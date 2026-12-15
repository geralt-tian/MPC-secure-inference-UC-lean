import MpcUC.GeoRangeArithmetic
import MpcUC.GeoAdapter
import MpcUC.Operator
import MpcUC.Uniform

/-!
GEO Algorithm 5, with the strict cutoff and explicit ideal floor rescaling.
The paper's line 3 leaves the rescaling of a fixed-point product implicit.
Both parties multiply their unsigned local shares by the public coefficient
as unbounded integers. A separate ideal operation corrects the signed wrap,
floors the product at precision f and returns fresh additive shares.
The other ideal calls are the encoded exponential, DReLU and MUX.
-/
set_option autoImplicit false
namespace Study.GEO.RangeExp
open PortUC

variable {l f : Nat}

def share (x r : BitVec l) : Pair l := (r, x - r)

@[simp] theorem share_sum (x r : BitVec l) : (share x r).1 + (share x r).2 = x := by
  change r + (x - r) = x
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

def expected (a : Params l f) (q : Request l f) : Int :=
  if value q < 8 * scale f then rescale a (a.lookup (reduced q)) else 0

def target (a : Params l f) (q : Request l f) : BitVec l :=
  BitVec.ofInt l (expected a q)

def post (a : Params l f) (q : Request l f) (o : Pair l) : Prop :=
  (o.1 + o.2).toInt = expected a q

theorem target_exact (a : Params l f) (q : Request l f) :
    (target a q).toInt = expected a q := by
  have hl : 0 < l := by have := q.width; omega
  unfold target expected
  split
  · exact rescale_exact _ _ hl
  · have h : 0 < (2 : Int)^(l-1) := Int.pow_pos (by decide)
    exact BitVec.toInt_ofInt_eq_self hl (by omega) h

/-- The numerical target at minimum width needs no comparison or MUX. -/
theorem no_cutoff (a : Params l f) (q : Request l f) (hl : l = f+4) :
    expected a q = rescale a (a.lookup (reduced q)) := by
  simp only [expected, minimum_width q hl, ↓reduceIte]

/-- FExp on both reduced shares, with an independently masked output. -/
def fExp (a : Params l f) (z : Pair (f+3)) (r : BitVec l) : Pair l :=
  share (a.lookup z) r

def localProduct (a : Params l f) (s : BitVec l) : Int :=
  (s.toNat : Int) * a.coeff

/-- This correction is internal to the ideal rescaling call. Each party
supplies its own sExp share and full local product. The correction and the
other party's product are absent from the local view. -/
def fRound (a : Params l f) (s : Pair l) (u : Int × Int) (r : BitVec l) : Pair l :=
  let wrap := (s.1.toNat : Int) + s.2.toNat - (s.1 + s.2).toInt
  let scaled := (u.1 + u.2 - wrap * a.coeff) / scale f
  share (BitVec.ofInt _ scaled) r

theorem round_exact (a : Params l f) (s : Pair l) (r : BitVec l) :
    fRound a s (localProduct a s.1, localProduct a s.2) r =
    share (BitVec.ofInt l (rescale a (s.1 + s.2))) r := by
  have h : localProduct a s.1 + localProduct a s.2 -
      ((s.1.toNat : Int) + s.2.toNat - (s.1 + s.2).toInt) * a.coeff =
      (s.1 + s.2).toInt * a.coeff := by
    rw [Int.sub_mul, Int.add_mul]
    unfold localProduct
    omega
  simp only [fRound, h, rescale]

/-- Independent local flooring can lose an encoded unit even with no wrap. -/
theorem local_floor_witness :
    ((1 : Int) * 1) / 2 + ((1 : Int) * 1) / 2 = 0 ∧
    (((1 : Int) + 1) * 1) / 2 = 1 := by decide

def fDReLU (x : Pair l) (r : Bool) : Bool × Bool :=
  (r, decide (0 ≤ (x.1 + x.2).toInt) ^^ r)

def fMux (s : Pair l) (b : Bool × Bool) (r : BitVec l) : Pair l :=
  share (if b.1 ^^ b.2 then s.1 + s.2 else 0) r

structure Replies (l : Nat) where
  exp : BitVec l
  scaled : BitVec l
  keep : Bool

/-- Lines 1–4 run for every request. Even a discarded exponential is
evaluated on its wrapped input in the smaller ring. -/
def calls (a : Params l f) (q : Request l f) (r : Replies l) : Replies l × Replies l :=
  let s := fExp a (reduced q) r.exp
  let y := fRound a s (localProduct a s.1, localProduct a s.2) r.scaled
  let b := fDReLU (testShares q) r.keep
  (⟨s.1, y.1, b.1⟩, ⟨s.2, y.2, b.2⟩)

def finish (v : Replies l × Replies l) (m : BitVec l) : Pair l :=
  fMux (v.1.scaled, v.2.scaled) (v.1.keep, v.2.keep) m

private def secrets (a : Params l f) (q : Request l f) : Replies l :=
  ⟨a.lookup (reduced q), BitVec.ofInt l (rescale a (a.lookup (reduced q))),
   decide (value q < 8 * scale f)⟩

private def other (s r : Replies l) : Replies l :=
  ⟨s.exp - r.exp, s.scaled - r.scaled, s.keep ^^ r.keep⟩

private theorem calls_eq (a : Params l f) (q : Request l f) (r : Replies l) :
    calls a q r = (r, other (secrets a q) r) := by
  have h : decide (0 ≤ ((testShares q).1 + (testShares q).2).toInt) =
      decide (value q < 8 * scale f) := by simp only [cutoff]
  simp only [calls, round_exact, fExp, share_sum, fDReLU, h]
  rfl

theorem finish_eq (a : Params l f) (q : Request l f) (r : Replies l) (m : BitVec l) :
    finish (calls a q r) m = share (target a q) m := by
  have xor (x y : Bool) : (x ^^ (y ^^ x)) = y := by cases x <;> cases y <;> rfl
  simp only [finish, fMux, calls_eq, other, xor, secrets, decide_eq_true_eq,
    target, expected]
  rw [BitVec.add_comm r.scaled, BitVec.sub_add_cancel]
  split
  · rfl
  · simp

theorem correct_tape (a : Params l f) (q : Request l f) (r : Replies l) (m : BitVec l) :
    post a q (finish (calls a q r) m) := by
  rw [finish_eq, post, share_sum, target_exact]

structure Early (l f : Nat) where
  input : BitVec l
  expArg : BitVec (f+3)
  replies : Replies l
  product : Int
  dreluArg : BitVec l

structure Late (l : Nat) where
  muxValue : BitVec l
  muxChoice : Bool
  out : BitVec l

def early (a : Params l f) (p : Bool) (x : BitVec l) (r : Replies l) : Early l f :=
  ⟨x, affine p (4 * scale f - 1) (x.setWidth _), r, localProduct a r.exp,
   affine p (8 * scale f - 1) x⟩

def late (r : Replies l) (o : BitVec l) : Late l := ⟨r.scaled, r.keep, o⟩

/-- The inputs in the observation are exactly the shares sent to FExp and DReLU. -/
theorem arguments (a : Params l f) (p : Bool) (q : Request l f) (r : Replies l) :
    let v := early a p (atParty p q.x) r
    v.expArg = atParty p (reduced q) ∧ v.dreluArg = atParty p (testShares q) := by
  cases p <;> exact ⟨rfl, rfl⟩

def masks (l : Nat) : Draw (Replies l) :=
  (uniform l).bind fun x => (uniform l).bind fun y =>
    .coin (.pure ⟨x, y, false⟩) (.pure ⟨x, y, true⟩)

def service (a : Params l f) (p : Bool) : Port (Request l f) (Pair l) (Early l f) (Late l) :=
  fun q => (masks l).bind fun r => (uniform l).bind fun m =>
    let v := calls a q r
    let t := atParty p v
    let o := finish v m
    .pure (o, early a p (atParty p q.x) t, late t (atParty p o))

def sample (a : Params l f) (q : Request l f) : Draw (Pair l) :=
  (uniform l).bind fun m => .pure (share (target a q) m)

theorem sample_ok (a : Params l f) (q : Request l f) : (sample a q).All (post a q) := by
  simp only [sample, Draw.all_bind, Draw.All, post, share_sum, target_exact]
  generalize uniform l = d
  induction d <;> simp [Draw.All, *]

/-- The parameters are public. The simulator gets only one input share
at start and the corresponding output share at delivery. -/
def spec (a : Params l f) : Spec (Request l f) (Pair l) (BitVec l) (BitVec l) :=
  Spec.ofShares (sample a) (post a) (sample_ok a) (fun p q => atParty p q.x)
    atParty (fun _ i o => (i, o))

def plan (a : Params l f) (p : Bool) (x : BitVec l) :
    Draw (Early l f × (BitVec l → Late l)) :=
  (masks l).bind fun r => .pure (early a p x r, late r)

theorem local_replies (a : Params l f) (p : Bool) (q : Request l f) (g : Replies l → Rat) :
    (masks l).expect (fun r => g (atParty p (calls a q r))) = (masks l).expect g := by
  simp only [calls_eq, atParty]
  cases p
  · rfl
  · generalize secrets a q = s
    simp only [masks, Draw.expect_bind, Draw.expect, other, ↓reduceIte]
    rw [uniform_sub s.exp (fun x => (uniform l).expect fun y =>
      (g ⟨x, s.scaled - y, s.keep ^^ false⟩ + g ⟨x, s.scaled - y, s.keep ^^ true⟩) / 2)]
    apply Draw.congr
    intro x
    rw [uniform_sub s.scaled (fun y =>
      (g ⟨x, y, s.keep ^^ false⟩ + g ⟨x, y, s.keep ^^ true⟩) / 2)]
    apply Draw.congr
    intro y
    cases s.keep
    · rfl
    · rw [Rat.add_comm]
      rfl

private def ideal (a : Params l f) (p : Bool) :
    Port (Request l f) (Pair l) (BitVec l × BitVec l) Unit := fun q =>
  (sample a q).bind fun o => .pure (o, (atParty p q.x, atParty p o), ())

private def simulate (a : Params l f) (p : Bool) (i : BitVec l × BitVec l) :
    Draw (Early l f × Late l) :=
  (plan a p i.1).bind fun t => .pure (t.1, t.2 i.2)

private theorem joint (a : Params l f) (p : Bool) :
    LocalLaw (service a p) (ideal a p) (simulate a p) := by
  intro q g
  let score := fun (m : BitVec l) (r : Replies l) =>
    let o := share (target a q) m
    g (o, early a p (atParty p q.x) r, late r (atParty p o))
  simp only [service, finish_eq, ideal, sample, simulate, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ (Draw.exchange (uniform l) (masks l) score).symm
  exact local_replies a p q (fun r => (uniform l).expect fun m => score m r)

theorem accepted (a : Params l f) : Certified (spec a) (service a) := by
  constructor
  intro p
  have h : SplitLaw (simulate a p) id (plan a p) := by
    intro i g
    simp only [simulate, Draw.expect_bind, Draw.expect, id_eq]
  have ports : (spec a).ideal p = delay (ideal a p) id := by
    funext q
    simp only [spec, Spec.ofShares, delay, ideal, id_eq]
    generalize sample a q = d
    induction d <;> simp [Draw.bind, *]
  rw [ports]
  exact (joint a p).delay h

theorem correct (a : Params l f) (p : Bool) : Correct (service a p) (post a) :=
  (accepted a).correct p

theorem uc (a : Params l f) (p : Bool) : Emulates (service a p) ((spec a).ideal p) :=
  (accepted a).uc p

end Study.GEO.RangeExp
