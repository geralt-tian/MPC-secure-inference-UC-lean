import MpcUC.GeoDivCalls
import MpcUC.Operator
import MpcUC.Uniform

/-!
A two-stage passive certificate for GEO Algorithm 3. Stage one exposes
the observed party's local tables, inputs and replies through DReLU.
Stage two exposes its B2A argument, reply and final output. The simulator
receives the local input and public parameters first, then the local output.
MW, two LUTs, DReLU and B2A use fresh, independent ideal masks.
-/
set_option autoImplicit false
namespace Study.GEO.Division
open PortUC

variable {w k : Nat}

structure Early (w k : Nat) where
  input : Input
  rows : Tables w k
  replies : Replies w k
  dreluArg : BitVec (k+1)

structure Late (w : Nat) where
  b2aArg : Bool
  b2aReply : BitVec (w+1)
  out : BitVec (w+1)

def early (p : Bool) (i : Input) (r : Replies w k) : Early w k :=
  ⟨i, tables w k p i, r, temp p i r.residue⟩

def masks (w k : Nat) : Draw (Replies w k) :=
  (uniform 2).bind fun i =>
    (uniform (w+1)).bind fun x =>
      (uniform (k+1)).bind fun y =>
        .coin (.pure ⟨i, x, y, false⟩) (.pure ⟨i, x, y, true⟩)

/-- The actual transcript includes only this party's arguments and replies.
Its MW share is the index share passed to both LUTs. -/
def trace (p : Bool) (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    Outputs w × Early w k × Late w :=
  let v := atParty p (calls q r)
  let (o, t) := finish q r m
  (o, early p (localInput p q) v, ⟨v.carry, atParty p t, atParty p o⟩)

def service (w k : Nat) (p : Bool) : Port (Request w k) (Outputs w) (Early w k) (Late w) :=
  fun q => (masks w k).bind fun r =>
    (uniform (w+1)).bind fun m => .pure (trace p q r m)

/-- The independent specification samples a fresh sharing of the signed floor. -/
def sample (q : Request w k) : Draw (Outputs w) :=
  (uniform (w+1)).bind fun m => .pure (share (target q) m)

theorem sample_ok (q : Request w k) : (sample q).All (post q) := by
  simp only [sample, Draw.all_bind, Draw.All, post, share_sum, target_exact]
  generalize uniform (w+1) = d
  induction d <;> simp [Draw.All, *]

def spec (w k : Nat) : Spec (Request w k) (Outputs w) Input (BitVec (w+1)) :=
  Spec.ofShares sample post sample_ok localInput atParty (fun _ i o => (i, o))

/-- Recover the local B2A reply only when the ideal service releases out. -/
def late (p : Bool) (i : Input) (r : Replies w k) (out : BitVec (w+1)) : Late w :=
  ⟨r.carry, out - partialQuot p i r.quotient, out⟩

def plan (w k : Nat) (p : Bool) (i : Input) :
    Draw (Early w k × (BitVec (w+1) → Late w)) :=
  (masks w k).bind fun r => .pure (early p i r, late p i r)

private theorem recover (p : Bool) (q : Request w k) (r : Replies w k)
    (m : BitVec (w+1)) :
    atParty p (finish q r m).2 =
      atParty p (finish q r m).1 -
        partialQuot p (localInput p q) (atParty p (calls q r)).quotient := by
  cases p <;> simp only [finish, atParty, Bool.false_eq_true, ↓reduceIte] <;>
    rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem outputs (q : Request w k) (r : Replies w k) (m : BitVec (w+1)) :
    (finish q r m).1 = share (target q) (m + base q r) := by
  have first : (finish q r m).1.1 = m + base q r := by
    simp only [finish, calls_eq, base, fB2A, share]
    exact BitVec.add_comm _ _
  refine Prod.ext first ?_
  change (finish q r m).1.2 = target q - (m + base q r)
  rw [← first, BitVec.eq_sub_iff_add_eq, BitVec.add_comm]
  exact reconstruct q r m

/-- Real and simulated records match for a particular change of masks.
Only this proof of equality uses the other party's data. -/
private theorem trace_eq (p : Bool) (q : Request w k) (r : Replies w k)
    (m : BitVec (w+1)) :
    let v := atParty p (calls q r)
    let o := share (target q) (m + base q r)
    trace p q r m = (o, early p (localInput p q) v,
      late p (localInput p q) v (atParty p o)) := by
  simp only [trace, late]
  rw [recover, outputs]

/-- The complete vector of the first four local replies is uniform for
either party, independent of the input shares. -/
theorem local_replies (p : Bool) (q : Request w k) (f : Replies w k → Rat) :
    (masks w k).expect (fun r => f (atParty p (calls q r))) =
    (masks w k).expect f := by
  simp only [calls_eq, atParty]
  cases p
  · rfl
  · generalize secrets q = s
    simp only [masks, Draw.expect_bind, Draw.expect, other, ↓reduceIte]
    rw [uniform_sub s.index (fun i => (uniform (w+1)).expect fun x =>
      (uniform (k+1)).expect fun y =>
        (f ⟨i, s.quotient - x, s.residue - y, s.carry ^^ false⟩ +
         f ⟨i, s.quotient - x, s.residue - y, s.carry ^^ true⟩) / 2)]
    apply Draw.congr
    intro i
    rw [uniform_sub s.quotient (fun x => (uniform (k+1)).expect fun y =>
      (f ⟨i, x, s.residue - y, s.carry ^^ false⟩ +
       f ⟨i, x, s.residue - y, s.carry ^^ true⟩) / 2)]
    apply Draw.congr
    intro x
    rw [uniform_sub s.residue (fun y =>
      (f ⟨i, x, y, s.carry ^^ false⟩ + f ⟨i, x, y, s.carry ^^ true⟩) / 2)]
    apply Draw.congr
    intro y
    cases s.carry
    · rfl
    · rw [Rat.add_comm]
      rfl

private def ideal (w k : Nat) (p : Bool) :
    Port (Request w k) (Outputs w) (Input × BitVec (w+1)) Unit := fun q =>
  (sample q).bind fun o => .pure (o, (localInput p q, atParty p o), ())

private def simulate (w k : Nat) (p : Bool) (l : Input × BitVec (w+1)) :
    Draw (Early w k × Late w) :=
  (plan w k p l.1).bind fun v => .pure (v.1, v.2 l.2)

private theorem joint (p : Bool) :
    LocalLaw (service w k p) (ideal w k p) (simulate w k p) := by
  intro q f
  let score := fun (m : BitVec (w+1)) (r : Replies w k) =>
    let o := share (target q) m
    f (o, early p (localInput p q) r, late p (localInput p q) r (atParty p o))
  simp only [service, ideal, sample, simulate, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ (Draw.exchange (uniform (w+1)) (masks w k) score).symm
  refine Eq.trans ?_ (local_replies p q (fun r => (uniform (w+1)).expect fun m => score m r))
  apply Draw.congr
  intro r
  simp only [trace_eq]
  exact uniform_add (base q r) (fun m => score m (atParty p (calls q r)))

/-- Both observer choices use the same ideal output law. Its late field is
withheld until the environment delivers that particular session. -/
theorem accepted (w k : Nat) : Certified (spec w k) (service w k) := by
  constructor
  intro p
  have h : SplitLaw (simulate w k p) id (plan w k p) := by
    intro l f
    simp only [simulate, Draw.expect_bind, Draw.expect, id_eq]
  have ports : (spec w k).ideal p = delay (ideal w k p) id := by
    funext q
    simp only [spec, Spec.ofShares, delay, ideal, id_eq]
    generalize sample q = d
    induction d <;> simp [Draw.bind, *]
  rw [ports]
  exact (joint p).delay h

theorem correct (w k : Nat) (p : Bool) : Correct (service w k p) post :=
  (accepted w k).correct p

theorem uc (w k : Nat) (p : Bool) :
    Emulates (service w k p) ((spec w k).ideal p) :=
  (accepted w k).uc p

end Study.GEO.Division
