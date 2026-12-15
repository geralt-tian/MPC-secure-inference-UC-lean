import MpcUC.Papers
import MpcUC.Upstream.GMW

/-!
GEO Algorithms 1–6 as fixed-width functions for the Frontier GMW backend.
Each party supplies its own word. The signed input bounds are checked inside
the function, with zero as the common off-domain result. The two input
shares must stay ordered since MW and the encoded table entries can depend
on their decomposition.

Each certificate is for a circuit computing the stated result, with external
output mask inputs. Freshness is a separate requirement on the caller.
No internal hybrid transcript is released. In particular a fixed per-row mask in a local-shift function
is a numerical parameter and does not provide any privacy by itself.
-/
set_option autoImplicit false
namespace Study.GEO.Circuit
open Study.Upstream.GMW

variable {w k n l f d μ : Nat}

private theorem word_bound (x : BitVec (w+1)) :
    0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 2 * (2 : Int)^w := by
  have h := x.isLt
  rw [Nat.pow_succ, Nat.mul_comm] at h
  have cast : ((2^w : Nat) : Int) = (2 : Int)^w := Int.natCast_pow 2 w
  rw [← cast]
  omega

/-- Public B and the signed range of the reconstructed input. -/
abbrev Valid (w : Nat) (B : Int) (z : BitVec (w+1) × BitVec (w+1)) :=
  (0 < B ∧ B ≤ (2 : Int)^w) ∧
    (-B ≤ signed (2^w) z.1.toNat z.2.toNat ∧ signed (2^w) z.1.toNat z.2.toNat < B)

def request (w : Nat) (B : Int) (z : BitVec (w+1) × BitVec (w+1))
    (h : Valid w B z) : Request :=
  ⟨2^w, B, z.1.toNat, z.2.toNat, h.1, word_bound _, word_bound _, h.2⟩

/-- Algorithm 1 with all three comparison branches and corrected widths. -/
def impl1 (w : Nat) (B : Int) : WordFn (w+1) 2 := fun z =>
  if h : Valid w B z then BitVec.ofInt 2 (Compare.algorithm1 (request w B z h)) else 0

def ref1 (w : Nat) (B : Int) : WordFn (w+1) 2 := fun z =>
  if Valid w B z then BitVec.ofInt 2 (mw (2^w) z.1.toNat z.2.toNat) else 0

theorem alg1 (w : Nat) (B : Int) : Secure (impl1 w B) (ref1 w B) := by
  apply certify
  intro z
  unfold impl1 ref1
  split
  · rw [Compare.algorithm1_correct]
    rfl
  · rfl

/-- Algorithm 2 returns MW on shares reduced modulo 2B. -/
def impl2 (w : Nat) (B : Int) : WordFn (w+1) 2 := fun z =>
  if h : Valid w B z ∧ 4 * B ∣ 2 * (2 : Int)^w
  then BitVec.ofInt 2 (Lift.algorithm2 (request w B z h.1)) else 0

def ref2 (w : Nat) (B : Int) : WordFn (w+1) 2 := fun z =>
  if Valid w B z ∧ 4 * B ∣ 2 * (2 : Int)^w
  then BitVec.ofInt 2 (mw B ((z.1.toNat : Int) % (2*B)) ((z.2.toNat : Int) % (2*B)))
  else 0

theorem alg2 (w : Nat) (B : Int) : Secure (impl2 w B) (ref2 w B) := by
  apply certify
  intro z
  unfold impl2 ref2
  split
  · rename_i h
    rw [Lift.algorithm2_correct _ h.2]
    rfl
  · rfl

/-- A fixed internal tape suffices for the circuit because reconstruction
is independent of all five masks. The external output mask remains fresh. -/
def impl3 (w k : Nat) (B D : Int) : WordFn (w+1) (w+1) := fun z =>
  if h : Valid w B z ∧ 0 < D ∧ D ≤ (2 : Int)^k then
    let q : Division.Request w k := ⟨request w B z h.1, rfl, D, h.2.1, h.2.2⟩
    let o := (Division.finish q ⟨0, 0, 0, false⟩ 0).1
    o.1 + o.2
  else 0

def ref3 (w k : Nat) (B D : Int) : WordFn (w+1) (w+1) := fun z =>
  if Valid w B z ∧ 0 < D ∧ D ≤ (2 : Int)^k
  then BitVec.ofInt _ (signed (2^w) z.1.toNat z.2.toNat / D) else 0

theorem alg3 (w k : Nat) (B D : Int) : Secure (impl3 w k B D) (ref3 w k B D) := by
  apply certify
  intro z
  unfold impl3 ref3
  split
  · dsimp only
    rw [Division.reconstruct]
    rfl
  · rfl

/-- Algorithm 4 with exact floor truncation of the reconstructed row. -/
theorem alg4 (a : Tables.Exp.Params μ f d l) :
    Secure (Tables.Exp.output a) (Tables.Exp.target a) :=
  certify (Tables.Exp.exact a)

/-- Algorithm 4 with local shifts and a fixed tape. The carry stays in
the reference function, including when the signed result wraps. -/
def impl4Shift (a : Tables.Exp.Params μ f d l) (m : Fin 3 → Tables.Exp.Full μ) :
    WordFn (f+3) l := fun z =>
  (Tables.shifted (2*μ+2+d) (52-d) (Tables.Exp.entry a z) m z).setWidth l

def ref4Shift (a : Tables.Exp.Params μ f d l) (m : Fin 3 → Tables.Exp.Full μ) :
    WordFn (f+3) l := fun z =>
  let i := Tables.slot z
  let x := Tables.Exp.entry a z i
  BitVec.ofInt l (Shift.floorValue (52-d) x - Shift.carry (52-d) (m i) (x - m i))

theorem alg4_shift (a : Tables.Exp.Params μ f d l) (m : Fin 3 → Tables.Exp.Full μ) :
    Secure (impl4Shift a m) (ref4Shift a m) :=
  certify fun z => Tables.Exp.algorithm4 a z m

/-- Algorithm 5 computes all calls even on the discarded branch. -/
def impl5 (a : RangeExp.Params l f) : WordFn l l := fun z =>
  if h : f+4 ≤ l ∧ 0 ≤ (z.1 + z.2).toInt then
    let q : RangeExp.Request l f := ⟨z, h.1, h.2⟩
    let o := RangeExp.finish (RangeExp.calls a q ⟨0, 0, false⟩) 0
    o.1 + o.2
  else 0

def ref5 (a : RangeExp.Params l f) : WordFn l l := fun z =>
  if h : f+4 ≤ l ∧ 0 ≤ (z.1 + z.2).toInt then
    RangeExp.target a ⟨z, h.1, h.2⟩
  else 0

theorem alg5 (a : RangeExp.Params l f) : Secure (impl5 a) (ref5 a) := by
  apply certify
  intro z
  unfold impl5 ref5
  split
  · dsimp only
    rw [RangeExp.finish_eq, RangeExp.share_sum]
  · rfl

/-- Instantiate the reduced exponential lookup with the exact-floor
Algorithm 4 circuit map and retain Algorithm 5's strict range predicate. -/
theorem alg5_table (a : Tables.Exp.Params μ f f l)
    (c : Int) (hc : 0 ≤ c ∧ c ≤ (2 : Int)^f) :
    Secure (impl5 (f:=f) (l:=l) ⟨Tables.Exp.output a, c, hc⟩)
      (ref5 (Tables.Exp.rangeParams a c hc)) := by
  rw [show Tables.Exp.output a = Tables.Exp.target a from funext (Tables.Exp.exact a)]
  exact alg5 (Tables.Exp.rangeParams a c hc)

/-- Algorithm 6 with exact floor truncation and signed output extension. -/
theorem alg6 (a : Tables.Sin.Params n d l) :
    Secure (Tables.Sin.output a) (Tables.Sin.target a) :=
  certify (Tables.Sin.exact a)

/-- Algorithm 6 with local shifts. Sign extension follows the carry. -/
def impl6Shift (a : Tables.Sin.Params n d l) (m : Fin 3 → BitVec 64) :
    WordFn (n+1) l := fun z =>
  (Tables.shifted (5+d) (58-d) (Tables.Sin.entry a z) m z).signExtend l

def ref6Shift (a : Tables.Sin.Params n d l) (m : Fin 3 → BitVec 64) :
    WordFn (n+1) l := fun z =>
  let i := Tables.slot z
  let x := Tables.Sin.entry a z i
  let low := BitVec.ofInt (5+d) (Shift.floorValue (58-d) x - Shift.carry (58-d) (m i) (x - m i))
  BitVec.ofInt l low.toInt

theorem alg6_shift (a : Tables.Sin.Params n d l) (m : Fin 3 → BitVec 64) :
    Secure (impl6Shift a m) (ref6Shift a m) := by
  apply certify
  intro z
  exact (BitVec.ofInt_toInt (x := impl6Shift a m z)).symm.trans
    (congrArg (BitVec.ofInt l) (Tables.Sin.algorithm6 a z m))

/-- A proper subset of the domain. At input −B the small ring MW and
the signed quotient are nonzero. Input +B is rejected. -/
theorem signed_boundary :
    let lo := (12#4, 0#4)
    let hi := (4#4, 0#4)
    Valid 3 4 lo ∧ ¬ Valid 3 4 hi ∧
    impl1 3 4 lo = 1 ∧ impl2 3 4 lo = 1 ∧ (impl3 3 1 4 2 lo).toInt = -2 ∧
    impl1 3 4 hi = 0 ∧ impl2 3 4 hi = 0 ∧ impl3 3 1 4 2 hi = 0 := by decide +kernel

end Study.GEO.Circuit
