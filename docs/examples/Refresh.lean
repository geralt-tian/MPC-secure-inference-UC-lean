import MpcUC

/-!
# Public scaling and share refresh

Work modulo 2^w. A public coefficient c multiplies the secret represented
by two additive shares. Setting c = 1 simply refreshes the shares.

Assume an ideal dealer supplies a fresh sharing (r, −r) of zero at finish.
At start the observed party sees only its input. Releasing its pad earlier
would already reveal its output. The dealer itself is outside this proof.
-/
set_option autoImplicit false
namespace Tutorial.Refresh
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Shares (w : Nat) := BitVec w × BitVec w
variable {w : Nat} (c : BitVec w)

-- 1. Each step uses one party's input and its own pad.
def step (x pad : BitVec w) := pad + c * x

def outputs (q : Shares w) (r : BitVec w) : Shares w :=
  (step c q.1 r, step c q.2 (-r))

theorem reconstruct (q : Shares w) (r : BitVec w) :
    (outputs c q r).1 + (outputs c q r).2 = c * (q.1 + q.2) := by
  simp only [outputs, step, BitVec.mul_add]
  rw [← BitVec.add_assoc, BitVec.add_comm r, BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]

-- With these sample inputs, the two outputs reconstruct to 9 modulo 256.
#eval let y := outputs 3#8 (250#8, 9#8) 5#8
      (y.1.toNat, y.2.toNat, (y.1 + y.2).toNat)

example : outputs 3#8 (250#8, 9#8) 5#8 = (243#8, 22#8) := by decide

-- 2. Separate the actual transcript from the ideal disclosure.
def side (p : Bool) (q : Shares w) := if p then q.2 else q.1

def real (p : Bool) : Port (Shares w) (Shares w) (BitVec w) (Shares w) := fun q =>
  (uniform w).bind fun r =>
    let o := outputs c q r
    .pure (o, side p q, side p (r,-r), side p o)

def fresh (q : Shares w) (m : BitVec w) : Shares w :=
  (m, c * (q.1 + q.2) - m)

def ideal (p : Bool) : Port (Shares w) (Shares w) (Shares w) Unit := fun q =>
  (uniform w).bind fun m =>
    let o := fresh c q m
    .pure (o, (side p q, side p o), ())

-- delay separates the local input at start from the output at finish.
def spec : Spec (Shares w) (Shares w) (BitVec w) (BitVec w) where
  ideal p := delay (ideal c p) id
  post q o := o.1 + o.2 = c * (q.1 + q.2)
  sound := by
    intro p q
    simp only [delay, ideal, Draw.all_bind, Draw.All, fresh]
    generalize uniform w = coins
    induction coins with
    | pure m => exact (BitVec.add_comm m _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩
  stable := by
    intro p p' q f
    simp only [delay, ideal, Draw.expect_bind, Draw.expect]

-- 3. Given local x and y, the local pad must be y − c*x.
def simulate (xy : Shares w) : Draw (BitVec w × Shares w) :=
  .pure (xy.1, xy.2 - c * xy.1, xy.2)

theorem joint (p : Bool) : LocalLaw (real c p) (ideal c p) (simulate c) := by
  intro q f
  let score := fun m =>
    (simulate c (side p q, side p (fresh c q m))).expect fun v => f (fresh c q m, v)
  simp only [real, ideal, Draw.expect_bind, Draw.expect]
  -- The ideal mask m = r + c*x₀ is uniform for every fixed input.
  rw [← uniform_add (c * q.1) score]
  apply Draw.congr
  intro r
  have eq : fresh c q (r + c * q.1) = outputs c q r := by
    refine Prod.ext rfl ?_
    change c * (q.1 + q.2) - (outputs c q r).1 = _
    rw [← reconstruct c q r, BitVec.add_comm, BitVec.add_sub_cancel]
  unfold score
  rw [eq]
  cases p <;> simp [side, simulate, Draw.expect, outputs, step, BitVec.add_sub_cancel]

-- The callback receives y only when the ideal service finishes.
def plan (x : BitVec w) : Draw (BitVec w × (BitVec w → Shares w)) :=
  .pure (x, fun y => (y - c * x, y))

theorem certified : Certified (spec c) (real c) :=
  ⟨fun p => (joint c p).delay (plan := plan c) (cut := id) (fun _ _ => rfl)⟩

-- 4. Reuse the library's private input decoder, simulator and UC lifting.
def operator : Operator := bundle (Inputs.pair (BitVec w)) (certified c)

theorem secure : Realizes (operator c).protocol (operator c).ideal :=
  (operator c).realization

-- The distinguishing error is zero at every allowed call budget.
theorem secure_exact :
    RealizesWithin (operator c).protocol (operator c).ideal (compSimPoly 2) (fun _ _ _ => 0) :=
  realizesWithin pair (certified c)

-- An honest client must issue finish before collecting the output shares.
theorem honest_output (κ : Nat) (p : Bool) (q : Shares w)
    {z : Trace (BitVec w) (Shares w) (BitVec w)}
    (hz : z ∈ (((server pair (real c)).protocol κ ∅).run (client p q.1 q.2)).eval.support) :
    ∃ o, z = success o ∧ o.1 + o.2 = c * (q.1 + q.2) := by
  have h := run_correct (Inputs.pair (BitVec w)) (certified c) κ p q (z := z)
  simp only [Inputs.pair, Bool.false_eq_true, ↓reduceIte] at h
  exact h hz

-- 5. A caller may use different word widths in different sessions.
-- Prove the caller's goal with ideal services first. This proof then
-- replaces all of them, reusing the original goal and call bound.
theorem compose {m : Nat} {width : Fin m → Nat}
    (cs : (j : Fin m) → BitVec (width j))
    {In Out N R G H : Type}
    {caller : HetMultiHybridProtocol m 2 In Out N R
      (fun j => Cmd (BitVec (width j))) (fun j => BitVec (width j))}
    {goal : IdealFunctionality 2 In Out G H} {b : Polynomial Nat}
    (budget : caller.PolyBounded b)
    (outer : Realizes (composeHetFamily caller fun j => (operator (cs j)).ideal.toProtocol) goal) :
    Realizes (composeHetFamily caller fun j => (operator (cs j)).protocol) goal :=
  Operator.compose (fun j => operator (cs j)) budget outer

end Tutorial.Refresh
