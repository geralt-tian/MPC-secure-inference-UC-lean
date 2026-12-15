import MpcUC.Examples.PrivateAnd
import MpcUC.Diagnostics

/-!
# Three broken protocols and a broken simulator for a correct one

Each failure is a proved negation. None relies on a tactic failing.
-/
set_option autoImplicit false
namespace Examples.PrivateAnd

open PortUC PortUC.Bridge.Staged

-- 1. Read the wrong OT branch. Input (true,false) should reconstruct false.
def swapped (p : Bool) : Port Bits Bits Bool Late :=
  fun q => (real p (q.1, !q.2)).bind fun z =>
    .pure (z.1, (if p then q.2 else q.1), z.2.2)

theorem swapped_incorrect (p : Bool) : ¬ Correct (swapped p) post := by
  intro h
  have bad := h (true,false)
  exact Bool.noConfusion (show true = false from bad.1)

-- 2. Reusing the constant zero in place of the fresh bit preserves the
-- answer but makes Alice's output deterministically false.
def fixed (p : Bool) : Port Bits Bits Bool Late :=
  fun q => .pure (step p q false)

theorem fixed_correct (p : Bool) : Correct (fixed p) post := by
  intro q
  have h := correct p q
  exact h.1

theorem fixed_wrong_law (p : Bool) :
    ¬ SameOutput (fixed p) (contract.spec.ideal p) := by
  intro same
  have bad := same (false,false) (fun o => if o.1 then 1 else 0)
  exact (by decide +kernel : (0 : Rat) ≠ (0 + 1) / 2) bad

theorem fixed_rejected : ¬ Certified contract.spec fixed :=
  fun cert => fixed_wrong_law false (cert.refines false).sameOutput

-- 3. Also broadcast Alice's input at start. Both the answer and the
-- entire output distribution still match. Bob can distinguish two
-- requests even when his own input is false and the AND result is false.
def broadcast (p : Bool) : Port Bits Bits Bits Late := fun q =>
  (real p q).bind fun z => .pure (z.1, (z.2.1, q.1), z.2.2)

theorem broadcast_same (p : Bool) :
    SameOutput (broadcast p) (contract.spec.ideal p) := by
  refine SameOutput.trans (F := real p) ?_ (certified.refines p).sameOutput
  intro q f
  simp only [broadcast, Draw.expect_bind, Draw.expect]

theorem broadcast_correct (p : Bool) : Correct (broadcast p) post :=
  (broadcast_same p).correct (contract.spec.sound p)

theorem broadcast_rejected : ¬ Certified contract.spec broadcast := by
  intro cert
  have bad := contract.early_eq cert true (false,false) (true,false) rfl
    (fun view => if view.2 then 1 else 0)
  exact (by decide +kernel : ((0 + 0) / 2 : Rat) ≠ (1 + 1) / 2) bad

-- 4. The protocol is fine here. A proposed simulator forgets to XOR
-- Alice's input into the second offered bit. The first mismatch is a
-- concrete joint event of mass 1/2 in the real run and 0 in this replay.
def badPlan (p x : Bool) : Draw (Bool × (Bool → Late)) :=
  .pure (x, fun out => if p then .receiver out else .sender out (out,out))

def witness : Bits × Bool × Late :=
  ((false,false), true, .sender false (false,true))

theorem found :
    contract.mismatch real badPlan false (true,false) = some witness := by decide +kernel

theorem probabilities :
    (real false (true,false)).mass witness = 1/2 ∧
    (contract.replay badPlan false (true,false)).mass witness = 0 := by decide +kernel

theorem bad_plan_rejected : ¬ contract.Matches real badPlan := by
  intro h
  have none := (contract.matches_iff real badPlan).mp h false (true,false)
  rw [found] at none
  contradiction

-- Exhausting this tiny domain also gives an alternative proof of joint.
theorem checked_joint : contract.Matches real plan := by
  apply (contract.matches_iff real plan).mpr
  rintro p ⟨x,y⟩
  cases p <;> cases x <;> cases y <;> decide +kernel

-- Equal laws need not have equal coin trees or equal counts of leaves.
theorem different_trees :
    (Draw.coin (.pure false) (.coin (.pure true) (.pure true))).firstDifference
      (.coin (.pure true) (.pure false)) = none := by decide +kernel

end Examples.PrivateAnd
