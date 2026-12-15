import MpcUC.Operator
import MpcUC.Negative

/-!
Two tests of the certificate boundary. The first isolates an incorrect
distribution of output shares. The second keeps the output fixed and
reveals a private request through the observer's early view.
-/
set_option autoImplicit false
namespace PortUC.Rejection

private def shareAt (p : Bool) (o : Bool × Bool) : Bool :=
  if p then o.2 else o.1

/-- A fair mask for XOR shares of false. Each party receives its own share. -/
def uniformFalse : Spec Unit (Bool × Bool) Unit Bool :=
  Spec.ofShares
    (fun _ => .coin (.pure (false, false)) (.pure (true, true)))
    (fun _ o => (o.1 ^^ o.2) = false)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => ()) shareAt (fun _ _ b => ((), b))

def fixedFalse (_ : Bool) : Port Unit (Bool × Bool) Unit Bool :=
  fun _ => .pure ((false, false), (), false)

theorem fixedFalse_correct (p : Bool) : Correct (fixedFalse p) uniformFalse.post :=
  fun _ => rfl

/-- For either party the probability of a true share is zero instead of one half. -/
theorem fixedFalse_not_sameOutput (p : Bool) :
    ¬ SameOutput (fixedFalse p) (uniformFalse.ideal p) := by
  intro h
  have bad := h () (fun o => if shareAt p o then 1 else 0)
  cases p <;> exact (by decide +kernel : (0 : Rat) ≠ (0 + 1) / 2) bad

theorem fixedFalse_not_certified : ¬ Certified uniformFalse fixedFalse :=
  fun c => fixedFalse_not_sameOutput false (c.refines false).sameOutput

/-- The caller always gets unit and neither observer gets any request data. -/
def silentSpec : Spec Bool Unit Unit Unit where
  ideal _ := Negative.silent
  post _ o := o = ()
  sound _ _ := rfl
  stable _ _ _ _ := rfl

theorem leaky_sameOutput (p : Bool) :
    SameOutput Negative.leaky (silentSpec.ideal p) := fun _ _ => rfl

theorem leaky_not_certified : ¬ Certified silentSpec (fun _ => Negative.leaky) :=
  fun c => Negative.leaky_not_emulates (c.uc false)

end PortUC.Rejection
