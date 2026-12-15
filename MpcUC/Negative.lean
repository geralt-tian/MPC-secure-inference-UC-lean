import MpcUC.Execution

set_option autoImplicit false
namespace PortUC.Negative

/-- Both ports always output Unit. Only the first reveals the private request. -/
def leaky : Port Bool Unit Bool Unit := fun b => .pure ((), b, ())
def silent : Port Bool Unit Unit Unit := fun _ => .pure ((), (), ())

def report : Observer Bool Unit Unit Bool Bool where
  init := .pure false
  start _ _ b := .pure (b, fun s _ => .pure s)
  talk s _ := .pure (s, s)

/-- Ask the observer while session 0 is pending, before any caller output. -/
def probe (b : Bool) : Env Bool Unit Unit Bool :=
  .start 0 b fun _ => .talk () fun answer => .done answer

/-- One ideal simulator must work for both probes, but cannot see their inputs. -/
theorem leaky_not_emulates : ¬ Emulates leaky silent := by
  intro h
  obtain ⟨τ, S, same⟩ := h Unit Bool Bool report
  have indist : exec silent S (probe false) = exec silent S (probe true) := by rfl
  have bad : (0 : Rat) = 1 :=
    (same (probe false)).trans (indist.trans (same (probe true)).symm)
  exact (by decide : (0 : Rat) ≠ 1) bad

end PortUC.Negative
