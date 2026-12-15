import MpcUC.Timed

/-!
The ideal timing for SEAF matters. A caller can ask for the observer's
prediction after Comp&Eq, before the output is delivered.
-/
set_option autoImplicit false
namespace Study.SEAF.Timing
open PortUC

def q : Request := ⟨4, ⟨false, 1⟩, ⟨true, 2⟩, by decide, by decide⟩

/-- A different ideal functionality. Both bits are fresh and hidden until delivery. -/
def allLate : Port Request Outputs (Nat × Word) Bits :=
  delay (idealPort false) fun l => ((l.H, l.input), l.out)

def predict : Observer Early Late Unit Bool Bool where
  init := .pure false
  talk b _ := .pure (b, b)
  start _ _ v := .pure (true ^^ v.input.m ^^ v.carryShare, fun s _ => .pure s)

def probe : Env Request Outputs Unit Bool :=
  .start 0 q fun _ =>
  .talk () fun guess =>
  .deliver 0 fun o => .done (match o with
    | some out => out.1.1 == guess
    | none => false)

theorem real_certain : exec (realPort false) predict probe = 1 := by
  decide +kernel

private def win (b g : Bool) : Rat := if (b == g) then 1 else 0

private theorem half (d : Draw Bool) :
    (d.expect (win false) + d.expect (win true)) / 2 = 1 / 2 := by
  let coin := Draw.coin (.pure false) (.pure true)
  have h := coin.exchange d win
  have h' : (fun g => coin.expect fun b => win b g) = (fun _ : Bool => (1 : Rat) / 2) := by
    funext g
    cases g <;> decide +kernel
  rw [h', Draw.expect_const] at h
  exact h

theorem ideal_half {σ : Type} (S : Observer (Nat × Word) Bits Unit Bool σ) :
    exec allLate S probe = 1 / 2 := by
  unfold exec
  refine Eq.trans ?_ (S.init.expect_const (1 / 2))
  apply Draw.congr
  intro s
  let guess := (S.start s 0 (q.H, q.a)).bind fun x =>
    (S.talk x.1 ()).bind fun y => Draw.pure y.2
  simp only [probe, run, activate, allLate, delay, idealPort, Draw.expect_bind, Draw.expect,
    put, ↓reduceIte, Draw.expect_const]
  have h := half guess
  simp only [guess, Draw.expect_bind, Draw.expect, win] at h
  have dbl (a : Rat) : (a + a) / 2 = a := by grind
  simp only [dbl]
  exact h

/-- The failure concerns a fresh independently masked all-late ideal port.
It does not imply leakage of the underlying secret. -/
theorem cannot_delay_both : ¬ Emulates (realPort false) allLate := by
  intro h
  obtain ⟨_, S, same⟩ := h Unit Bool Bool predict
  exact (by decide +kernel : (1 : Rat) ≠ 1 / 2)
    (real_certain.symm.trans ((same probe).trans (ideal_half S)))

end Study.SEAF.Timing
