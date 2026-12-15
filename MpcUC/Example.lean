import MpcUC.Services

/-!
An executable schedule. It branches on a message obtained while SEAF is
still pending. Both requests to GEO reconstruct to 0, but their MWs differ.
-/
set_option autoImplicit false
namespace Study.Demo
open PortUC

def seaf : SEAF.Request := ⟨4, ⟨false, 1⟩, ⟨true, 2⟩, by decide, by decide⟩

def geo : Bool → GEO.Request
  | false => ⟨8, 6, 0, 0, by decide, by decide, by decide, by decide⟩
  | true => ⟨8, 6, 1, 15, by decide, by decide, by decide, by decide⟩

/-- Report the early carry share, then the late DReLU share of P₀.
A GEO activation in between preserves the state. -/
def observer : Observer (SEAF.Early ⊕ GEO.Early) (SEAF.Late ⊕ GEO.Late) Unit Bool Bool where
  init := .pure false
  talk s _ := .pure (s, s)
  start s _ e :=
    let state := match e with | .inl v => v.carryShare | .inr _ => s
    .pure (state, fun now t =>
      .pure (match t with | .inl v => v.out.1 | .inr _ => now))

abbrev Requests := SEAF.Request ⊕ GEO.Request
abbrev Results := SEAF.Outputs ⊕ GEO.Outputs

/-- Start 10, ask the observer, start 20, attempt SID reuse,
finish in reverse order, check retired identifiers and all outputs. -/
def schedule (test : Bool → Bool) : Env Requests Results Unit Bool :=
  .start 10 (.inl seaf) fun ok₁ =>
  .talk () fun c =>
  .start 20 (.inr (geo c)) fun ok₂ =>
  .start 10 (.inr (geo (!c))) fun duplicate =>
  .deliver 20 fun g =>
  .deliver 10 fun a =>
  .talk () fun d =>
  .deliver 20 fun replay =>
  .start 10 (.inl seaf) fun reuse =>
    match a, g with
    | some (.inl x), some (.inr y) =>
      .done (ok₁ && ok₂ && !duplicate && !reuse && replay.isNone &&
        ((y.1 + y.2) == (if c then 1 else 0)) &&
        !(x.1.1 ^^ x.2.1) && (x.1.2 ^^ x.2.2) &&
        (d == x.1.1) && (d == !c) && test c)
    | _, _ => .done false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem all_checks : exec (Mixed.real false) observer (schedule fun _ => true) = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem branch : exec (Mixed.real false) observer (schedule id) = 1 / 2 := by
  decide +kernel

/-- A single simulator, chosen before the two tests, passes both. -/
theorem ideal_checks :
    ∃ (τ : Type) (S : Observer (SEAF.StartLeak ⊕ GEO.StartLeak) (Bool ⊕ BitVec 2) Unit Bool τ),
      exec (Mixed.ideal false) S (schedule fun _ => true) = 1 ∧
      exec (Mixed.ideal false) S (schedule id) = 1 / 2 := by
  obtain ⟨τ, S, h⟩ := Mixed.uc false Unit Bool Bool observer
  exact ⟨τ, S, (h _).symm.trans all_checks, (h _).symm.trans branch⟩

end Study.Demo
