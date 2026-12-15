import MpcUC.Acceptance
import MpcUC.Example

/-!
One stateful caller, two child sessions, one adaptive choice by its client.
The client never receives the pair of output shares. Its only return values
are progress and the result of the caller's arithmetic checks.
-/
set_option autoImplicit false
namespace Study.CallerTest
open PortUC

inductive Command where
  | beginSEAF
  | finishBoth (choose : Bool)

/-- The caller starts the first session on one command, keeps its identifier
and runs the other service on the next command, completing in reverse order. -/
def app : Caller Demo.Requests Demo.Results Command Bool (Option Nat) where
  initial := none
  handle u d := match u, d with
    | none, .beginSEAF => .start 10 (.inl Demo.seaf) fun ok =>
        .ret (if ok then some 10 else none, ok)
    | some sid, .finishBoth c =>
        .start (sid + 1) (.inr (Demo.geo c)) fun ok =>
        .deliver (sid + 1) fun g =>
        .deliver sid fun s =>
          match g, s with
          | some (.inr y), some (.inl x) =>
            .ret (none, ok && (y.1 + y.2 == if c then 1 else 0) &&
              !(x.1.1 ^^ x.2.1) && (x.1.2 ^^ x.2.2))
          | _, _ => .ret (none, false)
    | _, _ => .ret (u, false)

def client (test : Bool → Bool) : Client Command Bool Unit Bool :=
  .call .beginSEAF fun ok =>
  .talk () fun c =>
  .call (.finishBoth c) fun passed =>
  .done (ok && passed && test c)

def observer : Observer ((SEAF.Early × Unit) ⊕ (GEO.Early × Unit))
    ((SEAF.OT.View × Unit) ⊕ (GEO.OT.View × Unit)) Unit Bool Bool where
  init := .pure false
  talk s _ := .pure (s, s)
  start s _ e := .pure ((match e with | .inl v => v.1.carryShare | .inr _ => s),
    fun now _ => .pure now)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem checks : plugged (Mixed.expanded false) observer app (client fun _ => true) = 1 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem choice : plugged (Mixed.expanded false) observer app (client id) = 1 / 2 := by
  decide +kernel

/-- Specialize the generic substitution theorem, without writing any
simulator for this caller, client or scheduling pattern. -/
theorem replay :
    ∃ (τ : Type) (S : Observer (SEAF.StartLeak ⊕ GEO.StartLeak) (Bool ⊕ BitVec 2) Unit Bool τ),
      plugged (Mixed.ideal false) S app (client fun _ => true) = 1 ∧
      plugged (Mixed.ideal false) S app (client id) = 1 / 2 := by
  obtain ⟨τ, S, same⟩ := Mixed.contextual false Unit Bool Bool observer
  exact ⟨τ, S, (same _ _ _ app _).symm.trans checks, (same _ _ _ app _).symm.trans choice⟩

end Study.CallerTest
