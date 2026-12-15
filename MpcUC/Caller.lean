import MpcUC.Execution

/-! Deterministic changes to the caller interface leave the observer unchanged. -/

set_option autoImplicit false
namespace PortUC

variable {Q O Q' O' C R σ E T I J : Type}

def adapt (a : Q' → Q) (b : O → O') (P : Port Q O E T) : Port Q' O' E T :=
  fun q => (P (a q)).bind fun z => .pure (b z.1, z.2)

private def translate (a : Q' → Q) (b : O → O') : Env Q' O' C R → Env Q O C R
  | .done x => .done x
  | .coin l r => .coin (translate a b l) (translate a b r)
  | .talk c k => .talk c fun r => translate a b (k r)
  | .start i q k => .start i (a q) fun x => translate a b (k x)
  | .deliver i k => .deliver i fun o => translate a b (k (o.map b))

private def mapSlot (b : O → O') : Slot O σ → Slot O' σ
  | .fresh => .fresh
  | .pending o resume => .pending (b o) resume
  | .closed => .closed

private theorem map_put (b : O → O') (m : Table O σ) (i : Nat) (v : Slot O σ) :
    mapSlot b ∘ put m i v = put (mapSlot b ∘ m) i (mapSlot b v) := by
  funext j
  simp only [Function.comp_apply, put]
  split <;> rfl

/-- Mapping an output when it becomes pending or at delivery gives the same run. -/
private theorem run_adapt (a : Q' → Q) (b : O → O') (P : Port Q O E T)
    (A : Observer E T C R σ) (Z : Env Q' O' C R) (s : σ) (m : Table O σ) :
    run (adapt a b P) A Z s (mapSlot b ∘ m) = run P A (translate a b Z) s m := by
  induction Z generalizing s m with
  | done => rfl
  | coin _ _ ihl ihr => simp only [translate, run, ihl, ihr]
  | talk _ _ ih => simp only [translate, run, ih]
  | start i q k ih =>
    simp only [translate, run, Function.comp_apply]
    cases m i <;> simp only [mapSlot, activate, adapt, Draw.expect_bind, Draw.expect,
      ← ih, map_put]
  | deliver i k ih =>
    simp only [translate, run, Function.comp_apply]
    cases m i <;> simp only [mapSlot, Option.map, ← ih, map_put]

private theorem exec_adapt (a : Q' → Q) (b : O → O') (P : Port Q O E T)
    (A : Observer E T C R σ) (Z : Env Q' O' C R) :
    exec (adapt a b P) A Z = exec P A (translate a b Z) :=
  A.init.congr fun s => run_adapt a b P A Z s (fun _ => .fresh)

/-- The same simulator works for all translated environments. -/
theorem Emulates.adapt {P : Port Q O E T} {F : Port Q O I J}
    (h : Emulates P F) (a : Q' → Q) (b : O → O') :
    Emulates (adapt a b P) (adapt a b F) := by
  intro C R σ A
  obtain ⟨τ, S, hS⟩ := h C R σ A
  refine ⟨τ, S, fun Z => ?_⟩
  rw [exec_adapt, exec_adapt, hS]

end PortUC
