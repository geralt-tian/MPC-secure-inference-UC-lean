import MpcUC.Execution

/-!
A tagged pair of services with a shared observer, a single SID space and
one scheduler. The services may have unrelated kinds of inputs and outputs.
-/
set_option autoImplicit false
namespace PortUC

variable {Q O E T I J Q' O' E' T' I' J' C R σ : Type}

def route (P : Port Q O E T) (P' : Port Q' O' E' T') :
    Port (Q ⊕ Q') (O ⊕ O') (E ⊕ E') (T ⊕ T')
  | .inl q => (P q).bind fun z => .pure (.inl z.1, .inl z.2.1, .inl z.2.2)
  | .inr q => (P' q).bind fun z => .pure (.inr z.1, .inr z.2.1, .inr z.2.2)

private def focus (A : Observer I J C R σ) (early : E → I) (late : T → J) :
    Observer E T C R σ where
  init := A.init
  talk := A.talk
  start s i e := (A.start s i (early e)).bind fun v =>
    .pure (v.1, fun now t => v.2 now (late t))

/-- A session fixes its tag at start. A mismatched late event is unreachable
because route tags both observations from the same branch. -/
def combine (A : Observer I J C R σ) (B : Observer I' J' C R σ) :
    Observer (I ⊕ I') (J ⊕ J') C R σ where
  init := A.init
  talk := A.talk
  start s i e :=
    match e with
    | .inl a => (A.start s i a).bind fun v =>
        .pure (v.1, fun now t => match t with
          | .inl x => v.2 now x
          | .inr _ => .pure now)
    | .inr b => (B.start s i b).bind fun v =>
        .pure (v.1, fun now t => match t with
          | .inl _ => .pure now
          | .inr x => v.2 now x)

private def tag (i : O → O') (x : σ × Slot O σ) : σ × Slot O' σ :=
  (x.1, match x.2 with
  | .fresh => .fresh
  | .closed => .closed
  | .pending o k => .pending (i o) k)

variable {P : Port Q O E T} {F : Port Q O I J}
         {P' : Port Q' O' E' T'} {F' : Port Q' O' I' J'}

theorem StepEq.route {A : Observer (E ⊕ E') (T ⊕ T') C R σ}
    {S : Observer I J C R σ} {S' : Observer I' J' C R σ}
    (left : StepEq P F (focus A .inl .inl) S)
    (right : StepEq P' F' (focus A .inr .inr) S') :
    StepEq (route P P') (route F F') A (combine S S') := by
  intro s i q f
  cases q with
  | inl q =>
    have eq := left s i q (f ∘ tag .inl)
    simp only [PortUC.route, focus, combine, activate, Draw.expect_bind, Draw.expect,
      Function.comp_apply, tag] at eq ⊢
    exact eq
  | inr q =>
    have eq := right s i q (f ∘ tag .inr)
    simp only [PortUC.route, focus, combine, activate, Draw.expect_bind, Draw.expect,
      Function.comp_apply, tag] at eq ⊢
    exact eq

/-- Either branch can be left untouched by taking Refines.refl on that side.
The witnesses share one adversary state across all interleaved calls. -/
theorem Refines.route (left : Refines P F) (right : Refines P' F') :
    Refines (route P P') (route F F') := by
  intro C R σ A
  obtain ⟨S, hi, ht, hs⟩ := left C R σ (focus A .inl .inl)
  obtain ⟨S', _, _, hs'⟩ := right C R σ (focus A .inr .inr)
  exact ⟨combine S S', hi, ht, StepEq.route hs hs'⟩

end PortUC
