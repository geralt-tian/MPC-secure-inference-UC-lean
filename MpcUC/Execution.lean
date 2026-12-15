import MpcUC.LocalLaw

/-!
Perfect emulation in a restricted passive two-stage port model.

An environment chooses valid inputs, starts and completes sessions in any order,
can query the adversary between any two activations, flip coins and stop early.
A session accepts one request. A retired identifier can never be replayed.
A pending callback sees its own late observation only at delivery time.
This is a well-founded interaction tree, not Canetti's general ITM execution model.
-/
set_option autoImplicit false
namespace PortUC

/-- An adaptive closing environment with finite paths. Requests are typed.
The caller can use both outputs to decide its next action. -/
inductive Env (Q O C R : Type) where
  | done (accept : Bool)
  | coin (left right : Env Q O C R)
  | talk (command : C) (k : R → Env Q O C R)
  | start (sid : Nat) (q : Q) (k : Bool → Env Q O C R)
  | deliver (sid : Nat) (k : Option O → Env Q O C R)

/-- The statically selected passive adversary has persistent state. It can
communicate with the environment but cannot modify a protocol's input or output.
The callback returned by start receives the then-current state at completion. -/
structure Observer (E T C R σ : Type) where
  init : Draw σ
  talk : σ → C → Draw (σ × R)
  start : σ → Nat → E → Draw (σ × (σ → T → Draw σ))

/-- A callback keeps a pending late observation opaque to all other sessions. -/
inductive Slot (O σ : Type) where
  | fresh
  | pending (out : O) (resume : σ → Draw σ)
  | closed

abbrev Table (O σ : Type) := Nat → Slot O σ

variable {Q O C R σ E T L I J : Type}

def put (m : Table O σ) (sid : Nat) (v : Slot O σ) : Table O σ :=
  fun i => if i = sid then v else m i

/-- Only this kernel depends on the first/last observation types. -/
def activate (P : Port Q O E T) (A : Observer E T C R σ)
    (s : σ) (sid : Nat) (q : Q) : Draw (σ × Slot O σ) :=
  (P q).bind fun z =>
    (A.start s sid z.2.1).bind fun v =>
      .pure (v.1, .pending z.1 fun now => v.2 now z.2.2)

/-- Exact acceptance probability of the continuation. Pending outputs are hidden
until delivery. Unknown, closed and duplicate identifiers have explicit replies. -/
def run (P : Port Q O E T) (A : Observer E T C R σ)
    (Z : Env Q O C R) (s : σ) (m : Table O σ) : Rat :=
  match Z with
  | .done b => if b then 1 else 0
  | .coin l r => (run P A l s m + run P A r s m) / 2
  | .talk c k => (A.talk s c).expect fun x => run P A (k x.2) x.1 m
  | .start sid q k =>
    match m sid with
    | .fresh => (activate P A s sid q).expect fun x =>
        run P A (k true) x.1 (put m sid x.2)
    | _ => run P A (k false) s m
  | .deliver sid k =>
    match m sid with
    | .pending o resume => (resume s).expect fun now =>
        run P A (k (some o)) now (put m sid .closed)
    | _ => run P A (k none) s m

def exec (P : Port Q O E T) (A : Observer E T C R σ) (Z : Env Q O C R) : Rat :=
  A.init.expect fun s => run P A Z s (fun _ => .fresh)

/-- For every interface and adversary, choose a simulator BEFORE quantifying
over all environments. No computational or complexity claim is made. -/
def Emulates (P : Port Q O E T) (F : Port Q O I J) : Prop :=
  ∀ (C R σ : Type) (A : Observer E T C R σ),
    ∃ (τ : Type) (S : Observer I J C R τ), ∀ Z : Env Q O C R, exec P A Z = exec F S Z

/-- The simulator is an executable observer. It sees only permitted leakage
at start and a unit tick at delivery. It stores a simulated late message
in the callback, never presenting that message to A before delivery. -/
def liftSimulator (A : Observer E T C R σ) (sim : L → Draw (E × T)) :
    Observer L Unit C R σ where
  init := A.init
  talk := A.talk
  start s sid leak :=
    (sim leak).bind fun v =>
      (A.start s sid v.1).bind fun t =>
        .pure (t.1, fun now _ => t.2 now v.2)

variable {P : Port Q O E T} {F : Port Q O L Unit} {sim : L → Draw (E × T)}

/-- The ideal callback for every live session has the same joint law with the
state and output as the real callback. -/
theorem LocalLaw.step (h : LocalLaw P F sim) (A : Observer E T C R σ)
    (s : σ) (sid : Nat) (q : Q) (f : σ × Slot O σ → Rat) :
    (activate P A s sid q).expect f =
      (activate F (liftSimulator A sim) s sid q).expect f := by
  simp only [activate, Draw.expect_bind, Draw.expect, liftSimulator]
  exact h q (fun z => (A.start s sid z.2.1).expect fun t =>
    f (t.1, .pending z.1 fun now => t.2 now z.2.2))

/-- The observer interface may change, but its state and pending callbacks
have the same law against every continuation. This stronger certificate
is used for independent replacement of one branch of a service. -/
def StepEq (P : Port Q O E T) (F : Port Q O I J)
    (A : Observer E T C R σ) (S : Observer I J C R σ) : Prop :=
  ∀ (s : σ) (sid : Nat) (q : Q) (f : σ × Slot O σ → Rat),
    (activate P A s sid q).expect f = (activate F S s sid q).expect f

def Refines (P : Port Q O E T) (F : Port Q O I J) : Prop :=
  ∀ (C R σ : Type) (A : Observer E T C R σ),
    ∃ S : Observer I J C R σ, A.init = S.init ∧ A.talk = S.talk ∧ StepEq P F A S

theorem LocalLaw.refines (h : LocalLaw P F sim) : Refines P F :=
  fun _ _ _ A => ⟨liftSimulator A sim, rfl, rfl, h.step A⟩

/-- Replacement under arbitrary histories, including outstanding unrelated
sessions, early termination and adaptive backchannel messages. -/
theorem StepEq.replace {W : Port Q O I J}
    {A : Observer E T C R σ} {S : Observer I J C R σ}
    (h : StepEq P W A S) (talk : A.talk = S.talk)
    (Z : Env Q O C R) (s : σ) (m : Table O σ) :
    run P A Z s m = run W S Z s m := by
  induction Z generalizing s m with
  | done => rfl
  | coin _ _ ihl ihr => simp only [run, ihl, ihr]
  | talk c k ih =>
    simp only [run]
    rw [← talk]
    apply Draw.congr (A.talk s c)
    exact fun _ => ih _ _ _
  | start sid q k ih =>
    simp only [run]
    cases m sid with
    | fresh =>
      rw [h s sid q]
      apply Draw.congr
      exact fun _ => ih _ _ _
    | pending | closed => exact ih _ _ _
  | deliver sid k ih =>
    simp only [run]
    cases m sid with
    | pending o resume =>
      apply Draw.congr (resume s)
      exact fun _ => ih _ _ _
    | fresh | closed => exact ih _ _ _

theorem LocalLaw.replace (h : LocalLaw P F sim) (A : Observer E T C R σ)
    (Z : Env Q O C R) (s : σ) (m : Table O σ) :
    run P A Z s m = run F (liftSimulator A sim) Z s m :=
  StepEq.replace (S := liftSimulator A sim) (h.step A) rfl Z s m

theorem Refines.uc {W : Port Q O I J} (h : Refines P W) : Emulates P W := by
  intro C R σ A
  obtain ⟨S, hi, ht, step⟩ := h C R σ A
  refine ⟨σ, S, fun Z => ?_⟩
  unfold exec
  rw [← hi]
  exact A.init.congr fun s => step.replace ht Z s _

theorem Refines.refl (P : Port Q O E T) : Refines P P :=
  fun _ _ _ A => ⟨A, rfl, rfl, fun _ _ _ _ => rfl⟩

theorem Refines.trans {W : Port Q O I J} {G : Port Q O L σ}
    (h₁ : Refines P W) (h₂ : Refines W G) : Refines P G := by
  intro C R State A
  obtain ⟨S, hi, ht, h⟩ := h₁ C R State A
  obtain ⟨S', hi', ht', h'⟩ := h₂ C R State S
  exact ⟨S', hi.trans hi', ht.trans ht', fun s i q f => (h s i q f).trans (h' s i q f)⟩

theorem LocalLaw.uc (h : LocalLaw P F sim) : Emulates P F := h.refines.uc

theorem Emulates.refl (P : Port Q O E T) : Emulates P P :=
  fun _ _ σ A => ⟨σ, A, fun _ => rfl⟩

theorem Emulates.trans {W : Port Q O I J} {G : Port Q O L σ}
    (h₁ : Emulates P W) (h₂ : Emulates W G) : Emulates P G := by
  intro C R S A
  obtain ⟨S₁, A₁, e₁⟩ := h₁ C R S A
  obtain ⟨S₂, A₂, e₂⟩ := h₂ C R S₁ A₁
  exact ⟨S₂, A₂, fun Z => (e₁ Z).trans (e₂ Z)⟩

end PortUC
