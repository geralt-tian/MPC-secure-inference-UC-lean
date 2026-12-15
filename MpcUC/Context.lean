import MpcUC.Operator

/-!
A stateful upper protocol with a public command interface. Each activation
runs a well-founded program of child calls. The protocol may toss coins,
branch on delivered shares, and leave sessions pending across activations.
Its private state is separate from adversary state. There are two semantics:
an interpreter that runs the caller and the service together, and a compiler
that translates an interaction into a base environment.
-/
set_option autoImplicit false
namespace PortUC

inductive Program (Q O X : Type) where
  | ret (x : X)
  | coin (l r : Program Q O X)
  | start (sid : Nat) (q : Q) (k : Bool → Program Q O X)
  | deliver (sid : Nat) (k : Option O → Program Q O X)

structure Caller (Q O D B U : Type) where
  initial : U
  handle : U → D → Program Q O (U × B)

/-- A client of a caller can communicate with the observer between commands. -/
inductive Client (D B C R : Type) where
  | done (b : Bool)
  | coin (l r : Client D B C R)
  | talk (c : C) (k : R → Client D B C R)
  | call (d : D) (k : B → Client D B C R)

variable {Q O E T I J X D B U C R σ : Type}

def Program.run (P : Port Q O E T) (A : Observer E T C R σ)
    (prog : Program Q O X) (s : σ) (m : Table O σ)
    (k : X → σ → Table O σ → Rat) : Rat :=
  match prog with
  | .ret x => k x s m
  | .coin l r => (l.run P A s m k + r.run P A s m k) / 2
  | .start i q next =>
    match m i with
    | .fresh => (activate P A s i q).expect fun x =>
        (next true).run P A x.1 (put m i x.2) k
    | _ => (next false).run P A s m k
  | .deliver i next =>
    match m i with
    | .pending o resume => (resume s).expect fun t =>
        (next (some o)).run P A t (put m i .closed) k
    | _ => (next none).run P A s m k

def Program.compile (prog : Program Q O X) (k : X → Env Q O C R) : Env Q O C R :=
  match prog with
  | .ret x => k x
  | .coin l r => .coin (l.compile k) (r.compile k)
  | .start i q next => .start i q fun b => (next b).compile k
  | .deliver i next => .deliver i fun o => (next o).compile k

theorem Program.compile_correct (P : Port Q O E T) (A : Observer E T C R σ)
    (prog : Program Q O X) (k : X → Env Q O C R) (s : σ) (m : Table O σ) :
    PortUC.run P A (prog.compile k) s m =
      prog.run P A s m (fun x => PortUC.run P A (k x)) := by
  induction prog generalizing s m with
  | ret => rfl
  | coin _ _ ihl ihr => simp only [compile, PortUC.run, Program.run, ihl, ihr]
  | start i q next ih =>
    simp only [compile, PortUC.run, Program.run]
    cases m i <;> simp only [ih]
  | deliver i next ih =>
    simp only [compile, PortUC.run, Program.run]
    cases m i <;> simp only [ih]

def Client.run (P : Port Q O E T) (A : Observer E T C R σ) (K : Caller Q O D B U)
    (Z : Client D B C R) (u : U) (s : σ) (m : Table O σ) : Rat :=
  match Z with
  | .done b => if b then 1 else 0
  | .coin l r => (l.run P A K u s m + r.run P A K u s m) / 2
  | .talk c k => (A.talk s c).expect fun x => (k x.2).run P A K u x.1 m
  | .call d k => (K.handle u d).run P A s m fun x => (k x.2).run P A K x.1

def Client.compile (K : Caller Q O D B U) (Z : Client D B C R) (u : U) : Env Q O C R :=
  match Z with
  | .done b => .done b
  | .coin l r => .coin (l.compile K u) (r.compile K u)
  | .talk c k => .talk c fun r => (k r).compile K u
  | .call d k => (K.handle u d).compile fun x => (k x.2).compile K x.1

theorem Client.compile_correct (P : Port Q O E T) (A : Observer E T C R σ)
    (K : Caller Q O D B U) (Z : Client D B C R) (u : U) (s : σ) (m : Table O σ) :
    PortUC.run P A (Z.compile K u) s m = Z.run P A K u s m := by
  induction Z generalizing s m u with
  | done => rfl
  | coin _ _ ihl ihr => simp only [compile, PortUC.run, Client.run, ihl, ihr]
  | talk _ _ ih => simp only [compile, PortUC.run, Client.run, ih]
  | call d k ih =>
    simp only [compile, Program.compile_correct, Client.run]
    have step (x : U × B) :
        PortUC.run P A ((k x.2).compile K x.1) = (k x.2).run P A K x.1 := by
      funext t n
      exact ih x.2 _ _ _
    simp only [step]

def plugged (P : Port Q O E T) (A : Observer E T C R σ)
    (K : Caller Q O D B U) (Z : Client D B C R) : Rat :=
  A.init.expect fun s => Z.run P A K K.initial s (fun _ => .fresh)

theorem plugged_eq (P : Port Q O E T) (A : Observer E T C R σ)
    (K : Caller Q O D B U) (Z : Client D B C R) :
    plugged P A K Z = exec P A (Z.compile K K.initial) :=
  A.init.congr fun s => (Z.compile_correct P A K K.initial s _).symm

/-- The same simulator handles every caller, not just a particular schedule.
The caller may invoke a service repeatedly in the same activation. -/
def Substitutable (P : Port Q O E T) (F : Port Q O I J) : Prop :=
  ∀ (C R σ : Type) (A : Observer E T C R σ),
    ∃ (τ : Type) (S : Observer I J C R τ),
      ∀ (D B U : Type) (K : Caller Q O D B U) (Z : Client D B C R),
        plugged P A K Z = plugged F S K Z

theorem Emulates.substitute {P : Port Q O E T} {F : Port Q O I J}
    (h : Emulates P F) : Substitutable P F := by
  intro C R σ A
  obtain ⟨τ, S, same⟩ := h C R σ A
  refine ⟨τ, S, ?_⟩
  intro D B U K Z
  rw [plugged_eq, plugged_eq, same]

theorem Certified.substitute {s : Spec Q O I J} {P : Bool → Port Q O E T}
    (c : Certified s P) (p : Bool) : Substitutable (P p) (s.ideal p) :=
  (c.uc p).substitute

/-- A caller that simply forwards commands witnesses the converse. -/
private def forward : Caller Q O ((Nat × Q) ⊕ Nat) (Bool ⊕ Option O) Unit where
  initial := ()
  handle _ d := match d with
    | .inl (i, q) => .start i q fun b => .ret ((), .inl b)
    | .inr i => .deliver i fun o => .ret ((), .inr o)

private def asClient (Z : Env Q O C R) :
    Client ((Nat × Q) ⊕ Nat) (Bool ⊕ Option O) C R :=
  match Z with
  | .done b => .done b
  | .coin l r => .coin (asClient l) (asClient r)
  | .talk c k => .talk c fun r => asClient (k r)
  | .start i q k => .call (.inl (i, q)) fun b =>
      match b with | .inl b => asClient (k b) | .inr _ => .done false
  | .deliver i k => .call (.inr i) fun o =>
      match o with | .inl _ => .done false | .inr x => asClient (k x)

private theorem forward_id (Z : Env Q O C R) :
    (asClient Z).compile forward () = Z := by
  induction Z <;> simp only [asClient, Client.compile, forward, Program.compile] at * <;> simp_all only

theorem Substitutable.emulates {P : Port Q O E T} {F : Port Q O I J}
    (h : Substitutable P F) : Emulates P F := by
  intro C R σ A
  obtain ⟨τ, S, same⟩ := h C R σ A
  refine ⟨τ, S, fun Z => ?_⟩
  have eq := same _ _ _ forward (asClient Z)
  rw [plugged_eq, plugged_eq] at eq
  change exec P A ((asClient Z).compile forward ()) =
    exec F S ((asClient Z).compile forward ()) at eq
  rwa [forward_id] at eq

theorem emulates_iff_substitutable (P : Port Q O E T) (F : Port Q O I J) :
    Emulates P F ↔ Substitutable P F :=
  ⟨Emulates.substitute, Substitutable.emulates⟩

end PortUC
