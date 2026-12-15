import MpcUC.LocalLaw

/-!
Message-level perfect simulation for passive observers.

Each activation is one typed command, one public reply and one observation.
The caller may interleave activations, use the observer's backchannel and
stop at any point. Private state persists across activations. The simulator
receives the current ideal event and its own memory. It cannot inspect the
command, reply or private machine state unless the event discloses them.

Interaction trees have finite paths. Machines have a fixed initial state
and may sample fresh coins on each command. There is no runtime bound,
internal asynchronous scheduler, or general ITM composition claim.
-/
set_option autoImplicit false
namespace PortUC.Interactive

structure Machine (Q O E X : Type) where
  init : X
  step : X → Q → Draw (X × O × E)

structure Simulator (I E M : Type) where
  init : M
  step : M → I → Draw (M × E)

/-- The observer can remember and report events but cannot change the machine. -/
structure Observer (E C R σ : Type) where
  init : Draw σ
  observe : σ → E → Draw σ
  talk : σ → C → Draw (σ × R)

/-- A schedule is adaptive in all previous public replies and talk responses. -/
inductive Env (Q O C R : Type) where
  | done (accept : Bool)
  | coin (left right : Env Q O C R)
  | talk (c : C) (k : R → Env Q O C R)
  | send (q : Q) (k : O → Env Q O C R)

variable {Q O E I X Y M C R σ : Type}

def run (P : Machine Q O E X) (A : Observer E C R σ)
    (Z : Env Q O C R) (x : X) (s : σ) : Rat :=
  match Z with
  | .done b => if b then 1 else 0
  | .coin l r => (run P A l x s + run P A r x s) / 2
  | .talk c k => (A.talk s c).expect fun t => run P A (k t.2) x t.1
  | .send q k => (P.step x q).expect fun t =>
      (A.observe s t.2.2).expect fun s' => run P A (k t.2.1) t.1 s'

def exec (P : Machine Q O E X) (A : Observer E C R σ) (Z : Env Q O C R) : Rat :=
  A.init.expect (run P A Z P.init)

/-- The ideal observer runs the real one behind an online event simulator.
Talk updates the observer independently of the simulator's private state. -/
def Simulator.wrap (D : Simulator I E M) (A : Observer E C R σ) :
    Observer I C R (M × σ) where
  init := A.init.bind fun s => .pure (D.init, s)
  observe t i := (D.step t.1 i).bind fun z =>
    (A.observe t.2 z.2).bind fun s => .pure (z.1, s)
  talk t c := (A.talk t.2 c).bind fun z => .pure ((t.1, z.1), z.2)

/-- A single ideal observer must serve all adaptive callers. -/
def Emulates (P : Machine Q O E X) (F : Machine Q O I Y) : Prop :=
  ∀ (C R σ : Type) (A : Observer E C R σ),
    ∃ (τ : Type) (S : Observer I C R τ), ∀ Z : Env Q O C R, exec P A Z = exec F S Z

/-- One-step equality for all continuation tests agreeing on related successors
with the same reply and simulated event. No test can inspect the other side's
state. A different private representation on each side is permitted. -/
structure Simulation (P : Machine Q O E X) (F : Machine Q O I Y)
    (D : Simulator I E M) (rel : X → Y → M → Prop) : Prop where
  init : rel P.init F.init D.init
  step : ∀ x y m, rel x y m → ∀ (q : Q) (u : X → O → E → Rat)
    (v : Y → M → O → E → Rat),
    (∀ x' y' m', rel x' y' m' → ∀ o e, u x' o e = v y' m' o e) →
    (P.step x q).expect (fun z => u z.1 z.2.1 z.2.2) =
      (F.step y q).expect (fun z =>
        (D.step m z.2.2).expect fun t => v z.1 t.1 z.2.1 t.2)

variable {P : Machine Q O E X} {F : Machine Q O I Y}
  {D : Simulator I E M} {rel : X → Y → M → Prop}

/-- Every continuation has identical acceptance probability at related states,
including after an incomplete conversation and with arbitrary observer memory. -/
theorem Simulation.replace (h : Simulation P F D rel) (A : Observer E C R σ)
    (Z : Env Q O C R) (x : X) (y : Y) (m : M) (s : σ) (hr : rel x y m) :
    run P A Z x s = run F (D.wrap A) Z y (m, s) := by
  induction Z generalizing x y m s with
  | done => rfl
  | coin _ _ ihl ihr =>
    rw [run, run, ihl x y m s hr, ihr x y m s hr]
  | talk c k ih =>
    simp only [run, Simulator.wrap, Draw.expect_bind, Draw.expect]
    apply Draw.congr
    intro t
    exact ih t.2 x y m t.1 hr
  | send q k ih =>
    rw [run, run]
    refine h.step x y m hr q
      (fun x' o e => (A.observe s e).expect fun s' => run P A (k o) x' s')
      (fun y' m' o e => (A.observe s e).expect fun s' => run F (D.wrap A) (k o) y' (m', s'))
      ?_ |>.trans ?_
    · intro x' y' m' h' o e
      exact Draw.congr _ fun s' => ih o x' y' m' s' h'
    · simp only [Simulator.wrap, Draw.expect_bind, Draw.expect]

theorem Simulation.exec_eq (h : Simulation P F D rel) (A : Observer E C R σ)
    (Z : Env Q O C R) : exec P A Z = exec F (D.wrap A) Z := by
  unfold exec
  change _ = (A.init.bind fun s => Draw.pure (D.init, s)).expect _
  rw [Draw.expect_bind]
  exact Draw.congr _ fun s => h.replace A Z P.init F.init D.init s h.init

theorem Simulation.uc (h : Simulation P F D rel) : Emulates P F :=
  fun _ _ σ A => ⟨M × σ, D.wrap A, h.exec_eq A⟩

theorem Emulates.trans {J Z : Type} {G : Machine Q O J Z}
    (h : Emulates P F) (h' : Emulates F G) : Emulates P G := by
  intro C R σ A
  obtain ⟨τ, S, hs⟩ := h C R σ A
  obtain ⟨υ, T, ht⟩ := h' C R τ S
  exact ⟨υ, T, fun env => (hs env).trans (ht env)⟩

/-! ## Dynamically addressed sessions -/

/-- One persistent state per identifier. A caller can always return to an
existing identifier. Any rule for accepting, closing or replaying a request
belongs to the single-session machine. -/
def put {V : Type} (t : Nat → V) (i : Nat) (v : V) : Nat → V :=
  fun j => if j = i then v else t j

def Machine.sessions (P : Machine Q O E X) : Machine (Nat × Q) O (Nat × E) (Nat → X) where
  init _ := P.init
  step t cmd := (P.step (t cmd.1) cmd.2).bind fun z =>
    .pure (put t cmd.1 z.1, z.2.1, (cmd.1, z.2.2))

def Simulator.sessions (D : Simulator I E M) : Simulator (Nat × I) (Nat × E) (Nat → M) where
  init _ := D.init
  step t msg := (D.step (t msg.1) msg.2).bind fun z =>
    .pure (put t msg.1 z.1, (msg.1, z.2))

def perSession (rel : X → Y → M → Prop) (x : Nat → X) (y : Nat → Y) (m : Nat → M) : Prop :=
  ∀ i, rel (x i) (y i) (m i)

/-- Public routing tags let the simulator dispatch each event to the right
private memory. The observer and environment remain shared across sessions. -/
theorem Simulation.sessions (h : Simulation P F D rel) :
    Simulation P.sessions F.sessions D.sessions (perSession rel) := by
  refine ⟨fun _ => h.init, ?_⟩
  intro x y m hr cmd u v agree
  obtain ⟨i, q⟩ := cmd
  simp only [Machine.sessions, Simulator.sessions, Draw.expect_bind, Draw.expect]
  refine h.step _ _ _ (hr i) q
    (fun x' o e => u (put x i x') o (i, e))
    (fun y' m' o e => v (put y i y') (put m i m') o (i, e)) ?_
  intro x' y' m' h' o e
  apply agree
  intro j
  by_cases he : j = i
  · simpa only [put, he, ↓reduceIte] using h'
  · simpa only [put, ite_eq_right he] using hr j

/-! ## Independent service replacement -/

variable {Q' O' E' I' X' Y' M' : Type}

/-- Public branch tags distinguish commands, replies and events. Each
activation changes only the selected component's private machine state. -/
def Machine.route (P : Machine Q O E X) (B : Machine Q' O' E' X') :
    Machine (Q ⊕ Q') (O ⊕ O') (E ⊕ E') (X × X') where
  init := (P.init, B.init)
  step t cmd := match cmd with
    | .inl q => (P.step t.1 q).bind fun z => .pure ((z.1, t.2), .inl z.2.1, .inl z.2.2)
    | .inr q => (B.step t.2 q).bind fun z => .pure ((t.1, z.1), .inr z.2.1, .inr z.2.2)

def Simulator.route (D : Simulator I E M) (D' : Simulator I' E' M') :
    Simulator (I ⊕ I') (E ⊕ E') (M × M') where
  init := (D.init, D'.init)
  step t msg := match msg with
    | .inl i => (D.step t.1 i).bind fun z => .pure ((z.1, t.2), .inl z.2)
    | .inr i => (D'.step t.2 i).bind fun z => .pure ((t.1, z.1), .inr z.2)

def both (rel : X → Y → M → Prop) (rel' : X' → Y' → M' → Prop)
    (x : X × X') (y : Y × Y') (m : M × M') : Prop :=
  rel x.1 y.1 m.1 ∧ rel' x.2 y.2 m.2

theorem Simulation.route {P' : Machine Q' O' E' X'} {F' : Machine Q' O' I' Y'}
    {D' : Simulator I' E' M'} {rel' : X' → Y' → M' → Prop}
    (h : Simulation P F D rel) (h' : Simulation P' F' D' rel') :
    Simulation (P.route P') (F.route F') (D.route D') (both rel rel') := by
  refine ⟨⟨h.init, h'.init⟩, ?_⟩
  intro x y m hr cmd u v agree
  cases cmd with
  | inl q =>
    simp only [Machine.route, Simulator.route, Draw.expect_bind, Draw.expect]
    exact h.step _ _ _ hr.1 q
      (fun x' o e => u (x', x.2) (.inl o) (.inl e))
      (fun y' m' o e => v (y', y.2) (m', m.2) (.inl o) (.inl e))
      (fun x' y' m' hc o e =>
        agree (x', x.2) (y', y.2) (m', m.2) ⟨hc, hr.2⟩ (.inl o) (.inl e))
  | inr q =>
    simp only [Machine.route, Simulator.route, Draw.expect_bind, Draw.expect]
    exact h'.step _ _ _ hr.2 q
      (fun x' o e => u (x.1, x') (.inr o) (.inr e))
      (fun y' m' o e => v (y.1, y') (m.1, m') (.inr o) (.inr e))
      (fun x' y' m' hc o e =>
        agree (x.1, x') (y.1, y') (m.1, m') ⟨hr.1, hc⟩ (.inr o) (.inr e))

def Simulator.identity (E : Type) : Simulator E E Unit where
  init := ()
  step _ e := .pure ((), e)

theorem Simulation.refl (P : Machine Q O E X) :
    Simulation P P (Simulator.identity E) (fun x y _ => x = y) := by
  refine ⟨rfl, ?_⟩
  rintro x _ _ rfl q u v agree
  exact Draw.congr _ fun z => agree z.1 z.1 () rfl z.2.1 z.2.2

/-- The second machine can be any stateful service. Its pending work and
observations persist while the first machine is replaced. -/
theorem Simulation.replaceLeft (h : Simulation P F D rel) (B : Machine Q' O' E' X') :
    Emulates (P.route B) (F.route B) :=
  (h.route (Simulation.refl B)).uc

theorem Simulation.replaceRight (h : Simulation P F D rel) (B : Machine Q' O' E' X') :
    Emulates (B.route P) (B.route F) :=
  ((Simulation.refl B).route h).uc

end PortUC.Interactive
