import MpcUC.Upstream.Bridge
import MpcUC.Upstream.Extract

/-!
A two-party server around a certified staged port. Each private party port
accepts one word or record and returns only its own output on a later poll.
The network can start one observation, complete it or abort. It sees the
selected party's local events only if that party is statically corrupted.
Even with two corrupted parties this interface admits just one probe.
The decoder's accept/reject bit is public on a start attempt.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged

inductive Cmd (A : Type) where
  | submit (a : A)
  | poll

inductive Net where
  | start (p : Bool)
  | finish
  | abort

inductive Reply (E T : Type) where
  | early (e : Option E)
  | late (t : Option T)
  | aborted
  | rejected

inductive State (A B T : Type) where
  | waiting (C : Finset (Fin 2)) (left right : Option A)
  | pending (out : B × B) (view : Option T)
  | done (out : B × B)
  | aborted

variable {A B Q E T I J : Type}

def index (p : Bool) : Fin 2 := if p then 1 else 0

private def save (x : Option A) (cmd : Cmd A) : Option A :=
  match x, cmd with
  | none, .submit a => some a
  | _, _ => x

/-- Submissions are write-once. Polling an unfinished server reveals no output. -/
def party (i : Fin 2) (cmd : Cmd A) (s : State A B T) : Option B × State A B T :=
  match s with
  | .waiting C x y =>
    (none, .waiting C (if i = 0 then save x cmd else x) (if i = 1 then save y cmd else y))
  | .done o =>
    (match cmd with
     | .poll => some (if i = 0 then o.1 else o.2)
     | .submit _ => none, .done o)
  | _ => (none, s)

def request (decode : A → A → Option Q) (x y : Option A) : Option Q :=
  x.bind fun a => y.bind fun b => decode a b

/-- Sampling the port once keeps both outputs and both events correlated.
Only the early event is released before a successful finish. -/
def net (decode : A → A → Option Q) (P : Bool → Port Q (B × B) E T) (b : Net)
    (s : State A B T) : Draw (Reply E T × State A B T) :=
  match s, b with
  | .waiting C x y, .start p =>
    match request decode x y with
    | none => .pure (.rejected, s)
    | some q =>
      if index p ∈ C then
        (P p q).bind fun z => .pure (.early (some z.2.1), .pending z.1 (some z.2.2))
      else
        (P p q).bind fun z => .pure (.early none, .pending z.1 none)
  | .pending o t, .finish => .pure (.late t, .done o)
  | .waiting .., .abort | .pending .., .abort => .pure (.aborted, .aborted)
  | _, _ => .pure (.rejected, s)

def server (decode : A → A → Option Q) (P : Bool → Port Q (B × B) E T) :
    Server (Cmd A) B Net (Reply E T) (State A B T) where
  init C := .waiting C none none
  party := party
  net := net decode P

abbrev Memory (J T : Type) := J → Draw (Option T)
abbrev Plan (I J E T : Type) := Bool → I → Draw (Option E × Memory J T)

/-- A rejected command does not erase the pending continuation. The late
ideal disclosure is available to the translator only upon completion. -/
def translator (plan : Plan I J E T) : Translator Net (Reply I J) (Reply E T) (Memory J T) where
  init _ := .pure none
  step b r m := match b, r with
    | .start p, .early (some i) => (plan p i).bind fun v => .pure (.early v.1, v.2)
    | .start _, .early none => .pure (.early none, fun _ => .pure none)
    | .finish, .late (some j) => (m j).bind fun t => .pure (.late t, fun _ => .pure none)
    | .finish, .late none => .pure (.late none, fun _ => .pure none)
    | _, .aborted => .pure (.aborted, fun _ => .pure none)
    | _, _ => .pure (.rejected, m)

/-- Only the proof kernel may use a pending ideal event before delivery.
The translator stores a continuation, independent of the reserved event. -/
def kernel (m : Memory J T) (s : State A B J) : Draw (State A B T) :=
  match s with
  | .waiting C x y => .pure (.waiting C x y)
  | .pending o none => .pure (.pending o none)
  | .pending o (some j) => (m j).bind fun t => .pure (.pending o t)
  | .done o => .pure (.done o)
  | .aborted => .pure .aborted

private theorem party_eq (i : Fin 2) (a : Cmd A) (m : Memory J T)
    (y : State A B J) (f : Option B × State A B T → Rat) :
    (kernel m y).expect (fun x => f (party i a x)) =
      (kernel m (party i a y).2).expect fun x => f ((party i a y).1, x) := by
  cases y with
  | pending o j => cases j <;> simp only [kernel, party, Draw.expect_bind, Draw.expect]
  | _ => rfl

variable (decode : A → A → Option Q) {spec : Spec Q (B × B) I J}
  {P : Bool → Port Q (B × B) E T}

/-- A single simulator serves all corruption sets, probe choices and
activation histories. Its memory is precisely a saved late-event sampler. -/
theorem coupling (c : Certified spec P) :
    ∃ D : Translator Net (Reply I J) (Reply E T) (Memory J T),
      Coupling (server decode P) (server decode spec.ideal) D kernel := by
  choose plan law using fun p => (c.refines p).extract_staged
  refine ⟨translator plan, fun _ => rfl, party_eq, ?_⟩
  intro b m y f
  cases y with
  | waiting C x y =>
    cases b with
    | finish | abort => rfl
    | start p =>
      cases hq : request decode x y with
      | none => simp only [server, kernel, net, hq, translator, Draw.expect]
      | some q =>
        by_cases hp : index p ∈ C
        · simp only [server, kernel, net, hq, hp, ↓reduceIte, translator, Draw.expect_bind,
            Draw.expect]
          exact law p q (fun z => f (.early z.2.1, .pending z.1 z.2.2))
        · simp only [server, kernel, net, hq, hp, ↓reduceIte, translator, Draw.expect_bind,
            Draw.expect]
          exact (c.refines p).sameOutput q (fun o => f (.early none, .pending o none))
  | pending o j =>
    cases j <;> cases b <;>
      simp only [server, kernel, net, translator, Draw.expect_bind, Draw.expect, Draw.expect_const]
  | done | aborted => cases b <;> rfl

abbrev Trace (E T B : Type) := Reply E T × Option B × Reply E T × Option B × Option B

/-- Two separate submissions, one premature poll, a finish and two private
polls. The trace is a proof object, never returned on the network port. -/
def honest (P : Bool → Port Q (B × B) E T) (p : Bool) (a b : A) : Draw (Trace E T B) :=
  let S := server decode P
  let x := S.party 0 (.submit a) (S.init ∅)
  let y := S.party 1 (.submit b) x.2
  (S.net (.start p) y.2).bind fun r =>
    let early := S.party 0 .poll r.2
    (S.net .finish early.2).bind fun t =>
      let u := S.party 0 .poll t.2
      let v := S.party 1 .poll u.2
      .pure (r.1, early.1, t.1, u.1, v.1)

def success (o : B × B) : Trace E T B :=
  (.early none, none, .late none, some o.1, some o.2)

theorem honest_trace (P : Bool → Port Q (B × B) E T) (p : Bool) (a b : A) {q : Q}
    (h : decode a b = some q) :
    honest decode P p a b = (P p q).bind fun z => .pure (success z.1) := by
  simp [honest, server, party, save, net, request, h]
  generalize P p q = d
  induction d <;> simp [Draw.bind, success, *]

theorem honest_correct (c : Certified spec P) (p : Bool) (a b : A) {q : Q}
    (h : decode a b = some q) :
    (honest decode P p a b).All fun z => ∃ o, z = success o ∧ spec.post q o := by
  rw [honest_trace decode P p a b h, Draw.all_bind]
  have ok := c.correct p q
  generalize P p q = d at ok ⊢
  induction d with
  | pure z => exact ⟨z.1, rfl, ok⟩
  | coin _ _ l r => exact ⟨l ok.1, r ok.2⟩

end PortUC.Bridge.Staged
