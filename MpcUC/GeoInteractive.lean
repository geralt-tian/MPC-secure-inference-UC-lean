import MpcUC.GeoLiftPort
import MpcUC.Interactive

/-!
GEO Algorithm 2, one activation per ideal OT. The observer can report the
first transfer before the caller decides whether to request the second.
Only the second activation samples the correction mask and returns outputs.
A session can be reused after completion. Invalid requests leave it unchanged.
-/

set_option autoImplicit false
namespace Study.GEO.Lift.Interactive
open PortUC PortUC.Interactive

inductive Command where
  | first (q : Wide)
  | second

inductive Reply where
  | pending
  | done (out : Outputs)
  | rejected

/-- The observer does not see the caller's reply. -/
inductive Event (E L : Type) where
  | early (e : E)
  | late (l : L)
  | rejected

abbrev RealEvent := Event First Last
abbrev IdealEvent := Event StartLeak Word

/-- Each party keeps its own input and its intermediate MW share. -/
structure Pending where
  q : Wide
  shares : Outputs

def start (p : Bool) (q : Wide) (m : Word) : Pending × First :=
  let r := transfer (bit q.B false (y₀ q)) (bit q.B true (y₁ q)) m
  (⟨q, (m + delta q.B (y₀ q), r)⟩, first p (localInput p q) (atParty p (m,r)))

def complete (p : Bool) (s : Pending) (n : Word) : Outputs × Last :=
  let q := s.q
  let t := transfer (bit q.B false (hat q.B (y₀ q))) (bit q.B true (hat q.B (y₁ q))) n
  let out := (s.shares.1 - (offset q.B (y₀ q) - n), s.shares.2 - (0 - t))
  (out, last p (localInput p q) (atParty p (n,t)) (atParty p out))

/-- The two activations use exactly the transfer logs and arithmetic of the
staged port, for every pair of masks. -/
theorem assembled (p : Bool) (q : Wide) (m n : Word) :
    let s := start p q m
    let z := complete p s.1 n
    (z.1, s.2, z.2) = Lift.run p q m n := by rfl

def real (p : Bool) : Machine Command Reply RealEvent (Option Pending) where
  init := none
  step state cmd := match state, cmd with
    | none, .first q => (uniform 2).bind fun m =>
      let s := start p q m
      .pure (some s.1, .pending, .early s.2)
    | some s, .second => (uniform 2).bind fun n =>
      let z := complete p s n
      .pure (none, .done z.1, .late z.2)
    | _, _ => .pure (state, .rejected, .rejected)

/-- No final output is sampled or disclosed until a matching second command. -/
def ideal (p : Bool) : Machine Command Reply IdealEvent (Option Wide) where
  init := none
  step state cmd := match state, cmd with
    | none, .first q => .pure (some q, .pending, .early (localInput p q))
    | some q, .second => (sample q).bind fun o =>
      .pure (none, .done o, .late (atParty p o))
    | _, _ => .pure (state, .rejected, .rejected)

abbrev Memory := Option (StartLeak × Word)

/-- Keep only the input leakage and a locally sampled product share.
The other input, other output, and both honest OT states are inaccessible. -/
def simulator (p : Bool) : Simulator IdealEvent RealEvent Memory where
  init := none
  step state msg := match msg with
    | .early l => (uniform 2).bind fun r =>
      .pure (some (l,r), .early (first p l r))
    | .late o => match state with
      | some (l,r) => .pure (none, .late (finish p l r o))
      | none => .pure (none, .rejected)
    | .rejected => .pure (state, .rejected)

def observed (p : Bool) (q : Wide) (m : Word) : Word :=
  if p then firstVal q - m else m

inductive Related (p : Bool) : Option Pending → Option Wide → Memory → Prop where
  | idle : Related p none none none
  | waiting (q : Wide) (m : Word) :
    Related p (some (start p q m).1) (some q) (some (localInput p q, observed p q m))

private theorem first_eq (p : Bool) (q : Wide) (m : Word) :
    (start p q m).2 = first p (localInput p q) (observed p q m) := by
  simp only [start, transfer_correct]
  rfl

private theorem first_uniform (p : Bool) (q : Wide) (f : Word → Rat) :
    (uniform 2).expect (fun m => f (observed p q m)) = (uniform 2).expect f := by
  cases p
  · rfl
  · exact uniform_sub (firstVal q) f

private def shift (q : Wide) (m : Word) := m + delta q.B (y₀ q) - offset q.B (y₀ q)

/-- Conditional on any fixed first mask, adding a constant to the new mask
gives the ideal output mask. The late log follows from the local equation. -/
private theorem second_eq (p : Bool) (q : Wide) (m n : Word) :
    complete p (start p q m).1 n =
      let o := Lift.split q (n + shift q m)
      (o, finish p (localInput p q) (observed p q m) (atParty p o)) := by
  have h₀ : m + delta q.B (y₀ q) - (offset q.B (y₀ q) - n) = n + shift q m := by
    unfold shift
    grind
  have h₁ : firstVal q - m - (0 - (lastVal q - n)) =
      BitVec.ofInt 2 (target q) - (n + shift q m) := by
    rw [target_eq]
    unfold shift
    grind
  simp only [complete, start, transfer_correct, Lift.split]
  unfold firstVal lastVal at h₁
  rw [h₀, h₁]
  cases p
  · have e : offset q.B (y₀ q) - (m + delta q.B (y₀ q) - (n + shift q m)) = n := by
      unfold shift
      grind
    simp only [observed, atParty, Bool.false_eq_true, ↓reduceIte, finish, first, localInput]
    unfold y₀ at e
    rw [e]
  · have e : (0 : Word) - (firstVal q - m + 0 -
        (BitVec.ofInt 2 (target q) - (n + shift q m))) = lastVal q - n := by
      rw [← h₁]
      unfold firstVal lastVal
      grind
    simp only [observed, atParty, ↓reduceIte, finish, first]
    rw [e]
    rfl

/-- Every completed pair reconstructs the target MW as an integer, even
when the caller chose to resume after inspecting the first observation. -/
theorem complete_correct (p : Bool) (q : Wide) (m n : Word) :
    post q (complete p (start p q m).1 n).1 := by
  rw [second_eq]
  simp only [post, Lift.split]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  unfold target mw
  split <;> split <;> rfl

theorem simulation (p : Bool) :
    Simulation (real p) (ideal p) (simulator p) (Related p) := by
  refine ⟨.idle, ?_⟩
  intro x y memory h cmd u v agree
  cases h with
  | idle =>
    cases cmd with
    | second => exact agree _ _ _ .idle .rejected .rejected
    | first q =>
      simp only [real, ideal, simulator, Draw.expect, Draw.expect_bind, first_eq]
      refine Eq.trans ?_ (first_uniform p q (fun r =>
        v (some q) (some (localInput p q,r)) .pending (.early (first p (localInput p q) r))))
      exact Draw.congr _ fun m => agree _ _ _ (.waiting q m) _ _
  | waiting q m =>
    cases cmd with
    | first => exact agree _ _ _ (.waiting q m) .rejected .rejected
    | second =>
      simp only [real, ideal, simulator, sample, Draw.expect, Draw.expect_bind, second_eq]
      refine Eq.trans ?_ (uniform_add (shift q m) (fun x =>
        let o := Lift.split q x
        v none none (.done o) (.late (finish p (localInput p q) (observed p q m) (atParty p o)))))
      exact Draw.congr _ fun _ => agree _ _ _ .idle _ _

/-- One shared observer and adaptive caller may stop, talk, interleave
arbitrarily many session identifiers and resume any pending transfer. -/
theorem sessions (p : Bool) :
    PortUC.Interactive.Emulates (real p).sessions (ideal p).sessions :=
  (simulation p).sessions.uc

end Study.GEO.Lift.Interactive
