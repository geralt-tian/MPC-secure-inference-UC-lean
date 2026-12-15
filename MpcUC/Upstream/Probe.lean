import MpcUC.Upstream.Staged
import MpcUC.Papers

/-!
The probe chooses the single transcript that may be observed. Its choice
preserves the joint output distribution. In particular the no-corruption
execution is a real sampling of the two private outputs. When both parties
are honest, the network learns the public phase and whether a start request
was accepted. Private poll results never occur in the network reply.
-/
set_option autoImplicit false
namespace PortUC

/-- For a pair of shares this is equality of their joint laws, including
any correlation between the shares. The same result holds for sums of
output types, such as the combined SEAF and GEO service. -/
theorem Certified.probe_pmf {Q O E T I J : Type} {s : Spec Q O I J}
    {P : Bool → Port Q O E T} (c : Certified s P) (p p' : Bool) (q : Q) :
    (P p q).pmf.map Prod.fst = (P p' q).pmf.map Prod.fst :=
  (c.stable p p').pmf_eq q

namespace Bridge.Staged

variable {A B Q E T I J : Type} (decode : A → A → Option Q)
  {spec : Spec Q (B × B) I J} {P : Bool → Port Q (B × B) E T}

private def submitted (P : Bool → Port Q (B × B) E T) (C : Finset (Fin 2)) (a b : A) :=
  let S := server decode P
  let x := S.party 0 (.submit a) (S.init C)
  (S.party 1 (.submit b) x.2).2

private theorem submitted_eq (P : Bool → Port Q (B × B) E T)
    (C : Finset (Fin 2)) (a b : A) :
    submitted decode P C a b = .waiting C (some a) (some b) := by rfl

/-- Instrument both private ports and the network under the same schedule
as honest. This trace is only a proof object. -/
def probeTrace (P : Bool → Port Q (B × B) E T) (C : Finset (Fin 2))
    (p : Bool) (a b : A) : Draw (Trace E T B) :=
  let S := server decode P
  (S.net (.start p) (submitted decode P C a b)).bind fun r =>
    let early := S.party 0 .poll r.2
    (S.net .finish early.2).bind fun t =>
      let u := S.party 0 .poll t.2
      let v := S.party 1 .poll u.2
      .pure (r.1, early.1, t.1, u.1, v.1)

theorem probe_empty (P : Bool → Port Q (B × B) E T) (p : Bool) (a b : A) :
    probeTrace decode P ∅ p a b = honest decode P p a b := rfl

def render (C : Finset (Fin 2)) (p : Bool) (z : (B × B) × E × T) : Trace E T B :=
  if index p ∈ C then
    (.early (some z.2.1), none, .late (some z.2.2), some z.1.1, some z.1.2)
  else success z.1

theorem probe_trace (P : Bool → Port Q (B × B) E T) (C : Finset (Fin 2))
    (p : Bool) (a b : A) {q : Q} (h : decode a b = some q) :
    probeTrace decode P C p a b = (P p q).bind fun z => .pure (render C p z) := by
  unfold probeTrace
  rw [submitted_eq]
  by_cases hp : index p ∈ C <;>
    simp [server, net, request, h, hp] <;>
    generalize P p q = d <;>
    induction d <;> simp [Draw.bind, render, success, *] <;> rfl

def privatePolls (z : Trace E T B) : Option B × Option B := z.2.2.2

def networkReplies (z : Trace E T B) : Reply E T × Reply E T := (z.1, z.2.2.1)

/-- The private polls recover one pair drawn by the actual implementation.
One may choose any reference probe p', even a different party or a party
outside C. No conditioning on a transcript or a successful poll is needed. -/
theorem private_polls_pmf (c : Certified spec P) (C : Finset (Fin 2))
    (p p' : Bool) (a b : A) {q : Q} (h : decode a b = some q) :
    (probeTrace decode P C p a b).pmf.map privatePolls =
      ((P p' q).pmf.map Prod.fst).map (fun o => (some o.1, some o.2)) := by
  rw [probe_trace decode P C p a b h, Draw.pmf_map, ← c.probe_pmf p p' q,
    PMF.map_comp, PMF.map_comp]
  by_cases hp : index p ∈ C <;> simp only [Function.comp_def, render, hp, ↓reduceIte,
    privatePolls, success]

/-- Varying both the static set and the single probe preserves the joint
distribution of the two private polls on this completed schedule. -/
theorem private_polls_stable (c : Certified spec P) (C C' : Finset (Fin 2))
    (p p' : Bool) (a b : A) {q : Q} (h : decode a b = some q) :
    (probeTrace decode P C p a b).pmf.map privatePolls =
      (probeTrace decode P C' p' a b).pmf.map privatePolls :=
  (private_polls_pmf decode c C p p' a b h).trans
    (private_polls_pmf decode c C' p' p' a b h).symm

/-- With no corruption the entire honest completion trace, including the
premature poll and both hidden network events, has the same distribution. -/
theorem honest_probe_stable (c : Certified spec P) (p p' : Bool)
    (a b : A) {q : Q} (h : decode a b = some q) :
    (honest decode P p a b).pmf = (honest decode P p' a b).pmf := by
  rw [honest_trace decode P p a b h, honest_trace decode P p' a b h,
    Draw.pmf_map, Draw.pmf_map]
  exact congrArg (PMF.map (success (E:=E) (T:=T))) (c.probe_pmf p p' q)
    |> fun e => by simpa only [PMF.map_comp, Function.comp_def] using e

/-- With no access to the selected party the actual complete network
transcript is constant, independently of both private inputs and polls. -/
theorem hidden_pmf (P : Bool → Port Q (B × B) E T) (C : Finset (Fin 2))
    (p : Bool) (hp : index p ∉ C) (a b : A) {q : Q} (h : decode a b = some q) :
    (probeTrace decode P C p a b).pmf.map networkReplies =
      PMF.pure (.early none, .late none) := by
  rw [probe_trace decode P C p a b h, Draw.pmf_map, PMF.map_comp]
  simp only [Function.comp_def, render, hp, ↓reduceIte, networkReplies, success]
  exact PMF.map_const _ _

/-- Information sufficient to predict every network transition when the
parties are honest. Readiness includes successful decoding of both inputs. -/
inductive Phase where
  | waiting (ready : Bool)
  | pending
  | done
  | aborted

def phase (s : State A B T) : Phase :=
  match s with
  | .waiting _ x y => .waiting (request decode x y).isSome
  | .pending .. => .pending
  | .done _ => .done
  | .aborted => .aborted

def hidden : State A B T → Prop
  | .waiting C _ _ => C = ∅
  | .pending _ t => t = none
  | .done _ | .aborted => True

def publicStep (b : Net) (s : Phase) : Reply E T × Phase :=
  match s, b with
  | .waiting true, .start _ => (.early none, .pending)
  | .pending, .finish => (.late none, .done)
  | .waiting _, .abort | .pending, .abort => (.aborted, .aborted)
  | _, _ => (.rejected, s)

theorem hidden_init (P : Bool → Port Q (B × B) E T) :
    hidden ((server decode P).init ∅) := rfl

theorem hidden_party (P : Bool → Port Q (B × B) E T) (i : Fin 2) (a : Cmd A)
    (s : State A B T) (hs : hidden s) :
    hidden ((server decode P).party i a s).2 := by
  cases s <;> exact hs

/-- Even after malformed commands, replays or aborts, the next network
reply and the next phase are fixed by the current public phase and command.
Every branch preserves the invariant needed for the next activation. -/
theorem hidden_step (P : Bool → Port Q (B × B) E T) (b : Net)
    (s : State A B T) (hs : hidden s) :
    ((server decode P).net b s).All fun z =>
      hidden z.2 ∧ (z.1, phase decode z.2) = publicStep b (phase decode s) := by
  cases s with
  | waiting C x y =>
    change C = ∅ at hs
    subst C
    cases b with
    | start p =>
      cases hq : request decode x y with
      | none => simp [server, net, phase, hidden, hq, publicStep, Draw.All]
      | some q =>
        simp [server, net, phase, hidden, hq, publicStep, Draw.All]
        generalize P p q = d
        induction d <;> simp [Draw.All, *]
    | finish | abort =>
      cases hq : (request decode x y).isSome <;>
        simp [server, net, phase, hidden, hq, publicStep, Draw.All]
  | pending o t =>
    change t = none at hs
    subst t
    cases b <;> exact ⟨by trivial, rfl⟩
  | done | aborted => cases b <;> exact ⟨by trivial, rfl⟩

end Bridge.Staged
end PortUC

namespace Study.Papers

theorem probe_pmf (p p' : Bool) (q : SEAF.Request ⊕ GEO.Request) :
    (paired p q).pmf.map Prod.fst = (paired p' q).pmf.map Prod.fst :=
  accepted.probe_pmf p p' q

end Study.Papers
