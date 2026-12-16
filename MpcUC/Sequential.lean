import MpcUC.Authoring

/-!
# Sequential composition inside a staged two-party operator

Both subcall transcripts are delivered at the outer finish. The intermediate
share is retained in the observer's view. It must be simulatable from the
local input alone. For *every* valid intermediate pair, the second ideal
sampler must have exactly the desired final law, including both shares.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged.Sequential

open Contract
variable {A B C D E T U V : Type}

def wire (next : Bool → A → B → C) (q : A × A) (b : B × B) : C × C :=
  (next false q.1 b.1, next true q.2 b.2)

theorem own_wire (next : Bool → A → B → C) (p : Bool) (q : A × A) (b : B × B) :
    own p (wire next q b) = next p (own p q) (own p b) := by cases p <;> rfl

abbrev Record (B E T U V : Type) := (E × T) × B × (U × V)

def link (next : Bool → A → B → C)
    (P : Bool → Port (A × A) (B × B) E T)
    (R : Bool → Port (C × C) (D × D) U V)
    (p : Bool) : Port (A × A) (D × D) A (Record B E T U V) := fun q =>
  (P p q).bind fun x =>
    (R p (wire next q x.1)).bind fun y =>
      .pure (y.1, own p q, x.2, own p x.1, y.2)

def plan (next : Bool → A → B → C) (localShare : Bool → A → Draw B)
    (first : Bool → A → Draw (E × (B → T)))
    (second : Bool → C → Draw (U × (D → V)))
    (p : Bool) (a : A) : Draw (A × (D → Record B E T U V)) :=
  (localShare p a).bind fun b =>
    (first p a).bind fun x =>
      (second p (next p a b)).bind fun y =>
        .pure (a, fun out => ((x.1, x.2 b), b, y.1, y.2 out))

private theorem congr_on {α : Type} {d : Draw α} {ok : α → Prop} {f g : α → Rat}
    (h : d.All ok) (same : ∀ x, ok x → f x = g x) : d.expect f = d.expect g := by
  induction d with
  | pure x => exact same x h
  | coin _ _ l r => rw [Draw.expect, Draw.expect, l h.1, r h.2]

/-- A single simulator for the whole call. The wiring is party-local and
the decoder is fixed to the pair of private submissions at each boundary. -/
theorem joint {a : Contract A (A × A) B} {b : Contract C (C × C) D}
    (out : Contract A (A × A) D)
    {P : Bool → Port (A × A) (B × B) E T} {R : Bool → Port (C × C) (D × D) U V}
    {first : Bool → A → Draw (E × (B → T))} {second : Bool → C → Draw (U × (D → V))}
    (next : Bool → A → B → C) (localShare : Bool → A → Draw B)
    (h₁ : a.Matches P first) (h₂ : b.Matches R second)
    (da : a.inputs = Inputs.pair A) (db : b.inputs = Inputs.pair C)
    (dc : out.inputs = Inputs.pair A)
    (marginal : ∀ p q (f : B → Rat), (a.sample q).expect (fun v => f (own p v)) =
      (localShare p (own p q)).expect f)
    (consistent : ∀ q v, a.post q v → b.sample (wire next q v) = out.sample q) :
    out.Matches (link next P R) (plan next localShare first second) := by
  intro p q f
  let x := own p q
  let score := fun (v : B) (o : D × D) =>
    (first p x).expect fun s =>
      (second p (next p x v)).expect fun t =>
        f (o, x, (s.1, s.2 v), v, t.1, t.2 (own p o))
  have input (α : Type) (v : α × α) : (Inputs.pair α).localInput p v = own p v := rfl
  simp only [link, plan, dc, input, Draw.expect_bind, Draw.expect]
  rw [h₁ p q, da, input]
  calc
    _ = (a.sample q).expect (fun v => (out.sample q).expect (score (own p v))) := by
      apply congr_on (a.sound q)
      intro v hv
      simp only [h₂ p, db, input, own_wire, consistent q v hv]
      exact Draw.exchange (first p x) (out.sample q) (fun s o =>
        (second p (next p x (own p v))).expect fun t =>
          f (o, x, (s.1, s.2 (own p v)), own p v, t.1, t.2 (own p o)))
    _ = _ := by
      rw [marginal p q (fun v => (out.sample q).expect (score v))]
      exact Draw.exchange (localShare p x) (out.sample q) score

end PortUC.Bridge.Staged.Sequential
