import MpcUC.Sequential

/-!
# Composition across a visible intermediate share

If rounding depends on *both* intermediate shares, a caller may need a
different functionality. At start this interface discloses the observer's
local submission and its first output share, correlated with the final
result. The caller receives only the final pair. Internal records are
simulated in two groups, before and after that intermediate boundary.
-/
set_option autoImplicit false
namespace PortUC.Bridge.Staged.Sequential
open Contract

variable {A B C D E T U V : Type} (a : Contract A (A × A) B)
  (b : Contract C (C × C) D) (next : Bool → A → B → C)

private theorem after {α : Type} {d : Draw α} {P Q : α → Prop}
    (h : d.All P) (step : ∀ x, P x → Q x) : d.All Q := by
  induction d with
  | pure x => exact step x h
  | coin _ _ l r => exact ⟨l h.1,r h.2⟩

def boundary : Spec (A × A) (D × D) (A × B) D where
  ideal p q := (a.sample q).bind fun v =>
    (b.sample (wire next q v)).bind fun o =>
      .pure (o, (own p q, own p v), own p o)
  post q o := ∃ v, a.post q v ∧ b.post (wire next q v) o
  sound := by
    intro p q
    simp only [Draw.all_bind, Draw.All]
    apply after (a.sound q)
    intro v hv
    exact after (b.sound (wire next q v)) fun _ ho => ⟨v,hv,ho⟩
  stable := by
    intro p p' q f
    simp only [Draw.expect_bind, Draw.expect]

def expose (P : Bool → Port (A × A) (B × B) E T)
    (R : Bool → Port (C × C) (D × D) U V)
    (p : Bool) : Port (A × A) (D × D) (((E × T) × B × U)) V := fun q =>
  (P p q).bind fun x =>
    (R p (wire next q x.1)).bind fun y =>
      .pure (y.1, (x.2, own p x.1, y.2.1), y.2.2)

def boundaryPlan (first : Bool → A → Draw (E × (B → T)))
    (second : Bool → C → Draw (U × (D → V)))
    (p : Bool) (i : A × B) : Draw (((E × T) × B × U) × (D → V)) :=
  (first p i.1).bind fun x =>
    (second p (next p i.1 i.2)).bind fun y =>
      .pure (((x.1, x.2 i.2), i.2, y.1), y.2)

theorem boundary_certified
    {P : Bool → Port (A × A) (B × B) E T} {R : Bool → Port (C × C) (D × D) U V}
    {first : Bool → A → Draw (E × (B → T))} {second : Bool → C → Draw (U × (D → V))}
    (h₁ : a.Matches P first) (h₂ : b.Matches R second)
    (da : a.inputs = Inputs.pair A) (db : b.inputs = Inputs.pair C) :
    Certified (boundary a b next) (expose next P R) := by
  refine ⟨fun p _ _ _ obs =>
    ⟨stagedSimulator obs (boundaryPlan next first second p), rfl, rfl, ?_⟩⟩
  intro s i q f
  have input (α : Type) (v : α × α) : (Inputs.pair α).localInput p v = own p v := rfl
  simp only [activate, expose, boundary, stagedSimulator, boundaryPlan,
    Draw.expect_bind, Draw.expect]
  rw [h₁ p q, da, input]
  apply Draw.congr
  intro v
  simp only [h₂ p, db, input, own_wire]
  exact Draw.exchange (first p (own p q)) (b.sample (wire next q v)) (fun x o =>
    (second p (next p (own p q) (own p v))).expect fun y =>
      (obs.start s i ((x.1, x.2 (own p v)), own p v, y.1)).expect fun z =>
        f (z.1, .pending o fun now => z.2 now (y.2 (own p o))))

end PortUC.Bridge.Staged.Sequential
