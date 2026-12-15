import MpcUC.Authoring

/-!
# Exact diagnostics for small protocols

Enumerate both finite coin trees and report a joint event with different
probabilities. Each mass uses the actual branch weights, even when the trees
have different depths or repeated leaves. This takes quadratic time in the
number of leaves. For wide masks prove `Contract.Matches` symbolically.
-/
set_option autoImplicit false
namespace PortUC.Draw
variable {α : Type}

def leaves : Draw α → List α
  | .pure a => [a]
  | .coin l r => l.leaves ++ r.leaves

variable [DecidableEq α] (d e : Draw α)

def mass (a : α) : Rat := d.expect fun x => if a = x then 1 else 0

/-- Search both trees, including outcomes impossible on the real side. -/
def firstDifference : Option α :=
  (d.leaves ++ e.leaves).find? fun a => decide (d.mass a ≠ e.mass a)

theorem difference_sound {a : α} (h : d.firstDifference e = some a) :
    d.mass a ≠ e.mass a := by
  unfold firstDifference at h
  have bad := List.find?_some h
  exact of_decide_eq_true bad

private theorem expand (s : Finset α) (hs : ∀ a ∈ d.leaves, a ∈ s) (f : α → Rat) :
    d.expect f = ∑ a ∈ s, d.mass a * f a := by
  induction d with
  | pure x =>
    have hx := hs x (by simp [leaves])
    simp [expect, mass, ite_mul, hx]
  | coin l r hl hr =>
    have left := hl (fun a ha => hs a (List.mem_append.mpr (.inl ha)))
    have right := hr (fun a ha => hs a (List.mem_append.mpr (.inr ha)))
    rw [expect, left, right, ← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    simp only [mass, expect, div_mul_eq_mul_div, add_mul]

theorem difference_none_iff :
    d.firstDifference e = none ↔ ∀ f : α → Rat, d.expect f = e.expect f := by
  simp only [firstDifference, List.find?_eq_none, decide_eq_true_eq, ne_eq, not_not]
  constructor
  · intro agree f
    let s := (d.leaves ++ e.leaves).toFinset
    rw [expand d s (fun _ h => List.mem_toFinset.mpr (List.mem_append.mpr (.inl h))) f,
      expand e s (fun _ h => List.mem_toFinset.mpr (List.mem_append.mpr (.inr h))) f]
    exact Finset.sum_congr rfl fun a ha => congrArg (· * f a) (agree a (List.mem_toFinset.mp ha))
  · exact fun h a _ => h (fun x => if a = x then 1 else 0)

end PortUC.Draw

namespace PortUC.Bridge.Staged.Contract
variable {A Q B E T : Type} (c : Contract A Q B)
  (P : Bool → Port Q (B × B) E T) (plan : Bool → A → Draw (E × (B → T)))

/-- Draw the ideal outputs together with the simulated records. -/
def replay (p : Bool) (q : Q) : Draw ((B × B) × E × T) :=
  (c.sample q).bind fun o =>
    (plan p (c.inputs.localInput p q)).bind fun v => .pure (o, v.1, v.2 (own p o))

variable [DecidableEq B] [DecidableEq E] [DecidableEq T]

/-- A discrepancy refutes this plan on this request. It does not exclude
another simulator. The witness contains private data and is for local use. -/
def mismatch (p : Bool) (q : Q) : Option ((B × B) × E × T) :=
  (P p q).firstDifference (c.replay plan p q)

/-- Exhaustive checking over all valid requests and both parties suffices.
Checking only a few inputs cannot establish the universal quantifier. -/
theorem matches_iff :
    c.Matches P plan ↔ ∀ p q, c.mismatch P plan p q = none := by
  simp only [Matches, mismatch, Draw.difference_none_iff, replay, Draw.expect_bind, Draw.expect]

end PortUC.Bridge.Staged.Contract
