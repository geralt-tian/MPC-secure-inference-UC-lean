import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
Every finite Boolean input/output specification admits a De Morgan circuit.
Each output disjoins the minterms of its accepting rows. This construction
establishes existence and can use exponentially many gates.
-/
set_option autoImplicit false
namespace Study.Upstream
open Cslib.Circuits

private theorem all_rows (n : ℕ) : ∃ s : Finset (Fin n → Bool), ∀ x, x ∈ s := by
  induction n with
  | zero =>
    refine ⟨{Fin.elim0}, fun x => Finset.mem_singleton.mpr ?_⟩
    exact funext fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    let push (a : Bool) (w : Fin n → Bool) : Fin (n+1) → Bool := Fin.cases a w
    refine ⟨s.image (push false) ∪ s.image (push true), fun x => ?_⟩
    have h : x ∈ s.image (push (x 0)) := by
      refine Finset.mem_image.mpr ⟨fun i => x i.succ, hs _, ?_⟩
      funext i
      cases i using Fin.cases <;> rfl
    rw [Finset.mem_union]
    cases hx : x 0 <;> rw [hx] at h <;> first | exact Or.inl h | exact Or.inr h

/-- Synthesize all output bits of a Boolean map in the same circuit. -/
theorem boolean_circuit {n m : ℕ} (f : (Fin n → Bool) → Fin m → Bool) :
    ∃ c : Circuit Boolean.signature n m, ∀ x, c.eval Boolean.interpretation x = f x := by
  obtain ⟨univ, mem⟩ := all_rows n
  let rows (j : Fin m) := univ.filter (fun x => f x j = true)
  let cost (j : Fin m) := (∑ _ ∈ rows j, (2 * n + 1 + 1)) + 1
  have bit (j : Fin m) : Synthesis Boolean.interpretation (inputs n)
      {fun x => f x j} (cost j) := by
    have h := Synthesis.exists_mem (rows j)
      (fun w x => decide (x = w)) (fun _ => 2 * n + 1)
      (fun w _ => Boolean.synthesis_minterm id w)
    have agree : (fun x => decide (∃ w ∈ rows j, decide (x = w) = true)) =
        (fun x => f x j) := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [rows, mem]
    rw [agree] at h
    exact h
  obtain ⟨c, hc, _⟩ := (Synthesis.family (fun j x => f x j) cost bit).exists_circuit_outputs
  exact ⟨c, hc⟩

end Study.Upstream
