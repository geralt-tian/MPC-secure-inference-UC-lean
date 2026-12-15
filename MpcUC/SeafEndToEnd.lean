import MpcUC.SeafPrecision
import MpcUC.SeafSelectors

/-!
From finite minimax selection (§4.2.2) to encoded activation outputs (§4.3).
Every error is measured against an integer reference in output ULPs. These
bounds concern integer evaluation before any final modular wrap. They do not
establish accuracy against a continuous real function.
-/
set_option autoImplicit false
namespace Study.SEAF.EndToEnd
open Precision Selectors Intervals

/-- The chosen row and a symbolic additive perturbation of AppTR.
The perturbation can vary with the input. -/
def fittedCore (g : Grid) (target : Int → Int) (p : Config)
    (noise : Int → Int) (x : Int) : Int :=
  affine g p (fit g target p (index g x)) x (noise x)

variable {g : Grid} {target : Int → Int} {ε : Nat} {ps : List Config} {p : Config}

/-- Corrected Algorithm 6 uses Eq. (4) and the negative half-open grid.
The flank bounds are needed only when their branches are selected. -/
theorem alg6_bound (choice : choose g target ε ps = some p) (grid : g.negative = true)
    (noise : Int → Int) (x l r : Int) (el er : Nat)
    (perturb : -1 ≤ noise x ∧ noise x ≤ 1)
    (lo : x < -2^g.h → (l - target x).natAbs ≤ el)
    (hi : 0 ≤ x → (r - target x).natAbs ≤ er) :
    let b := cate2 g.h x
    (select6 l (fittedCore g target p noise x) r b.1 b.2 - target x).natAbs ≤
      max (ε + 1) (max el er) := by
  simp only [alg6_correct]
  split
  · have hl := lo (by assumption)
    omega
  · split
    · have hc := chosen_error choice x (noise x)
        (by simp only [left, grid, ↓reduceIte]; omega) perturb
      unfold fittedCore
      omega
    · have hr := hi (by omega)
      omega

/-- The adjusted negative input differs by one grid step. The last step
compares the last fitted point with the first point beyond the fitted grid. -/
theorem adjusted_bound (choice : choose g target ε ps = some p) (grid : g.negative = false)
    (noise : Int → Int) (x : Int) (jump : Nat) (hx : -2^g.h ≤ x ∧ x < 2^g.h)
    (perturb : -1 ≤ noise (foldInput true x) ∧ noise (foldInput true x) ≤ 1)
    (adjacent : x < 0 → (target (-x-1) - target (-x)).natAbs ≤ jump) :
    (fittedCore g target p noise (foldInput true x) - target (foldInput false x)).natAbs
      ≤ ε + 1 + jump := by
  have inside := alg7_fold_range g.h x hx
  have hc := chosen_error choice (foldInput true x) (noise (foldInput true x))
    (by simpa [left, grid] using inside) perturb
  unfold fittedCore
  by_cases hn : 0 ≤ x
  · simp [foldInput, hn] at hc ⊢
    omega
  · have ha := adjacent (by omega)
    simp [foldInput, hn] at hc ⊢
    omega

/-- Algorithm 7. δ=true uses the adjusted path. δ=false requires a separate
bound at the negative endpoint because its ordinary absolute value is 2^h.
The nonnegative-side outer approximation and pointwise parity are explicit. -/
theorem alg7_bound (choice : choose g target ε ps = some p) (grid : g.negative = false)
    (noise : Int → Int) (odd δ : Bool) (x outer : Int) (tail jump : Nat)
    (parity : target x = signedOutput odd x (target (foldInput false x)))
    (perturb : -1 ≤ noise (foldInput δ x) ∧ noise (foldInput δ x) ≤ 1)
    (adjacent : δ = true → -2^g.h ≤ x → x < 0 →
      (target (-x-1) - target (-x)).natAbs ≤ jump)
    (endpoint : δ = false → x = -2^g.h →
      (fittedCore g target p noise (2^g.h) - target (2^g.h)).natAbs ≤ tail)
    (outside : ¬(-2^g.h ≤ x ∧ x < 2^g.h) →
      (outer - target (foldInput false x)).natAbs ≤ tail) :
    (evaluate7 odd δ g.h (fittedCore g target p noise) x outer - target x).natAbs ≤
      max tail (ε + 1 + if δ then jump else 0) := by
  let bound := max tail (ε + 1 + if δ then jump else 0)
  have inner (hx : -2^g.h ≤ x ∧ x < 2^g.h) :
      (fittedCore g target p noise (foldInput δ x) - target (foldInput false x)).natAbs
        ≤ bound := by
    unfold bound
    cases δ with
    | true =>
      exact Nat.le_trans (adjusted_bound choice grid noise x jump hx perturb
        (adjacent rfl hx.1)) (Nat.le_max_right _ _)
    | false =>
      by_cases he : x = -2^g.h
      · rw [he, (alg7_endpoint g.h).2]
        exact Nat.le_trans (endpoint rfl he) (Nat.le_max_left _ _)
      · have hr : 0 ≤ foldInput false x ∧ foldInput false x < 2^g.h := by
          simp only [foldInput, Bool.false_eq_true, ↓reduceIte]
          split <;> omega
        have hc := chosen_error choice (foldInput false x) (noise (foldInput false x))
          (by simpa [left, grid] using hr) perturb
        exact Nat.le_trans hc (Nat.le_max_right _ _)
  have result := alg7_error odd δ g.h (fittedCore g target p noise) target x outer
    (bound : Int) parity
    (fun hx => by have := inner hx; omega)
    (fun hx => by have := Nat.le_trans (outside hx) (Nat.le_max_left _ (ε+1+if δ then jump else 0))
                  change _ ≤ bound at this
                  omega)
  change _ ≤ bound
  omega

/-- A finite reference can jump at the adjusted endpoint, even with zero
fitting error and zero truncation perturbation. -/
theorem endpoint_jump :
    let demo : Grid := ⟨5,2,2,1,false,128,by decide,by decide,by decide⟩
    let step := fun x : Int => if x = -4 ∨ x = 4 then (7:Int) else 0
    choose demo step 0 [⟨1,1⟩] = some ⟨1,1⟩ ∧
    (evaluate7 false true 2 (fittedCore demo step ⟨1,1⟩ (fun _ => 0)) (-4) 7 -
      step (-4)).natAbs = 7 := by
  decide +kernel

end Study.SEAF.EndToEnd
