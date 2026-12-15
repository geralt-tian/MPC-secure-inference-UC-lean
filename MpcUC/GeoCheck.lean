import Std

set_option autoImplicit false

namespace Study.GEO

/- Guo et al., USENIX Security 2026, §3 and §4.2. L = 2H.
   Arithmetic checks only. No cryptographic backend is assumed or verified. -/

def signed (H x0 x1 : Int) : Int :=
  let x := (x0 + x1) % (2 * H)
  if x ≥ H then x - 2 * H else x

/-- Equation (5), MSB plus Wrap. -/
def mw (H x0 x1 : Int) : Int :=
  (if (x0 + x1) % (2 * H) ≥ H then 1 else 0) +
  (if x0 + x1 ≥ 2 * H then 1 else 0)

private theorem sum_mod {H x0 x1 : Int}
    (h0 : 0 ≤ x0 ∧ x0 < 2 * H) (h1 : 0 ≤ x1 ∧ x1 < 2 * H) :
    (x0 + x1) % (2 * H) =
      if x0 + x1 ≥ 2 * H then x0 + x1 - 2 * H else x0 + x1 := by
  split
  · rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Theorem 1. The paper's bound includes the lower endpoint -B. -/
theorem theorem1 {H B x0 x1 : Int} (hB : 0 < B ∧ B ≤ H)
    (h0 : 0 ≤ x0 ∧ x0 < 2 * H) (h1 : 0 ≤ x1 ∧ x1 < 2 * H)
    (hx : -B ≤ signed H x0 x1 ∧ signed H x0 x1 < B) :
    mw H x0 x1 =
      (if (x0 - B) % (2 * H) + x1 ≥ 2 * (2 * H) - 2 * B then 1 else 0) +
      (if x0 ≥ B then 1 else 0) := by
  have sum := sum_mod h0 h1
  have shift : (x0 - B) % (2 * H) =
      if x0 ≥ B then x0 - B else x0 - B + 2 * H := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only [signed] at hx
  unfold mw
  omega

/-- Equal cleartexts need not give equal MW coefficients. -/
theorem same_plaintext :
    signed 8 0 0 = signed 8 1 15 ∧ mw 8 0 0 = 0 ∧ mw 8 1 15 = 1 := by
  decide

end Study.GEO
