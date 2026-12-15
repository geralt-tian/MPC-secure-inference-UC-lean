import MpcUC.Upstream.GeoGMW
import MpcUC.Upstream.Error

/-! Quantization of a signed full-precision table row. Result units are
always those of the final output word, including for the table error.
The range predicate includes a spare unit below the exact floor to
cover an arbitrary discarded carry. -/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Analytic
open Shift

variable {n k w d p : Nat}

def Room (n k : Nat) (x : BitVec w) : Prop :=
  0 < n ∧ -2^(n-1) ≤ floorValue k x - 1 ∧ floorValue k x < 2^(n-1)

theorem floor_loss (hd : d ≤ p) (x : BitVec w) :
    ulp d (argument p x.toInt) (argument d (floorValue (p-d) x)) < 1 := by
  let k := p-d
  have h : (0:Int) < divisor k := by unfold divisor; positivity
  have hs : (0:ℝ) < 2^d := by positivity
  have hk : (0:ℝ) < 2^k := by positivity
  have hlo : (floorValue k x : ℝ) ≤ x.toInt / (2:ℝ)^k := by
    apply (le_div_iff₀ hk).mpr
    have t := Int.ediv_mul_le x.toInt (Int.ne_of_gt h)
    unfold floorValue divisor
    unfold divisor at t
    exact_mod_cast t
  have hhi : (x.toInt : ℝ) / (2:ℝ)^k < (floorValue k x : ℝ) + 1 := by
    apply (div_lt_iff₀ hk).mpr
    have t := Int.lt_ediv_add_one_mul_self x.toInt h
    unfold floorValue divisor
    unfold divisor at t
    exact_mod_cast t
  have hp : (2:ℝ)^p = 2^k * 2^d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [ulp, argument_eq, argument_eq, hp, div_mul_eq_div_div, ← sub_div, abs_div,
    abs_of_pos hs, div_mul_cancel₀ _ hs.ne', abs_of_nonneg (sub_nonneg.mpr hlo)]
  exact sub_lt_iff_lt_add'.mpr hhi

theorem row_bound {v E : ℝ} (hd : d ≤ p) (x : BitVec w)
    (h : Room n (p-d) x) (he : ulp d v (argument p x.toInt) ≤ E)
    (c : Int) (hc : c = 0 ∨ c = 1) :
    ulp d v (argument d (BitVec.ofInt n (floorValue (p-d) x - c)).toInt) <
      E + 1 + (c:ℝ) := by
  have fit : (BitVec.ofInt n (floorValue (p-d) x - c)).toInt = floorValue (p-d) x - c := by
    obtain ⟨hn, l, u⟩ := h
    exact BitVec.toInt_ofInt_eq_self hn (by omega) (by omega)
  rw [fit]
  let z := floorValue (p-d) x
  have delta : ulp d (argument d z) (argument d (z-c)) = (c:ℝ) := by
    have hs : (0:ℝ) < 2^d := by positivity
    have hc' : (0:ℝ) ≤ c := by exact_mod_cast (by omega : (0:Int) ≤ c)
    rw [ulp, argument_eq, argument_eq, Int.cast_sub, ← sub_div, sub_sub_cancel, abs_div,
      abs_of_nonneg hc', abs_of_pos hs, div_mul_cancel₀ _ hs.ne']
  have h1 := (ulp_triangle d v _ _).trans_lt (add_lt_add_of_le_of_lt he (floor_loss hd x))
  exact (ulp_triangle d v (argument d z) _).trans_lt (add_lt_add_of_lt_of_le h1 delta.le)

theorem exact_row {v E : ℝ} (hd : d ≤ p) (x : BitVec w)
    (h : Room n (p-d) x) (he : ulp d v (argument p x.toInt) ≤ E) :
    ulp d v (argument d (BitVec.ofInt n (floorValue (p-d) x)).toInt) < E + 1 := by
  simpa only [Int.sub_zero, Int.cast_zero, add_zero] using
    row_bound hd x h he 0 (Or.inl rfl)

theorem shift_row {v E : ℝ} (hd : d ≤ p) (x r : BitVec w)
    (h : Room n (p-d) x) (he : ulp d v (argument p x.toInt) ≤ E) :
    ulp d v (argument d (BitVec.ofInt n
      (floorValue (p-d) x - carry (p-d) r (x-r))).toInt) < E + 2 := by
  have hc : carry (p-d) r (x-r) = 0 ∨ carry (p-d) r (x-r) = 1 := by
    unfold carry
    split <;> simp
  refine (row_bound hd x h he _ hc).trans_le ?_
  rcases hc with h₀|h₀ <;> rw [h₀] <;> push_cast <;> linarith

end Study.GEO.Analytic
