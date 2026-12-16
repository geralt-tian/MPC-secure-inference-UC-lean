import MpcUC.CrypTen.Wrap
import MpcUC.CrypTen.Rescale

/-!
# Signed wrap probability for a freshly shared 64-bit value

The representatives range from −2^63 through 2^63 − 1, with mean −1/2.
For the sharing (m, x − m) each share is uniform. For fixed x, only one
direction of signed wrap is possible, so the difference of means determines
its probability exactly. This is the exceptional event for the hypothesis
of `Rescale.error_lt_two`. The probability of a numerical error exceeding
a given threshold can be smaller.
-/
set_option autoImplicit false
namespace CrypTen.SignedWrap
open PortUC

def bad (x m : BitVec 64) : Rat :=
  if x.toInt = m.toInt + (x - m).toInt then 0 else 1

theorem noWrap_iff (x m : BitVec 64) :
    Rescale.NoWrap (m, x - m) ↔ bad x m = 0 := by
  have h : m + (x - m) = x := (BitVec.add_comm _ _).trans (BitVec.sub_add_cancel _ _)
  simp only [Rescale.NoWrap, Rescale.decode, h, bad]
  split
  · rename_i eq
    exact iff_of_true eq rfl
  · rename_i ne
    exact iff_of_false ne (by decide +kernel)

private theorem possibilities (x m : BitVec 64) :
    x.toInt = m.toInt + (x - m).toInt ∨
    (0 ≤ x.toInt ∧ x.toInt = m.toInt + (x - m).toInt + 2^64) ∨
    (x.toInt < 0 ∧ x.toInt = m.toInt + (x - m).toInt - 2^64) := by
  have hx := BitVec.toInt_lt (x := x)
  have hm := BitVec.le_toInt m
  have hx' := BitVec.le_toInt x
  have hm' := BitVec.toInt_lt (x := m)
  rw [BitVec.toInt_sub, Int.bmod_eq_emod]
  split <;> omega

private def step (x : BitVec 64) : Rat :=
  if 0 ≤ x.toInt then 2^64 else -(2^64)

/-- The signed discrepancy is either zero or a fixed signed modulus. -/
private theorem discrepancy (x m : BitVec 64) :
    (m.toInt : Rat) + (x - m).toInt + step x * bad x m = x.toInt := by
  rcases possibilities x m with eq | ⟨sgn,eq⟩ | ⟨sgn,eq⟩
  · rw [bad, ite_eq_left eq, mul_zero, add_zero]
    exact_mod_cast eq.symm
  · have ne : x.toInt ≠ m.toInt + (x - m).toInt := by omega
    rw [bad, ite_eq_right ne, mul_one, step, ite_eq_left sgn]
    exact_mod_cast eq.symm
  · have ne : x.toInt ≠ m.toInt + (x - m).toInt := by omega
    rw [bad, ite_eq_right ne, mul_one, step, ite_eq_right (by omega), ← sub_eq_add_neg]
    exact_mod_cast eq.symm

private theorem balance (x : BitVec 64) (d : Draw (BitVec 64)) :
    (d.expect fun m => (m.toInt : Rat)) + (d.expect fun m => ((x - m).toInt : Rat)) +
      step x * d.expect (bad x) = x.toInt := by
  induction d with
  | pure m => exact discrepancy x m
  | coin _ _ hl hr =>
    simp only [Draw.expect]
    linarith only [hl,hr]

private theorem uniform_balance (x : BitVec 64) :
    (uniform 64).expect (fun m => (m.toInt : Rat)) +
    (uniform 64).expect (fun m => (m.toInt : Rat)) +
    step x * (uniform 64).expect (bad x) = x.toInt := by
  have h := balance x (uniform 64)
  rw [uniform_sub x (fun m => (m.toInt : Rat))] at h
  exact h

/-- The two shares of the signed word −1 always add without wrap. -/
theorem neg_one_good (m : BitVec 64) : bad (-1#64) m = 0 := by
  have h : (-1#64).toInt = -1 := by decide +kernel
  have hm' := BitVec.toInt_lt (x := m)
  have hx := BitVec.toInt_lt (x := -1#64 - m)
  unfold bad
  apply ite_eq_left
  rcases possibilities (-1#64) m with eq | he | he
  · exact eq
  · omega
  · omega

private theorem mean_pair :
    (uniform 64).expect (fun m => (m.toInt : Rat)) +
    (uniform 64).expect (fun m => (m.toInt : Rat)) = -1 := by
  have h := uniform_balance (-1#64)
  rw [show bad (-1#64) = fun _ => 0 from funext neg_one_good, Draw.expect_const,
    mul_zero, add_zero, show (-1#64).toInt = -1 by decide +kernel] at h
  exact_mod_cast h

/-- Exact probability of signed wrap for a fixed secret and a uniformly
random first share, including the asymmetric endpoints of the word range. -/
theorem probability (x : BitVec 64) :
    (uniform 64).expect (bad x) = ((x.toInt + 1).natAbs : Rat) / 2^64 := by
  have h := uniform_balance x
  rw [mean_pair, step] at h
  rw [eq_div_iff (by positivity : (2 : Rat)^64 ≠ 0), ← Int.cast_natCast,
    Int.natCast_natAbs, Int.cast_abs, Int.cast_add, Int.cast_one]
  split at h
  · rename_i hx
    have h' : 0 ≤ (x.toInt : Rat) := by exact_mod_cast hx
    rw [abs_of_nonneg (by linarith only [h'] : 0 ≤ (x.toInt : Rat) + 1)]
    linarith only [h]
  · rename_i hx
    have h' : (x.toInt : Rat) + 1 ≤ 0 := by
      exact_mod_cast (show x.toInt + 1 ≤ 0 by omega)
    rw [abs_of_nonpos h']
    linarith only [h]

end CrypTen.SignedWrap
