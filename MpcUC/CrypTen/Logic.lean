import MpcUC.CrypTen.Arithmetic

/-!
# CrypTen §A.1.4, signed comparisons and the ReLU boundary

A binary right shift extracts the sign bit. Interpreting a modular
difference as an ordinary signed comparison requires no signed overflow.
We distinguish the paper's strict selector, its evaluation by subtraction,
and an all-input nonnegative selector for the same ReLU function.
-/
set_option autoImplicit false
namespace CrypTen.Logic
open PortUC.Bridge.Staged

def indicator (b : Bool) : Word := B2A.bit 64 b

def top (x : Word) : Bool := (x >>> 63).getLsbD 0

theorem top_eq (x : Word) : top x = x.msb := by
  rw [top, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]

theorem top_negative (x : Word) : top x = decide (x.toInt < 0) := by
  rw [top_eq]
  cases h : x.msb
  · exact (decide_eq_false (not_lt.mpr (BitVec.toInt_nonneg_of_msb_false h))).symm
  · exact (decide_eq_true (BitVec.toInt_neg_of_msb_true h)).symm

theorem top_shares (a b : Word) : (top a ^^ top b) = top (a ^^^ b) := by
  simp only [top_eq, BitVec.msb_xor]

def lt (x y : Word) := top (x - y)
def ge (x y : Word) := !(lt x y)
def gt (x y : Word) := lt y x
def le (x y : Word) := !(gt x y)
def eq (x y : Word) := (le x y && ge x y)

theorem lt_signed (x y : Word) (h : ¬ x.ssubOverflow y) :
    lt x y = decide (x.toInt < y.toInt) := by
  simp only [lt, top_negative, BitVec.toInt_sub_of_not_ssubOverflow h, sub_neg]

theorem comparisons (x y : Word) (h : ¬ x.ssubOverflow y) (k : ¬ y.ssubOverflow x) :
    ge x y = decide (x.toInt ≥ y.toInt) ∧ gt x y = decide (x.toInt > y.toInt) ∧
    le x y = decide (x.toInt ≤ y.toInt) ∧ eq x y = decide (x.toInt = y.toInt) := by
  simp only [ge, gt, le, eq, lt_signed x y h, lt_signed y x k]
  rcases lt_trichotomy x.toInt y.toInt with a | a | a
  · simp [a, a.le, a.ne, not_lt.mpr a.le, not_le.mpr a]
  · simp [a]
  · simp [a, a.le, a.ne', not_lt.mpr a.le, not_le.mpr a]

theorem equality_formula (x y : Word) (h : ¬ x.ssubOverflow y) (k : ¬ y.ssubOverflow x) :
    indicator (le x y) - indicator (lt x y) = indicator (decide (x.toInt = y.toInt)) := by
  rw [(comparisons x y h k).2.2.1, lt_signed x y h]
  rcases lt_trichotomy x.toInt y.toInt with a | a | a
  · simp [indicator, B2A.bit, a, a.le, a.ne]
  · simp [indicator, B2A.bit, a]
  · simp [indicator, B2A.bit, not_le.mpr a, not_lt.mpr a.le, a.ne']

theorem mux (x y : Word) (b : Bool) :
    indicator b * x + (1 - indicator b) * y = if b then x else y := by
  cases b <;> simp [indicator, B2A.bit]

def relu (x : Word) := BitVec.ofInt 64 (max 0 x.toInt)

theorem relu_signed (x : Word) : (relu x).toInt = max 0 x.toInt := by
  by_cases h : x.toInt < 0
  · simp [relu, max_eq_left h.le]
  · rw [relu, max_eq_right (not_lt.mp h), BitVec.ofInt_toInt]

/-- Strict mathematical comparison in the paper, including x = 0. -/
theorem strict_formula (x : Word) :
    x * indicator (decide (0 < x.toInt)) = relu x := by
  by_cases h : 0 < x.toInt
  · simp [indicator, B2A.bit, h, relu, max_eq_right h.le]
  · simp [indicator, B2A.bit, h, relu, max_eq_left (not_lt.mp h)]

/-- The literal sign-of-difference circuit for [x > 0] first negates x. -/
theorem strict_sub (x : Word) (h : x ≠ BitVec.intMin 64) :
    x * indicator (top (-x)) = relu x := by
  simp only [top_negative, BitVec.toInt_neg_of_ne_intMin h, neg_neg_iff_pos, strict_formula]

theorem min_counterexample :
    let x := BitVec.intMin 64
    gt x 0 = true ∧ x * indicator (gt x 0) ≠ relu x := by decide +kernel

/-- Replacing the final strict test by [x ≥ 0] changes the bit at zero,
but multiplication removes the difference. No negation is needed. -/
theorem nonnegative (x : Word) : x * (1 - indicator (top x)) = relu x := by
  rw [top_eq]
  cases h : x.msb
  · simp [indicator, B2A.bit, relu, max_eq_right (BitVec.toInt_nonneg_of_msb_false h)]
  · simp [indicator, B2A.bit, relu, max_eq_left (BitVec.toInt_neg_of_msb_true h).le]

theorem same_product (x : Word) :
    x * indicator (decide (0 < x.toInt)) = x * (1 - indicator (top x)) :=
  (strict_formula x).trans (nonnegative x).symm

end CrypTen.Logic
