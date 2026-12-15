import MpcUC.SeafIntervals

/-!
SEAF §4.3. Category 2 follows Eq. (4) and the nested selects in the ELU
implementation. The printed Algorithm 6 has a different base in two places.
Category 3 first evaluates a nonnegative branch and then restores parity.
All values and perturbations here are in encoded integer units.
-/
set_option autoImplicit false
namespace Study.SEAF.Selectors
open Intervals

/-- Literal reading of Algorithm 6 lines 9–11, with the left and right
linear values assigned as in line 5. -/
def printed6 (left z right : Int) (b mid : Bool) : Int :=
  right + (if mid then z - right else 0) + (if b then right - left else 0)

/-- Equation (4) uses the left-hand linear branch as the base. -/
def select6 (left z right : Int) (b mid : Bool) : Int :=
  left + (if mid then z - left else 0) + (if b then right - left else 0)

/-- At x=0 the intended ELU branch is 0, for any unused table result. -/
theorem alg6_printed_counterexample (z : Int) :
    printed6 (-1) z 0 true false = 1 ∧ select6 (-1) z 0 true false = 0 := by
  exact ⟨rfl, rfl⟩

theorem alg6_select (left z right : Int) (b mid : Bool) (disjoint : ¬(b && mid) = true) :
    select6 left z right b mid = if b then right else if mid then z else left := by
  cases b <;> cases mid <;> simp [select6] at * <;> omega

/-- The two nested SS calls in the ELU code give the corrected selector. -/
theorem alg6_nested (left z right : Int) (b mid : Bool) (disjoint : ¬(b && mid) = true) :
    (if b ^^ mid then (if b then right else z) else left) = select6 left z right b mid := by
  rw [alg6_select _ _ _ _ _ disjoint]
  cases b <;> cases mid <;> simp_all

theorem alg6_correct (h : Nat) (x left z right : Int) :
    select6 left z right (cate2 h x).1 (cate2 h x).2 =
      if x < -2^h then left else if x < 0 then z else right := by
  have hD : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  rw [alg6_select]
  · simp only [cate2, decide_eq_true_eq]
    grind
  · simp only [cate2, Bool.and_eq_true, decide_eq_true_eq]
    omega

/-- δ=true takes the modified absolute value on negative inputs (one ULP
below ordinary absolute value). δ=false models the optional unadjusted path. -/
def foldInput (δ : Bool) (x : Int) : Int :=
  if 0 ≤ x then x else -x - (if δ then 1 else 0)

/-- The adjusted path stays in the lookup domain including the negative endpoint. -/
theorem alg7_fold_range (h : Nat) (x : Int) (hx : -2^h ≤ x ∧ x < 2^h) :
    0 ≤ foldInput true x ∧ foldInput true x < 2^h := by
  simp only [foldInput, ↓reduceIte]
  split <;> omega

/-- This also covers the smallest representable signed input at word width n+1. -/
theorem alg7_fold_word {n : Nat} (x : BitVec (n+1)) :
    (BitVec.ofInt (n+1) (foldInput true x.toInt)).toInt = foldInput true x.toInt := by
  have bounds := alg7_fold_range n x.toInt ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩
  exact BitVec.toInt_ofInt_eq_self (by omega) (by simp; omega) bounds.2

theorem alg7_endpoint (h : Nat) :
    foldInput true (-2^h) = 2^h - 1 ∧ foldInput false (-2^h) = 2^h := by
  have hD : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  simp only [foldInput, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

/-- The edge case from §4.3 at f=12, h=f+2 and 64 table entries. -/
theorem alg7_gelu_index :
    (foldInput true (-16384) % 16384) / 256 = 63 ∧
    (foldInput false (-16384) % 16384) / 256 = 0 := by decide

def signedOutput (odd : Bool) (x y : Int) : Int :=
  if x < 0 ∧ odd then -y else y

/-- Lines 12–13. The outer branch must represent the nonnegative-side
linear approximation. -/
def select7 (odd : Bool) (z outer : Int) (b neg pos : Bool) : Int :=
  let mag := if neg ^^ pos then z else outer
  if b then mag else if odd then -mag else mag

theorem alg7_select (odd : Bool) (h : Nat) (x z outer : Int) :
    let b := cate3 h x
    select7 odd z outer b.1 b.2.1 b.2.2 =
      signedOutput odd x (if -2^h ≤ x ∧ x < 2^h then z else outer) := by
  have hD : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  have hxor : ((cate3 h x).2.1 ^^ (cate3 h x).2.2) = decide (-2^h ≤ x ∧ x < 2^h) := by
    simp only [cate3, cate2]
    grind
  simp only [select7, hxor, signedOutput]
  simp only [cate3, cate2, decide_eq_true_eq]
  grind

/-- The non-linear oracle consumes the adjusted word. The outer branch is
supplied by the caller, so no parity or approximation hypothesis is implicit. -/
def evaluate7 (odd δ : Bool) (h : Nat) (core : Int → Int) (x outer : Int) : Int :=
  let b := cate3 h x
  let arg := if b.1 then x else -x - (if δ then 1 else 0)
  select7 odd (core arg) outer b.1 b.2.1 b.2.2

theorem alg7_correct (odd δ : Bool) (h : Nat) (core : Int → Int) (x outer : Int) :
    evaluate7 odd δ h core x outer =
      signedOutput odd x (if -2^h ≤ x ∧ x < 2^h then core (foldInput δ x) else outer) := by
  simpa only [evaluate7, cate3, cate2, decide_eq_true_eq, foldInput]
    using alg7_select odd h x (core (foldInput δ x)) outer

/-- Transfer a proven bound for the chosen magnitude to the signed output.
The core premise must include the effect of δ, table error and rounding. -/
theorem alg7_error (odd δ : Bool) (h : Nat) (core target : Int → Int)
    (x outer ε : Int)
    (parity : target x = signedOutput odd x (target (foldInput false x)))
    (inside : -2^h ≤ x ∧ x < 2^h →
      -ε ≤ core (foldInput δ x) - target (foldInput false x) ∧
      core (foldInput δ x) - target (foldInput false x) ≤ ε)
    (outside : ¬(-2^h ≤ x ∧ x < 2^h) →
      -ε ≤ outer - target (foldInput false x) ∧ outer - target (foldInput false x) ≤ ε) :
    -ε ≤ evaluate7 odd δ h core x outer - target x ∧
      evaluate7 odd δ h core x outer - target x ≤ ε := by
  rw [alg7_correct, parity]
  unfold signedOutput
  grind

end Study.SEAF.Selectors
