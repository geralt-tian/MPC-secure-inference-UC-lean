import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MpcUC.GeoIdentities
import MpcUC.GeoAdapter
import MpcUC.GeoRangeExp

/-!
GEO's analytic identities over ℝ and two error contributions of Algorithm 5.
Mathlib supplies all exponential and trigonometric laws. These statements
concern exact function evaluations before table encoding, intermediate
rounding or overflow. The range cutoff compares zero to the exact e^(-x).
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Analytic
open Study.GEO.Identities

/-- A dyadic phase interpreted as an exact real number. -/
def argument (f : Nat) (x : Int) : ℝ := (phase f x : ℝ)

theorem argument_eq (f : Nat) (x : Int) : argument f x = (x : ℝ) / (2 : ℝ)^f := by
  simp only [argument, phase, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat]

def decoded (f : Nat) (q : Request) : ℝ := argument f (signed q.H q.a q.b)

def row (f : Nat) (q : Request) : ℝ := argument f (offset q.H (mw q.H q.a q.b))

theorem decode_real (f : Nat) (q : Request) :
    decoded f q = argument f q.a + argument f q.b + row f q := by
  simp only [decoded, row, argument, phase_decode f q.ha q.hb, Rat.cast_add]

/-- The additive-to-multiplicative law on all dyadic arguments, proved from
Real.exp_add. The base is positive in the real-power corollary below. -/
theorem exp_log (f : Nat) (q : Request) (base : ℝ) :
    Real.exp (decoded f q * Real.log base) =
      Real.exp (argument f q.a * Real.log base) * Real.exp (argument f q.b * Real.log base) *
      Real.exp (row f q * Real.log base) := by
  refine equation13 f q.ha q.hb (fun x => Real.exp ((x : ℝ) * Real.log base)) ?_
  intro x y
  rw [Rat.cast_add, add_mul, Real.exp_add]

/-- Equation (13) for actual positive real bases. -/
theorem power (f : Nat) (q : Request) {base : ℝ} (h : 0 < base) :
    base ^ decoded f q =
      base ^ argument f q.a * base ^ argument f q.b * base ^ row f q := by
  simp only [Real.rpow_def_of_pos h, mul_comm (Real.log base)]
  exact exp_log f q base

private theorem sine_laws :
    AdditionLaws (fun x => Real.sin (x : ℝ)) (fun x => Real.cos (x : ℝ)) where
  sine x y := by rw [Rat.cast_add, Real.sin_add]
  cosine x y := by rw [Rat.cast_add, Real.cos_add]

private theorem expansion : Expansion ℝ where
  addMul := add_mul
  subMul := sub_mul
  addSub x y z := (add_sub_assoc x y z).symm

/-- The exact real polynomial evaluated by the grouped row of Algorithm 6. -/
theorem sine (f : Nat) (q : Request) :
    let x := argument f q.a
    let y := argument f q.b
    let z := row f q
    Real.sin (decoded f q) =
      (Real.sin x * Real.cos y + Real.cos x * Real.sin y) * Real.cos z +
      (Real.cos x * Real.cos y - Real.sin x * Real.sin y) * Real.sin z :=
  sine_grouped f q.ha q.hb _ _ sine_laws

/-- Equation (12) in four terms with the subtraction sign preserved. -/
theorem sine_four_terms (f : Nat) (q : Request) :
    let x := argument f q.a
    let y := argument f q.b
    let z := row f q
    Real.sin (decoded f q) =
      Real.sin x * Real.cos y * Real.cos z + Real.cos x * Real.sin y * Real.cos z +
      Real.cos x * Real.cos y * Real.sin z - Real.sin x * Real.sin y * Real.sin z :=
  equation12 f q.ha q.hb _ _ sine_laws expansion

/-- Absolute error measured against the exact real reference in units of 2⁻ᶠ. -/
def ulp (f : Nat) (reference approximate : ℝ) : ℝ :=
  |reference - approximate| * 2^f

theorem exp_neg_eight :
    (0.00033546 : ℝ) < Real.exp (-8) ∧ Real.exp (-8) < 0.00033547 := by
  have he : Real.exp (-8) = Real.exp (-1) ^ (8 : Nat) := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [he]
  constructor
  · exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by decide : (8 : Nat) ≠ 0))
  · exact lt_trans
      (pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_nonneg _) (by decide : (8 : Nat) ≠ 0))
      (by norm_num)

/-- At the included endpoint x = 8, the strict bound 1.37 ULP at f = 12
would be too small. This is solely the error incurred by returning zero. -/
theorem cutoff_endpoint :
    1.37 < ulp 12 (Real.exp (-8)) 0 ∧ ulp 12 (Real.exp (-8)) 0 < 1.375 := by
  rw [ulp, sub_zero, abs_of_nonneg (Real.exp_nonneg _)]
  obtain ⟨lo, hi⟩ := exp_neg_eight
  constructor <;> linarith

theorem cutoff_bound {x : ℝ} (hx : 8 ≤ x) :
    ulp 12 (Real.exp (-x)) 0 < 1.375 := by
  refine lt_of_le_of_lt ?_ cutoff_endpoint.2
  simp only [ulp, sub_zero, abs_of_nonneg (Real.exp_nonneg _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hx)) (by norm_num)

/-- Inside the kept range, the exact shifted product loses strictly less
than one unit of size τ. The proof uses the tangent inequality for exp. -/
theorem shift_error {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) :
    |Real.exp (-x) - Real.exp (-x + 4 - τ) * Real.exp (-4)| < τ := by
  rw [← Real.exp_add, show -x + 4 - τ + -4 = -x + -τ by ring,
    Real.exp_add, ← mul_one_sub]
  have h₁ : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have h₂ : 0 ≤ 1 - Real.exp (-τ) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτ.le))
  rw [abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) h₂)]
  refine lt_of_le_of_lt (mul_le_of_le_one_left h₂ h₁) ?_
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hτ.ne')]


variable {l f : Nat}

/-- Interpret an actual pair of fixed-width input shares at precision f. -/
def input (q : RangeExp.Request l f) : ℝ := argument f (RangeExp.value q)

def reducedInput (q : RangeExp.Request l f) : ℝ :=
  argument f ((RangeExp.reduced q).1 + (RangeExp.reduced q).2).toInt

theorem reduction (q : RangeExp.Request l f)
    (h : RangeExp.value q < 8 * RangeExp.scale f) :
    reducedInput q = -input q + 4 - 1 / 2^f := by
  have hd : (2 : ℝ)^f ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [reducedInput, RangeExp.reduced_exact q h, argument_eq, input, argument_eq]
  simp only [RangeExp.scale, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Int.cast_one]
  rw [sub_div, sub_div, mul_div_cancel_right₀ _ hd]
  ring

/-- For the retained branch only, use exact exp and the exact factor e⁻⁴.
Quantizing either of those values may contribute additional error. -/
theorem retained_shift_ulp (q : RangeExp.Request l f)
    (h : RangeExp.value q < 8 * RangeExp.scale f) :
    ulp f (Real.exp (-input q)) (Real.exp (reducedInput q) * Real.exp (-4)) < 1 := by
  have hd : 0 < (2 : ℝ)^f := pow_pos (by norm_num) _
  have hx : 0 ≤ input q := by
    rw [input, argument_eq]
    exact div_nonneg (by exact_mod_cast (show 0 ≤ RangeExp.value q from q.hx)) hd.le
  rw [ulp, reduction q h]
  exact (lt_div_iff₀ hd).mp (shift_error hx (one_div_pos.mpr hd))

/-- For the discarded branch the actual reconstructed output is zero for
every encoded lookup and coefficient. The error bound therefore applies to
any output satisfying the numerical postcondition of the certified service. -/
theorem discarded_ulp (a : RangeExp.Params l 12) (q : RangeExp.Request l 12)
    (o : RangeExp.Pair l) (ok : RangeExp.post a q o)
    (h : 8 * RangeExp.scale 12 ≤ RangeExp.value q) :
    ulp 12 (Real.exp (-input q)) (argument 12 (o.1 + o.2).toInt) < 1.375 := by
  have hx : 8 ≤ input q := by
    rw [input, argument_eq, le_div_iff₀ (by norm_num : 0 < (2 : ℝ)^12)]
    unfold RangeExp.scale at h
    exact_mod_cast h
  have hz : (o.1 + o.2).toInt = 0 := by
    rw [RangeExp.post, RangeExp.expected, ite_eq_right (not_lt.mpr h)] at ok
    exact ok
  rw [hz, argument_eq, Int.cast_zero, zero_div]
  exact cutoff_bound hx

/-- A width-17 encoding of x = 8 gives the lower-bound witness on the
actual zero branch independently of the choice of exponential backend. -/
def endpoint : RangeExp.Request 17 12 := ⟨(32768, 0), by decide, by decide⟩

theorem endpoint_ulp (a : RangeExp.Params 17 12) (o : RangeExp.Pair 17)
    (ok : RangeExp.post a endpoint o) :
    1.37 < ulp 12 (Real.exp (-input endpoint)) (argument 12 (o.1 + o.2).toInt) ∧
    ulp 12 (Real.exp (-input endpoint)) (argument 12 (o.1 + o.2).toInt) < 1.375 := by
  have h : 8 * RangeExp.scale 12 ≤ RangeExp.value endpoint := by decide
  have hx : input endpoint = 8 := by
    rw [input, argument_eq, show RangeExp.value endpoint = 32768 by decide]
    norm_num
  rw [RangeExp.post, RangeExp.expected, ite_eq_right (not_lt.mpr h)] at ok
  rw [hx, ok, argument_eq, Int.cast_zero, zero_div]
  exact cutoff_endpoint


private theorem all_mono {α : Type} (d : PortUC.Draw α) {p q : α → Prop}
    (h : ∀ x, p x → q x) (hp : d.All p) : d.All q := by
  induction d with
  | pure x => exact h x hp
  | coin _ _ hl hr => exact ⟨hl hp.1, hr hp.2⟩

/-- The endpoint witness holds for every output tape of the actual
four-call hybrid, for both choices of passive observer. -/
theorem endpoint_tapes (a : RangeExp.Params 17 12) (p : Bool) :
    (RangeExp.service a p endpoint).All (fun z =>
      let e := ulp 12 (Real.exp (-input endpoint)) (argument 12 (z.1.1 + z.1.2).toInt)
      1.37 < e ∧ e < 1.375) :=
  all_mono _ (fun z h => endpoint_ulp a z.1 h) (RangeExp.correct a p endpoint)

end Study.GEO.Analytic
