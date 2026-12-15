import MpcUC.Upstream.Error
import MpcUC.GeoTables

/-!
GEO Algorithm 6, lines 1–12. The selected full word has 58 fractional
bits, from two 14-bit local scales and one 30-bit correction scale.
The table generation rule is external. Its six pointwise residuals give
an explicit error budget before any local shift or final sign extension.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Analytic.SinFactors
open PortUC.Shared (Pair)
open Tables (slot)
open Tables.Sin (Params products terms entry)

variable {n d l : Nat} (a : Params n d l) (q : Pair (n+1))

/-- The two 32-bit combinations and the selected 64-bit final addition.
All six signed multiplications already have full-width outputs. -/
structure NoWrap : Prop where
  sc_cs : ¬ BitVec.saddOverflow (products a q).1 (products a q).2.1
  cc_ss : ¬ BitVec.ssubOverflow (products a q).2.2.1 (products a q).2.2.2
  total : ¬ BitVec.saddOverflow (terms a q (slot q)).1 (terms a q (slot q)).2

structure Factors where
  s₀ : ℝ
  c₀ : ℝ
  s₁ : ℝ
  c₁ : ℝ
  sCorr : ℝ
  cCorr : ℝ

def scPlusCs (v : Factors) : ℝ := v.s₀ * v.c₁ + v.c₀ * v.s₁
def ccMinusSs (v : Factors) : ℝ := v.c₀ * v.c₁ - v.s₀ * v.s₁

def polynomial (v : Factors) : ℝ :=
  scPlusCs v * v.cCorr + ccMinusSs v * v.sCorr

def encoded : Factors :=
  ⟨argument 14 (a.sinWord q.1).toInt, argument 14 (a.cosWord q.1).toInt,
   argument 14 (a.sinWord q.2).toInt, argument 14 (a.cosWord q.2).toInt,
   argument 30 (a.sinCorr (slot q)).toInt, argument 30 (a.cosCorr (slot q)).toInt⟩

private theorem mul32 (x y : BitVec 16) :
    (BitVec.ofInt 32 (x.toInt * y.toInt)).toInt = x.toInt * y.toInt :=
  PortUC.FixedPoint.product 15 15 x y

private theorem mul64 (x y : BitVec 32) :
    (BitVec.ofInt 64 (x.toInt * y.toInt)).toInt = x.toInt * y.toInt :=
  PortUC.FixedPoint.product 31 31 x y

/-- Decoding the selected entry before shifting is exactly evaluation of
the grouped polynomial on the caller-supplied fixed-point factors. -/
theorem entry_eq (h : NoWrap a q) :
    argument 58 (entry a q (slot q)).toInt = polynomial (encoded a q) := by
  rw [entry, BitVec.toInt_add_of_not_saddOverflow h.total]
  simp only [terms, mul64]
  rw [BitVec.toInt_add_of_not_saddOverflow h.sc_cs,
    BitVec.toInt_sub_of_not_ssubOverflow h.cc_ss]
  simp only [products, mul32, polynomial, scPlusCs, ccMinusSs, encoded, argument_eq,
    Int.cast_add, Int.cast_mul, Int.cast_sub]
  ring

/-- The exact correction argument uses the same ordered pair as the lookup. -/
def reference (f : Nat) : Factors :=
  let x := argument f q.1.toNat
  let y := argument f q.2.toNat
  let z := argument f (Identities.offset (2^n) (Tables.coefficient q))
  ⟨Real.sin x, Real.cos x, Real.sin y, Real.cos y, Real.sin z, Real.cos z⟩

private theorem bounds (x : BitVec (n+1)) :
    0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 2 * (2 : Int)^n := by
  have hx := x.isLt
  rw [Nat.pow_succ, Nat.mul_comm] at hx
  exact ⟨by omega, by exact_mod_cast hx⟩

theorem reference_eq (f : Nat) :
    Real.sin (argument f (signed (2^n) q.1.toNat q.2.toNat)) = polynomial (reference q f) := by
  have he : argument f (signed (2^n) q.1.toNat q.2.toNat) =
      argument f q.1.toNat + argument f q.2.toNat +
      argument f (Identities.offset (2^n) (Tables.coefficient q)) := by
    simp only [argument, Tables.coefficient,
      Identities.phase_decode f (bounds q.1) (bounds q.2), Rat.cast_add]
  rw [he, Real.sin_add, Real.sin_add, Real.cos_add]
  rfl

/-- Each product is perturbed first in its second input and then in its
first. The actual second factor accounts for the cross term. -/
def productCost (p : Nat) (x y u v : ℝ) : ℝ :=
  |v| * ulp p x u + |x| * ulp p y v

def residual (p : Nat) (x y : Factors) : ℝ :=
  (|y.cCorr| * (productCost p x.s₀ x.c₁ y.s₀ y.c₁ + productCost p x.c₀ x.s₁ y.c₀ y.s₁)
    + |scPlusCs x| * ulp p x.cCorr y.cCorr) +
  (|y.sCorr| * (productCost p x.c₀ x.c₁ y.c₀ y.c₁ + productCost p x.s₀ x.s₁ y.s₀ y.s₁)
    + |ccMinusSs x| * ulp p x.sCorr y.sCorr)

private theorem add_error (p : Nat) (x y u v : ℝ) :
    ulp p (x + y) (u + v) ≤ ulp p x u + ulp p y v := by
  unfold ulp
  rw [← add_mul, show x + y - (u + v) = (x-u)+(y-v) by ring]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)

private theorem sub_error (p : Nat) (x y u v : ℝ) :
    ulp p (x - y) (u - v) ≤ ulp p x u + ulp p y v := by
  unfold ulp
  rw [← add_mul, show x - y - (u - v) = (x-u)+ -(y-v) by ring]
  exact mul_le_mul_of_nonneg_right (by simpa only [abs_neg] using abs_add_le (x-u) (-(y-v)))
    (by positivity)

/-- The bound depends only on individual factor errors and magnitudes.
The reporting precision p is independent of both input precisions. -/
theorem polynomial_ulp (p : Nat) (x y : Factors) :
    ulp p (polynomial x) (polynomial y) ≤ residual p x y := by
  have plus := (add_error p (x.s₀*x.c₁) (x.c₀*x.s₁) (y.s₀*y.c₁) (y.c₀*y.s₁)).trans
    (add_le_add (product_ulp p _ _ _ _) (product_ulp p _ _ _ _))
  have minus := (sub_error p (x.c₀*x.c₁) (x.s₀*x.s₁) (y.c₀*y.c₁) (y.s₀*y.s₁)).trans
    (add_le_add (product_ulp p _ _ _ _) (product_ulp p _ _ _ _))
  refine (add_error p _ _ _ _).trans (add_le_add ?_ ?_)
  · exact (product_ulp p _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left plus (abs_nonneg _)) le_rfl)
  · exact (product_ulp p _ _ _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left minus (abs_nonneg _)) le_rfl)

def budget (f : Nat) : ℝ := residual d (reference q f) (encoded a q)

/-- Entry error measured in units of the final output scale 2^(-d). -/
theorem entry_ulp (f : Nat) (h : NoWrap a q) :
    ulp d (Real.sin (argument f (signed (2^n) q.1.toNat q.2.toNat)))
      (argument 58 (entry a q (slot q)).toInt) ≤ budget a q f := by
  rw [entry_eq a q h, reference_eq q f]
  exact polynomial_ulp d _ _

end Study.GEO.Analytic.SinFactors
