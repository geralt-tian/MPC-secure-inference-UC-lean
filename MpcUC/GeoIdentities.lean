import MpcUC.GeoCheck

/-!
GEO equations (3), (4), (12) and (13) before quantization.
Only the arguments are dyadic rationals. The codomain is arbitrary. An
analytic instantiation must supply the stated addition laws on these
arguments. This file neither defines transcendental functions on rationals
nor transfers exact identities to rounded lookup entries or machine words.
-/
set_option autoImplicit false
namespace Study.GEO.Identities

/-- The third summand uses the MW of this particular ordered pair of shares. -/
def offset (H j : Int) : Int := -j * (2 * H)

variable {H a b : Int}

theorem decode (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H) :
    signed H a b = a + b + (-mw H a b) * (2 * H) := by
  have sum : (a + b) % (2 * H) =
      if a + b ≥ 2 * H then a + b - 2 * H else a + b := by
    split
    · rw [← Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  rw [Int.neg_mul]
  simp only [signed, mw, sum, Int.add_mul]
  split <;> split <;> simp <;> omega

theorem index : mw H a b = 0 ∨ mw H a b = 1 ∨ mw H a b = 2 := by
  unfold mw
  split <;> split <;> decide

/-- Exact argument in units of 2⁻ᶠ. -/
def phase (f : Nat) (x : Int) : Rat := (x : Rat) / (2 : Rat)^f

theorem phase_add (f : Nat) (x y : Int) :
    phase f (x + y) = phase f x + phase f y := by
  simp only [phase, Rat.div_def, Rat.intCast_add, Rat.add_mul]

theorem phase_decode (f : Nat) (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H) :
    phase f (signed H a b) =
      phase f a + phase f b + phase f (offset H (mw H a b)) := by
  rw [decode ha hb, phase_add, phase_add]
  rfl

variable {R : Type} [Mul R]

/-- Equation (13), where power is the exponential for a fixed public base
restricted to rational arguments. Its multiplicative law is a premise. -/
theorem equation13 (f : Nat) (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H)
    (power : Rat → R) (mulLaw : ∀ x y, power (x + y) = power x * power y) :
    power (phase f (signed H a b)) =
      power (phase f a) * power (phase f b) * power (phase f (offset H (mw H a b))) := by
  rw [phase_decode f ha hb, mulLaw, mulLaw]

variable [Add R]

/-- One factor per party and one public correction term per table row. -/
structure Term (R : Type) where
  left : Rat → R
  right : Rat → R
  table : Rat → R

def evaluate [OfNat R 0] (terms : List (Term R)) (x y z : Rat) : R :=
  terms.foldr (fun t acc => t.left x * t.right y * t.table z + acc) 0

/-- Equation (4) for every finite list of factors satisfying equation (3). -/
theorem equation4 [OfNat R 0] (f : Nat) (ha : 0 ≤ a ∧ a < 2 * H)
    (hb : 0 ≤ b ∧ b < 2 * H) (func : Rat → R) (terms : List (Term R))
    (shape : ∀ x y z, func (x + y + z) = evaluate terms x y z) :
    func (phase f (signed H a b)) =
      evaluate terms (phase f a) (phase f b) (phase f (offset H (mw H a b))) := by
  rw [phase_decode f ha hb, shape]

variable [Sub R]

/-- The two addition formulas needed by the sine decomposition. -/
structure AdditionLaws (s c : Rat → R) : Prop where
  sine : ∀ x y, s (x + y) = s x * c y + c x * s y
  cosine : ∀ x y, c (x + y) = c x * c y - s x * s y

/-- The grouping used in Algorithm 6, before any finite encoding. -/
theorem sine_grouped (f : Nat) (ha : 0 ≤ a ∧ a < 2 * H)
    (hb : 0 ≤ b ∧ b < 2 * H) (s c : Rat → R) (laws : AdditionLaws s c) :
    let x := phase f a
    let y := phase f b
    let z := phase f (offset H (mw H a b))
    s (phase f (signed H a b)) =
      (s x * c y + c x * s y) * c z + (c x * c y - s x * s y) * s z := by
  dsimp only
  rw [phase_decode f ha hb, laws.sine, laws.sine, laws.cosine]

/-- The three elementary algebraic laws needed to expand the grouped row. -/
structure Expansion (R : Type) [Mul R] [Add R] [Sub R] : Prop where
  addMul : ∀ x y z : R, (x + y) * z = x * z + y * z
  subMul : ∀ x y z : R, (x - y) * z = x * z - y * z
  addSub : ∀ x y z : R, x + (y - z) = x + y - z

/-- Equation (12) in its printed four-term form. -/
theorem equation12 (f : Nat) (ha : 0 ≤ a ∧ a < 2 * H)
    (hb : 0 ≤ b ∧ b < 2 * H) (s c : Rat → R) (laws : AdditionLaws s c)
    (alg : Expansion R) :
    let x := phase f a
    let y := phase f b
    let z := phase f (offset H (mw H a b))
    s (phase f (signed H a b)) =
      s x * c y * c z + c x * s y * c z + c x * c y * s z - s x * s y * s z := by
  dsimp only
  rw [sine_grouped f ha hb s c laws, alg.addMul, alg.subMul, alg.addSub]

end Study.GEO.Identities
