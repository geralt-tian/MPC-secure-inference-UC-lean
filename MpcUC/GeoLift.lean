import MpcUC.GeoCompare

/-!
GEO §4.3, Lemma 3, Theorem 2 and Algorithm 2.
Here 2H is the target modulus and 4H is the intermediate modulus.
All signed bounds include the negative endpoint, as in the paper's notation.
-/
set_option autoImplicit false
namespace Study.GEO.Lift

private theorem mod_once {x L : Int} (hx : 0 ≤ x ∧ x < 2 * L) :
    x % L = if x ≥ L then x - L else x := by
  split
  · rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem regions {H a b : Int} (ha : 0 ≤ a ∧ a < 2 * H)
    (hb : 0 ≤ b ∧ b < 2 * H) :
    mw H a b = if a + b < H then 0 else if a + b < 3 * H then 1 else 2 := by
  unfold mw
  rw [mod_once (by omega)]
  omega

private theorem ranges {H a b : Int} (ha : 0 ≤ a ∧ a < 4 * H)
    (hb : 0 ≤ b ∧ b < 4 * H)
    (hx : -H ≤ signed (2 * H) a b ∧ signed (2 * H) a b < H) :
    a + b < H ∨ (3 * H ≤ a + b ∧ a + b < 5 * H) ∨ 7 * H ≤ a + b := by
  dsimp only [signed] at hx
  rw [mod_once (by omega)] at hx
  omega

/-- The two indicator products in equation (8). -/
def upper (H a b : Int) : Int :=
  if (2 * H ≤ a ∧ a < 3 * H) ∧ (2 * H ≤ b ∧ b < 3 * H) then 1 else 0

def lower (H a b : Int) : Int :=
  if (H ≤ a ∧ a < 2 * H) ∧ (H ≤ b ∧ b < 2 * H) then 1 else 0

theorem lemma3 {H a b : Int} (ha : 0 ≤ a ∧ a < 4 * H)
    (hb : 0 ≤ b ∧ b < 4 * H)
    (hx : -H ≤ signed (2 * H) a b ∧ signed (2 * H) a b < H) :
    mw H (a % (2 * H)) (b % (2 * H)) =
      mw (2 * H) a b - upper H a b + lower H a b := by
  have h := ranges ha hb hx
  have h₀ := mod_once (L := 2 * H) (x := a) (by omega)
  have h₁ := mod_once (L := 2 * H) (x := b) (by omega)
  rw [regions (H := H) (by omega) (by omega), regions (H := 2 * H) (by omega) (by omega)]
  unfold upper lower
  omega

def hat (H y : Int) := (y + 2 * H) % (4 * H)
def star (H y : Int) := (hat H y - H) % (4 * H)
def bias (H a : Int) : Int := if hat H a ≥ H then 1 else 0
def product (H a b : Int) : Int :=
  if star H a ≥ 2 * H ∧ hat H b ≥ 2 * H then 1 else 0

/-- A single BitMul suffices for the signed difference of the two indicators. -/
theorem theorem2 {H a b : Int} (ha : 0 ≤ a ∧ a < 4 * H)
    (hb : 0 ≤ b ∧ b < 4 * H)
    (hx : -H ≤ signed (2 * H) a b ∧ signed (2 * H) a b < H) :
    upper H a b - lower H a b = 1 - bias H a - product H a b := by
  have h := ranges ha hb hx
  have hat_eq (y : Int) (hy : 0 ≤ y ∧ y < 4 * H) :
      hat H y = if y ≥ 2 * H then y - 2 * H else y + 2 * H := by
    unfold hat
    rw [mod_once (by omega)]
    omega
  have h₀ := hat_eq a ha
  have h₁ := hat_eq b hb
  have h₂ : star H a = if hat H a ≥ H then hat H a - H else hat H a - H + 4 * H := by
    unfold star
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
  unfold upper lower bias product
  omega

/-- Reduction to any divisor ring preserves a representable signed value. -/
theorem narrow_signed {J H a b : Int} (h : 0 < H) (hd : 2 * H ∣ 2 * J)
    (hx : -H ≤ signed J a b ∧ signed J a b < H) :
    signed H (a % (2 * H)) (b % (2 * H)) = signed J a b := by
  have he : signed J a b % (2 * H) = (a + b) % (2 * H) := by
    dsimp only [signed]
    split
    · rw [Int.sub_emod, Int.emod_emod_of_dvd _ hd, Int.emod_eq_zero_of_dvd hd,
        Int.sub_zero, Int.emod_emod]
    · exact Int.emod_emod_of_dvd _ hd
  have hz : signed J a b % (2 * H) =
      if signed J a b < 0 then signed J a b + 2 * H else signed J a b := by
    split
    · rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  conv => lhs; dsimp only [signed]; rw [← Int.add_emod, ← he, hz]
  omega

/-- Reconstructed Algorithm 2. The first MW is evaluated on shares in the
intermediate ring. The second term uses just the one product of line 5. -/
def algorithm2 (q : Request) : Int :=
  let H := q.B
  let a := q.a % (4 * H)
  let b := q.b % (4 * H)
  mw (2 * H) a b - (1 - bias H a - product H a b)

/-- The source modulus is 2q.H, divisible by 4q.B. This covers every
power-of-two source of at least one extra bit. The result refers to the
ordered low shares and is not, in general, MW of the original wide shares. -/
theorem algorithm2_correct (q : Request) (hd : 4 * q.B ∣ 2 * q.H) :
    algorithm2 q = mw q.B (q.a % (2 * q.B)) (q.b % (2 * q.B)) := by
  obtain ⟨J, H, a, b, hB, ha, hb, hx⟩ := q
  change 4 * H ∣ 2 * J at hd
  have ht : 2 * (2 * H) = 4 * H := by omega
  have hs := narrow_signed (H := 2 * H) (J := J) (a := a) (b := b)
    (by omega) (by rw [ht]; exact hd) (by omega)
  rw [ht] at hs
  have valid (x : Int) : 0 ≤ x % (4 * H) ∧ x % (4 * H) < 4 * H :=
    ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have hx' : -H ≤ signed (2 * H) (a % (4 * H)) (b % (4 * H)) ∧
      signed (2 * H) (a % (4 * H)) (b % (4 * H)) < H := by rw [hs]; exact hx
  have h₃ := lemma3 (valid a) (valid b) hx'
  have h₂ := theorem2 (valid a) (valid b) hx'
  have dv : 2 * H ∣ 4 * H := ⟨2, by omega⟩
  rw [Int.emod_emod_of_dvd _ dv, Int.emod_emod_of_dvd _ dv] at h₃
  dsimp only [algorithm2]
  omega

end Study.GEO.Lift
