import Std

/-!
GEO Algorithm 5 on the encoded integer lattice. A word X represents X / 2^f.
The exponential lookup may depend on the ordered decomposition of its input.
Its table values and the public encoding of exp(−4) are parameters. No
transcendental equality or numerical ULP estimate is assumed or proved here.
-/
set_option autoImplicit false
namespace Study.GEO.RangeExp

abbrev Pair (w : Nat) := BitVec w × BitVec w

structure Params (l f : Nat) where
  lookup : Pair (f+3) → BitVec l
  coeff : Int
  hc : 0 ≤ coeff ∧ coeff ≤ (2 : Int)^f

structure Request (l f : Nat) where
  x : Pair l
  width : f+4 ≤ l
  hx : 0 ≤ (x.1 + x.2).toInt

variable {l f n : Nat}

def value (q : Request l f) : Int := (q.x.1 + q.x.2).toInt

def scale (f : Nat) : Int := 2^f

/-- Party zero adds the public offset. Both parties negate their share. -/
def affine (p : Bool) (t : Int) (x : BitVec n) : BitVec n :=
  if p then -x else BitVec.ofInt n t - x

private theorem affine_sum (t : Int) (x y : BitVec n) :
    affine false t x + affine true t y = BitVec.ofInt n t - (x + y) := by
  simp only [affine, Bool.false_eq_true, ↓reduceIte, BitVec.sub_eq_add_neg,
    BitVec.add_assoc, BitVec.neg_add]

private theorem ofInt_sub (t x : Int) :
    BitVec.ofInt n (t - x) = BitVec.ofInt n t - BitVec.ofInt n x := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

/-- Algorithm 5 line 1, reduced to f+3 bits. -/
def reduced (q : Request l f) : Pair (f+3) :=
  (affine false (4 * scale f - 1) (q.x.1.setWidth _),
   affine true (4 * scale f - 1) (q.x.2.setWidth _))

theorem reduced_sum (q : Request l f) :
    (reduced q).1 + (reduced q).2 = BitVec.ofInt (f+3) (4 * scale f - 1 - value q) := by
  have hw : f+3 ≤ l := by have := q.width; omega
  have hn : (q.x.1 + q.x.2).msb = false := by
    cases h : (q.x.1 + q.x.2).msb
    · rfl
    · exact False.elim ((Int.not_lt.mpr q.hx) (BitVec.toInt_neg_of_msb_true h))
  unfold reduced value
  rw [affine_sum, ← BitVec.setWidth_add _ _ hw, ofInt_sub (4 * scale f - 1),
    BitVec.toInt_eq_toNat_of_msb hn, BitVec.ofInt_natCast, BitVec.ofNat_toNat]

/-- In the retained interval the reduced argument is exactly 4−x−2⁻ᶠ.
No relation to exp at the original unshifted point is asserted. -/
theorem reduced_exact (q : Request l f) (h : value q < 8 * scale f) :
    ((reduced q).1 + (reduced q).2).toInt = 4 * scale f - 1 - value q := by
  rw [reduced_sum]
  have hx : 0 ≤ value q := q.hx
  have hp : (2 : Int)^(f+3-1) = 4 * scale f := by
    rw [show f+3-1 = f+2 by omega, Int.pow_add, Int.mul_comm]
    rfl
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals rw [hp]; omega

private theorem half_ge (q : Request l f) : 8 * scale f ≤ (2 : Int)^(l-1) := by
  have hw := q.width
  have h := Int.ofNat_le.mpr (Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show f+3 ≤ l-1 by omega))
  rw [Int.natCast_pow, Int.natCast_pow, Int.pow_add, Int.mul_comm] at h
  exact h

/-- At minimum width the signed input interval already excludes x = 8. -/
theorem minimum_width (q : Request l f) (hl : l = f+4) : value q < 8 * scale f := by
  have h : value q < (2 : Int)^(l-1) := BitVec.toInt_lt
  rw [show l-1 = f+3 by omega, Int.pow_add, Int.mul_comm] at h
  exact h

/-- Line 4 corrected for the paper's DReLU convention [t ≥ 0].
Subtracting one encoded unit implements the strict cutoff X < 8·2^f. -/
def testShares (q : Request l f) : Pair l :=
  (affine false (8 * scale f - 1) q.x.1,
   affine true (8 * scale f - 1) q.x.2)

theorem test_exact (q : Request l f) :
    ((testShares q).1 + (testShares q).2).toInt = 8 * scale f - 1 - value q := by
  unfold testShares
  rw [affine_sum, value]
  have hu : (q.x.1 + q.x.2).toInt < (2 : Int)^(l-1) := BitVec.toInt_lt
  have hp : 0 < scale f := Int.pow_pos (by decide)
  have hl := half_ge q
  have hx := q.hx
  have hw := q.width
  have he : BitVec.ofInt l (8 * scale f - 1 - (q.x.1 + q.x.2).toInt) =
      BitVec.ofInt l (8 * scale f - 1) - (q.x.1 + q.x.2) := by
    rw [ofInt_sub, BitVec.ofInt_toInt]
  rw [← he]
  apply BitVec.toInt_ofInt_eq_self (by omega) <;> omega

theorem cutoff (q : Request l f) :
    0 ≤ ((testShares q).1 + (testShares q).2).toInt ↔ value q < 8 * scale f := by
  rw [test_exact]
  omega

/-- Literal line 4 including signed wraparound in l bits. -/
def printed (q : Request l f) : Bool :=
  decide (0 ≤ (BitVec.ofInt l (8 * scale f - value q)).toInt)

/-- At f = 2 the printed gate accepts X = 32 when l = 7. At the minimum
width l = 6 it rejects X = 0 if evaluated instead of being omitted. -/
theorem printed_boundary :
    let hi : Request 7 2 := ⟨(32, 0), by decide, by decide⟩
    let lo : Request 6 2 := ⟨(0, 0), by decide, by decide⟩
    printed hi = true ∧ value hi = 8 * scale 2 ∧
    printed lo = false ∧ value lo = 0 := by decide +kernel

/-- Full signed product followed by exact floor rescaling. -/
def rescale (a : Params l f) (s : BitVec l) : Int :=
  s.toInt * a.coeff / scale f

theorem floor_bounds (a : Params l f) (s : BitVec l) :
    rescale a s * scale f ≤ s.toInt * a.coeff ∧
    s.toInt * a.coeff < (rescale a s + 1) * scale f := by
  have hp : 0 < scale f := Int.pow_pos (by decide)
  exact ⟨Int.ediv_mul_le _ (by omega), Int.lt_ediv_add_one_mul_self _ hp⟩

theorem rescale_exact (a : Params l f) (s : BitVec l) (hl : 0 < l) :
    (BitVec.ofInt l (rescale a s)).toInt = rescale a s := by
  have hs : 0 < scale f := Int.pow_pos (by decide)
  have hc : a.coeff ≤ scale f := a.hc.2
  have hh : 0 < (2 : Int)^(l-1) := Int.pow_pos (by decide)
  apply BitVec.toInt_ofInt_eq_self hl
  · apply Int.le_ediv_of_mul_le hs
    exact Int.le_trans (Int.mul_le_mul_of_nonpos_left (by omega) hc)
      (Int.mul_le_mul_of_nonneg_right (BitVec.le_toInt s) a.hc.1)
  · apply Int.ediv_lt_of_lt_mul hs
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_right
      (show s.toInt ≤ (2 : Int)^(l-1) - 1 by have := BitVec.toInt_lt (x := s); omega) a.hc.1)
    apply Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left hc (by omega))
    exact Int.mul_lt_mul_of_pos_right (by omega) hs

end Study.GEO.RangeExp
