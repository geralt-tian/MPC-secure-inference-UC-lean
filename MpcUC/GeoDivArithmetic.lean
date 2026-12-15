import MpcUC.GeoAdapter

/-!
GEO §5.1, Algorithm 3. The input ring has width w+1 and the smaller
remainder ring has width k+1. The proof allows any k with d ≤ 2^k,
including k = ceil(log₂ d). The dividend hypothesis includes −B as
in Theorem 1, extending the strict lower bound printed in Algorithm 3.
Integer quotients are rounded down even for a negative table numerator.
-/
set_option autoImplicit false
namespace Study.GEO.Division

/-- The inherited bounds on the ordered pair of input shares also make
this request admissible to the existing MW functionality. -/
structure Request (w k : Nat) extends Study.GEO.Request where
  hw : H = (2 : Int)^w
  d : Int
  hd : 0 < d
  fit : d ≤ (2 : Int)^k

variable {w k : Nat}

abbrev Outputs (w : Nat) := BitVec (w+1) × BitVec (w+1)

def post (q : Request w k) (o : Outputs w) : Prop :=
  (o.1 + o.2).toInt = signed q.H q.a q.b / q.d

def target (q : Request w k) : BitVec (w+1) :=
  BitVec.ofInt _ (signed q.H q.a q.b / q.d)

/-- The quotient always fits the signed output ring, even for d = 1. -/
theorem target_exact (q : Request w k) :
    (target q).toInt = signed q.H q.a q.b / q.d := by
  have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q.d from q.hd)
    (show 0 ≤ q.H by have := q.hB; omega)
  rw [Int.mul_one] at h
  have hb := q.hB
  have hx := q.hx
  have hw := q.hw
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
  · apply Int.le_ediv_of_mul_le q.hd
    rw [Nat.succ_sub_one, ← hw, Int.neg_mul]
    omega
  · apply Int.ediv_lt_of_lt_mul q.hd
    rw [Nat.succ_sub_one, ← hw]
    omega

def row (H b j : Int) : Int := b - j * (2 * H)

def numerator (q : Request w k) : Int := row q.H q.b (mw q.H q.a q.b)

def tempInt (q : Request w k) : Int := q.a % q.d + numerator q % q.d - q.d

def correction (q : Request w k) : Int := if 0 ≤ tempInt q then 1 else 0

private theorem sum_mod {H a b : Int}
    (ha : 0 ≤ a ∧ a < 2 * H) (hb : 0 ≤ b ∧ b < 2 * H) :
    (a + b) % (2 * H) = if a + b ≥ 2 * H then a + b - 2 * H else a + b := by
  split
  · rw [← Int.sub_emod_right]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  · exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Equation (5) relates the selected table numerator to the signed input. -/
theorem decode (q : Request w k) :
    signed q.H q.a q.b = q.a + numerator q := by
  simp only [signed, numerator, row, mw, sum_mod q.ha q.hb, Int.add_mul]
  split <;> split <;> simp <;> omega

/-- Equations (10) and (11). The residue of the entire adjusted numerator
uses Euclidean modulus, including when that numerator is negative. -/
theorem division (q : Request w k) :
    signed q.H q.a q.b / q.d = q.a / q.d + numerator q / q.d + correction q := by
  have hd := q.hd
  rw [decode, Int.add_ediv (by omega : q.d ≠ 0)]
  simp only [Int.sign_eq_one_of_pos hd, Int.natAbs_of_nonneg (by omega : 0 ≤ q.d),
    correction, tempInt]
  simp only [Int.sub_nonneg]

/-- The carry test is exact at both endpoints, including temp = −d and
temp = 0. Its signed reading uses k+1 bits even for a power-of-two d. -/
theorem temp_exact (q : Request w k) :
    (BitVec.ofInt (k+1) (tempInt q)).toInt = tempInt q := by
  have hd := q.hd
  have fit := q.fit
  have h₁ := Int.emod_nonneg q.a (by omega : q.d ≠ 0)
  have h₂ := Int.emod_nonneg (numerator q) (by omega : q.d ≠ 0)
  have h₃ := Int.emod_lt_of_pos q.a hd
  have h₄ := Int.emod_lt_of_pos (numerator q) hd
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos _)
  all_goals simp only [Nat.succ_sub_one, tempInt]; omega

/-- Two bits represent each valid table index without wraparound. -/
theorem mw_index (q : Request w k) :
    ((BitVec.ofInt 2 (mw q.H q.a q.b)).toNat : Int) = mw q.H q.a q.b ∧
    (BitVec.ofInt 2 (mw q.H q.a q.b)).toNat < 3 := by
  unfold mw
  split <;> split <;> decide

/-- The paper's k = ceil(log₂ d), excluding the additional sign bit. -/
def remainderWidth (d : Int) : Nat :=
  if d ≤ 1 then 0 else (d.toNat - 1).log2 + 1

/-- Exactly the allowed widths, including k = 0 for d = 1. -/
theorem width_iff {d : Int} (hd : 0 < d) (k : Nat) :
    remainderWidth d ≤ k ↔ d ≤ (2 : Int)^k := by
  have cast : ((2^k : Nat) : Int) = (2 : Int)^k := Int.natCast_pow 2 k
  rw [← cast]
  unfold remainderWidth
  split
  · have := Nat.two_pow_pos k
    omega
  · have hl := Nat.log2_lt (k := k) (show d.toNat - 1 ≠ 0 by omega)
    omega

/-- Negative dividend, exact carry at equality and smallest signed temp. -/
theorem boundaries :
    let a : Request 3 1 :=
      ⟨⟨8, 8, 15, 14, by decide, by decide, by decide, by decide⟩, by decide, 2, by decide, by decide⟩
    let b : Request 3 1 :=
      ⟨⟨8, 8, 15, 15, by decide, by decide, by decide, by decide⟩, by decide, 2, by decide, by decide⟩
    let c : Request 3 2 :=
      ⟨⟨8, 8, 12, 12, by decide, by decide, by decide, by decide⟩, by decide, 4, by decide, by decide⟩
    (target a).toInt = -2 ∧ tempInt b = 0 ∧ correction b = 1 ∧
    tempInt c = -4 ∧ correction c = 0 := by decide +kernel

end Study.GEO.Division
