import MpcUC.SeafAdapter

/-!
SEAF §§3.2–3.4, Algorithms 1, 3 and 4. The input has k+h+1 bits. Removing
the h low bits leaves k+1 bits including the sign. All bounds are encoded
integer units, so a fixed-point scale of 2^f must be applied to real bounds.
-/
set_option autoImplicit false

namespace Study.SEAF.Intervals

abbrev Input (k h : Nat) := BitVec (k + h + 1)
abbrev Reduced (k : Nat) := BitVec (k + 1)
abbrev Triple := Bool × Bool × Bool

variable {k h : Nat}

/-- Exact truncate-and-reduce. Integer division rounds down for negative words. -/
def tr (k h : Nat) (x : Input k h) : Reduced k :=
  BitVec.ofInt (k + 1) (x.toInt / 2^h)

theorem tr_exact (x : Input k h) :
    (tr k h x).toInt = x.toInt / 2^h := by
  have d : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  apply BitVec.toInt_ofInt_eq_self (by omega)
  · rw [Int.le_ediv_iff_mul_le d, Int.neg_mul, ← Int.pow_add]
    exact BitVec.le_toInt x
  · rw [Int.ediv_lt_iff_lt_mul d, ← Int.pow_add]
    exact BitVec.toInt_lt

/-- Sign extension after TR reproduces the full-width arithmetic shift. -/
theorem tr_shift (x : Input k h) :
    (tr k h x).signExtend (k+h+1) = x.sshiftRight h := by
  rw [← BitVec.toInt_inj, BitVec.toInt_signExtend_of_le (by omega),
    tr_exact, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rfl

theorem tr_zero (x : Input k h) :
    tr k h x = 0 ↔ 0 ≤ x.toInt ∧ x.toInt < 2^h := by
  have d : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  rw [← BitVec.toInt_inj, show (0 : Reduced k).toInt = 0 by simp, tr_exact, Int.ediv_eq_iff_of_pos d]
  simp

/-- A public unwrapped interval [α,α+2^h) within the signed domain. -/
structure Window (k h : Nat) where
  left : Int
  lo : -2^(k+h) ≤ left
  hi : left + 2^h ≤ 2^(k+h)

/-- The public shift acts only on party 0's additive share. -/
def shift (w : Window k h) (x : Input k h) : Input k h :=
  x - BitVec.ofInt _ w.left

theorem shift_local (w : Window k h) (a b : Input k h) :
    shift w a + b = shift w (a+b) := by
  simp only [shift, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [BitVec.add_comm (-_ : Input k h)]

def inSingle (w : Window k h) (x : Input k h) : Bool :=
  decide (tr k h (shift w x) = 0)

/-- Algorithm 1. Both implications account for wraparound of the public shift. -/
theorem alg1_correct (w : Window k h) (x : Input k h) :
    inSingle w x = decide (w.left ≤ x.toInt ∧ x.toInt < w.left + 2^h) := by
  have lo := w.lo
  have hi := w.hi
  apply Bool.eq_iff_iff.mpr
  simp only [inSingle, decide_eq_true_eq, tr_zero]
  constructor
  · intro hz
    have undo : BitVec.ofInt (k+h+1) ((shift w x).toInt + w.left) = x := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
      exact BitVec.sub_add_cancel _ _
    have hval := congrArg BitVec.toInt undo
    rw [BitVec.toInt_ofInt_eq_self (by omega) (by simp; omega) (by simp; omega)] at hval
    omega
  · intro hz
    have repr : shift w x = BitVec.ofInt (k+h+1) (x.toInt + -w.left) := by
      rw [BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt, shift, BitVec.sub_eq_add_neg]
    have bound : (2 : Int)^h ≤ 2^(k+h) := by
      simpa using Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h ≤ k+h))
    rw [repr, BitVec.toInt_ofInt_eq_self (by omega) (by simp; omega) (by simp; omega)]
    omega

/-- Public meaning of Eq. (3), with α = -2^h. -/
def cate2 (h : Nat) (x : Int) : Bits :=
  (decide (0 ≤ x), decide (-2^h ≤ x ∧ x < 0))

/-- Public meaning of Eq. (5), with β = 2^h. -/
def cate3 (h : Nat) (x : Int) : Triple :=
  ((cate2 h x).1, (cate2 h x).2, decide (0 ≤ x ∧ x < 2^h))

/-- Parse one additive share for SEAF Algorithm 2. -/
def parse (a : Reduced k) : Word :=
  ⟨decide (2^k ≤ a.toNat), if a.toNat < 2^k then a.toNat else a.toNat - 2^k⟩

theorem parse_lt (a : Reduced k) : (parse a).y < 2^k := by
  have ha := a.isLt
  rw [Nat.pow_succ] at ha
  unfold parse
  dsimp only
  split <;> omega

theorem parse_val (a : Reduced k) : val (2^k) (parse a) = a.toNat := by
  simp only [parse, val, decide_eq_true_eq]
  split <;> split <;> omega

def request (s : Reduced k × Reduced k) : Request :=
  ⟨2^k, parse s.1, parse s.2, parse_lt _, parse_lt _⟩

private theorem signed_pair (a b : Reduced k) :
    expected (2^k) (parse a) (parse b) =
      (decide (0 ≤ (a+b).toInt), decide ((a+b).toInt = -1)) := by
  have mod : 2 * 2^k = 2^(k+1) := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [expected, parse_val, mod, ← BitVec.toNat_add, Prod.mk.injEq]
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← Int.not_lt, BitVec.toInt_neg_iff]
    omega
  · have h : (BitVec.allOnes (k+1)).toInt = -1 := by simp
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ← BitVec.toNat_allOnes, ← h, BitVec.toInt_inj, BitVec.toNat_inj]

/-- Algorithm 3 evaluated on any valid sharing returned by TR. -/
def inCate2 (s : Reduced k × Reduced k) : Bits :=
  flags (2^k) (parse s.1) (parse s.2)

/-- Algorithm 4 invokes Zero on those same TR shares. -/
def inCate3 (s : Reduced k × Reduced k) : Triple :=
  ((inCate2 s).1, (inCate2 s).2, decide (s.1 + s.2 = 0))

theorem alg3_expected (x : Input k h) (s : Reduced k × Reduced k)
    (hs : s.1 + s.2 = tr k h x) :
    expected (request s).H (request s).a (request s).b = cate2 h x.toInt := by
  have d : 0 < (2 : Int)^h := Int.pow_pos (by decide)
  simp only [request, signed_pair, hs, tr_exact, cate2, Prod.mk.injEq]
  constructor
  · simp only [Int.ediv_nonneg_iff_of_pos d]
  · apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Int.ediv_eq_iff_of_pos d]
    simp
    omega

theorem alg3_correct (x : Input k h) (s : Reduced k × Reduced k)
    (hs : s.1 + s.2 = tr k h x) :
    inCate2 s = cate2 h x.toInt := by
  rw [inCate2, flags_correct _ _ _ (parse_lt _) (parse_lt _)]
  exact alg3_expected x s hs

theorem alg4_correct (x : Input k h) (s : Reduced k × Reduced k)
    (hs : s.1 + s.2 = tr k h x) :
    inCate3 s = cate3 h x.toInt := by
  simp only [inCate3, alg3_correct x s hs, hs, tr_zero, cate3]

end Study.SEAF.Intervals
