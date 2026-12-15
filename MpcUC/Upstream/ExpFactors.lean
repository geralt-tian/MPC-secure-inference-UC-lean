import MpcUC.Upstream.Error
import MpcUC.GeoTables

/-!
GEO Algorithm 4 before output truncation. The two signed multiplications
lose no bits. Thus a bound on the three input encodings gives a bound on
the full-width row, in any specified output ULP. No accuracy hypothesis
on public tables follows just from their widths.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Analytic
open PortUC
open PortUC.Shared (Pair)

variable {μ f d l : Nat} (a : Tables.Exp.Params μ f d l)
  (q : Pair (f+3)) (i : Fin 3)

private theorem full_mul {m n : Nat} (x : BitVec m) (y : BitVec n)
    (hm : 0 < m) (hn : 0 < n) :
    (BitVec.ofInt (m+n) (x.toInt * y.toInt)).toInt = x.toInt * y.toInt := by
  cases m with
  | zero => omega
  | succ u =>
    cases n with
    | zero => omega
    | succ v =>
      rw [show u.succ + v.succ = u + v + 2 by omega]
      exact FixedPoint.product u v x y

theorem exp_product_int :
    (Tables.Exp.product a q).toInt = (a.localFactor q.1).toInt * (a.localFactor q.2).toInt := by
  unfold Tables.Exp.product
  rw [Nat.two_mul]
  exact full_mul _ _ (by omega) (by omega)

theorem exp_entry_int :
    (Tables.Exp.entry a q i).toInt =
      (a.localFactor q.1).toInt * (a.localFactor q.2).toInt * (a.correction i).toInt := by
  unfold Tables.Exp.entry
  rw [full_mul _ _ (by omega) (by decide), exp_product_int]

/-- Each local factor has ten fractional bits and each correction has 32. -/
theorem exp_entry_real :
    argument 52 (Tables.Exp.entry a q i).toInt =
      argument 10 (a.localFactor q.1).toInt * argument 10 (a.localFactor q.2).toInt *
        argument 32 (a.correction i).toInt := by
  simp only [exp_entry_int, argument_eq, Int.cast_mul]
  ring

/-- The two input error terms use the actual encoded correction. The last
term uses the exact product of the local factors. This includes cross terms. -/
def expFactorError (r : Nat) (x y z : ℝ) : ℝ :=
  let u := argument 10 (a.localFactor q.1).toInt
  let v := argument 10 (a.localFactor q.2).toInt
  let c := argument 32 (a.correction i).toInt
  |c| * (|v| * ulp r x u + |x| * ulp r y v) + |x * y| * ulp r z c

/-- The error scale r is independent of both the input precision and
the 52-bit fractional precision of the untruncated row. -/
theorem exp_entry_ulp (r : Nat) (x y z : ℝ) :
    ulp r (x * y * z) (argument 52 (Tables.Exp.entry a q i).toInt) ≤
      expFactorError a q i r x y z := by
  rw [exp_entry_real]
  exact (product_ulp r _ _ _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left (product_ulp r _ _ _ _) (abs_nonneg _)) le_rfl)

private theorem word_bound {n : Nat} (x : BitVec (n+1)) :
    0 ≤ (x.toNat : Int) ∧ (x.toNat : Int) < 2 * (2 : Int)^n := by
  have h := x.isLt
  rw [Nat.pow_succ, Nat.mul_comm] at h
  have e : ((2^n : Nat) : Int) = (2 : Int)^n := Int.natCast_pow 2 n
  rw [← e]
  omega

/-- The signed decoding of an actual pair agrees with the integer MW model. -/
theorem signed_pair {n : Nat} (x y : BitVec (n+1)) :
    (x+y).toInt = signed (2^n) x.toNat y.toNat := by
  have h : ((x+y).toNat : Int) = ((x.toNat : Int) + y.toNat) % (2 * 2^n) := by
    rw [BitVec.toNat_add, Int.natCast_emod, Int.natCast_add, Nat.pow_succ,
      Nat.mul_comm (2^n), Int.natCast_mul, Int.natCast_pow]
    rfl
  rw [signed, ← h, BitVec.toInt_eq_toNat_cond, Nat.pow_succ]
  have e : ((2^n : Nat) : Int) = (2 : Int)^n := Int.natCast_pow 2 n
  rw [← e]
  dsimp only
  split <;> split <;> omega

/-- Specialization to the exponential at the signed sum of the two
input words. The MW index chooses the correction row for these shares. -/
theorem exp_selected_ulp (r : Nat) :
    ulp r (Real.exp (argument f (q.1 + q.2).toInt))
      (argument 52 (Tables.Exp.entry a q (Tables.slot q)).toInt) ≤
    expFactorError a q (Tables.slot q) r
      (Real.exp (argument f q.1.toNat)) (Real.exp (argument f q.2.toNat))
      (Real.exp (argument f (Identities.offset (2^(f+2)) (Tables.coefficient q)))) := by
  have h : argument f (q.1 + q.2).toInt =
      argument f q.1.toNat + argument f q.2.toNat +
      argument f (Identities.offset (2^(f+2)) (Tables.coefficient q)) := by
    rw [signed_pair]
    simp only [argument, Identities.phase_decode f (word_bound q.1) (word_bound q.2),
      Rat.cast_add, Tables.coefficient]
  rw [h, Real.exp_add, Real.exp_add]
  exact exp_entry_ulp a q _ r _ _ _

namespace ExpFactors

/-- Three separate approximation errors, measured at output precision d. -/
def budget (base : ℝ) : ℝ :=
  expFactorError a q (Tables.slot q) d
    (base ^ argument f q.1.toNat) (base ^ argument f q.2.toNat)
    (base ^ argument f (Identities.offset (2^(f+2)) (Tables.coefficient q)))

/-- Equation (13) specialized to the actual full-width table entry. -/
theorem selected_ulp (base : ℝ) (hb : 0 < base) :
    ulp d (base ^ argument f (signed (2^(f+2)) q.1.toNat q.2.toNat))
      (argument 52 (Tables.Exp.entry a q (Tables.slot q)).toInt) ≤ budget a q base := by
  have h : argument f (signed (2^(f+2)) q.1.toNat q.2.toNat) =
      argument f q.1.toNat + argument f q.2.toNat +
      argument f (Identities.offset (2^(f+2)) (Tables.coefficient q)) := by
    simp only [argument, Identities.phase_decode f (word_bound q.1) (word_bound q.2),
      Rat.cast_add, Tables.coefficient]
  rw [h, Real.rpow_add hb, Real.rpow_add hb]
  exact exp_entry_ulp a q _ d _ _ _

end ExpFactors
end Study.GEO.Analytic
