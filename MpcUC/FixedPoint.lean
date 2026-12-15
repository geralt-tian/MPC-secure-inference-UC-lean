import MpcUC.Shared

/-! Arithmetic facts shared by the two case studies. -/
set_option autoImplicit false
namespace PortUC.FixedPoint

theorem low {n h : Nat} (hn : h ≤ n) (x : Int) :
    (BitVec.ofInt n x).setWidth h = BitVec.ofInt h x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hpos : (0 : Int) < ↑((2:Nat)^n) := by exact_mod_cast Nat.pow_pos (by decide : 0 < 2)
  have pos := Int.emod_nonneg x (Int.ne_of_gt hpos)
  have hl : ((↑((2:Nat)^h)):Int) ∣ ↑((2:Nat)^n) := by
    exact_mod_cast Nat.pow_dvd_pow 2 hn
  have l := Int.emod_emod_of_dvd x hl
  have m := Int.natCast_emod (x % ↑((2:Nat)^n)).toNat ((2:Nat)^h)
  rw [Int.toNat_of_nonneg pos, l] at m
  simpa only [Int.toNat_natCast] using congrArg Int.toNat m

private theorem pow_cast (n : Nat) : (2:Int)^n = ↑((2:Nat)^n) := by simp

theorem product (a b : Nat) (u : BitVec (a+1)) (v : BitVec (b+1)) :
    (BitVec.ofInt (a+b+2) (u.toInt * v.toInt)).toInt = u.toInt * v.toInt := by
  have bound {k : Nat} (z : BitVec (k+1)) : z.toInt.natAbs ≤ 2^k := by
    have l : -((2:Int)^k) ≤ z.toInt := BitVec.le_toInt z
    have h : z.toInt < (2:Int)^k := BitVec.toInt_lt
    rw [pow_cast] at l h
    omega
  have h := Nat.mul_le_mul (bound u) (bound v)
  rw [← Int.natAbs_mul, ← Nat.pow_add] at h
  have g : 0 < 2^(a+b) := Nat.pow_pos (by decide)
  apply BitVec.toInt_ofInt_eq_self (by omega)
  all_goals
    rw [show a+b+2-1 = a+b+1 from rfl, pow_cast, Nat.pow_succ]
    omega

theorem signed_shift {n : Nat} (x : BitVec n) (j : Nat) :
    (x.sshiftRight j).toInt = x.toInt / (2:Int)^j := by
  rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  rfl

end PortUC.FixedPoint
