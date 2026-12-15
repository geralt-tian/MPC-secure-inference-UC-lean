import MpcUC.Uniform
import MpcUC.Stages

/-!
GEO Algorithm 4 line 8 and the local-shift reading of Algorithm 6 line 13.
These statements concern one fixed-point table entry, before lookup.
The arithmetic bound is pointwise in the shares. The probability statements
use a uniform additive sharing and do not assume independent output shares.
-/
set_option autoImplicit false
namespace Study.GEO.Shift
open PortUC

variable {w n k : Nat}

def divisor (k : Nat) : Int := ((2 ^ k : Nat) : Int)

def localWord (n k : Nat) (x : BitVec w) : BitVec n := (x.sshiftRight k).setWidth n

def floorValue (k : Nat) (x : BitVec w) := x.toInt / divisor k

def carry (k : Nat) (x y : BitVec w) : Int :=
  if divisor k ≤ x.toInt % divisor k + y.toInt % divisor k then 1 else 0

private theorem positive (k : Nat) : 0 < divisor k :=
  by unfold divisor; have := Nat.two_pow_pos k; omega

/-- Congruent inputs stay congruent after floor division, losing k bits. -/
private theorem shift_congr {a b : Int} (hw : n + k ≤ w)
    (he : a % divisor w = b % divisor w) :
    BitVec.ofInt n (a / divisor k) = BitVec.ofInt n (b / divisor k) := by
  have h := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp he)
  have hd : divisor (n + k) ∣ divisor w := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hw)
  obtain ⟨r, hr⟩ := Int.dvd_trans hd h
  have eq : a = b + (r * divisor n) * divisor k := by
    unfold divisor at *
    rw [Nat.pow_add, Int.natCast_mul] at hr
    rw [Int.mul_comm r, Int.mul_assoc, Int.mul_comm r, ← Int.mul_assoc]
    omega
  rw [eq, Int.add_mul_ediv_right _ _ (Int.ne_of_gt (positive k))]
  simp only [BitVec.toNat_eq, BitVec.toNat_ofInt, divisor, Int.add_mul_emod_self_right]

theorem local_eq (hw : n ≤ w) (x : BitVec w) :
    localWord n k x = BitVec.ofInt n (floorValue k x) := by
  rw [localWord, BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]
  unfold floorValue divisor
  rw [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have hn : 0 ≤ (x.toInt / ↑(2 ^ k : Nat)) % ↑(2 ^ w : Nat) :=
    Int.emod_nonneg _ (Int.ne_of_gt (positive w))
  have tmp := Int.toNat_emod hn (Int.natCast_nonneg (2 ^ n))
  rw [Int.toNat_natCast] at tmp
  rw [← tmp,
      Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hw))]

/-- The discard width removes all sign-extension bits. The surviving local
word is therefore also the one obtained by a logical shift of an unsigned share. -/
theorem logical_eq (hw : n + k ≤ w) (x : BitVec w) :
    localWord n k x = (x >>> k).setWidth n := by
  have e : (x.toNat : Int) % divisor w = x.toInt % divisor w := by
    rw [BitVec.toInt_eq_toNat_bmod, divisor, Int.bmod_emod]
  rw [local_eq (by omega), floorValue, ← shift_congr hw e, divisor, ← Int.natCast_ediv,
    BitVec.ofInt_natCast, BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The lost unit is determined by a comparison of discarded low bits.
This identity holds even when the input sum wraps. -/
theorem carry_iff (hw : k ≤ w) (x y : BitVec w) :
    carry k x y = 1 ↔ (x+y).toInt % divisor k < x.toInt % divisor k := by
  have hd : divisor k ∣ divisor w := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hw)
  have hp := positive k
  have hx := Int.emod_nonneg x.toInt (Int.ne_of_gt hp)
  have hy := Int.emod_nonneg y.toInt (Int.ne_of_gt hp)
  have h₀ := Int.emod_lt_of_pos x.toInt hp
  have h₁ := Int.emod_lt_of_pos y.toInt hp
  have he : (x+y).toInt % divisor k =
      (x.toInt % divisor k + y.toInt % divisor k) % divisor k := by
    rw [← Int.emod_emod_of_dvd _ hd, BitVec.toInt_add]
    change ((x.toInt + y.toInt).bmod (2^w) % ↑(2^w : Nat)) % divisor k = _
    rw [Int.bmod_emod, Int.emod_emod_of_dvd _ (show divisor k ∣ ↑(2^w : Nat) from hd), ← Int.add_emod]
  rw [he]
  unfold carry
  split
  · rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega

/-- Pointwise equality in the output ring. This includes negative inputs and
wraparound in the input ring. No output range hypothesis is used here. -/
theorem exact_mod (hw : n + k ≤ w) (x y : BitVec w) :
    localWord n k x + localWord n k y =
      BitVec.ofInt n (floorValue k (x + y) - carry k x y) := by
  have he : (x.toInt + y.toInt) % divisor w = (x + y).toInt % divisor w := by
    rw [BitVec.toInt_add, divisor, Int.bmod_emod]
  have eq := shift_congr hw he
  have h := positive k
  have hd : (x.toInt + y.toInt) / divisor k = floorValue k x + floorValue k y + carry k x y := by
    rw [Int.add_ediv (Int.ne_of_gt h), Int.sign_eq_one_of_pos h, Int.natAbs_of_nonneg (Int.le_of_lt h)]
    rfl
  rw [local_eq (by omega), local_eq (by omega), ← BitVec.ofInt_add]
  unfold floorValue
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add ((x + y).toInt / divisor k), ← eq, hd,
    BitVec.ofInt_add (floorValue k x + floorValue k y), BitVec.ofInt_neg,
    ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]
  rfl

/-- If the floor and the possible lower neighbour both fit the signed target
width, signed decoding has no wrap and loses either zero or one unit. -/
theorem signed_bound (hw : n + k ≤ w) (hn : 0 < n) (x y : BitVec w)
    (lo : -(2 : Int) ^ (n-1) < floorValue k (x + y))
    (hi : floorValue k (x + y) < (2 : Int) ^ (n-1)) :
    let out := (localWord n k x + localWord n k y).toInt
    out = floorValue k (x + y) ∨ out = floorValue k (x + y) - 1 := by
  rw [exact_mod hw]
  have hc : carry k x y = 0 ∨ carry k x y = 1 := by unfold carry; split <;> omega
  rw [BitVec.toInt_ofInt_eq_self hn (by omega) (by omega)]
  omega

/-- Uniform additive sharing of a fixed word, with the two shares correlated
through x. They are individually uniform, not independently sampled. -/
def shifted (n k : Nat) (x : BitVec w) : Draw (BitVec n × BitVec n) :=
  (uniform w).bind fun r => .pure (localWord n k r, localWord n k (x-r))

theorem second_uniform (x : BitVec w) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (x-r)) = (uniform w).expect f := uniform_sub x f

/-- The pointwise identity determines the law of the reconstructed result
for every rational test, including tests of the two signed neighbours. -/
theorem shifted_law (hw : n + k ≤ w) (x : BitVec w) (f : BitVec n → Rat) :
    (shifted n k x).expect (fun s => f (s.1 + s.2)) =
      (uniform w).expect (fun r => f (BitVec.ofInt n (floorValue k x - carry k r (x-r)))) := by
  simp only [shifted, Draw.expect_bind, Draw.expect, exact_mod hw]
  apply Draw.congr
  intro r
  rw [BitVec.add_comm r, BitVec.sub_add_cancel]

/-- Algorithm 4 line 8. f_A=10 and f_M=32 give a 52-bit input scale. -/
theorem algorithm4 (μ f : Nat) (hf : f ≤ 52) (x : BitVec (2 * (μ + 10) + 34))
    (fout : BitVec (2 * μ + 2 + f) → Rat) :
    (shifted (2 * μ + 2 + f) (52-f) x).expect (fun s => fout (s.1 + s.2)) =
      (uniform _).expect (fun r =>
        fout (BitVec.ofInt _ (floorValue (52-f) x - carry (52-f) r (x-r)))) :=
  shifted_law (by omega) x fout

/-- Algorithm 6 line 13, interpreted as independent local shifts.
The 64-bit input has 58 fractional bits. The output drops one extra high bit. -/
theorem algorithm6 (f : Nat) (hf : f ≤ 58) (x : BitVec 64) (fout : BitVec (5 + f) → Rat) :
    (shifted (5 + f) (58-f) x).expect (fun s => fout (s.1 + s.2)) =
      (uniform _).expect (fun r =>
        fout (BitVec.ofInt _ (floorValue (58-f) x - carry (58-f) r (x-r)))) :=
  shifted_law (by omega) x fout

/-- A fixed negative plaintext. The two legal sharings attain different
neighbours although arithmetic shift of the plaintext is deterministic. -/
theorem negative_witness :
    let a := (6 : BitVec 3)
    let b := (1 : BitVec 3)
    a.toInt = -2 ∧ floorValue 1 a = -1 ∧
    (localWord 2 1 0#3 + localWord 2 1 a).toInt = -1 ∧
    (localWord 2 1 b + localWord 2 1 (a-b)).toInt = -2 := by decide +kernel

/-- At the most negative target value, losing one unit wraps to the largest
positive value. A signed bound without a range check would be false. -/
theorem signed_wrap_witness :
    let a := (1 : BitVec 3)
    let b := (3 : BitVec 3)
    (a+b).toInt = -4 ∧ floorValue 1 (a+b) = -2 ∧
    (localWord 2 1 a + localWord 2 1 b).toInt = 1 := by decide +kernel

namespace Timing

/-- At x=0 the caller reconstructs 0 or -1 with equal probability.
The local observer sees one uniformly random original share on activation. -/
def real : Port Unit (BitVec 2) (BitVec 3) Unit := fun _ =>
  (uniform 3).bind fun r => .pure (localWord 2 1 r + localWord 2 1 (0-r), r, ())

/-- A reference with the same marginal output law, no advance disclosure,
and the result disclosed at delivery. -/
def delayed : Port Unit (BitVec 2) Unit (BitVec 2) := fun _ =>
  .coin (.pure (0, (), 0)) (.pure (3, (), 3))

theorem same_output (f : BitVec 2 → Rat) :
    (real ()).expect (fun z => f z.1) = (delayed ()).expect (fun z => f z.1) := by
  let v := (f 0 + f 3) / 2
  change ((v + v) / 2 + (v + v) / 2) / 2 = v
  grind

def predict : Observer (BitVec 3) Unit Unit Bool Bool where
  init := .pure false
  talk b _ := .pure (b, b)
  start _ _ r := .pure (r.getLsbD 0, fun s _ => .pure s)

def probe : Env Unit (BitVec 2) Unit Bool :=
  .start 0 () fun _ => .talk () fun guess =>
  .deliver 0 fun out => .done (out == some (if guess then 3 else 0))

theorem real_certain : exec real predict probe = 1 := by decide +kernel

private def win (x : BitVec 2) (g : Bool) : Rat :=
  if some x == some (if g then (3 : BitVec 2) else 0) then 1 else 0

private theorem half (d : Draw Bool) :
    (d.expect (win 0) + d.expect (win 3)) / 2 = 1 / 2 := by
  let coin : Draw (BitVec 2) := .coin (.pure 0) (.pure 3)
  have h := coin.exchange d win
  have he : (fun g => coin.expect fun x => win x g) = (fun _ : Bool => (1 : Rat) / 2) := by
    funext g
    cases g <;> decide +kernel
  rw [he, Draw.expect_const] at h
  exact h

theorem ideal_half {σ : Type} (S : Observer Unit (BitVec 2) Unit Bool σ) :
    exec delayed S probe = 1 / 2 := by
  unfold exec
  refine Eq.trans ?_ (S.init.expect_const (1 / 2))
  apply Draw.congr
  intro s
  let guess := (S.start s 0 ()).bind fun x => (S.talk x.1 ()).bind fun y => Draw.pure y.2
  simp only [probe, run, activate, delayed, Draw.expect_bind, Draw.expect,
    put, ↓reduceIte, Draw.expect_const]
  have h := half guess
  simp only [guess, Draw.expect_bind, Draw.expect, win] at h
  exact h

/-- Keeping just the output marginal hides an observable dependence on
the original share. This example has no private input to recover. -/
theorem cannot_delay_error : ¬ Emulates real delayed := by
  intro h
  obtain ⟨_, S, same⟩ := h Unit Bool Bool predict
  exact (by decide +kernel : (1 : Rat) ≠ 1 / 2)
    (real_certain.symm.trans ((same probe).trans (ideal_half S)))

end Timing
end Study.GEO.Shift
