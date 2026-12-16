import MpcUC.Authoring

/-!
# CrypTen two-party division by a public positive integer

The simple local truncation method in CrypTen (NeurIPS 2021, supplement
A.1.1, pp. 1–2) is instantiated with signed two's-complement representatives.
We choose rounding towards zero for each local integer division. The bounds
use that convention and a representable positive public divisor, including
a fixed-point encoder scale. This variant omits wrap correction. Its signed
wrap count differs from Algorithm 1's carry on unsigned representatives.

The ideal result depends on the input shares. In particular, the same
reconstructed input need not give the same reconstructed output.
-/
set_option autoImplicit false
namespace CrypTen.Rescale
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Shares (w : Nat) := BitVec w × BitVec w
abbrev Divisor (w : Nat) := { d : BitVec w // 0 < d.toInt }

variable {w : Nat} (d : Divisor w) (q : Shares w)

def decode (q : Shares w) := (q.1 + q.2).toInt

def NoWrap (q : Shares w) : Prop := decode q = q.1.toInt + q.2.toInt

def applyShares (d : Divisor w) (q : Shares w) : Shares w :=
  (q.1.sdiv d.val, q.2.sdiv d.val)

/-- Positive divisors rule out the signed minimum divided by negative one. -/
theorem signed_div (x : BitVec w) :
    (x.sdiv d.val).toInt = x.toInt.tdiv d.val.toInt := by
  refine BitVec.toInt_sdiv_of_ne_or_ne _ _ (.inr ?_)
  intro bad
  have hd := d.property
  rw [bad, BitVec.neg_one_eq_allOnes, BitVec.toInt_allOnes] at hd
  split at hd <;> omega

private theorem half_bound (x n : Int) (hn : 2 ≤ n) :
    min x 0 ≤ x.tdiv n * 2 ∧ x.tdiv n * 2 ≤ max x 0 := by
  have bound (a : Int) (ha : 0 ≤ a) : 0 ≤ a.tdiv n * 2 ∧ a.tdiv n * 2 ≤ a := by
    have h := Int.tdiv_nonneg ha (by omega : 0 ≤ n)
    have h₁ := Int.mul_le_mul_of_nonneg_right hn h
    have h₂ := Int.mul_tdiv_self_le (k := n) ha
    omega
  rcases le_total 0 x with hx | hx
  · have := bound x hx
    omega
  · have h := bound (-x) (by omega)
    rw [Int.neg_tdiv] at h
    omega

/-- For any divisor at least two, the sum of the two signed quotients
already fits in one signed word. The input sum may still wrap. -/
theorem quotient_sum (hd : 2 ≤ d.val.toInt) :
    decode (applyShares d q) =
    q.1.toInt.tdiv d.val.toInt + q.2.toInt.tdiv d.val.toInt := by
  have bounds (x : BitVec w) :
      -((↑(2^w : Nat) : Int) / 2) ≤ x.toInt ∧
      x.toInt < ((↑(2^w : Nat) : Int) + 1) / 2 := by
    rw [BitVec.toInt_eq_toNat_bmod]
    exact ⟨Int.le_bmod (Nat.two_pow_pos w), Int.bmod_lt (Nat.two_pow_pos w)⟩
  have hl := bounds q.1
  have hr := bounds q.2
  have a := half_bound q.1.toInt _ hd
  have b := half_bound q.2.toInt _ hd
  simp only [decode, applyShares, BitVec.toInt_add, signed_div]
  apply Int.bmod_eq_of_le_mul_two <;> omega

def wraps (q : Shares w) : Int := (q.1.toInt + q.2.toInt).bdiv (2^w)

def remainders (d : Divisor w) (q : Shares w) : Int :=
  q.1.toInt.tmod d.val.toInt + q.2.toInt.tmod d.val.toInt

/-- Exact correction for input wraparound, before interpreting output units. -/
theorem wrap_identity (hd : 2 ≤ d.val.toInt) :
    decode (applyShares d q) * d.val.toInt + remainders d q =
      decode q + (2 : Int)^w * wraps q := by
  rw [quotient_sum d q hd, add_mul, remainders, Int.tdiv_mul_self, Int.tdiv_mul_self,
    decode, BitVec.toInt_add, Int.bmod_eq_self_sub_mul_bdiv, wraps, Int.natCast_pow]
  change _ = _ - (2 : Int)^w * _ + _
  omega

/-- Exact integer error measured in units of the input word. -/
theorem residual (h : NoWrap q) :
    decode q - decode (applyShares d q) * d.val.toInt = remainders d q := by
  have hd := d.property
  by_cases hd' : d.val.toInt = 1
  · simp only [decode, applyShares, BitVec.toInt_add, signed_div, hd', Int.tdiv_one,
      mul_one, sub_self, remainders, Int.tmod_one, add_zero]
  rw [quotient_sum d q (by omega), add_mul, Int.tdiv_mul_self, Int.tdiv_mul_self, h,
    remainders]
  omega

/-- A share-wise truncation contributes strictly less than two output units
when the original signed shares add without wraparound. -/
theorem error_lt_two (h : NoWrap q) :
    |(decode q : ℝ) / d.val.toInt - decode (applyShares d q)| < 2 := by
  have hd := d.property
  have hr : |remainders d q| < 2 * d.val.toInt := by
    have a := Int.lt_tmod_of_pos q.1.toInt hd
    have b := Int.tmod_lt_of_pos q.1.toInt hd
    have c := Int.lt_tmod_of_pos q.2.toInt hd
    have e := Int.tmod_lt_of_pos q.2.toInt hd
    rw [abs_lt, remainders]
    omega
  have hd' : (0 : ℝ) < d.val.toInt := by exact_mod_cast hd
  have subeq (a b n : ℝ) (hn : n ≠ 0) : a / n - b = (a - b * n) / n := by
    rw [sub_div, mul_div_cancel_right₀ _ hn]
  rw [subeq _ _ _ hd'.ne', abs_div, abs_of_pos hd', div_lt_iff₀ hd']
  have err := residual d q h
  exact_mod_cast (show |decode q - decode (applyShares d q) * d.val.toInt| <
    2 * d.val.toInt by rw [err]; exact hr)

/-! ## The deterministic, share-dependent ideal functionality -/

def target (d : Divisor w) (q : Shares w) : Shares w :=
  (BitVec.ofInt w (q.1.toInt.tdiv d.val.toInt),
   BitVec.ofInt w (q.2.toInt.tdiv d.val.toInt))

theorem agree : target d q = applyShares d q := by
  simp only [target, applyShares, ← signed_div d, BitVec.ofInt_toInt]

def post (d : Divisor w) (q o : Shares w) : Prop :=
  o.1.toInt = q.1.toInt.tdiv d.val.toInt ∧ o.2.toInt = q.2.toInt.tdiv d.val.toInt

theorem post_iff (o : Shares w) : post d q o ↔ o = applyShares d q := by
  constructor
  · rintro ⟨hl,hr⟩
    exact Prod.ext (BitVec.eq_of_toInt_eq (hl.trans (signed_div d q.1).symm))
      (BitVec.eq_of_toInt_eq (hr.trans (signed_div d q.2).symm))
  · rintro rfl
    exact ⟨signed_div d _, signed_div d _⟩

def contract (d : Divisor w) : Contract (BitVec w) (Shares w) (BitVec w) where
  inputs := Inputs.pair _
  sample u := .pure (target d u)
  post := post d
  sound u := (post_iff d u _).mpr (agree d u)

/-- The local signed quotient is visible immediately to the selected party.
No messages are exchanged for this operation. -/
def real (d : Divisor w) (p : Bool) : Port (Shares w) (Shares w) (Shares w) Unit :=
  fun u =>
    let x := if p then u.2 else u.1
    .pure (applyShares d u, (x, x.sdiv d.val), ())

def plan (d : Divisor w) (_ : Bool) (x : BitVec w) :
    Draw (Shares w × (BitVec w → Unit)) :=
  .pure ((x, BitVec.ofInt w (x.toInt.tdiv d.val.toInt)), fun _ => ())

theorem correct (p : Bool) : Correct (real d p) (post d) :=
  fun u => (post_iff d u _).mpr rfl

theorem joint : (contract d).Matches (real d) (plan d) := by
  intro p u f
  simp only [contract, real, Inputs.pair, plan, agree, ← signed_div d, BitVec.ofInt_toInt,
    Draw.expect]

theorem certified : Certified (contract d).spec (real d) :=
  (contract d).certify (joint d)

def operator (d : Divisor w) : Operator := (contract d).operator (certified d)

theorem secure : Realizes (operator d).protocol (operator d).ideal :=
  (operator d).realization

theorem honest (κ : Nat) (p : Bool) :
    (∃ o, Returns (contract d).inputs (real d) κ p q o) ∧
    (∀ o, Returns (contract d).inputs (real d) κ p q o → post d q o) :=
  (contract d).honest (correct d) κ p q

theorem honest_error_lt_two {κ : Nat} {p : Bool} {o : Shares w}
    (h : NoWrap q) (ret : Returns (contract d).inputs (real d) κ p q o) :
    |(decode q : ℝ) / d.val.toInt - decode o| < 2 := by
  rw [(post_iff d q o).mp ((honest d q κ p).2 o ret)]
  exact error_lt_two d q h

/-! ## Concrete obstructions to stronger specifications -/

def two : Divisor 8 := ⟨2#8, by decide⟩

theorem share_dependence :
    NoWrap (1#8, 1#8) ∧ NoWrap (2#8, 0#8) ∧
    decode (1#8, 1#8) = decode (2#8, 0#8) ∧
    decode (applyShares two (1#8, 1#8)) = 0 ∧
    decode (applyShares two (2#8, 0#8)) = 1 := by
  unfold NoWrap
  decide +kernel

/-- Even without input wrap, no ideal output whose reconstructed law only
depends on the reconstructed input can admit this staged certificate. -/
theorem no_plain_certificate {I J : Type} (s : Spec (Shares 8) (Shares 8) I J)
    (law : ∀ (u v : Shares 8), NoWrap u → NoWrap v → decode u = decode v →
      ∀ g : Int → Rat, (s.ideal false u).expect (fun z => g (decode z.1)) =
                        (s.ideal false v).expect (fun z => g (decode z.1))) :
    ¬ Certified s (real two) := by
  intro c
  obtain ⟨ha, hb, eq, h0, h1⟩ := share_dependence
  let g := fun x : Int => if x = 0 then (1 : Rat) else 0
  have same := (c.refines false).sameOutput
  have bad := (same _ (fun o => g (decode o))).trans
    ((law _ _ ha hb eq g).trans (same _ (fun o => g (decode o))).symm)
  simp only [real, Draw.expect, h0, h1, g] at bad
  exact (by decide +kernel : (1 : Rat) ≠ 0) bad

/-- At a 64-bit width and scale 2^16, both shares are divisible by the
scale, so there is no rounding error. Wraparound alone makes a following
ReLU see a large positive word instead of the exact quotient -2. -/
theorem wrap_sign_flip :
    let scale : Divisor 64 := ⟨65536#64, by decide⟩
    let x := 9223372036854710272#64
    decode (x,x) = -131072 ∧ (decode (x,x)).tdiv scale.val.toInt = -2 ∧
    wraps (x,x) = 1 ∧ remainders scale (x,x) = 0 ∧
    decode (applyShares scale (x,x)) = 281474976710654 := by decide +kernel

end CrypTen.Rescale
