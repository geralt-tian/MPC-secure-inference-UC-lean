import MpcUC.Upstream.GMW

/-!
A new fixed-point operator. The implementation tests the sign bit of
the sum in the original ring. The reference takes a signed maximum.
The binary scale is unchanged, so reconstruction introduces no rounding.
-/
set_option autoImplicit false
namespace Study.Examples.Relu
open Study.Upstream.GMW

def impl (w : Nat) : WordFn w w := fun q =>
  let x := q.1 + q.2
  if x.msb then 0 else x

def spec (w : Nat) : WordFn w w := fun q =>
  BitVec.ofInt w (max 0 (q.1 + q.2).toInt)

theorem exact_signed (w : Nat) (q : BitVec w × BitVec w) :
    (impl w q).toInt = max 0 (q.1 + q.2).toInt := by
  unfold impl
  cases h : (q.1 + q.2).msb with
  | true => rw [max_eq_left (BitVec.toInt_neg_of_msb_true h).le] ; simp [h]
  | false => rw [max_eq_right (BitVec.toInt_nonneg_of_msb_false h)] ; simp [h]

theorem secure (w : Nat) : Secure (impl w) (spec w) := by
  apply certify
  intro q
  rw [spec, ← exact_signed, BitVec.ofInt_toInt]

/-- Masked output reconstruction for all words, including the signed minimum. -/
theorem result {w : Nat} (q : BitVec w × BitVec w) (r s : BitVec w) :
    let o := unpack (masked (impl w) (submit q r s))
    (o.1 + o.2).toInt = max 0 (q.1 + q.2).toInt := by
  simp only [reconstruct, exact_signed]

/-- Treating the sum as unsigned would keep the encoding of −1. -/
theorem unsigned_rejected :
    ¬ Secure (n:=8) (k:=8) (fun q => q.1 + q.2) (spec 8) := by
  intro h
  exact (by decide : (255#8 + 0#8) ≠ spec 8 (255#8,0#8)) (h.correct (255#8, 0#8))

end Study.Examples.Relu
