import MpcUC.CrypTen.Bilinear

/-!
# CrypTen Table 3, ger

The outer product of two private vectors uses one fresh bilinear triple.
The shape is public. The joint simulation covers the whole matrix, including
correlations due to the repeated vector entries. Results are raw ring words
before fixed-point rescaling, with atomic delivery as in the bilinear gate.
-/
set_option autoImplicit false
namespace CrypTen.Bilinear
open Cslib.Crypto.Protocols.UC

def ger (w m n : Nat) : Map (Vec w m) (Vec w n) (Mat w m n) where
  op x y := Matrix.of fun i j => x i * y j
  left_add := by
    intro x x' y
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, add_mul]
  right_add := by
    intro x y y'
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add]
  leftMask := (Mask.word w).vector m
  rightMask := (Mask.word w).vector n
  outMask := (Mask.word w).matrix m n

theorem ger_correct {w m n : Nat} (q : Request (Vec w m) (Vec w n))
    (t : Coins (Vec w m) (Vec w n)) (c : Mat w m n) (i : Fin m) (j : Fin n) :
    let o := (ger w m n).outputs q t c
    o.1 i j + o.2 i j = (q.1.1 i + q.2.1 i) * (q.1.2 j + q.2.2 j) :=
  congrArg (fun z => z i j) ((ger w m n).reconstruct q t c)

theorem ger_secure (w m n : Nat) :
    Realizes (ger w m n).operator.protocol (ger w m n).operator.ideal :=
  (ger w m n).secure

end CrypTen.Bilinear
