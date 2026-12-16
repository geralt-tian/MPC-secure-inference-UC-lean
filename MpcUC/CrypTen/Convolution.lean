import MpcUC.CrypTen.Bilinear

/-!
# Convolution as one bilinear Beaver gate

CrypTen supplementary material §A.1.1. Here “convolution” follows the usual
neural-network convention of sliding cross-correlation, with no reversal of
the kernel. These are single-channel raw ring results, unit stride and
dilation, valid windows only, without bias, padding or rescaling. The filter
is secret-shared. Each ideal triple covers the entire input and filter, so
overlapping windows and repeated uses of a filter share a single opening.
-/
set_option autoImplicit false
namespace CrypTen.Convolution
open Bilinear
open Cslib.Crypto.Protocols.UC

/-- A valid window starting at i always contains its j-th position. -/
def index (n : Nat) {r : Nat} (i : Fin (n+1-r)) (j : Fin r) : Fin n :=
  ⟨i.val + j.val, by omega⟩

def conv1d (w n r : Nat) : Map (Vec w n) (Vec w r) (Vec w (n+1-r)) where
  op x y i := ∑ j, x (index n i j) * y j
  left_add := by
    intro a b c
    funext i
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  right_add := by
    intro a b c
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  leftMask := (Mask.word w).vector n
  rightMask := (Mask.word w).vector r
  outMask := (Mask.word w).vector (n+1-r)

def conv2d (w m n r s : Nat) :
    Map (Mat w m n) (Mat w r s) (Mat w (m+1-r) (n+1-s)) where
  op x y := Matrix.of fun i j =>
    ∑ a, ∑ b, x (index m i a) (index n j b) * y a b
  left_add := by
    intro x x' y
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  right_add := by
    intro x y y'
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  leftMask := (Mask.word w).matrix m n
  rightMask := (Mask.word w).matrix r s
  outMask := (Mask.word w).matrix (m+1-r) (n+1-s)

variable {w m n r s : Nat}

theorem conv1d_correct (q : Request (Vec w n) (Vec w r))
    (t : Coins (Vec w n) (Vec w r)) (c : Vec w (n+1-r)) (i : Fin (n+1-r)) :
    let o := (conv1d w n r).outputs q t c
    o.1 i + o.2 i = ∑ j, (q.1.1 (index n i j) + q.2.1 (index n i j)) *
      (q.1.2 j + q.2.2 j) :=
  congrFun ((conv1d w n r).reconstruct q t c) i

theorem conv2d_correct (q : Request (Mat w m n) (Mat w r s))
    (t : Coins (Mat w m n) (Mat w r s)) (c : Mat w (m+1-r) (n+1-s))
    (i : Fin (m+1-r)) (j : Fin (n+1-s)) :
    let o := (conv2d w m n r s).outputs q t c
    o.1 i j + o.2 i j = ∑ a, ∑ b,
      (q.1.1 (index m i a) (index n j b) + q.2.1 (index m i a) (index n j b)) *
      (q.1.2 a b + q.2.2 a b) :=
  congrArg (fun z => z i j) ((conv2d w m n r s).reconstruct q t c)

theorem conv1d_secure (w n r : Nat) :
    Realizes (conv1d w n r).operator.protocol (conv1d w n r).operator.ideal :=
  (conv1d w n r).secure

theorem conv2d_secure (w m n r s : Nat) :
    Realizes (conv2d w m n r s).operator.protocol (conv2d w m n r s).operator.ideal :=
  (conv2d w m n r s).secure

end CrypTen.Convolution
