import MpcUC.Papers
import MpcUC.Upstream.GMW

/-!
# SEAF under the Frontier GMW backend

Each function takes one fixed-width input word per party. The flags are packed
most-significant first and the output mask is additive on the entire word.
This backend evaluates the encoded functions directly. It has its own input,
output and scheduling convention, independent of the staged OT transcripts.
Algorithms 5–7 use a fixed public rounding increment. The fold switch in
Algorithm 7 is a separate public parameter.
-/

set_option autoImplicit false
namespace Study.SEAF.Circuit
open Study.Upstream.GMW Intervals Selectors Precision

variable {k h n : Nat}

def packFlags (v : Bits) : BitVec 2 :=
  BitVec.ofBool v.1 ++ BitVec.ofBool v.2

def packTriple (v : Triple) : BitVec 3 :=
  packFlags (v.1,v.2.1) ++ BitVec.ofBool v.2.2

theorem packFlags_injective (x y : Bits) (e : packFlags x = packFlags y) : x = y := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> revert e <;> decide

theorem packTriple_injective (x y : Triple) (e : packTriple x = packTriple y) : x = y := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨d,u,v⟩ := y
  cases a <;> cases b <;> cases c <;> cases d <;> cases u <;> cases v <;> revert e <;> decide

/-- Algorithm 1. The public offset is applied to party zero's word. -/
def single (w : Window k h) : WordFn (k+h+1) 1 := fun q =>
  BitVec.ofBool (decide (tr k h (shift w q.1 + q.2) = 0))

def singleRef (w : Window k h) : WordFn (k+h+1) 1 := fun q =>
  let x := (q.1 + q.2).toInt
  BitVec.ofBool (decide (w.left ≤ x ∧ x < w.left + 2^h))

theorem alg1 (w : Window k h) : Secure (single w) (singleRef w) := by
  apply certify
  intro q
  unfold single
  rw [shift_local]
  exact congrArg BitVec.ofBool (alg1_correct w (q.1 + q.2))

/-- Algorithm 2 parses both local words before evaluating the flags. -/
def dreluNegone (k : Nat) : WordFn (k+1) 2 := fun q => packFlags (inCate2 q)

def dreluNegoneRef (k : Nat) : WordFn (k+1) 2 := fun q =>
  let x := (q.1+q.2).toInt
  packFlags (decide (0 ≤ x), decide (x = -1))

theorem alg2 (k : Nat) : Secure (dreluNegone k) (dreluNegoneRef k) := by
  apply certify
  intro q
  have hr : q.1 + q.2 = tr k 0 (q.1 + q.2) := by
    rw [← BitVec.toInt_inj, tr_exact, Int.pow_zero, Int.ediv_one]
  unfold dreluNegone dreluNegoneRef
  rw [alg3_correct (k:=k) (h:=0) _ _ hr]
  have hh (x : Int) : (-2^(0:Nat) ≤ x ∧ x < 0) ↔ x = -1 := by simp; omega
  simp only [cate2, hh]

/-- A deterministic decomposition internal to the circuit. No intermediate
TR share is exported. The flag equations hold for every decomposition. -/
def reducedShares (k h : Nat) (q : Shares k h) : SmallPair k :=
  let r := q.1.setWidth (k+1)
  (r, tr k h (q.1+q.2) - r)

theorem reduced_sum (q : Shares k h) :
    (reducedShares k h q).1 + (reducedShares k h q).2 = tr k h (q.1+q.2) := by
  simp only [reducedShares]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

def test2 (k h : Nat) : WordFn (k+h+1) 2 := fun q =>
  packFlags (inCate2 (reducedShares k h q))

def test2Ref (k h : Nat) : WordFn (k+h+1) 2 := fun q =>
  packFlags (cate2 h (q.1+q.2).toInt)

theorem alg3 (k h : Nat) : Secure (test2 k h) (test2Ref k h) :=
  certify fun q => congrArg packFlags (alg3_correct _ _ (reduced_sum (k:=k) (h:=h) q))

def test3 (k h : Nat) : WordFn (k+h+1) 3 := fun q =>
  packTriple (inCate3 (reducedShares k h q))

def test3Ref (k h : Nat) : WordFn (k+h+1) 3 := fun q =>
  packTriple (cate3 h (q.1+q.2).toInt)

theorem alg4 (k h : Nat) : Secure (test3 k h) (test3Ref k h) :=
  certify fun q => congrArg packTriple (alg4_correct _ _ (reduced_sum (k:=k) (h:=h) q))

variable {g : Grid} {c : Config} (a : Affine.Params g c) (b : Bool)

def nonlinear : WordFn g.bits g.bits := fun q =>
  Affine.result (Combined.fixed a b) q b

def nonlinearRef : WordFn g.bits g.bits := fun q =>
  Combined.core a b (q.1 + q.2)

theorem alg5 : Secure (nonlinear a b) (nonlinearRef a b) :=
  certify (Combined.eval5 a b)

/-- Each party supplies its own input and both flank shares as x ‖ left ‖ right. -/
def pack6 (v : Local6 n) : BitVec (n+(n+n)) := v.x ++ (v.left ++ v.right)

def unpack6 (w : BitVec (n+(n+n))) : Local6 n :=
  let t := w.extractLsb' 0 (n+n)
  ⟨w.extractLsb' (n+n) n, t.extractLsb' n n, t.extractLsb' 0 n⟩

theorem unpack_pack6 (v : Local6 n) : unpack6 (pack6 v) = v := by
  simp only [unpack6, pack6, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

/-- Algorithm 6 uses the corrected left base from Equation (4). -/
def category2 : WordFn (g.bits+(g.bits+g.bits)) g.bits := fun q =>
  let x := unpack6 (n:=g.bits) q.1
  let y := unpack6 (n:=g.bits) q.2
  let flags := cate2 g.h (x.x + y.x).toInt
  let z := nonlinear a b (x.x,y.x)
  BitVec.ofInt _ (select6 (x.left + y.left).toInt z.toInt (x.right + y.right).toInt
    flags.1 flags.2)

def category2Ref : WordFn (g.bits+(g.bits+g.bits)) g.bits := fun q =>
  target6 g.h (Combined.core a b) (unpack6 q.1,unpack6 q.2)

theorem alg6 : Secure (category2 a b) (category2Ref a b) := by
  apply certify
  intro q
  simp only [category2, category2Ref, nonlinear, Combined.eval5, join, alg6_word]

/-- Each party supplies its own word and the nonnegative-side outer share. -/
def pack7 (v : Local7 n) : BitVec (n+n) := v.x ++ v.outer

def unpack7 (w : BitVec (n+n)) : Local7 n :=
  ⟨w.extractLsb' n n, w.extractLsb' 0 n⟩

theorem unpack_pack7 (v : Local7 n) : unpack7 (pack7 v) = v := by
  simp only [unpack7, pack7, BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

/-- Folding and parity restoration are internal to one circuit. The argument
to the nonlinear function is converted back to the original word width. -/
def category3 (odd fold : Bool) : WordFn (g.bits+g.bits) g.bits := fun q =>
  let x := unpack7 (n:=g.bits) q.1
  let y := unpack7 (n:=g.bits) q.2
  let evalCore := fun u : Int => (nonlinear a b (BitVec.ofInt g.bits u,0)).toInt
  BitVec.ofInt _ (evaluate7 odd fold g.h evalCore (x.x + y.x).toInt (x.outer + y.outer).toInt)

def category3Ref (odd fold : Bool) : WordFn (g.bits+g.bits) g.bits := fun q =>
  target7 g.h odd fold (Combined.core a b) (unpack7 q.1,unpack7 q.2)

theorem alg7 (odd fold : Bool) :
    Secure (category3 a b odd fold) (category3Ref a b odd fold) := by
  apply certify
  intro q
  have add_zero_word (w : W g.bits) : w + 0 = w := BitVec.add_zero w
  simp only [category3, category3Ref, nonlinear, Combined.eval5, join, add_zero_word, alg7_word]

/-- A deterministic reconstructed result inherits every tape-wise error
bound of an independently verified implementation of the same target. -/
private theorem transfer {T : Type} {d : PortUC.Draw (Words n × T)}
    {v : W n} {y : Int} {e : Nat}
    (correct : d.All fun t => join t.1 = v)
    (bound : d.All fun t => ((join t.1).toInt - y).natAbs ≤ e) :
    (v.toInt - y).natAbs ≤ e := by
  induction d with
  | pure t =>
    simp only [PortUC.Draw.All] at correct bound
    rw [← correct]
    exact bound
  | coin _ _ ih _ => exact ih correct.1 bound.1

open Combined
variable {target : Int → Int} {ε : Nat} {ps : List Config}
  (choice : choose g target ε ps = some c)

/-- Algorithm 6 on packed inputs. Both output-mask contributions are arbitrary.
The signed range hypothesis protects the whole approximation interval. -/
theorem fitted6_error (grid : g.negative = true) (q : Pair (Local6 g.bits))
    (el er : Nat)
    (lo : arg6 q < -2^g.h → ((q.1.left + q.2.left).toInt - target (arg6 q)).natAbs ≤ el)
    (hi : 0 ≤ arg6 q → ((q.1.right + q.2.right).toInt - target (arg6 q)).natAbs ≤ er)
    (fit : Fits g (target (arg6 q)) (max (ε+1) (max el er))) (r s : W g.bits) :
    let v := unpack (masked (category2 (fitted b choice) b)
      (submit (pack6 q.1, pack6 q.2) r s))
    ((v.1 + v.2).toInt - target (arg6 q)).natAbs ≤ max (ε+1) (max el er) := by
  simp only [Study.Upstream.GMW.reconstruct, (alg6 (fitted b choice) b).correct,
    category2Ref, unpack_pack6]
  exact transfer ((accepted6 (fitted b choice) b).correct false q)
    (Combined.fitted6_error b choice grid false q el er lo hi fit)

/-- Algorithm 7 with adjusted fold. The one-unit input displacement is
charged separately through the bound on adjacent reference values. -/
theorem fitted7_error (grid : g.negative = false) (odd : Bool) (q : Pair (Local7 g.bits))
    (tail jump : Nat)
    (parity : target (arg7 q) = signedOutput odd (arg7 q) (target (foldInput false (arg7 q))))
    (adjacent : -2^g.h ≤ arg7 q → arg7 q < 0 →
      (target (-(arg7 q)-1) - target (-(arg7 q))).natAbs ≤ jump)
    (outside : ¬(-2^g.h ≤ arg7 q ∧ arg7 q < 2^g.h) →
      ((q.1.outer + q.2.outer).toInt - target (foldInput false (arg7 q))).natAbs ≤ tail)
    (fit : Fits g (target (arg7 q)) (max tail (ε+1+jump))) (r s : W g.bits) :
    let v := unpack (masked (category3 (fitted b choice) b odd true)
      (submit (pack7 q.1, pack7 q.2) r s))
    ((v.1 + v.2).toInt - target (arg7 q)).natAbs ≤ max tail (ε+1+jump) := by
  simp only [Study.Upstream.GMW.reconstruct, (alg7 (fitted b choice) b odd true).correct,
    category3Ref, unpack_pack7]
  exact transfer ((accepted7 (fitted b choice) b odd true).correct false q)
    (Combined.fitted7_error b choice grid odd false q tail jump parity adjacent outside fit)

end Study.SEAF.Circuit
