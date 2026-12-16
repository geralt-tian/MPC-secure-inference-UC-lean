import MpcUC.Authoring
import Mathlib.Data.BitVec
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# CrypTen bilinear gates, dot products and matrix multiplication

Supplement §A.1.1 applies the Beaver identity to maps additive in each
argument. A whole m × n by n × k multiplication uses a *single* triple of
matrices. Its revealed matrices, local triple share and output matrix are
simulated jointly, retaining the shared rows and columns across output cells.

We work in the raw ring before any fixed-point rescaling. The fresh dealer and
the one batched opening have the same atomic delivery assumption as the scalar
gate. Dimensions are public. No communication cost or scheduling theorem for
individual entries is assumed.
-/
set_option autoImplicit false
namespace CrypTen.Bilinear
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

/-- A finite sampler invariant under all additive complements. Delay the
coin tree so deterministic evaluation on a given triple never enumerates
the distribution of every possible triple. -/
structure Mask (A : Type) [AddCommGroup A] where
  generate : Unit → Draw A
  reflect : ∀ x (f : A → Rat),
    (generate ()).expect (fun r => f (x-r)) = (generate ()).expect f

namespace Mask
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

abbrev draw (a : Mask A) : Draw A := a.generate ()

theorem translate (a : Mask A) (x : A) (f : A → Rat) :
    a.draw.expect (fun r => f (r+x)) = a.draw.expect f := by
  have h := (a.reflect 0 (fun r => f (x-r))).trans (a.reflect x f)
  simpa only [zero_sub, sub_neg_eq_add, add_comm x] using h

def prod (a : Mask A) (b : Mask B) : Mask (A × B) where
  generate := fun _ => a.draw.bind fun x => b.draw.bind fun y => .pure (x,y)
  reflect := by
    intro x f
    simp only [Draw.expect_bind, Draw.expect]
    rw [← a.reflect x.1 (fun r => b.draw.expect fun s => f (r,s))]
    apply Draw.congr
    exact fun r => b.reflect x.2 (fun s => f (x.1-r,s))

private def prepend {n : Nat} (a : A) (v : Fin n → A) : Fin (n+1) → A :=
  Fin.cons a v

private theorem sub_prepend {n : Nat} (x : Fin (n+1) → A) (r : A) (y : Fin n → A) :
    x - prepend r y = prepend (x 0 - r) (Fin.tail x - y) := by
  funext i
  cases i using Fin.cases <;> simp [prepend, Fin.tail]

/-- Independent samples for each coordinate, including empty vectors. -/
def vector (a : Mask A) : (n : Nat) → Mask (Fin n → A)
  | 0 => {
      generate := fun _ => .pure (fun i => Fin.elim0 i)
      reflect := by
        intro x f
        apply congrArg f
        funext i
        exact Fin.elim0 i }
  | n+1 =>
    let b := vector a n
    { generate := fun _ => a.draw.bind fun r => b.draw.bind fun y => .pure (prepend r y)
      reflect := by
        intro x f
        simp only [Draw.expect_bind, Draw.expect, sub_prepend]
        rw [← a.reflect (x 0) (fun r => b.draw.expect fun y => f (prepend r y))]
        apply Draw.congr
        exact fun r => b.reflect (Fin.tail x) (fun y => f (prepend (x 0-r) y)) }

def matrix (a : Mask A) (m n : Nat) : Mask (Matrix (Fin m) (Fin n) A) :=
  let rows := (a.vector n).vector m
  { generate := fun _ => rows.draw.bind fun r => .pure (Matrix.of r)
    reflect := by
      intro x f
      simp only [Draw.expect_bind, Draw.expect]
      exact rows.reflect (Matrix.of.symm x) (fun y => f (Matrix.of y)) }

def word (w : Nat) : Mask (BitVec w) := ⟨fun _ => uniform w, uniform_sub⟩

end Mask

/-- The two arguments and the output can have unrelated dimensions. -/
structure Map (A B C : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] where
  op : A → B → C
  left_add : ∀ x y z, op (x+y) z = op x z + op y z
  right_add : ∀ x y z, op x (y+z) = op x y + op x z
  leftMask : Mask A
  rightMask : Mask B
  outMask : Mask C

abbrev Request (A B : Type) := (A × B) × (A × B)
abbrev Coins (A B : Type) := (A × B) × (A × B)

structure Late (A B C : Type) where
  ab : A × B
  c : C
  sent : A × B
  received : A × B
  revealed : A × B
  output : C

namespace Map
variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (g : Map A B C)

def target (q : Request A B) : C := g.op (q.1.1 + q.2.1) (q.1.2 + q.2.2)

def post (q : Request A B) (o : C × C) := o.1 + o.2 = g.target q

def sample (q : Request A B) : Draw (C × C) :=
  g.outMask.draw.bind fun r => .pure (r,g.target q - r)

def contract : Contract (A × B) (Request A B) C where
  inputs := Inputs.pair (A × B)
  sample := g.sample
  post := g.post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, post]
    generalize g.outMask.draw = d
    induction d with
    | pure r => exact add_sub_cancel _ _
    | coin _ _ l r => exact ⟨l,r⟩

def operands : Mask (A × B) := g.leftMask.prod g.rightMask

def coins : Draw (Coins A B) := g.operands.draw.bind fun x =>
  g.operands.draw.bind fun y => .pure (x,y)

def masks (k : Coins A B) : Request A B := (k.2,k.1-k.2)

def products (k : Coins A B) (c : C) : C × C := (c,g.op k.1.1 k.1.2 - c)

theorem triple (k : Coins A B) (c : C) :
    (g.products k c).1 + (g.products k c).2 = g.target (masks k) := by
  simp [target, products, masks]

def opened (q : Request A B) (k : Coins A B) : A × B :=
  (q.1 - (masks k).1) + (q.2 - (masks k).2)

theorem opened_eq (q : Request A B) (k : Coins A B) :
    opened q k = q.1 + q.2 - k.1 := by
  simp only [opened, masks]
  abel

def correction (p : Bool) (u d : A × B) : C :=
  g.op d.1 u.2 + g.op u.1 d.2 + (if p then 0 else g.op d.1 d.2)

def outputs (q : Request A B) (k : Coins A B) (c : C) : C × C :=
  let d := opened q k
  ((g.products k c).1 + g.correction false (masks k).1 d,
   (g.products k c).2 + g.correction true (masks k).2 d)

private theorem combine (d u v : A × B) :
    g.correction false u d + g.correction true v d =
      g.op d.1 (u.2+v.2) + g.op (u.1+v.1) d.2 + g.op d.1 d.2 := by
  simp only [correction, g.left_add, g.right_add, ↓reduceIte, Bool.false_eq_true]
  abel

theorem reconstruct (q : Request A B) (k : Coins A B) (c : C) :
    (g.outputs q k c).1 + (g.outputs q k c).2 = g.target q := by
  let d := opened q k
  have hd : d+k.1 = q.1+q.2 := by rw [show d = _ from opened_eq q k, sub_add_cancel]
  simp only [outputs]
  rw [add_add_add_comm, g.combine, g.triple]
  change _ = g.op (q.1+q.2).1 (q.1+q.2).2
  rw [← hd]
  simp only [masks, target, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    add_sub_cancel, g.left_add, g.right_add, d]
  abel

def record (i u : A × B) (c : C) (d : A × B) (o : C) : Late A B C :=
  ⟨u,c,i-u,d-(i-u),d,o⟩

def view (p : Bool) (q : Request A B) (k : Coins A B) (c : C) : Late A B C :=
  record (Contract.own p q) (Contract.own p (masks k)) (Contract.own p (g.products k c))
    (opened q k) (Contract.own p (g.outputs q k c))

theorem received_eq (p : Bool) (q : Request A B) (k : Coins A B) (c : C) :
    (g.view p q k c).received = Contract.own (!p) q - Contract.own (!p) (masks k) := by
  cases p <;> simp [view, record, Contract.own, opened]

def real (p : Bool) : Port (Request A B) (C × C) (A × B) (Late A B C) := fun q =>
  g.coins.bind fun k => g.outMask.draw.bind fun c =>
    .pure (g.outputs q k c, Contract.own p q, g.view p q k c)

def simulate (p : Bool) (i : A × B) (k : Coins A B) (o : C) : Late A B C :=
  record i k.2 (o - g.correction p k.2 k.1) k.1 o

def plan (p : Bool) (i : A × B) : Draw ((A × B) × (C → Late A B C)) :=
  g.coins.bind fun k => .pure (i, g.simulate p i k)

def reindex (p : Bool) (q : Request A B) (k : Coins A B) : Coins A B :=
  (opened q k, Contract.own p (masks k))

theorem view_eq (p : Bool) (q : Request A B) (k : Coins A B) (c : C) :
    g.view p q k c = g.simulate p (Contract.own p q) (reindex p q k)
      (Contract.own p (g.outputs q k c)) := by
  cases p <;> simp [view, simulate, reindex, Contract.own, outputs]

theorem reindex_uniform (p : Bool) (q : Request A B) (f : Coins A B → Rat) :
    g.coins.expect (fun k => f (reindex p q k)) = g.coins.expect f := by
  simp only [coins, Draw.expect_bind, Draw.expect, reindex, opened_eq, masks]
  rw [← g.operands.reflect (q.1+q.2) (fun d => g.operands.draw.expect fun u => f (d,u))]
  apply Draw.congr
  intro ab
  cases p
  · rfl
  · exact g.operands.reflect ab (fun u => f (q.1+q.2-ab,u))

theorem joint : g.contract.Matches g.real g.plan := by
  intro p q f
  let score (k : Coins A B) (m : C) :=
    let o := (m,g.target q - m)
    f (o, Contract.own p q, g.simulate p (Contract.own p q) k (Contract.own p o))
  simp only [real, contract, sample, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ ((g.reindex_uniform p q (fun k => g.outMask.draw.expect (score k))).trans
    (g.coins.exchange g.outMask.draw score))
  apply Draw.congr
  intro k
  rw [← g.outMask.translate (g.correction false (masks k).1 (opened q k)) (score (reindex p q k))]
  apply Draw.congr
  intro c
  have e : ((g.outputs q k c).1, g.target q - (g.outputs q k c).1) = g.outputs q k c := by
    rw [← g.reconstruct q k c, add_sub_cancel_left]
  rw [g.view_eq]
  exact (congrArg (fun o => f (o, Contract.own p q, g.simulate p (Contract.own p q)
    (reindex p q k) (Contract.own p o))) e).symm

theorem certified : Certified g.contract.spec g.real := g.contract.certify g.joint

def operator : Operator := g.contract.operator g.certified

theorem secure : Realizes g.operator.protocol g.operator.ideal := g.operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Request A B) :
    (∃ o, Returns g.contract.inputs g.real κ p q o) ∧
    (∀ o, Returns g.contract.inputs g.real κ p q o → g.post q o) :=
  g.contract.honest (fun p => g.certified.correct p) κ p q

end Map

abbrev Vec (w n : Nat) := Fin n → BitVec w
abbrev Mat (w m n : Nat) := Matrix (Fin m) (Fin n) (BitVec w)

def dot (w n : Nat) : Map (Vec w n) (Vec w n) (BitVec w) where
  op := dotProduct
  left_add := add_dotProduct
  right_add := dotProduct_add
  leftMask := (Mask.word w).vector n
  rightMask := (Mask.word w).vector n
  outMask := Mask.word w

def matmul (w m n k : Nat) : Map (Mat w m n) (Mat w n k) (Mat w m k) where
  op x y := x * y
  left_add := Matrix.add_mul
  right_add := Matrix.mul_add
  leftMask := (Mask.word w).matrix m n
  rightMask := (Mask.word w).matrix n k
  outMask := (Mask.word w).matrix m k

variable {w m n k : Nat}

theorem dot_correct (q : Request (Vec w n) (Vec w n)) (t : Coins (Vec w n) (Vec w n))
    (c : BitVec w) :
    let o := (dot w n).outputs q t c
    o.1 + o.2 = ∑ j, (q.1.1 j + q.2.1 j) * (q.1.2 j + q.2.2 j) :=
  (dot w n).reconstruct q t c

theorem matmul_correct (q : Request (Mat w m n) (Mat w n k))
    (t : Coins (Mat w m n) (Mat w n k)) (c : Mat w m k) (i : Fin m) (l : Fin k) :
    let o := (matmul w m n k).outputs q t c
    o.1 i l + o.2 i l = ∑ j, (q.1.1 i j + q.2.1 i j) * (q.1.2 j l + q.2.2 j l) := by
  have h := congrArg (fun a => a i l) ((matmul w m n k).reconstruct q t c)
  simpa only [Matrix.add_apply, Map.target, matmul, Matrix.mul_apply] using h

theorem dot_secure (w n : Nat) :
    Realizes (dot w n).operator.protocol (dot w n).operator.ideal := (dot w n).secure

theorem matmul_secure (w m n k : Nat) :
    Realizes (matmul w m n k).operator.protocol (matmul w m n k).operator.ideal :=
  (matmul w m n k).secure

end CrypTen.Bilinear
