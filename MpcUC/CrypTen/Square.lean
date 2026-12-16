import MpcUC.CrypTen.Beaver

/-!
# CrypTen, passive two-party square

CrypTen, NeurIPS 2021, supplementary material §A.1.1, “Square”.
The ideal dealer draws independent uniform words a, a₀ and b₀ once
per request. Parties receive additive shares of a and b = a². They
open only ε = x − a. Each adds 2εaᵢ to bᵢ, and party zero adds ε².

As for the Beaver product, start discloses only the selected input.
Finish releases the local preprocessing, both masked contributions,
their sum and the local output atomically. This is a raw ring operation
modulo 2^w, before any fixed-point rescaling.
-/
set_option autoImplicit false
namespace CrypTen.Square
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open CrypTen.Beaver (Pair fresh pairs)

variable {w : Nat}

def target (q : Pair w) : BitVec w := (q.1 + q.2) * (q.1 + q.2)

def post (q o : Pair w) : Prop := o.1 + o.2 = target q

def sample (q : Pair w) : Draw (Pair w) :=
  (uniform w).bind fun r => .pure (fresh (target q) r)

def contract (w : Nat) : Contract (BitVec w) (Pair w) (BitVec w) where
  inputs := Inputs.pair _
  sample := sample
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, fresh, post]
    generalize uniform w = d
    induction d with
    | pure r => exact (BitVec.add_comm r _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

/-- k = (a, a₀), with b₀ supplied by a third independent draw. -/
def masks (k : Pair w) : Pair w := fresh k.1 k.2

def squares (k : Pair w) (b₀ : BitVec w) : Pair w :=
  fresh (k.1 * k.1) b₀

theorem pair_correct (k : Pair w) (b₀ : BitVec w) :
    (squares k b₀).1 + (squares k b₀).2 = target (masks k) := by
  simp only [squares, masks, fresh, target]
  grind

def opened (q k : Pair w) : BitVec w :=
  (q.1 - (masks k).1) + (q.2 - (masks k).2)

theorem opened_eq (q k : Pair w) :
    opened q k = (q.1 + q.2) - k.1 := by
  simp only [opened, masks, fresh]
  grind

def correction (p : Bool) (a e : BitVec w) : BitVec w :=
  (e + e) * a + (if p then 0 else e * e)

def outputs (q k : Pair w) (b₀ : BitVec w) : Pair w :=
  let e := opened q k
  ((squares k b₀).1 + correction false (masks k).1 e,
   (squares k b₀).2 + correction true (masks k).2 e)

theorem reconstruct (q k : Pair w) (b₀ : BitVec w) :
    (outputs q k b₀).1 + (outputs q k b₀).2 = target q := by
  simp only [outputs, squares, masks, fresh, correction, ↓reduceIte,
    Bool.false_eq_true, opened_eq, target]
  grind

structure Late (w : Nat) where
  a : BitVec w
  b : BitVec w
  sent : BitVec w
  received : BitVec w
  revealed : BitVec w
  output : BitVec w
  deriving DecidableEq, Repr

def record (x a b e o : BitVec w) : Late w :=
  ⟨a, b, x - a, e - (x - a), e, o⟩

def view (p : Bool) (q k : Pair w) (b₀ : BitVec w) : Late w :=
  record (Contract.own p q) (Contract.own p (masks k)) (Contract.own p (squares k b₀))
    (opened q k) (Contract.own p (outputs q k b₀))

theorem received_eq (p : Bool) (q k : Pair w) (b₀ : BitVec w) :
    (view p q k b₀).received = Contract.own (!p) q - Contract.own (!p) (masks k) := by
  cases p <;> simp [view, record, Contract.own, opened] <;> grind

def real (w : Nat) (p : Bool) : Port (Pair w) (Pair w) (BitVec w) (Late w) :=
  fun q => (pairs w).bind fun k => (uniform w).bind fun b₀ =>
    .pure (outputs q k b₀, Contract.own p q, view p q k b₀)

theorem correct (w : Nat) (p : Bool) : Correct (real w p) post := by
  intro q
  simp only [real, Draw.all_bind, Draw.All]
  generalize pairs w = d
  induction d with
  | coin _ _ l r => exact ⟨l,r⟩
  | pure k =>
    simp only [Draw.All]
    generalize uniform w = t
    induction t with
    | pure b₀ => exact reconstruct q k b₀
    | coin _ _ l r => exact ⟨l,r⟩

/-- The simulator's pair is (ε, aᵢ). At finish it recovers bᵢ from
the local output, and the other masked contribution from ε. -/
def simulate (p : Bool) (x : BitVec w) (k : Pair w) (o : BitVec w) : Late w :=
  record x k.2 (o - correction p k.2 k.1) k.1 o

def plan (w : Nat) (p : Bool) (x : BitVec w) :
    Draw (BitVec w × (BitVec w → Late w)) :=
  (pairs w).bind fun k => .pure (x, simulate p x k)

def reindex (p : Bool) (q k : Pair w) : Pair w :=
  (opened q k, Contract.own p (masks k))

theorem reindex_uniform (p : Bool) (q : Pair w) (f : Pair w → Rat) :
    (pairs w).expect (fun k => f (reindex p q k)) = (pairs w).expect f := by
  simp only [pairs, reindex, opened_eq, masks, Draw.expect_bind, Draw.expect]
  rw [← uniform_sub (q.1 + q.2) (fun e => (uniform w).expect fun a => f (e,a))]
  apply Draw.congr
  intro a
  cases p
  · rfl
  · exact uniform_sub a (fun u => f (q.1 + q.2 - a,u))

theorem view_eq (p : Bool) (q k : Pair w) (b₀ : BitVec w) :
    view p q k b₀ = simulate p (Contract.own p q) (reindex p q k)
      (Contract.own p (outputs q k b₀)) := by
  cases p <;> simp [view, simulate, reindex, Contract.own, outputs, BitVec.add_sub_cancel]

/-- The free choice of b₀ makes the output pair a fresh sharing even
when ε and the local share of a have been fixed. -/
theorem masked_output (q k : Pair w) (f : Pair w → Rat) :
    (uniform w).expect (fun b₀ => f (outputs q k b₀)) = (sample q).expect f := by
  simp only [sample, Draw.expect_bind, Draw.expect]
  rw [← uniform_add (correction false (masks k).1 (opened q k))
    (fun m => f (fresh (target q) m))]
  apply Draw.congr
  intro b₀
  apply congrArg f
  refine Prod.ext rfl ?_
  change _ = target q - (outputs q k b₀).1
  rw [← reconstruct q k b₀, BitVec.add_comm, BitVec.add_sub_cancel]

theorem joint (w : Nat) : (contract w).Matches (real w) (plan w) := by
  intro p q f
  let score (k o : Pair w) :=
    f (o, Contract.own p q, simulate p (Contract.own p q) k (Contract.own p o))
  simp only [real, contract, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ ((pairs w).exchange (sample q) score)
  rw [← reindex_uniform p q (fun k => (sample q).expect (score k))]
  apply Draw.congr
  intro k
  rw [← masked_output q k (score (reindex p q k))]
  apply Draw.congr
  intro b₀
  rw [view_eq]

theorem certified (w : Nat) : Certified (contract w).spec (real w) :=
  (contract w).certify (joint w)

def operator (w : Nat) : Operator := (contract w).operator (certified w)

theorem secure (w : Nat) : Realizes (operator w).protocol (operator w).ideal :=
  (operator w).realization

theorem honest (w κ : Nat) (p : Bool) (q : Pair w) :
    (∃ o, Returns (contract w).inputs (real w) κ p q o) ∧
    (∀ o, Returns (contract w).inputs (real w) κ p q o → post q o) :=
  (contract w).honest (correct w) κ p q

end CrypTen.Square
