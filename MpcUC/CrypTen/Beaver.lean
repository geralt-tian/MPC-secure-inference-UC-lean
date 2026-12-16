import MpcUC.Authoring

/-!
# CrypTen, passive scalar Beaver product

CrypTen, NeurIPS 2021, supplementary material §A.1.1, multiplication.
Two parties hold additive shares of the operands over the ring modulo 2^w.
An ideal dealer generates one fresh Beaver triple per call, using five
independent uniform words. Party zero adds the public cross term once.

The observer sees its input at start and receives its triple share, the
two masked contributions, their opened sums and its output together at
finish. This proves the raw ring product before any fixed-point rescaling.
The batched opening and triple delivery are atomic in this model.
-/
set_option autoImplicit false
namespace CrypTen.Beaver
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Pair (w : Nat) := BitVec w × BitVec w
/-- Each row contains the local shares of x and y, in that order. -/
abbrev Request (w : Nat) := Pair w × Pair w

variable {w : Nat}

def add (a b : Pair w) : Pair w := (a.1 + b.1, a.2 + b.2)
def sub (a b : Pair w) : Pair w := (a.1 - b.1, a.2 - b.2)

def target (q : Request w) : BitVec w := (q.1.1 + q.2.1) * (q.1.2 + q.2.2)

def fresh (v r : BitVec w) : Pair w := (r, v-r)

def sample (q : Request w) : Draw (Pair w) :=
  (uniform w).bind fun r => .pure (fresh (target q) r)

def post (q : Request w) (o : Pair w) : Prop := o.1 + o.2 = target q

def contract (w : Nat) : Contract (Pair w) (Request w) (BitVec w) where
  inputs := Inputs.pair (Pair w)
  sample := sample
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, fresh, post]
    generalize uniform w = d
    induction d with
    | pure r => exact (BitVec.add_comm r _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

/-- The dealer draws (a,b) and (a₀,b₀) independently, then c₀ separately. -/
abbrev Coins (w : Nat) := Pair w × Pair w

def pairs (w : Nat) : Draw (Pair w) :=
  (uniform w).bind fun a => (uniform w).bind fun b => .pure (a,b)

def coins (w : Nat) : Draw (Coins w) :=
  (pairs w).bind fun ab => (pairs w).bind fun u => .pure (ab,u)

def masks (k : Coins w) : Request w := (k.2, sub k.1 k.2)

def products (k : Coins w) (c : BitVec w) : Pair w := fresh (k.1.1 * k.1.2) c

theorem triple (k : Coins w) (c : BitVec w) :
    (products k c).1 + (products k c).2 = target (masks k) := by
  simp only [products, fresh, target, masks, sub]
  grind

/-- Batch-reveal the two masked operands in raw ring units. -/
def opened (q : Request w) (k : Coins w) : Pair w :=
  add (sub q.1 (masks k).1) (sub q.2 (masks k).2)

theorem opened_eq (q : Request w) (k : Coins w) :
    opened q k = sub (add q.1 q.2) k.1 := by
  simp only [opened, masks, add, sub, Prod.mk.injEq]
  grind

/-- u = (aᵢ,bᵢ) and d = (ε,δ). Only rank zero adds εδ. -/
def correction (p : Bool) (u d : Pair w) : BitVec w :=
  d.1 * u.2 + u.1 * d.2 + (if p then 0 else d.1 * d.2)

def outputs (q : Request w) (k : Coins w) (c : BitVec w) : Pair w :=
  let d := opened q k
  ((products k c).1 + correction false (masks k).1 d,
   (products k c).2 + correction true (masks k).2 d)

theorem reconstruct (q : Request w) (k : Coins w) (c : BitVec w) :
    (outputs q k c).1 + (outputs q k c).2 = target q := by
  simp only [outputs, products, fresh, correction, ↓reduceIte, Bool.false_eq_true,
    opened_eq, masks, sub, add, target]
  grind

structure Late (w : Nat) where
  ab : Pair w
  c : BitVec w
  sent : Pair w
  received : Pair w
  revealed : Pair w
  output : BitVec w
  deriving DecidableEq, Repr

def record (i u : Pair w) (c : BitVec w) (d : Pair w) (o : BitVec w) : Late w :=
  let sent := sub i u
  ⟨u,c,sent,sub d sent,d,o⟩

def view (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) : Late w :=
  record (Contract.own p q) (Contract.own p (masks k)) (Contract.own p (products k c))
    (opened q k) (Contract.own p (outputs q k c))

theorem received_eq (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) :
    (view p q k c).received = sub (Contract.own (!p) q) (Contract.own (!p) (masks k)) := by
  cases p <;> simp [view, record, Contract.own, opened, sub, add] <;> grind

def real (w : Nat) (p : Bool) : Port (Request w) (Pair w) (Pair w) (Late w) := fun q =>
  (coins w).bind fun k => (uniform w).bind fun c =>
    .pure (outputs q k c, Contract.own p q, view p q k c)

theorem correct (w : Nat) (p : Bool) : Correct (real w p) post := by
  intro q
  simp only [real, Draw.all_bind, Draw.All]
  generalize coins w = d
  induction d with
  | coin _ _ l r => exact ⟨l,r⟩
  | pure k =>
    simp only [Draw.All]
    generalize uniform w = t
    induction t with
    | pure c => exact reconstruct q k c
    | coin _ _ l r => exact ⟨l,r⟩

/-- The simulator samples d = (ε,δ) and its local u = (aᵢ,bᵢ) independently.
The output then determines the only consistent cᵢ and the peer messages. -/
def simulate (p : Bool) (i : Pair w) (k : Coins w) (o : BitVec w) : Late w :=
  record i k.2 (o - correction p k.2 k.1) k.1 o

def plan (w : Nat) (p : Bool) (i : Pair w) : Draw (Pair w × (BitVec w → Late w)) :=
  (coins w).bind fun k => .pure (i, simulate p i k)

def reindex (p : Bool) (q : Request w) (k : Coins w) : Coins w :=
  (opened q k, Contract.own p (masks k))

theorem view_eq (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) :
    view p q k c = simulate p (Contract.own p q) (reindex p q k)
      (Contract.own p (outputs q k c)) := by
  cases p <;> simp [view, simulate, reindex, Contract.own, outputs, BitVec.add_sub_cancel]

private theorem pairs_sub (x : Pair w) (f : Pair w → Rat) :
    (pairs w).expect (fun r => f (sub x r)) = (pairs w).expect f := by
  simp only [pairs, sub, Draw.expect_bind, Draw.expect]
  rw [← uniform_sub x.1 (fun a => (uniform w).expect fun b => f (a,b))]
  apply Draw.congr
  exact fun r => uniform_sub x.2 (fun b => f (x.1-r,b))

theorem reindex_uniform (p : Bool) (q : Request w) (f : Coins w → Rat) :
    (coins w).expect (fun k => f (reindex p q k)) = (coins w).expect f := by
  simp only [coins, Draw.expect_bind, Draw.expect, reindex, opened_eq, masks]
  rw [← pairs_sub (add q.1 q.2) (fun d => (pairs w).expect fun u => f (d,u))]
  apply Draw.congr
  intro ab
  cases p
  · rfl
  · exact pairs_sub ab (fun u => f (sub (add q.1 q.2) ab,u))

theorem joint (w : Nat) : (contract w).Matches (real w) (plan w) := by
  intro p q f
  let score (k : Coins w) (m : BitVec w) :=
    let o := fresh (target q) m
    f (o, Contract.own p q, simulate p (Contract.own p q) k (Contract.own p o))
  simp only [real, contract, sample, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ ((reindex_uniform p q (fun k => (uniform w).expect (score k))).trans
    ((coins w).exchange (uniform w) score))
  apply Draw.congr
  intro k
  rw [← uniform_add (correction false (masks k).1 (opened q k)) (score (reindex p q k))]
  apply Draw.congr
  intro c
  have e : fresh (target q) ((outputs q k c).1) = outputs q k c := by
    refine Prod.ext rfl ?_
    change target q - (outputs q k c).1 = (outputs q k c).2
    rw [← reconstruct q k c, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [view_eq]
  exact (congrArg (fun o => f (o, Contract.own p q, simulate p (Contract.own p q)
    (reindex p q k) (Contract.own p o))) e).symm

theorem certified (w : Nat) : Certified (contract w).spec (real w) :=
  (contract w).certify (joint w)

def operator (w : Nat) : Operator := (contract w).operator (certified w)

theorem secure (w : Nat) : Realizes (operator w).protocol (operator w).ideal :=
  (operator w).realization

theorem honest (w κ : Nat) (p : Bool) (q : Request w) :
    (∃ o, Returns (contract w).inputs (real w) κ p q o) ∧
    (∀ o, Returns (contract w).inputs (real w) κ p q o → post q o) :=
  (contract w).honest (correct w) κ p q

end CrypTen.Beaver
