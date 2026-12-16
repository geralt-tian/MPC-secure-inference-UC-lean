import MpcUC.CrypTen.Beaver

/-!
# CrypTen binary sharing

Supplement §A.1.2. XOR and logical shifts act locally on the shares. For
AND we use XOR-shared Beaver triples. The width-one gate is identified with
the arithmetic protocol over ℤ/2ℤ, including the observer's full view.
Each packed word uses independent bits and one fresh triple per operation.
-/
set_option autoImplicit false
namespace CrypTen.Binary
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Beaver (Pair Request Coins Late pairs coins)

variable {w : Nat}

def xor (q : Request w) : Pair w := (q.1.1 ^^^ q.1.2, q.2.1 ^^^ q.2.2)

theorem xor_correct (q : Request w) :
    (xor q).1 ^^^ (xor q).2 = (q.1.1 ^^^ q.2.1) ^^^ (q.1.2 ^^^ q.2.2) := by
  unfold xor
  dsimp only
  ac_rfl

def shift (o : Pair w) (n : Nat) : Pair w := (o.1 >>> n, o.2 >>> n)

theorem shift_correct (o : Pair w) (n : Nat) :
    (shift o n).1 ^^^ (shift o n).2 = (o.1 ^^^ o.2) >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [shift, hi]

def target (q : Request w) : BitVec w := (q.1.1 ^^^ q.2.1) &&& (q.1.2 ^^^ q.2.2)

def fresh (v r : BitVec w) : Pair w := (r,v ^^^ r)

def post (q : Request w) (o : Pair w) := o.1 ^^^ o.2 = target q

private theorem xor_cancel (x y : BitVec w) : x ^^^ (y ^^^ x) = y := by
  rw [BitVec.xor_comm y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

def sample (q : Request w) : Draw (Pair w) :=
  (uniform w).bind fun r => .pure (fresh (target q) r)

def contract (w : Nat) : Contract (Pair w) (Request w) (BitVec w) where
  inputs := Inputs.pair (Pair w)
  sample := sample
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, fresh, post]
    generalize uniform w = d
    induction d with
    | pure r => exact xor_cancel _ _
    | coin _ _ l r => exact ⟨l,r⟩

def mix (a b : Pair w) : Pair w := (a.1 ^^^ b.1, a.2 ^^^ b.2)

def masks (k : Coins w) : Request w := (k.2, mix k.1 k.2)

def products (k : Coins w) (c : BitVec w) : Pair w := fresh (k.1.1 &&& k.1.2) c

theorem triple (k : Coins w) (c : BitVec w) :
    (products k c).1 ^^^ (products k c).2 = target (masks k) := by
  simp only [products, fresh, masks, target, mix, xor_cancel]

def opened (q : Request w) (k : Coins w) : Pair w :=
  mix (mix q.1 (masks k).1) (mix q.2 (masks k).2)

theorem opened_eq (q : Request w) (k : Coins w) :
    opened q k = mix (mix q.1 q.2) k.1 := by
  simp only [opened, masks, mix, Prod.mk.injEq]
  constructor <;> ext i hi <;> simp only [BitVec.getElem_xor] <;> grind

def correction (p : Bool) (u d : Pair w) : BitVec w :=
  (d.1 &&& u.2) ^^^ (u.1 &&& d.2) ^^^ (if p then 0 else d.1 &&& d.2)

def outputs (q : Request w) (k : Coins w) (c : BitVec w) : Pair w :=
  let d := opened q k
  ((products k c).1 ^^^ correction false (masks k).1 d,
   (products k c).2 ^^^ correction true (masks k).2 d)

theorem reconstruct (q : Request w) (k : Coins w) (c : BitVec w) :
    (outputs q k c).1 ^^^ (outputs q k c).2 = target q := by
  simp only [outputs, products, fresh, correction, ↓reduceIte, Bool.false_eq_true,
    opened_eq, masks, mix, target]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and,
    show (0 : BitVec w).getLsbD i = false from BitVec.getLsbD_zero]
  grind

def record (i u : Pair w) (c : BitVec w) (d : Pair w) (o : BitVec w) : Late w :=
  let sent := mix i u
  ⟨u,c,sent,mix d sent,d,o⟩

def view (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) : Late w :=
  record (Contract.own p q) (Contract.own p (masks k)) (Contract.own p (products k c))
    (opened q k) (Contract.own p (outputs q k c))

def real (w : Nat) (p : Bool) : Port (Request w) (Pair w) (Pair w) (Late w) := fun q =>
  (coins w).bind fun k => (uniform w).bind fun c =>
    .pure (outputs q k c, Contract.own p q, view p q k c)

theorem bit_add (x y : BitVec 1) : x + y = x ^^^ y := by decide +revert +kernel
theorem bit_sub (x y : BitVec 1) : x - y = x ^^^ y := by decide +revert +kernel
theorem bit_mul (x y : BitVec 1) : x * y = x &&& y := by decide +revert +kernel

theorem bit_real_eq : real 1 = Beaver.real 1 := by
  funext p q
  simp only [real, Beaver.real, view, Beaver.view, record, Beaver.record, outputs,
    Beaver.outputs, opened, Beaver.opened, products, Beaver.products, fresh, Beaver.fresh,
    correction, Beaver.correction, masks, Beaver.masks, mix, Beaver.add, Beaver.sub,
    bit_add, bit_sub, bit_mul]

theorem bit_contract_eq : contract 1 = Beaver.contract 1 := by
  have hs : @sample 1 = @Beaver.sample 1 := by
    funext q
    simp only [sample, Beaver.sample, fresh, Beaver.fresh, target, Beaver.target,
      bit_add, bit_sub, bit_mul]
  have hp : @post 1 = @Beaver.post 1 := by
    funext q o
    simp only [post, Beaver.post, target, Beaver.target, bit_add, bit_mul]
  unfold contract Beaver.contract
  simp only [hs,hp]

theorem bit_certified : Certified (contract 1).spec (real 1) := by
  rw [bit_contract_eq, bit_real_eq]
  exact Beaver.certified 1

theorem bit_secure :
    Realizes (server pair (real 1)).protocol
      (server pair (contract 1).spec.ideal).functionality := by
  rw [bit_contract_eq, bit_real_eq]
  exact Beaver.secure 1

/-! ## Security of packed AND, including correlations among the bits -/

private theorem xor_cancel_right (x y : BitVec w) : x ^^^ y ^^^ y = x := by
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem received_eq (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) :
    (view p q k c).received = mix (Contract.own (!p) q) (Contract.own (!p) (masks k)) := by
  cases p <;> simp [view, record, Contract.own, opened, mix] <;>
    constructor <;> ext i hi <;> simp only [BitVec.getElem_xor] <;> grind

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

/-- For a whole word, the simulator samples d = (ε,δ) and its local u = (aᵢ,bᵢ) independently.
The output then determines the only consistent cᵢ and the peer messages. -/
def simulate (p : Bool) (i : Pair w) (k : Coins w) (o : BitVec w) : Late w :=
  record i k.2 (o ^^^ correction p k.2 k.1) k.1 o

def plan (w : Nat) (p : Bool) (i : Pair w) : Draw (Pair w × (BitVec w → Late w)) :=
  (coins w).bind fun k => .pure (i, simulate p i k)

def reindex (p : Bool) (q : Request w) (k : Coins w) : Coins w :=
  (opened q k, Contract.own p (masks k))

theorem view_eq (p : Bool) (q : Request w) (k : Coins w) (c : BitVec w) :
    view p q k c = simulate p (Contract.own p q) (reindex p q k)
      (Contract.own p (outputs q k c)) := by
  cases p <;> simp [view, simulate, reindex, Contract.own, outputs, xor_cancel_right]

theorem uniform_xor (x : BitVec w) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (x ^^^ r)) = (uniform w).expect f :=
  uniform_perm (fun r => x ^^^ r) (fun r => r ^^^ x)
    (fun r => by rw [BitVec.xor_comm x, xor_cancel_right]) (xor_cancel x) f

private theorem pairs_mix (x : Pair w) (f : Pair w → Rat) :
    (pairs w).expect (fun r => f (mix x r)) = (pairs w).expect f := by
  simp only [pairs, mix, Draw.expect_bind, Draw.expect]
  rw [← uniform_xor x.1 (fun a => (uniform w).expect fun b => f (a,b))]
  apply Draw.congr
  exact fun r => uniform_xor x.2 (fun b => f (x.1 ^^^ r,b))

theorem reindex_uniform (p : Bool) (q : Request w) (f : Coins w → Rat) :
    (coins w).expect (fun k => f (reindex p q k)) = (coins w).expect f := by
  simp only [coins, Draw.expect_bind, Draw.expect, reindex, opened_eq, masks]
  rw [← pairs_mix (mix q.1 q.2) (fun d => (pairs w).expect fun u => f (d,u))]
  apply Draw.congr
  intro ab
  cases p
  · rfl
  · exact pairs_mix ab (fun u => f (mix (mix q.1 q.2) ab,u))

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
  let bump := correction false (masks k).1 (opened q k)
  have shift_eq := uniform_perm (fun c => c ^^^ bump) (fun c => c ^^^ bump)
    (fun c => xor_cancel_right c bump) (fun c => xor_cancel_right c bump)
    (score (reindex p q k))
  rw [← shift_eq]
  apply Draw.congr
  intro c
  have e : fresh (target q) ((outputs q k c).1) = outputs q k c := by
    refine Prod.ext rfl ?_
    change target q ^^^ (outputs q k c).1 = (outputs q k c).2
    rw [← reconstruct q k c, BitVec.xor_comm (outputs q k c).1 (outputs q k c).2, xor_cancel_right]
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

end CrypTen.Binary
