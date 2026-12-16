import MpcUC.Authoring

/-!
# CrypTen, Supplement A.1.3, Algorithm 2

A single XOR-shared bit is converted into additive shares modulo 2^w.
The dealer samples one fair bit, shared in both domains with independent
fresh pads. The opening is an ideal two-party XOR broadcast. This atomic
operator discloses the local input at start and its full record at finish.
-/
set_option autoImplicit false
namespace CrypTen.B2A
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

abbrev Bits := Bool × Bool
abbrev Pair (w : Nat) := BitVec w × BitVec w
variable {w : Nat}

def bit (w : Nat) (b : Bool) : BitVec w := if b then 1 else 0
def fair : Draw Bool := .coin (.pure false) (.pure true)
def pads : Draw Bits := fair.bind fun r => fair.bind fun u => .pure (r,u)
def split (x m : BitVec w) : Pair w := (m,x-m)

def sample (w : Nat) (q : Bits) : Draw (Pair w) :=
  (uniform w).bind fun m => .pure (split (bit w (q.1 ^^ q.2)) m)

def post (q : Bits) (v : Pair w) : Prop := v.1 + v.2 = bit w (q.1 ^^ q.2)

def contract (w : Nat) : Contract Bool Bits (BitVec w) where
  inputs := Inputs.pair Bool
  sample := sample w
  post := post
  sound := by
    intro q
    simp only [sample, Draw.all_bind, Draw.All, split, post]
    generalize uniform w = d
    induction d with
    | pure m => exact (BitVec.add_comm m _).trans (BitVec.sub_add_cancel _ _)
    | coin _ _ l r => exact ⟨l,r⟩

/-- k.1 is the hidden bit r. k.2 is its first XOR share. -/
def binary (k : Bits) : Bits := (k.2, k.1 ^^ k.2)
def arithmetic (k : Bits) (a : BitVec w) := split (bit w k.1) a

def opened (q k : Bits) : Bool :=
  (q.1 ^^ (binary k).1) ^^ (q.2 ^^ (binary k).2)

theorem opened_eq (q k : Bits) : opened q k = ((q.1 ^^ q.2) ^^ k.1) := by
  simp [opened, binary, Bool.xor_left_comm, Bool.xor_comm]

/-- Local arithmetic XOR with the public opening. Only rank zero adds z. -/
def update (p z : Bool) (a : BitVec w) : BitVec w :=
  if z then (if p then -a else 1-a) else a

theorem formula (p z : Bool) (a : BitVec w) :
    update p z a = a + (if p then 0 else bit w z) - 2 * a * bit w z := by
  cases p <;> cases z <;> simp [bit, update] <;> grind

theorem undo (p z : Bool) (a : BitVec w) : update p z (update p z a) = a := by
  cases p <;> cases z <;> simp [update]
  grind

def outputs (q k : Bits) (a : BitVec w) : Pair w :=
  let z := opened q k
  (update false z (arithmetic k a).1, update true z (arithmetic k a).2)

theorem reconstruct (q k : Bits) (a : BitVec w) : post q (outputs q k a) := by
  simp only [post, outputs, arithmetic, split, opened_eq]
  cases h : q.1 ^^ q.2 <;> cases hr : k.1 <;> simp [update, bit] <;> grind

structure Late (w : Nat) where
  arithmeticPad : BitVec w
  binaryPad : Bool
  sent : Bool
  received : Bool
  openedBit : Bool
  output : BitVec w

def record (x u z : Bool) (a y : BitVec w) : Late w :=
  ⟨a, u, x ^^ u, (x ^^ u) ^^ z, z, y⟩

theorem peer (p : Bool) (q k : Bits) :
    ((Contract.own p q ^^ Contract.own p (binary k)) ^^ opened q k) =
      (Contract.own (!p) q ^^ Contract.own (!p) (binary k)) := by
  cases p <;> simp [Contract.own, opened, Bool.xor_left_comm, Bool.xor_comm]

def view (p : Bool) (q k : Bits) (a : BitVec w) : Late w :=
  record (Contract.own p q) (Contract.own p (binary k)) (opened q k)
    (Contract.own p (arithmetic k a)) (Contract.own p (outputs q k a))

def real (w : Nat) (p : Bool) : Port Bits (Pair w) Bool (Late w) := fun q =>
  pads.bind fun k => (uniform w).bind fun a =>
    .pure (outputs q k a, Contract.own p q, view p q k a)

/-- A simulated opening and local XOR pad are independent fair bits.
The output uniquely determines the corresponding arithmetic pad. -/
def simulate (p x : Bool) (k : Bits) (y : BitVec w) : Late w :=
  record x k.2 k.1 (update p k.1 y) y

def plan (w : Nat) (p x : Bool) : Draw (Bool × (BitVec w → Late w)) :=
  pads.bind fun k => .pure (x, simulate p x k)

def reindex (p : Bool) (q k : Bits) := (opened q k, Contract.own p (binary k))

theorem view_eq (p : Bool) (q k : Bits) (a : BitVec w) :
    view p q k a = simulate p (Contract.own p q) (reindex p q k)
      (Contract.own p (outputs q k a)) := by
  cases p <;> simp only [view, simulate, reindex, Contract.own, outputs,
    Bool.false_eq_true, ↓reduceIte, undo]

theorem reindex_uniform (p : Bool) (q : Bits) (f : Bits → Rat) :
    pads.expect (fun k => f (reindex p q k)) = pads.expect f := by
  rcases q with ⟨x,y⟩
  cases p <;> cases x <;> cases y <;>
    simp [pads, fair, Draw.expect, reindex, opened, binary, Contract.own] <;> grind

theorem update_uniform (z : Bool) (f : BitVec w → Rat) :
    (uniform w).expect (fun a => f (update false z a)) = (uniform w).expect f := by
  cases z
  · rfl
  · exact uniform_sub 1 f

theorem joint (w : Nat) : (contract w).Matches (real w) (plan w) := by
  intro p q f
  let score (k : Bits) (m : BitVec w) :=
    let o := split (bit w (q.1 ^^ q.2)) m
    f (o, Contract.own p q, simulate p (Contract.own p q) k (Contract.own p o))
  simp only [real, contract, sample, plan, Draw.expect_bind, Draw.expect]
  refine Eq.trans ?_ ((reindex_uniform p q (fun k => (uniform w).expect (score k))).trans
    (pads.exchange (uniform w) score))
  apply Draw.congr
  intro k
  rw [← update_uniform (opened q k) (score (reindex p q k))]
  apply Draw.congr
  intro a
  have e : split (bit w (q.1 ^^ q.2)) (outputs q k a).1 = outputs q k a := by
    refine Prod.ext rfl ?_
    change bit w (q.1 ^^ q.2) - (outputs q k a).1 = (outputs q k a).2
    have h := reconstruct q k a
    unfold post at h
    rw [← h, BitVec.add_comm, BitVec.add_sub_cancel]
  rw [view_eq]
  exact (congrArg (fun o => f (o, Contract.own p q, simulate p (Contract.own p q)
    (reindex p q k) (Contract.own p o))) e).symm

theorem certified (w : Nat) : Certified (contract w).spec (real w) :=
  (contract w).certify (joint w)

def operator (w : Nat) : Operator := (contract w).operator (certified w)

theorem secure (w : Nat) : Realizes (operator w).protocol (operator w).ideal :=
  (operator w).realization

theorem honest (w κ : Nat) (p : Bool) (q : Bits) :
    (∃ o, Returns (contract w).inputs (real w) κ p q o) ∧
    (∀ o, Returns (contract w).inputs (real w) κ p q o → post q o) :=
  (contract w).honest (certified w).correct κ p q

end CrypTen.B2A
