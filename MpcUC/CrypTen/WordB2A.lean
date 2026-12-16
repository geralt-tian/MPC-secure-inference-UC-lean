import MpcUC.Weighted
import MpcUC.CrypTen.B2A

/-!
# Binary to arithmetic conversion of a whole word

CrypTen supplement A.1.3. For a w-bit word the bit at position i (LSB
position 0) has weight 2^i. Each position invokes the actual single-bit
Algorithm 2 model with fresh independent preprocessing. We retain the
local transcript of every conversion. The simulator gets no intermediate
share from the ideal functionality.
-/
set_option autoImplicit false
namespace CrypTen.WordB2A
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract (own)
open B2A (Pair bit)

variable {w : Nat}

/-- The two inputs supplied to one invocation are locally computable. -/
def bits (i : Nat) (q : Pair w) := (q.1.getLsbD i,q.2.getLsbD i)

def digit (w i : Nat) : WordGate (BitVec w) w where
  View := Bool × B2A.Late w
  value q := bit w ((q.1 ^^^ q.2).getLsbD i)
  run p q := B2A.real w p (bits i q)
  sim p x := (B2A.plan w p (x.getLsbD i)).bind fun s => .pure (fun y => (s.1,s.2 y))
  law := by
    intro p q f
    have input : (B2A.contract w).inputs.localInput p (bits i q) = (own p q).getLsbD i := by
      cases p <;> rfl
    rw [B2A.joint w p (bits i q), input, BitVec.getLsbD_xor]
    simp only [B2A.contract, B2A.sample, B2A.split, bits, Draw.expect_bind, Draw.expect]

/-- Prefix through inclusive index i, with coefficient one at position zero. -/
def through (w : Nat) : Nat → WordGate (BitVec w) w
  | 0 => digit w 0
  | i+1 => (through w i).weighted (digit w (i+1)) (BitVec.ofNat w (2^(i+1)))

theorem bit_value (x : BitVec w) (i : Nat) :
    bit w (x.getLsbD i) = BitVec.ofNat w (x.toNat / 2^i % 2) := by
  rw [← Nat.toNat_testBit]
  change bit w (x.getLsbD i) = BitVec.ofNat w (x.getLsbD i).toNat
  cases x.getLsbD i <;> rfl

theorem prefix_value (q : Pair w) (i : Nat) :
    (through w i).value q = BitVec.ofNat w ((q.1 ^^^ q.2).toNat % 2^(i+1)) := by
  induction i with
  | zero =>
    change bit w ((q.1 ^^^ q.2).getLsbD 0) = _
    simp only [bit_value, Nat.pow_zero, Nat.div_one]
    rfl
  | succ i ih =>
    change (through w i).value q +
      BitVec.ofNat w (2^(i+1)) * bit w ((q.1 ^^^ q.2).getLsbD (i+1)) = _
    rw [ih, bit_value, Nat.mod_pow_succ (k := i+1), BitVec.ofNat_add, BitVec.ofNat_mul]

/-- No bits and no calls at width zero. -/
def empty : WordGate (BitVec 0) 0 where
  View := Unit
  value _ := 0
  run _ _ := .pure ((0,0),())
  sim _ _ := .pure (fun _ => ())
  law _ _ _ := rfl

def word : (w : Nat) → WordGate (BitVec w) w
  | 0 => empty
  | n+1 => through (n+1) n

def target (q : Pair w) := q.1 ^^^ q.2

theorem reconstruct (q : Pair w) : (word w).value q = target q := by
  cases w with
  | zero => exact (BitVec.of_length_zero (x := target q)).symm
  | succ n =>
    rw [word, prefix_value, Nat.mod_eq_of_lt (q.1 ^^^ q.2).isLt]
    simp [target]

def contract (w : Nat) := WordGate.contract (target (w := w))
def real (w : Nat) := (word w).real
def plan (w : Nat) := (word w).plan

theorem joint (w : Nat) : (contract w).Matches (real w) (plan w) :=
  (word w).joint target reconstruct

theorem certified (w : Nat) : Certified (contract w).spec (real w) :=
  (contract w).certify (joint w)

def operator (w : Nat) := (contract w).operator (certified w)

theorem secure (w : Nat) : Realizes (operator w).protocol (operator w).ideal :=
  (operator w).realization

theorem honest (κ : Nat) (p : Bool) (q : Pair w) :
    (∃ o, Returns (contract w).inputs (real w) κ p q o) ∧
    (∀ o, Returns (contract w).inputs (real w) κ p q o → o.1 + o.2 = q.1 ^^^ q.2) :=
  (contract w).honest (certified w).correct κ p q

/-- Reading the b-th bit as position b−1 but weighting it by 2^b.
We model this indexing choice separately from the algorithm above. -/
def oneBased (x : BitVec w) : Nat → BitVec w
  | 0 => 0
  | i+1 => oneBased x i + BitVec.ofNat w (2^(i+1)) * bit w (x.getLsbD i)

theorem oneBased_eq (x : BitVec w) (n : Nat) :
    oneBased x n = 2 * BitVec.ofNat w (x.toNat % 2^n) := by
  induction n with
  | zero => simp [oneBased, Nat.mod_one]
  | succ n ih =>
    rw [oneBased, ih, bit_value, Nat.mod_pow_succ (k := n), BitVec.ofNat_add,
      BitVec.mul_add, BitVec.ofNat_mul, Nat.pow_succ, Nat.mul_comm _ 2, BitVec.ofNat_mul,
      BitVec.mul_assoc]
    rfl

theorem doubled (x : BitVec w) : oneBased x w = 2*x := by
  rw [oneBased_eq, Nat.mod_eq_of_lt x.isLt]
  simp

theorem off_by_one : oneBased 1#8 8 = 2 ∧ (word 8).value (1,0) = 1 := by
  rw [doubled, reconstruct]
  decide +kernel

end CrypTen.WordB2A
