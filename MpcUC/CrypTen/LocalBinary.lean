import MpcUC.CrypTen.Arithmetic
import MpcUC.CrypTen.Binary

/-!
# Local operations on CrypTen XOR shares

There is no fresh mask or internal message. The observer sees its own input
at start and its actual output share at finish. Public constants enter an
XOR sharing exactly once. Arithmetic right shift copies the sign bit of
each XOR share, which reconstructs the sign bit of the secret.
-/
set_option autoImplicit false
namespace CrypTen.LocalBinary
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Beaver (Pair Request)

variable {w : Nat}

def xor (w : Nat) (_ : Bool) (i : Pair w) : BitVec w := i.1 ^^^ i.2

theorem xor_eq (q : Request w) : Local.applyBoth (xor w) q = Binary.xor q := rfl

theorem xor_correct (q : Request w) :
    let o := Local.applyBoth (xor w) q
    o.1 ^^^ o.2 = (q.1.1 ^^^ q.2.1) ^^^ (q.1.2 ^^^ q.2.2) :=
  Binary.xor_correct q

theorem xor_secure (w : Nat) :
    Realizes (Local.operator (xor w)).protocol (Local.operator (xor w)).ideal :=
  Local.secure _

theorem xor_honest (κ : Nat) (p : Bool) (q : Request w) :
    (∃ o, Returns (Local.contract (xor w)).inputs (Local.real (xor w)) κ p q o) ∧
    (∀ o, Returns (Local.contract (xor w)).inputs (Local.real (xor w)) κ p q o →
      o.1 ^^^ o.2 = (q.1.1 ^^^ q.2.1) ^^^ (q.1.2 ^^^ q.2.2)) := by
  obtain ⟨run,out⟩ := Local.honest (xor w) κ p q
  exact ⟨run, fun o h => (out o h).symm ▸ xor_correct q⟩

/-- The mask or shift distance is a public parameter of the operator. -/
inductive Unary (w : Nat)
  | andMask (m : BitVec w)
  | orMask (m : BitVec w)
  | xorMask (m : BitVec w)
  | invert
  | shl (n : Nat)
  | lshr (n : Nat)
  | ashr (n : Nat)

def target (k : Unary w) (x : BitVec w) : BitVec w :=
  match k with
  | .andMask m => x &&& m
  | .orMask m => x ||| m
  | .xorMask m => x ^^^ m
  | .invert => ~~~x
  | .shl n => x <<< n
  | .lshr n => x >>> n
  | .ashr n => x.sshiftRight n

/-- On mask bits set to one, OR places the public sharing (1,0).
Only party zero complements a share for NOT or injects an XOR constant. -/
def step (k : Unary w) (p : Bool) (x : BitVec w) : BitVec w :=
  match k with
  | .andMask m => x &&& m
  | .orMask m => if p then x &&& ~~~m else x ||| m
  | .xorMask m => if p then x else x ^^^ m
  | .invert => if p then x else ~~~x
  | .shl n => x <<< n
  | .lshr n => x >>> n
  | .ashr n => x.sshiftRight n

theorem shift_eq (q : Pair w) (n : Nat) :
    Local.applyBoth (step (.lshr n)) q = Binary.shift q n := rfl

theorem correct (k : Unary w) (q : Pair w) :
    let o := Local.applyBoth (step k) q
    o.1 ^^^ o.2 = target k (q.1 ^^^ q.2) := by
  cases k with
  | andMask m =>
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    cases h : m.getLsbD i <;> simp [Local.applyBoth, step, target, h]
  | orMask m =>
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases h : m[i] <;> simp [Local.applyBoth, step, target, h, hi]
  | xorMask m =>
    change q.1 ^^^ m ^^^ q.2 = (q.1 ^^^ q.2) ^^^ m
    ac_rfl
  | invert => exact BitVec.not_xor_left.symm
  | shl n => exact (BitVec.shiftLeft_xor_distrib q.1 q.2 n).symm
  | lshr n => exact Binary.shift_correct q n
  | ashr n => exact (BitVec.sshiftRight_xor_distrib q.1 q.2 n).symm

theorem secure (k : Unary w) :
    Realizes (Local.operator (step k)).protocol (Local.operator (step k)).ideal :=
  Local.secure _

theorem honest (k : Unary w) (κ : Nat) (p : Bool) (q : Pair w) :
    (∃ o, Returns (Local.contract (step k)).inputs (Local.real (step k)) κ p q o) ∧
    (∀ o, Returns (Local.contract (step k)).inputs (Local.real (step k)) κ p q o →
      o.1 ^^^ o.2 = target k (q.1 ^^^ q.2)) := by
  obtain ⟨run,out⟩ := Local.honest (step k) κ p q
  exact ⟨run, fun o h => (out o h).symm ▸ correct k q⟩

/-- No deterministic local word output at a fixed input can realize a
contract requiring its first share to be uniformly random at that input.
The argument covers both the binary XOR and every unary operation above. -/
theorem no_refresh {A E T : Type} (hw : 0 < w) (op : Bool → A → BitVec w) (q : A × A)
    (s : Spec (A × A) (Pair w) E T)
    (fresh : ∀ f : BitVec w → Rat,
      (s.ideal false q).expect (fun z => f z.1.1) = (uniform w).expect f) :
    ¬ Certified s (Local.real op) := by
  intro c
  let r := op false q.1
  have det (f : BitVec w → Rat) : f r = (uniform w).expect f :=
    ((c.refines false).sameOutput q (fun z => f z.1)).trans (fresh f)
  let test := fun v : BitVec w => if v = r then (1 : Rat) else 0
  have inv (v : BitVec w) : ~~~(~~~v) = v := BitVec.not_not
  have eq : test (~~~r) = test r :=
    (det (fun x => test (~~~x))).trans
      ((uniform_perm (fun x => ~~~x) (fun x => ~~~x) inv inv test).trans (det test).symm)
  simp [test, BitVec.not_self_ne hw] at eq

end CrypTen.LocalBinary
