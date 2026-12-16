import MpcUC.CrypTen.Arithmetic
import MpcUC.CrypTen.SPKBeaver
import MpcUC.CrypTen.WordB2A

/-!
# Refreshing 64-bit shares by conversion in both directions

The intermediate local word and the two subcall records are retained at
outer completion. The ideal functionality gives the simulator only the
original local share at start and the new local share at finish. The A2B
stage uses all thirteen packed Beaver AND calls, and B2A converts each
of the 64 bits with fresh independent correlated bits and masks.

Each composite preserves the shared word and returns a fresh split in
the original domain. Both the output-pair law and each party's marginal
are established for every fixed input pair, even a deterministic one.
-/
set_option autoImplicit false
namespace CrypTen.RoundTrip
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract (own)

/-- Pass on the local converted word without reconstructing it. -/
def pass (_ : Bool) (_ v : Word) := v

namespace Additive

def contract := fresh join
def real := Sequential.link pass SPKBeaver.real (WordB2A.real 64)
def plan := Sequential.plan pass localMask SPKBeaver.plan (WordB2A.plan 64)

theorem joint : contract.Matches real plan := by
  refine Sequential.joint _ pass localMask SPKBeaver.joint (WordB2A.joint 64)
    rfl rfl rfl SPKShares.marginal ?_
  intro q v hv
  change v.1 ^^^ v.2 = join q at hv
  change (uniform 64).bind (fun r => Draw.pure (r, (v.1 ^^^ v.2) - r)) = _
  rw [hv]
  rfl

theorem certified : Certified contract.spec real := contract.certify joint
def operator := contract.operator certified
theorem secure : Realizes operator.protocol operator.ideal := operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns contract.inputs real κ p q o) ∧
    (∀ o, Returns contract.inputs real κ p q o → join o = join q) :=
  contract.honest certified.correct κ p q

theorem distribution (p : Bool) (q : Shares) (f : Shares → Rat) :
    (real p q).expect (fun z => f z.1) =
      (uniform 64).expect (fun r => f (r, join q - r)) := by
  rw [(certified.refines p).sameOutput q f]
  simp only [contract, fresh, Contract.spec, Spec.ofShares, Draw.expect_bind, Draw.expect]

theorem uniform_share (p i : Bool) (q : Shares) (f : Word → Rat) :
    (real p q).expect (fun z => f (own i z.1)) = (uniform 64).expect f := by
  rw [distribution p q (fun o => f (own i o))]
  cases i
  · rfl
  · exact uniform_sub (join q) f

/-- The retained intermediate share is jointly independent of the final
output pair, even conditioned on the original input pair. -/
theorem intermediate (p : Bool) (q : Shares) (f : Shares → Word → Rat) :
    (real p q).expect (fun z => f z.1 z.2.2.2.1) =
      (uniform 64).expect (fun r => (uniform 64).expect (f (r,join q - r))) := by
  rw [joint p q (fun z => f z.1 z.2.2.2.1)]
  simp only [plan, Sequential.plan, localMask, contract, fresh, Draw.expect_bind,
    Draw.expect, Draw.expect_const]

end Additive

namespace Xor

def target (q : Shares) := q.1 ^^^ q.2

def contract : Contract Word Shares Word where
  inputs := Inputs.pair Word
  sample q := (uniform 64).bind fun r => .pure (r,target q ^^^ r)
  post q o := target o = target q
  sound := by
    intro q
    simp only [Draw.all_bind, Draw.All, target]
    generalize uniform 64 = d
    induction d with
    | pure r =>
      rw [Draw.All, BitVec.xor_comm (q.1 ^^^ q.2), ← BitVec.xor_assoc,
        BitVec.xor_self, BitVec.zero_xor]
    | coin _ _ l r => exact ⟨l,r⟩

def real := Sequential.link pass (WordB2A.real 64) SPKBeaver.real
def plan := Sequential.plan pass localMask (WordB2A.plan 64) SPKBeaver.plan

theorem joint : contract.Matches real plan := by
  refine Sequential.joint _ pass localMask (WordB2A.joint 64) SPKBeaver.joint
    rfl rfl rfl (marginal target) ?_
  intro q v hv
  change v.1 + v.2 = target q at hv
  change (uniform 64).bind (fun r => Draw.pure (r, (v.1 + v.2) ^^^ r)) = _
  rw [hv]
  rfl

theorem certified : Certified contract.spec real := contract.certify joint
def operator := contract.operator certified
theorem secure : Realizes operator.protocol operator.ideal := operator.realization

theorem honest (κ : Nat) (p : Bool) (q : Shares) :
    (∃ o, Returns contract.inputs real κ p q o) ∧
    (∀ o, Returns contract.inputs real κ p q o → o.1 ^^^ o.2 = q.1 ^^^ q.2) :=
  contract.honest certified.correct κ p q

theorem distribution (p : Bool) (q : Shares) (f : Shares → Rat) :
    (real p q).expect (fun z => f z.1) =
      (uniform 64).expect (fun r => f (r, target q ^^^ r)) := by
  rw [(certified.refines p).sameOutput q f]
  simp only [contract, Contract.spec, Spec.ofShares, Draw.expect_bind, Draw.expect]

theorem uniform_share (p i : Bool) (q : Shares) (f : Word → Rat) :
    (real p q).expect (fun z => f (own i z.1)) = (uniform 64).expect f := by
  rw [distribution p q (fun o => f (own i o))]
  cases i
  · rfl
  · exact Binary.uniform_xor (target q) f

/-- The retained intermediate share is jointly independent of the final
output pair, even conditioned on the original input pair. -/
theorem intermediate (p : Bool) (q : Shares) (f : Shares → Word → Rat) :
    (real p q).expect (fun z => f z.1 z.2.2.2.1) =
      (uniform 64).expect (fun r => (uniform 64).expect (f (r,target q ^^^ r))) := by
  rw [joint p q (fun z => f z.1 z.2.2.2.1)]
  simp only [plan, Sequential.plan, localMask, contract, Draw.expect_bind,
    Draw.expect, Draw.expect_const]

end Xor
end CrypTen.RoundTrip
