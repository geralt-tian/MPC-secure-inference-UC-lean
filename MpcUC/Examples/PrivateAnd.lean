import MpcUC.Authoring
import MpcUC.IdealOT

/-!
# Copy this file to start a two-party proof

Alice holds x and Bob holds y. They want fresh XOR shares of x AND y.
The server samples a fresh pad and one atomic ideal OT together at start.
Each party sees its input first. The pad and offered pair become visible
to Alice and the selected bit to Bob only at finish. This assumes ideal OT.
-/
set_option autoImplicit false
namespace Examples.PrivateAnd
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC

-- 1. Specify the answer and its distribution independently of the protocol.
abbrev Bits := Bool × Bool

def target (x y : Bool) := x && y

def post (q o : Bits) := (o.1 ^^ o.2) = target q.1 q.2

def sample (q : Bits) : Draw Bits :=
  let t := target q.1 q.2
  .coin (.pure (false, t)) (.pure (true, !t))

def contract : Contract Bool Bits Bool where
  inputs := Inputs.pair Bool
  sample := sample
  post := post
  sound := by
    rintro ⟨x,y⟩
    cases x <;> cases y <;> exact ⟨rfl,rfl⟩

-- 2. Model actual steps and the complete local records of this hybrid.
inductive Late where
  | sender (pad : Bool) (messages : Bits)
  | receiver (selected : Bool)
  deriving DecidableEq, Repr

def offer (x r : Bool) : Bits := (r, r ^^ x)

def step (p : Bool) (q : Bits) (r : Bool) : Bits × Bool × Late :=
  let messages := offer q.1 r
  let z := IdealOT.receive messages q.2
  let record := if p then Late.receiver z else Late.sender r messages
  ((r,z), if p then q.2 else q.1, record)

def real (p : Bool) : Port Bits Bits Bool Late := fun q =>
  .coin (.pure (step p q false)) (.pure (step p q true))

-- 3. Check the actual outputs before writing any simulator.
theorem correct (p : Bool) : Correct (real p) post := by
  rintro ⟨x,y⟩
  cases x <;> cases y <;> exact ⟨rfl,rfl⟩

theorem honest (κ : Nat) (p : Bool) (q : Bits) :
    (∃ o, Returns contract.inputs real κ p q o) ∧
    (∀ o, Returns contract.inputs real κ p q o → post q o) :=
  contract.honest correct κ p q

-- 4. The sender's output is its pad. Bob only receives the selected bit.
-- x is the selected party's own submission. The callback gets only its output.
def plan (p x : Bool) : Draw (Bool × (Bool → Late)) :=
  .pure (x, fun out => if p then .receiver out else .sender out (offer x out))

theorem joint : contract.Matches real plan := by
  rintro p ⟨x,y⟩ f
  cases p <;> cases x <;> cases y <;> rfl

-- 5. Reuse these lines for other protocols with the same disclosure policy.
theorem certified : Certified contract.spec real := contract.certify joint

def operator : Operator := contract.operator certified

theorem secure : Realizes operator.protocol operator.ideal := operator.realization

end Examples.PrivateAnd
