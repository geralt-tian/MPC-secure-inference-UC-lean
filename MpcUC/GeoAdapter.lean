import MpcUC.LocalLaw
import MpcUC.GeoBridge

/-!
The GEO exact-comparison and B2A hybrid as a two-stage port.
The input type enforces the signed interval of Theorem 1, including -B.
-/

set_option autoImplicit false

namespace Study.GEO
open PortUC

structure Request where
  H : Int
  B : Int
  a : Int
  b : Int
  hB : 0 < B ∧ B ≤ H
  ha : 0 ≤ a ∧ a < 2 * H
  hb : 0 ≤ b ∧ b < 2 * H
  hx : -B ≤ signed H a b ∧ signed H a b < B

structure Early where
  H : Int
  B : Int
  input : Int
  cmpArg : Int
  cmpShare : Bool

structure Late where
  b2aArg : Bool
  b2aReply : BitVec 2
  out : BitVec 2

/-- Public parameters and the observed party's input and output shares. -/
structure Leak where
  H : Int
  B : Int
  input : Int
  out : BitVec 2

def splitView (H B : Int) (v : View) : Early × Late :=
  (⟨H, B, v.input, v.cmpArg, v.cmpShare⟩, ⟨v.b2aArg, v.b2aReply, v.out⟩)

private def uniformMask {α : Type} (k : BitVec 2 → Draw α) : Draw α :=
  .coin (.coin (k 0) (k 1)) (.coin (k 2) (k 3))

/-- Independent two-bit arithmetic mask and Boolean comparison mask. -/
def realPort (p : Bool) : Port Request Outputs Early Late := fun q =>
  let run := fun r =>
    let z := real q.H q.B q.a q.b p r
    (z.1, splitView q.H q.B z.2)
  uniformMask fun m => .coin (.pure (run (false, m))) (.pure (run (true, m)))

/-- F_MW samples its output share before the simulator draws its own coin. -/
def idealPort (p : Bool) : Port Request Outputs Leak Unit := fun q =>
  uniformMask fun m =>
    let outs := (m, BitVec.ofInt 2 (mw q.H q.a q.b) - m)
    .pure (outs, ⟨q.H, q.B, atParty p (q.a, q.b), atParty p outs⟩, ())

def simulate (p : Bool) (l : Leak) : Draw (Early × Late) :=
  let run := fun c => splitView l.H l.B (sim l.H l.B p l.input l.out c)
  .coin (.pure (run false)) (.pure (run true))

/-- For each fixed arithmetic mask, first average the two possible local bits. -/
private def average (f : Tape → Rat) : Rat :=
  let row := fun m => (f (false, m) + f (true, m)) / 2
  ((row 0 + row 1) / 2 + (row 2 + row 3) / 2) / 2

private theorem average_eq (f : Tape → Rat) :
    average f = (tapes.map f).sum / 2 / 2 / 2 := by
  simp only [average, tapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Rat.zero_add, Rat.div_def, ← Rat.add_mul, Rat.add_assoc, Rat.add_comm, Rat.add_left_comm]

/-- Every rational test on the joint outputs and staged view has the same
expectation. The uniform mask in the ideal port is independent of simulation. -/
theorem certified (p : Bool) : LocalLaw (realPort p) (idealPort p) (simulate p) := by
  intro q f
  let score : Outputs × View → Rat := fun z => f (z.1, splitView q.H q.B z.2)
  change average (score ∘ real q.H q.B q.a q.b p) =
    average (score ∘ ideal q.H q.B q.a q.b p)
  rw [average_eq, average_eq, ← List.map_map, ← List.map_map]
  rw [perm_sum (joint_simulation q.H q.B q.a q.b p q.hB q.ha q.hb q.hx) score]

end Study.GEO
