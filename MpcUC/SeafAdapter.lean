import MpcUC.LocalLaw
import MpcUC.SeafCheck

/-!
SEAF, Algorithm 2. The two stages expose a party's local view of Comp&Eq
and AND in the ideal-call model. Both parties' output shares stay in the
joint law, but only the observed party's shares reach the simulator.
-/

set_option autoImplicit false

namespace Study.SEAF
open PortUC

structure Request where
  H : Nat
  a : Word
  b : Word
  ha : a.y < H
  hb : b.y < H

structure Early where
  H : Nat
  input : Word
  cmpArg : Nat
  carryShare : Bool
  eqShare : Bool

structure Late where
  andArgs : Bits
  andReply : Bool
  out : Bits

structure Leak where
  H : Nat
  input : Word
  out : Bits

/-- The AND reply is also the second local output bit. -/
def splitView (H : Nat) (v : View) : Early × Late :=
  (⟨H, v.input, v.cmpArg, v.carryShare, v.eqShare⟩, ⟨v.andArgs, v.out.2, v.out⟩)

/-- Fair independent masks for the carry, equality, and AND replies.
Group by the first and third mask so the two trees have the same shape. -/
def realPort (p : Bool) : Port Request Outputs Early Late := fun q =>
  let run := fun r =>
    let z := real q.H q.a q.b p r
    Draw.pure (z.1, splitView q.H z.2)
  .coin
    (.coin (.coin (run (false, false, false)) (run (false, true, false)))
           (.coin (run (false, false, true)) (run (false, true, true))))
    (.coin (.coin (run (true, false, false)) (run (true, true, false)))
           (.coin (run (true, false, true)) (run (true, true, true))))

/-- Sample just the two output masks. The specification uses signed-word
semantics, independently of the comparison and AND construction. -/
def idealPort (p : Bool) : Port Request Outputs Leak Unit := fun q =>
  let f := expected q.H q.a q.b
  let run := fun (m : Bits) =>
    let outs := (m, (f.1 ^^ m.1, f.2 ^^ m.2))
    let leak : Leak := ⟨q.H, atParty p (q.a, q.b), atParty p outs⟩
    Draw.pure (outs, leak, ())
  .coin (.coin (run (false, false)) (run (false, true)))
        (.coin (run (true, false)) (run (true, true)))

/-- The local equality share is the simulator's only fresh bit. -/
def simulate (p : Bool) (l : Leak) : Draw (Early × Late) :=
  let run := fun c => splitView l.H (sim l.H p l.input l.out c)
  .coin (.pure (run false)) (.pure (run true))

private def average (f : Tape → Rat) : Rat :=
  let row := fun i k => (f (i, false, k) + f (i, true, k)) / 2
  ((row false false + row false true) / 2 + (row true false + row true true) / 2) / 2

private theorem average_eq (f : Tape → Rat) : average f = (tapes.map f).sum / 8 := by
  simp only [average, tapes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  grind

/-- Equality for every rational observation of both outputs and the staged view. -/
theorem certified (p : Bool) : LocalLaw (realPort p) (idealPort p) (simulate p) := by
  intro q f
  let score : Outputs × View → Rat := fun z => f (z.1, splitView q.H z.2)
  change average (score ∘ real q.H q.a q.b p) =
    average (score ∘ ideal q.H q.a q.b p)
  rw [average_eq, average_eq, ← List.map_map, ← List.map_map]
  rw [perm_sum (joint_simulation q.H q.a q.b p q.ha q.hb) score]

end Study.SEAF
