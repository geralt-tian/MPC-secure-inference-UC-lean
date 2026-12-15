import MpcUC.IdealOT
import MpcUC.GeoChain

/-!
GEO's Boolean-to-arithmetic call in the ideal 1-out-of-2 OT hybrid.
P₀ keeps a uniform mask and adds the local correction after conversion.
P₁ learns only the selected word. Both words are residues modulo four.
-/
set_option autoImplicit false

namespace Study.GEO.OT
open PortUC

inductive View where
  | sender (bit : Bool) (correction mask : BitVec 2)
      (pair : IdealOT.Offer (BitVec 2)) (out : BitVec 2)
  | receiver (choice : Bool) (reply out : BitVec 2)

private def encode (b : Bool) : BitVec 2 := if b then 1 else 0

def offer (b : Bool) (m : BitVec 2) : IdealOT.Offer (BitVec 2) :=
  (encode b - m, encode (!b) - m)

/-- Selection gives exactly P₁'s arithmetic share, for each fixed mask. -/
theorem selected (b₀ b₁ : Bool) (m : BitVec 2) :
    IdealOT.receive (offer b₀ m) b₁ = (b2a (b₀, b₁) m).2 := by
  cases b₀ <;> cases b₁ <;> rfl

private def mask : Draw (BitVec 2) :=
  .coin (.coin (.pure 0) (.pure 1)) (.coin (.pure 2) (.pure 3))

def port (p : Bool) : Port Conversion Outputs View Unit := fun q =>
  mask.bind fun m =>
    let pair := offer q.bits.1 m
    let reply := IdealOT.receive pair q.bits.2
    let out := m + q.correction
    let v := if p then View.receiver q.bits.2 reply reply
      else View.sender q.bits.1 q.correction m pair out
    .pure ((out, reply), v, ())

/-- For P₀ the B2A reply is the mask. Its corrected output determines δ.
For P₁, the reply and output are already present in its local record. -/
def simulate (p : Bool) (l : Late) : Draw (View × Unit) :=
  let v := if p then View.receiver l.b2aArg l.b2aReply l.out
    else View.sender l.b2aArg (l.out - l.b2aReply) l.b2aReply
      (offer l.b2aArg l.b2aReply) l.out
  .pure (v, ())

theorem certified (p : Bool) : LocalLaw (port p) (G p) (simulate p) := by
  intro q f
  simp only [port, G, Draw.expect_bind, Draw.expect]
  apply Draw.congr mask
  intro m
  rw [selected]
  cases p
  · simp only [simulate, atParty, Draw.expect, Bool.false_eq_true, ↓reduceIte, b2a]
    rw [BitVec.add_comm m q.correction, BitVec.add_sub_cancel]
  · rfl

end Study.GEO.OT
