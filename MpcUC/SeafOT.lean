import MpcUC.IdealOT
import MpcUC.SeafChain

/-!
SEAF's shared AND in the ideal one-out-of-two OT hybrid. Each party sends one
masked cross term and receives the other. The DReLU share passes through.
-/

set_option autoImplicit false
namespace Study.SEAF.OT
open PortUC

/-- Complete local record for one party in both OT roles. -/
structure View where
  party : Bool
  input : AndInput
  mask : Bool
  sent : IdealOT.Offer Bool
  choice : Bool
  reply : Bool
  out : Bits

private def fair : Draw Bool := .coin (.pure false) (.pure true)

private def offer (a : AndInput) (r : Bool) : IdealOT.Offer Bool :=
  (r, r ^^ a.eqShare)

private def finish (p : Bool) (a : AndInput) (r reply : Bool) : View :=
  let y := (a.eqShare && a.msb) ^^ r ^^ reply
  ⟨p, a, r, offer a r, a.msb, reply, (a.dreluShare, y)⟩

private def execute (p : Bool) (a b : AndInput) (r s : Bool) : Outputs × View × Unit :=
  let x := finish false a r (IdealOT.receive (offer b s) a.msb)
  let y := finish true b s (IdealOT.receive (offer a r) b.msb)
  ((x.out, y.out), atParty p (x, y), ())

/-- Each sender chooses its own independent fair mask. -/
def port (p : Bool) : Port (AndInput × AndInput) Outputs View Unit := fun q =>
  fair.bind fun r => fair.bind fun s => .pure (execute p q.1 q.2 r s)

/-- The XOR output equation determines the received bit from the local mask. -/
private def reconstructView (p : Bool) (l : Late) (r : Bool) : View :=
  let a : AndInput := ⟨l.andArgs.1, l.andArgs.2, l.out.1⟩
  let reply := (a.eqShare && a.msb) ^^ r ^^ l.andReply
  ⟨p, a, r, offer a r, a.msb, reply, l.out⟩

def simulate (p : Bool) (l : Late) : Draw (View × Unit) :=
  fair.bind fun r => .pure (reconstructView p l r, ())

private def idealLeaf (p : Bool) (a b : AndInput) (k m : Bool) : Outputs × View × Unit :=
  let t := share ((a.eqShare ^^ b.eqShare) && (a.msb ^^ b.msb)) k
  let outs := ((a.dreluShare, t.1), (b.dreluShare, t.2))
  let w := atParty p (a, b)
  let o := atParty p outs
  (outs, reconstructView p ⟨(w.eqShare, w.msb), o.2, o⟩ m, ())

private def offset (a b : AndInput) : Bool :=
  (a.eqShare && a.msb) ^^ (b.eqShare && a.msb)

/-- Couple the ideal output mask to party 0's actual AND share. Only the
proof of this coupling uses the other party's private bits. -/
private theorem match_leaf (p : Bool) (a b : AndInput) (r s : Bool) :
    execute p a b r s =
      idealLeaf p a b (offset a b ^^ r ^^ s) (atParty p (r, s)) := by
  obtain ⟨x, y, _⟩ := a
  obtain ⟨z, w, _⟩ := b
  cases p <;> cases x <;> cases y <;> cases z <;> cases w <;> cases r <;> cases s <;> rfl

private def avg (f : Bool → Bool → Rat) : Rat :=
  ((f false false + f false true) / 2 + (f true false + f true true) / 2) / 2

/-- For either observer the output mask and the observed local mask are
jointly uniform, even after adding an arbitrary fixed offset. -/
private theorem reindex (p c : Bool) (f : Bool → Bool → Rat) :
    avg (fun r s => f (c ^^ r ^^ s) (atParty p (r, s))) = avg f := by
  cases p <;> cases c <;> simp [avg, atParty] <;> grind

theorem certified (p : Bool) : LocalLaw (port p) (G p) (simulate p) := by
  rintro ⟨a, b⟩ f
  change avg (fun r s => f (execute p a b r s)) = avg (fun k m => f (idealLeaf p a b k m))
  simp only [match_leaf]
  exact reindex p (offset a b) (fun k m => f (idealLeaf p a b k m))

end Study.SEAF.OT
