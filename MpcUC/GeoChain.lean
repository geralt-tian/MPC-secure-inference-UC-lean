import MpcUC.Chain
import MpcUC.GeoAdapter
import MpcUC.Execution

/-!
GEO Theorem 1 as two replaceable calls. The first computes the exact M*
comparison. The second converts its XOR shares and applies P₀'s correction.
Only the final arithmetic shares are returned to the caller.
-/
set_option autoImplicit false

namespace Study.GEO
open PortUC

private def bitMask : Draw Bool := .coin (.pure false) (.pure true)
private def wordMask : Draw (BitVec 2) :=
  .coin (.coin (.pure 0) (.pure 1)) (.coin (.pure 2) (.pure 3))

/-- The observer sees only its own comparison argument, input and reply. -/
def F (p : Bool) : Port Request (Bool × Bool) Early Unit := fun q =>
  bitMask.bind fun r =>
    let bits := (r, mStar q.H q.B q.a q.b ^^ r)
    let w := atParty p (q.a, q.b)
    .pure (bits, ⟨q.H, q.B, w, cmpArg q.H q.B p w, atParty p bits⟩, ())

/-- B2A gets the two XOR shares. Only P₀ needs the local correction bit. -/
structure Conversion where
  bits : Bool × Bool
  correction : BitVec 2
  binary : correction = 0 ∨ correction = 1

def wire (q : Request) (bits : Bool × Bool) : Conversion :=
  ⟨bits, delta q.B q.a, by unfold delta; split <;> simp⟩

def G (p : Bool) : Port Conversion Outputs Late Unit := fun q =>
  wordMask.bind fun r =>
    let t := b2a q.bits r
    let outs := (t.1 + q.correction, t.2)
    .pure (outs, ⟨atParty p q.bits, atParty p t, atParty p outs⟩, ())

/-- The two independent masks may be drawn in either order. -/
theorem hybrid_certified (p : Bool) :
    LocalLaw (hybrid (F p) wire (G p)) (idealPort p) (simulate p) := by
  intro q f
  rw [← certified p q f]
  exact Draw.exchange bitMask wordMask fun i m =>
    let z := real q.H q.B q.a q.b p (i, m)
    f (z.1, splitView q.H q.B z.2)

/-- Both implementations are arbitrary subject to their local certificates.
The final ideal port still discloses only GEO.Leak to the simulator. -/
theorem replace_calls (p : Bool) {E T E' T' : Type}
    {P : Port Request (Bool × Bool) E T} {P' : Port Conversion Outputs E' T'}
    {s : Early → Draw (E × T)} {s' : Late → Draw (E' × T')}
    (first : LocalLaw P (F p) s) (second : LocalLaw P' (G p) s') :
    Emulates (chain P wire P') (idealPort p) :=
  (LocalLaw.chain (hybrid_certified p) first second).uc

end Study.GEO
