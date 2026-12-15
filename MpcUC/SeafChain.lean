import MpcUC.Chain
import MpcUC.SeafAdapter
import MpcUC.Execution

/-! Substitution at the two ideal calls of SEAF Algorithm 2. -/

set_option autoImplicit false
namespace Study.SEAF
open PortUC

private def fair : Draw Bool := .coin (.pure false) (.pure true)

structure Comparison where
  carryShares : Bits
  eqShares : Bits

/-- Local encoding followed by Comp&Eq. Each output bit has a fresh mask. -/
def F (p : Bool) : Port Request Comparison Early Unit := fun q =>
  fair.bind fun i => fair.bind fun j =>
    let c := share (carry q.H q.a q.b) i
    let e := share (equal q.H q.a q.b) j
    let w := atParty p (q.a, q.b)
    .pure (⟨c, e⟩, ⟨q.H, w, cmpArg q.H p w, atParty p c, atParty p e⟩, ())

/-- A party supplies two AND operands and keeps its own DReLU bit. -/
structure AndInput where
  eqShare : Bool
  msb : Bool
  dreluShare : Bool

/-- The two parties form their requests locally. Only party 0 flips its bit. -/
def andRequests (q : Request) (r : Comparison) : AndInput × AndInput :=
  (⟨r.eqShares.1, q.a.m, true ^^ q.a.m ^^ r.carryShares.1⟩,
   ⟨r.eqShares.2, q.b.m, q.b.m ^^ r.carryShares.2⟩)

/-- Ideal shared AND followed by assembly of the two output shares. -/
def G (p : Bool) : Port (AndInput × AndInput) Outputs Late Unit := fun r =>
  fair.bind fun k =>
    let (a, b) := r
    let t := share ((a.eqShare ^^ b.eqShare) && (a.msb ^^ b.msb)) k
    let outs := ((a.dreluShare, t.1), (b.dreluShare, t.2))
    let w := atParty p r
    let out := atParty p outs
    .pure (outs, ⟨(w.eqShare, w.msb), out.2, out⟩, ())

/-- The sequential calls draw masks in carry, equality, AND order. The original
certificate groups leaves by carry and AND before sampling equality. -/
private theorem reorder (f : Bool → Bool → Bool → Rat) :
    (fair.expect fun i => fair.expect fun j => fair.expect fun k => f i j k) =
    (fair.expect fun i => fair.expect fun k => fair.expect fun j => f i j k) :=
  fair.congr fun i => fair.exchange fair (f i)

theorem hybrid_certified (p : Bool) :
    LocalLaw (hybrid (F p) andRequests (G p)) (idealPort p) (simulate p) := by
  intro q f
  rw [← certified p q f]
  let score := fun i j k =>
    let z := real q.H q.a q.b p (i, j, k)
    f (z.1, splitView q.H z.2)
  cases p <;> exact reorder score

/-- Both calls can be replaced by arbitrary implementations meeting their
local laws. The outer ideal port discloses only the original SEAF leak. -/
theorem replace_calls (p : Bool) {E T E' T' : Type}
    {P : Port Request Comparison E T} {P' : Port (AndInput × AndInput) Outputs E' T'}
    {first : Early → Draw (E × T)} {second : Late → Draw (E' × T')}
    (h₁ : LocalLaw P (F p) first) (h₂ : LocalLaw P' (G p) second) :
    Emulates (chain P andRequests P') (idealPort p) :=
  ((hybrid_certified p).chain h₁ h₂).uc

end Study.SEAF
