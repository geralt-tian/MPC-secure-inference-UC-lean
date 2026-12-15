import MpcUC.Stages
import MpcUC.SeafChain
import MpcUC.GeoChain

/-!
The main ideal services make the disclosure schedule explicit. The
simulator has no access to the second SEAF bit or the GEO output at start.
-/
set_option autoImplicit false
namespace Study
open PortUC

namespace SEAF

structure StartLeak where
  H : Nat
  input : Word
  dreluShare : Bool

def cut (l : Leak) : StartLeak × Bool := (⟨l.H, l.input, l.out.1⟩, l.out.2)

def stagedIdeal (p : Bool) : Port Request Outputs StartLeak Bool :=
  delay (idealPort p) cut

/-- The carry share determines the local DReLU share immediately. -/
def plan (p : Bool) (l : StartLeak) : Draw (Early × (Bool → Late)) :=
  let run := fun c =>
    let w := l.input
    let e : Early := ⟨l.H, w, cmpArg l.H p w, l.dreluShare ^^ w.m ^^ (!p), c⟩
    (e, fun b => (⟨(c, w.m), b, (l.dreluShare, b)⟩ : Late))
  .coin (.pure (run false)) (.pure (run true))

theorem causal (p : Bool) : SplitLaw (simulate p) cut (plan p) := by
  intro l f
  rfl

theorem staged (p : Bool) : Refines (realPort p) (stagedIdeal p) :=
  (certified p).delay (causal p)

/-- A replacement certificate with only the DReLU share available at start. -/
theorem replace_staged (p : Bool) {E T V W : Type}
    {P : Port Request Comparison E T} {P' : Port (AndInput × AndInput) Outputs V W}
    {first : Early → Draw (E × T)} {second : Late → Draw (V × W)}
    (h₁ : LocalLaw P (F p) first) (h₂ : LocalLaw P' (G p) second) :
    Refines (chain P andRequests P') (stagedIdeal p) :=
  ((hybrid_certified p).chain h₁ h₂).delay
    ((causal p).chain [false, true] false (by decide) first second)

end SEAF

namespace GEO

structure StartLeak where
  H : Int
  B : Int
  input : Int

def cut (l : Leak) : StartLeak × BitVec 2 := (⟨l.H, l.B, l.input⟩, l.out)

def stagedIdeal (p : Bool) : Port Request Outputs StartLeak (BitVec 2) :=
  delay (idealPort p) cut

/-- The comparison share can be sampled before the local MW share is known. -/
def plan (p : Bool) (l : StartLeak) : Draw (Early × (BitVec 2 → Late)) :=
  let run := fun c =>
    let w := l.input
    let e : Early := ⟨l.H, l.B, w, cmpArg l.H l.B p w, c⟩
    (e, fun b => (⟨c, if p then b else b - delta l.B w, b⟩ : Late))
  .coin (.pure (run false)) (.pure (run true))

theorem causal (p : Bool) : SplitLaw (simulate p) cut (plan p) := by
  intro l f
  rfl

theorem staged (p : Bool) : Refines (realPort p) (stagedIdeal p) :=
  (certified p).delay (causal p)

theorem replace_staged (p : Bool) {E T V W : Type}
    {P : Port Request (Bool × Bool) E T} {P' : Port Conversion Outputs V W}
    {first : Early → Draw (E × T)} {second : Late → Draw (V × W)}
    (h₁ : LocalLaw P (F p) first) (h₂ : LocalLaw P' (G p) second) :
    Refines (chain P wire P') (stagedIdeal p) :=
  ((hybrid_certified p).chain h₁ h₂).delay
    ((causal p).chain [0, 1, 2, 3] 0 (by decide) first second)

end GEO
end Study
