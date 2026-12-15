import CslibFrontier.Crypto.Protocols.MPC.SharedMul
import MpcUC.SeafChain

/-!
SEAF Algorithm 2, second call. The protocol below retains the local DReLU bit
while running CSLib Frontier's two-party multiplication in its ideal 1-out-of-4
OT world. The privacy claim is the upstream static, semi-honest joint law.
The comparison call and a network realization of OT are outside that claim.
-/

set_option autoImplicit false

namespace Study.SEAF.Upstream

open Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC

abbrev Inputs := fun (_ : Fin 2) => AndInput
abbrev Coins : Fin 2 → Type := Fin.cases Bool (fun _ => Unit)
abbrev Results := fun (_ : Fin 2) => Bits

def operands (_ : Fin 2) (x : AndInput) : Bits := (x.eqShare, x.msb)

/-- Only the equality and MSB shares are used in the OT query. -/
noncomputable def protocol :
    Protocol 2 ot14Spec twoPartyMulSchedule Inputs Coins Results where
  sampleCoins := twoPartyMulSampleCoins
  steps := .oracle
    (fun s st => twoPartyMulQuery s (operands s st.1, st.2))
    (.done fun i st =>
      (st.1.1.dreluShare, twoPartyMulOutput i ((operands i st.1.1, st.1.2), st.2)))

def attach (x : Fin 2 → AndInput) (z : Fin 2 → Bool) (i : Fin 2) : Bits :=
  ((x i).dreluShare, z i)

noncomputable def functionality : Functionality 2 Inputs Results :=
  fun x => attach x <$> sharedMulFunctionality 2 (fun i => operands i (x i))

/-- The upstream simulator needs just the AND bit of each corrupted output. -/
def simulator (I : Finset (Fin 2)) :
    CoalitionSimulator twoPartyMulSchedule Inputs Coins Results I :=
  fun x y => mapInputSim (In := Inputs) operands twoPartyMulSim I x (fun i => (y i).2)

/-- Full coalition views jointly with both parties' two-bit outputs. -/
theorem privacy : PerfectSemiHonestPrivate protocol ot14World functionality simulator := by
  intro I x
  have h := perfectSemiHonestPrivate_twoPartyMul.mapInput
    (In := Inputs) (enc := operands) I x
  have hm := congrArg (PMF.map (Prod.map id (attach x))) h
  simp only [eval_idealJoint, functionality, ProbComp.eval_map, PMF.bind_map,
    Protocol.realJoint, Protocol.evalWith_eq, PMF.map_bind, PMF.map_comp] at hm ⊢
  exact hm

/-- The same mask convention as SEAF's ideal shared-AND service `G`. -/
def result (x : Fin 2 → AndInput) (mask : Bool) : Fin 2 → Bits :=
  let t := share (((x 0).eqShare ^^ (x 1).eqShare) && ((x 0).msb ^^ (x 1).msb)) mask
  attach x (Fin.cases t.1 (fun _ => t.2))

theorem eval_functionality (x : Fin 2 → AndInput) :
    ProbComp.eval (functionality x) = (PMF.uniformOfFintype Bool).map (result x) := by
  rewrite [functionality, ProbComp.eval_map, sharedMulFunctionality,
    ProbComp.eval_sampleAdditiveShares_two, PMF.map_comp, Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

/-- One uniform mask followed by simulation from coalition-local data exactly
reproduces the real OT execution, including both outputs. -/
theorem joint (I : Finset (Fin 2)) (x : Fin 2 → AndInput) :
    protocol.realJoint ot14World I x =
      (PMF.uniformOfFintype Bool).bind fun mask =>
        let y := result x mask
        (ProbComp.eval (simulator I (I.restrict x) (I.restrict y))).map (·, y) := by
  rewrite [← privacy I x, eval_idealJoint, eval_functionality, PMF.bind_map]
  rfl

def observe (p : Bool) (x : Fin 2 → AndInput) (y : Fin 2 → Bits) :
    Outputs × Late × Unit :=
  let w := atParty p (x 0, x 1)
  let out := atParty p (y 0, y 1)
  ((y 0, y 1), ⟨(w.eqShare, w.msb), out.2, out⟩, ())

/-- Both branches of the local port use precisely the outputs in `joint`. -/
theorem G_eq (p : Bool) (x : Fin 2 → AndInput) :
    G p (x 0, x 1) =
      .coin (.pure (observe p x (result x false))) (.pure (observe p x (result x true))) :=
  rfl

/-- For any comparison masks, the reconstructed flags have signed-word semantics. -/
theorem flags_of_result (q : Request) (a b mask : Bool) :
    let r := andRequests q ⟨share (carry q.H q.a q.b) a, share (equal q.H q.a q.b) b⟩
    let y := result (Fin.cases r.1 (fun _ => r.2)) mask
    ((y 0).1 ^^ (y 1).1, (y 0).2 ^^ (y 1).2) = expected q.H q.a q.b :=
  reconstruct q.H q.a q.b false (a, b, mask) q.ha q.hb

end Study.SEAF.Upstream
