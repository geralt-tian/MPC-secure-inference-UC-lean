import MpcUC.Upstream.Mpc
import MpcUC.Upstream.Distribution
import MpcUC.SeafChain
import MpcUC.GeoAlgorithm1

/-!
Compose SEAF's comparison/equality port with Frontier's actual shared
multiplication protocol. This theorem concerns the complete joint PMF,
not an interactive UC realization. Input encoders are party-local.
-/
set_option autoImplicit false
noncomputable section
namespace Study.SEAF.Upstream
open PortUC Cslib Cslib.Probability Cslib.Crypto.Protocols.MPC

def party (p : Bool) : Fin 2 := if p then 1 else 0
def singleton (p : Bool) : Finset (Fin 2) := {party p}
abbrev Log (p : Bool) := (i : singleton p) → PartyView Inputs Coins twoPartyMulSchedule i
abbrev Observation (p : Bool) := Outputs × Early × Log p

def unpack (l : Late) : AndInput := ⟨l.andArgs.1, l.andArgs.2, l.out.1⟩

/-- The simulator for the inner OT call sees only the late local record. -/
def simulateOT (p : Bool) (l : Late) : PMF (Log p) :=
  ProbComp.eval (simulator (singleton p) (fun _ => unpack l) (fun _ => l.out))

def encode (x : AndInput × AndInput) : Fin 2 → AndInput :=
  Fin.cases x.1 (fun _ => x.2)

def jointPort (p : Bool) (x : AndInput × AndInput) : PMF (Outputs × Log p) :=
  (protocol.realJoint ot14World (singleton p) (encode x)).map
    (fun z => ((z.2 0, z.2 1), z.1))

private theorem restricted (p : Bool) (x : Fin 2 → AndInput) (b : Bool) :
    let l := (observe p x (result x b)).2.1
    (singleton p).restrict x = (fun _ => unpack l) ∧
    (singleton p).restrict (result x b) = (fun _ => l.out) := by
  constructor <;> funext i <;> obtain ⟨i,hi⟩ := i <;>
    have h : i = party p := Finset.mem_singleton.mp hi <;>
    subst i <;> cases p <;> rfl

theorem inner_bridge (p : Bool) (x : AndInput × AndInput) :
    jointPort p x = (G p x).pmf.bind fun z =>
      (simulateOT p z.2.1).map (fun v => (z.1, v)) := by
  let y := encode x
  have e : G p x = .coin (.pure (observe p y (result y false)))
      (.pure (observe p y (result y true))) := G_eq p y
  unfold jointPort
  rw [joint, PMF.map_bind, e, Draw.pmf, PMF.bind_bind]
  apply congrArg (PMF.bind (PMF.uniformOfFintype Bool))
  funext b
  rw [PMF.map_comp]
  have h := restricted p y b
  change ((ProbComp.eval (simulator (singleton p) ((singleton p).restrict y)
    ((singleton p).restrict (result y b)))).map _) = _
  rw [h.1, h.2]
  cases b <;> simp only [Draw.pmf, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind] <;> rfl

def realPMF (p : Bool) (q : Request) : PMF (Observation p) :=
  (F p q).pmf.bind fun z =>
    (jointPort p (andRequests q z.1)).map fun v => (v.1, z.2.1, v.2)

def idealPMF (p : Bool) (q : Request) : PMF (Observation p) :=
  (idealPort p q).pmf.bind fun z =>
    (simulate p z.2.1).pmf.bind fun v =>
      (simulateOT p v.2).map fun t => (z.1, v.1, t)

/-- Both parties' output shares, the complete local comparison view and
the actual Frontier OT view have the simulated joint law. -/
theorem seaf_joint (p : Bool) (q : Request) : realPMF p q = idealPMF p q := by
  let enrich := fun z : Outputs × Early × Late =>
    (simulateOT p z.2.2).map fun t => (z.1, z.2.1, t)
  have h := congrArg (fun d => PMF.bind d enrich) ((hybrid_certified p).joint_pmf q)
  simp only [hybrid, Draw.pmf_bind, Draw.pmf, PMF.bind_bind, PMF.pure_bind,
    PMF.bind_map, Function.comp_def, enrich] at h
  simpa only [realPMF, idealPMF, inner_bridge, PMF.map_bind, PMF.map_comp, Function.comp_def]
    using h

end Study.SEAF.Upstream
end
