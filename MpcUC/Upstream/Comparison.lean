import MpcUC.Upstream.Run
import MpcUC.Upstream.GeoTrace
import MpcUC.Upstream.RawGate

/-!
GEO Algorithm 2 on one accepted, non-aborting schedule. We compare actual
Frontier machine runs, including a premature poll and both final private
polls. We separately compare the passive record on that schedule. The raw
gate can release the sender's output immediately. RawGate.timing_advantage
explains why these identities cannot transfer interactive UC security to
the independently scheduled OT gate.
-/
set_option autoImplicit false
noncomputable section
namespace Study.GEO.Lift.Upstream.Comparison

open Cslib Cslib.Crypto.Protocols.UC PortUC
open PortUC.Bridge.Staged (server client run_honest probeTrace probe_trace index)

abbrev StageTrace := Bridge.Staged.Trace First Last Word
abbrev stage := server Wide.decode Lift.service

/-- A staged poll reports a word. The raw gate uses the SFE output tag. -/
def polls (z : StageTrace) : Trace :=
  (z.2.1.map SFEOutput.output, z.2.2.2.1.map SFEOutput.output,
   z.2.2.2.2.map SFEOutput.output)

/-- The default staged client polls the sender early, whereas the raw
script polls the receiver early. Both get none in the compared runs. -/
theorem client_polls (κ : Nat) (p : Bool) (q : Wide) :
    (((stage.protocol κ ∅).run
      (client p (localInput false q) (localInput true q))).eval.map polls) =
        (honest κ q).eval := by
  rw [run_honest, Bridge.Staged.honest_trace _ _ _ _ _ (Wide.decode_localInput q),
    Draw.pmf_map, PMF.map_comp, ← forget_view κ p q, ProbComp.eval_map,
    recorded_pmf, PMF.map_comp]
  rfl

/-- The observable output law is exactly the uniformly masked target. -/
theorem client_target (κ : Nat) (p : Bool) (q : Wide) :
    (((stage.protocol κ ∅).run
      (client p (localInput false q) (localInput true q))).eval.map polls) =
        (Lift.sample q).pmf.map delivered :=
  (client_polls κ p q).trans (honest_pmf κ q)

/-- Preserve both staged records whenever they are present. -/
def toRaw (z : StageTrace) : Transcript :=
  (polls z, match z.1, z.2.2.1 with
    | .early (some e), .late (some t) => some (e,t)
    | _, _ => none)

/-- Read the entire staged trace from the recorded terminal OT state.
A missing observation, abort or unexpected poll yields none. -/
def fromRaw (r : Transcript) : Option StageTrace :=
  (extract r).map fun z =>
    (.early (some z.2.1), none, .late (some z.2.2), some z.1.1, some z.1.2)

/-- The probe flag enables the observer in the staged server. On the raw
side we instrument an honest execution by reading only p's projection. -/
theorem probe_recorded (κ : Nat) (C : Finset (Fin 2)) (p : Bool)
    (hp : index p ∈ C) (q : Wide) :
    (probeTrace Wide.decode Lift.service C p (localInput false q)
      (localInput true q)).pmf.map toRaw = (recorded κ p q).eval := by
  rw [probe_trace _ _ _ _ _ _ (Wide.decode_localInput q), Draw.pmf_map, recorded_pmf,
    PMF.map_comp]
  simp only [Function.comp_def, Bridge.Staged.render, hp, ↓reduceIte]
  rfl

/-- In the reverse direction no mass is lost by the partial decoder. -/
theorem recorded_probe (κ : Nat) (C : Finset (Fin 2)) (p : Bool)
    (hp : index p ∈ C) (q : Wide) :
    (recorded κ p q).eval.map fromRaw =
      (probeTrace Wide.decode Lift.service C p (localInput false q)
        (localInput true q)).pmf.map some := by
  rw [probe_trace _ _ _ _ _ _ (Wide.decode_localInput q), Draw.pmf_map, recorded_pmf,
    PMF.map_comp, PMF.map_comp]
  simp only [Function.comp_def, Bridge.Staged.render, hp, ↓reduceIte]
  rfl

abbrev StageAPI := Bridge.Staged.API StartLeak Word First Last

/-- Match the raw script's early receiver poll exactly. The two network
commands correspond to the first and second OT releases on that script. -/
def receiverClient (p : Bool) (q : Wide) : ProbOracleComp StageAPI StageTrace := do
  let _ ← ProbOracleComp.query (spec := StageAPI) (.inl (0, .submit (localInput false q)))
  let _ ← ProbOracleComp.query (spec := StageAPI) (.inl (1, .submit (localInput true q)))
  let first ← ProbOracleComp.query (spec := StageAPI) (.inr (.start p))
  let early ← ProbOracleComp.query (spec := StageAPI) (.inl (1, .poll))
  let last ← ProbOracleComp.query (spec := StageAPI) (.inr .finish)
  let l ← ProbOracleComp.query (spec := StageAPI) (.inl (0, .poll))
  let r ← ProbOracleComp.query (spec := StageAPI) (.inl (1, .poll))
  return (first,early,last,l,r)

/-- Evaluation at the direct machine ports. In particular, C enables a
probe but is not an instruction to change either party's submitted data. -/
theorem receiver_trace (κ : Nat) (C : Finset (Fin 2)) (p : Bool) (q : Wide) :
    ((stage.protocol κ C).run (receiverClient p q)).eval =
      (probeTrace Wide.decode Lift.service C p (localInput false q)
        (localInput true q)).pmf := by
  let x := localInput false q
  let y := localInput true q
  let saved : Bridge.Staged.State StartLeak Word Last := .waiting C (some x) (some y)
  let initial : (stage.protocol κ C).State := stage.init C
  have hi : (stage.protocol κ C).init.eval = PMF.pure initial := rfl
  let left (i : Fin 2) (cmd : Bridge.Staged.Cmd StartLeak) (s : (stage.protocol κ C).State) :
      Option Word × (stage.protocol κ C).State := stage.party i cmd s
  let right (b : Bridge.Staged.Net) (s : (stage.protocol κ C).State) :
      PMF (Bridge.Staged.Reply First Last × (stage.protocol κ C).State) := (stage.net b s).pmf
  have partyLaw (i : Fin 2) (cmd : Bridge.Staged.Cmd StartLeak) (s : (stage.protocol κ C).State) :
      Machine.closeEval (((stage.protocol κ C).handle (.inl (i,cmd))).run s) =
        PMF.pure (left i cmd s) := Machine.closeEval_pure _
  have netLaw (b : Bridge.Staged.Net) (s : (stage.protocol κ C).State) :
      Machine.closeEval (((stage.protocol κ C).handle (.inr b)).run s) =
        right b s :=
    (Machine.closeEval_sample (stage.net b s).sample).trans (Draw.sample_eval _)
  have run : ((stage.protocol κ C).run (receiverClient p q)).eval =
      (stage.net (.start p) saved).pmf.bind fun r =>
        let early := stage.party 1 .poll r.2
        (stage.net .finish early.2).pmf.map fun t =>
          let u := stage.party 0 .poll t.2
          let v := stage.party 1 .poll u.2
          (r.1, early.1, t.1, u.1, v.1) := by
    rw [Machine.eval_run_eq_bind_closeEval, hi]
    rw [PMF.pure_bind]
    simp only [receiverClient, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
      Machine.closeEval_bind, Machine.closeEval_pure, partyLaw, netLaw, PMF.pure_bind,
      PMF.map_bind, PMF.pure_map]
    rfl
  rw [run, probe_trace _ _ _ _ _ _ (Wide.decode_localInput q), Draw.pmf_map]
  have h : Bridge.Staged.request Wide.decode (some x) (some y) = some q :=
    Wide.decode_localInput q
  by_cases hp : index p ∈ C <;>
    simp only [stage, server, saved, Bridge.Staged.net, h, hp, ↓reduceIte,
      Draw.pmf_map, PMF.bind_map, Function.comp_def, Bridge.Staged.party, Draw.pmf,
      PMF.pure_map] <;>
    simp only [PMF.map, Function.comp_def, Bridge.Staged.render, hp, ↓reduceIte,
      Bridge.Staged.success] <;> rfl

/-- On the matched schedule, both programs now poll the same parties in
the same order and retain the two private final outputs jointly. -/
theorem receiver_polls (κ : Nat) (p : Bool) (q : Wide) :
    ((stage.protocol κ ∅).run (receiverClient p q)).eval.map polls = (honest κ q).eval := by
  rw [receiver_trace, Bridge.Staged.probe_empty, ← run_honest _ _ κ]
  exact client_polls κ p q

/-- For the enabled passive probe the full trace, including both network
events and all three poll answers, can be reconstructed from the raw run. -/
theorem receiver_recorded (κ : Nat) (C : Finset (Fin 2)) (p : Bool)
    (hp : index p ∈ C) (q : Wide) :
    ((stage.protocol κ C).run (receiverClient p q)).eval.map some =
      (recorded κ p q).eval.map fromRaw := by
  rw [receiver_trace, recorded_probe κ C p hp]

/-- UC applies to the staged server. The connection to the raw gate is an
equality of projected laws for valid inputs on this particular schedule. -/
theorem certified_alignment :
    Realizes stage.protocol (server Wide.decode Lift.spec.ideal).functionality ∧
      ∀ (κ : Nat) (p : Bool) (q : Wide),
        ((stage.protocol κ ∅).run (receiverClient p q)).eval.map polls = (honest κ q).eval :=
  ⟨Study.GEO.Staged.alg2, receiver_polls⟩

def senderOnly (l : StartLeak) : ProbOracleComp StageAPI Bool := do
  let _ ← ProbOracleComp.query (spec := StageAPI) (.inl (0, .submit l))
  let out ← ProbOracleComp.query (spec := StageAPI) (.inl (0, .poll))
  return out.isSome

/-- The equality of poll observations does not extend to this shorter
schedule. With only the sender present, the staged machine waits and the
raw machine replies. This compares schedules with different port types. -/
theorem sender_timing (κ : Nat) (l : StartLeak) :
    ((stage.protocol κ ∅).run (senderOnly l)).eval = PMF.pure false ∧
      RawGate.firstPoll RawGate.raw κ ∅ l = PMF.pure true := by
  refine ⟨?_, RawGate.raw_early κ ∅ (by simp) l⟩
  let initial : (stage.protocol κ ∅).State := stage.init ∅
  have hi : (stage.protocol κ ∅).init.eval = PMF.pure initial := rfl
  let call (cmd : Bridge.Staged.Cmd StartLeak) (s : (stage.protocol κ ∅).State) :
      Option Word × (stage.protocol κ ∅).State := stage.party 0 cmd s
  have step (cmd : Bridge.Staged.Cmd StartLeak) (s : (stage.protocol κ ∅).State) :
      Machine.closeEval (((stage.protocol κ ∅).handle (.inl (0,cmd))).run s) =
        PMF.pure (call cmd s) := Machine.closeEval_pure _
  rw [Machine.eval_run_eq_bind_closeEval, hi, PMF.pure_bind]
  simp only [senderOnly, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    Machine.closeEval_bind, Machine.closeEval_pure, step, PMF.pure_bind, PMF.pure_map]
  rfl

end Study.GEO.Lift.Upstream.Comparison
