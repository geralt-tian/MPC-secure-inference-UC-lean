import MpcUC.Upstream.UC
import MpcUC.Upstream.Distribution

/-!
# GEO Algorithm 2: the actual two-OT run and the local law

For the honest seven-command schedule of `Upstream.honest`, retain the
three poll answers and project one party's view from the linked machine's
final state. Read only the sender's submissions or the receiver's choices
and delivered messages. This is an analytical projection, not a new public
port. The theorem couples the view to both outputs on this fixed schedule.
It does not transfer an arbitrary interactive security theorem across models.
-/

set_option autoImplicit false
namespace Study.GEO.Lift.Upstream
open Cslib Cslib.Crypto.Protocols.UC PortUC

abbrev Transcript := Trace × Option (First × Last)
abbrev Transfers := Fin 2 → OTState Word

/-- Both offers are read verbatim. The first element of each offer is
the negative mask, so the sender's randomness can also be recovered. -/
def senderView (l : StartLeak) (out : Word) (a b : OTMessages Word) : First × Last :=
  let m := 0 - a.m₀
  let n := 0 - b.m₀
  let y := reduce l.B l.input
  (⟨l, .sender (operand false false l) m (a.m₀, a.m₁), m + delta l.B y⟩,
   ⟨.sender (operand false true l) n (b.m₀, b.m₁), offset l.B y - n, out⟩)

/-- The receiver sees the choices and selected values, never the other entries. -/
def receiverView (l : StartLeak) (out : Word) (x y : Bool) (r t : Word) : First × Last :=
  (⟨l, .receiver x r, r + 0⟩, ⟨.receiver y t, 0 - t, out⟩)

/-- Project a single party's record. Missing or aborted observations
remain explicit. Only the corresponding party's final poll is inspected. -/
def localView (p : Bool) (l : StartLeak) (polls : Trace) (s : Transfers) :
    Option (First × Last) :=
  if p then
    match polls.2.2, (s 0).receiverChoice, (s 1).receiverChoice,
        (s 0).receiverOutput, (s 1).receiverOutput with
    | some (.output out), some x, some y, some (.delivered r), some (.delivered t) =>
      some (receiverView l out x y r t)
    | _, _, _, _, _ => none
  else
    match polls.2.1, (s 0).senderMsgs, (s 1).senderMsgs with
    | some (.output out), some a, some b => some (senderView l out a b)
    | _, _, _ => none

private abbrev linked (κ : Nat) := composeMulti gate (fot Word).toProtocol κ ∅

private def remaining (q : Wide) : ProbOracleComp Ports Trace := do
  let _ ← ProbOracleComp.query (spec := Ports) (.inl (1, .input (localInput true q)))
  let _ ← ProbOracleComp.query (spec := Ports) (.inr (.sub 0 (.inr .deliver)))
  let early ← ProbOracleComp.query (spec := Ports) (.inl (1, .query))
  let _ ← ProbOracleComp.query (spec := Ports) (.inr (.sub 1 (.inr .deliver)))
  let s ← ProbOracleComp.query (spec := Ports) (.inl (0, .query))
  let r ← ProbOracleComp.query (spec := Ports) (.inl (1, .query))
  return (early, s, r)

def script (q : Wide) : ProbOracleComp Ports Trace := do
  let _ ← ProbOracleComp.query (spec := Ports) (.inl (0, .input (localInput false q)))
  remaining q

/-- The exact schedule used by the existing honest client. -/
theorem script_eq (κ : Nat) (q : Wide) :
    (composeMulti gate (fot Word).toProtocol κ ∅).run (script q) = honest κ q := rfl

/-- Instrumentation keeps the real responses and one local projection.
Both arise from the same execution against Frontier's two isolated OTs. -/
def recorded (κ : Nat) (p : Bool) (q : Wide) : ProbComp Transcript :=
  Machine.closeProgram do
    let s ← ProbOracleComp.sample (linked κ).init
    let z ← (linked κ).runFrom (script q) s
    return (z.1, localView p (localInput p q) z.1 z.2.2)

theorem forget_view (κ : Nat) (p : Bool) (q : Wide) :
    Prod.fst <$> recorded κ p q = honest κ q := by
  rw [← script_eq, recorded, ← Machine.closeProgram_map, Machine.run, Machine.link]
  simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- Display the local record alongside the three poll answers. -/
def render (z : Outputs × First × Last) : Transcript := (delivered z.1, some z.2)

private def emptyStore : Transfers :=
  Fin.cons ({} : OTState Word) (Fin.cons ({} : OTState Word) (fun i => Fin.elim0 i))

private def sentState (l : StartLeak) (m n : Word) : Option Word × Transfers :=
  (some (senderShare l m n),
   Function.update (Function.update emptyStore 0 {senderMsgs := some (table (operand false false l) m)})
     1 {senderMsgs := some (table (operand false true l) n)})

private theorem submit (κ : Nat) (l : StartLeak) :
    ((linked κ).handle (.inl (0, .input l))).run (none, emptyStore) =
      (do
        let a ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let b ← ProbOracleComp.sample (ProbComp.unifFin 3)
        return (none, sentState l (BitVec.ofNat 2 a.val) (BitVec.ofNat 2 b.val))) := rfl

private def ready (q : Wide) (m n : Word) (u v : Bool) : Transfers :=
  let x := localInput false q
  let y := localInput true q
  Fin.cons (⟨some (table (operand false false x) m), some (operand true false y), u, false⟩ : OTState Word)
    (Fin.cons ⟨some (table (operand false true x) n), some (operand true true y), v, false⟩
    (fun i => Fin.elim0 i))

private theorem setup (κ : Nat) (q : Wide) (m n : Word) :
    ((linked κ).handle (.inl (1, .input (localInput true q)))).run
      (sentState (localInput false q) m n) =
      pure (none, some (senderShare (localInput false q) m n), ready q m n false false) := by
  have hr (s : Transfers) : s =
      Fin.cons (s 0) (Fin.cons (s 1) (fun i => Fin.elim0 i)) := by
    funext i
    fin_cases i <;> rfl
  let s := (sentState (localInput false q) m n).2
  let y := localInput true q
  let z := Function.update (Function.update s 0 {s 0 with receiverChoice := some (operand true false y)})
      1 {s 1 with receiverChoice := some (operand true true y)}
  have hz : z = ready q m n false false := hr z
  rw [← hz]
  rfl

private theorem release (κ : Nat) (q : Wide) (m n : Word) (a : Option Word) (i : Fin 2) :
    ((linked κ).handle (.inr (.sub i (.inr .deliver)))).run (a, ready q m n (i == 1) false) =
      pure (.inr (.inr .ack), a, ready q m n true (i == 1)) := by
  let s := ready q m n (i == 1) false
  have hz : Function.update s i {s i with delivered := true} = ready q m n true (i == 1) := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← hz]
  fin_cases i <;> rfl

private theorem poll (κ : Nat) (a : Option Word) (s : Transfers) :
    ((linked κ).handle (.inl (1, .query))).run (a, s) =
      pure (collect (s 0).receiverOutput (s 1).receiverOutput, a, s) := by
  have h : Function.update (Function.update s 0 (s 0)) 1 (s 1) = s := by
    funext i
    fin_cases i <;> rfl
  change (pure (collect (s 0).receiverOutput (s 1).receiverOutput, a,
      Function.update (Function.update s 0 (s 0)) 1 (s 1)) :
        ProbOracleComp OracleSpec.empty (Option Output × Option Word × Transfers)) = _
  rw [h]

private theorem own (κ : Nat) (a : Option Word) (s : Transfers) :
    ((linked κ).handle (.inl (0, .query))).run (a, s) =
      pure (a.map SFEOutput.output, a, s) := rfl

private theorem tail_state (κ : Nat) (q : Wide) (m n : Word) :
    (linked κ).runFrom (remaining q) (sentState (localInput false q) m n) =
      pure (delivered (Lift.run false q m n).1, some (senderShare (localInput false q) m n),
        ready q m n true true) := by
  unfold remaining
  erw [Machine.runFrom_bind, Machine.runFrom_query, setup, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, release κ q m n _ 0, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, poll, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, release κ q m n _ 1, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, own, pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, poll, pure_bind,
    Machine.runFrom_pure]
  rfl

private theorem tail_view (κ : Nat) (p : Bool) (q : Wide) (m n : Word) :
    (do
      let z ← (linked κ).runFrom (remaining q) (sentState (localInput false q) m n)
      return (z.1, localView p (localInput p q) z.1 z.2.2)) =
      (pure (render (Lift.run p q m n)) : ProbOracleComp OracleSpec.empty Transcript) := by
  erw [tail_state, pure_bind]
  cases p
  · have mask (x : Word) : (0 : Word) - (0 - x) = x := BitVec.neg_neg
    change (pure (delivered (Lift.run false q m n).1, some (senderView (localInput false q)
      (senderShare (localInput false q) m n)
      (table (operand false false (localInput false q)) m)
      (table (operand false true (localInput false q)) n))) :
      ProbOracleComp OracleSpec.empty Transcript) = _
    simp only [senderView, table, offers, mask]
    rfl
  · rfl

/-- Program equality before taking probabilities. Both transcripts depend
on the exact two masks drawn by the sender in `gate`. -/
theorem recorded_trace (κ : Nat) (p : Bool) (q : Wide) :
    recorded κ p q = (do
      let a ← ProbComp.unifFin 3
      let b ← ProbComp.unifFin 3
      return render (Lift.run p q (BitVec.ofNat 2 a.val) (BitVec.ofNat 2 b.val))) := by
  have hi : (linked κ).init = pure (none, emptyStore) := rfl
  simp only [recorded, script, hi, Machine.runFrom_bind, Machine.runFrom_query]
  erw [ProbOracleComp.sample_pure, pure_bind, submit]
  simp only [bind_assoc, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_sample]
  refine congrArg (fun k : Fin 4 → ProbComp Transcript => ProbComp.unifFin 3 >>= k) ?_
  funext a
  refine congrArg (fun k : Fin 4 → ProbComp Transcript => ProbComp.unifFin 3 >>= k) ?_
  funext b
  rw [← Machine.closeProgram_bind, tail_view, Machine.closeProgram_pure]

/-- The sender samples Fin 4. Its actual conversion to a two-bit word
has the same law as the local library's two independent coin flips. -/
theorem word_pmf :
    (ProbComp.unifFin 3).eval.map (fun i => BitVec.ofNat 2 i.val) = (uniform 2).pmf := by
  let e : Fin 4 ≃ Word :=
    ⟨fun i => BitVec.ofNat 2 i.val, fun w => w.toFin,
      by intro i; fin_cases i <;> rfl, by intro x; exact (BitVec.ofNat_toNat 2 x).trans (BitVec.setWidth_eq x)⟩
  rw [ProbComp.eval_unifFin, uniform_pmf_eq]
  exact Cslib.Probability.PMF.uniformOfFintype_map_equiv e

/-- Joint law of the poll answers and one party's two OT records. The
map keeps both output shares and records a failed early poll explicitly. -/
theorem recorded_pmf (κ : Nat) (p : Bool) (q : Wide) :
    (recorded κ p q).eval = (Lift.service p q).pmf.map render := by
  rw [recorded_trace]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, Lift.service, Draw.pmf_bind,
    Draw.pmf, ← word_pmf, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]

/-- Read completed outputs and the two records. Keep an explicit failure
case for a missing record, an unexpected early reply or an abort. -/
def extract : Transcript → Option (Outputs × First × Last)
  | ((none, some (.output x), some (.output y)), some v) => some ((x,y),v)
  | _ => none

/-- The projection is lossless on honest runs and has the local joint law. -/
theorem extracted_pmf (κ : Nat) (p : Bool) (q : Wide) :
    (recorded κ p q).eval.map extract = (Lift.service p q).pmf.map some := by
  rw [recorded_pmf, PMF.map_comp]
  rfl

/-- An exact simulator for this projection. Its sole inputs are the
observed party's public parameters, its local word and its own output share. -/
theorem recorded_simulation (κ : Nat) (p : Bool) (q : Wide) :
    (recorded κ p q).eval = (Lift.sample q).pmf.bind (fun o =>
      (Lift.simulate p (localInput p q, atParty p o)).pmf.map
        (fun v => (delivered o, some v))) := by
  rw [recorded_pmf, (Lift.certified p).joint_pmf q]
  simp only [combinedIdeal, Draw.pmf_bind, Draw.pmf, PMF.bind_bind, PMF.pure_bind,
    PMF.map_bind, PMF.map_comp, Function.comp_def, render]

/-- Forgetting the local view gives the full distribution of the
original honest client's three polls, including the uniform output mask. -/
theorem honest_pmf (κ : Nat) (q : Wide) :
    (honest κ q).eval = (Lift.sample q).pmf.map delivered := by
  rw [← forget_view κ false, ProbComp.eval_map, recorded_simulation, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  change ((Lift.sample q).pmf.bind fun o =>
    (Lift.simulate false (localInput false q, atParty false o)).pmf.map
      (Function.const _ (delivered o))) = _
  simp only [PMF.map_const]
  rfl

end Study.GEO.Lift.Upstream
