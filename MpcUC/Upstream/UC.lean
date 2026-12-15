import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import MpcUC.GeoInteractive

/-!
# GEO Algorithm 2 in CSLib Frontier's call-bounded UC model

The outer machine has two private party ports. Its two fixed, independently
addressed subroutines are word OTs. All security statements here use the
upstream static-corruption model. They compare implementations of the OT
subroutines inside the same outer machine. No realization of an ideal MW
functionality or identification with the local passive model is assumed.

Receiver-output AND is a separate bit-level example. Its unmasked output
would disclose an intermediate bit if used in place of a shared product.
-/

set_option autoImplicit false
namespace Study.GEO.Lift.Upstream
open Cslib Cslib.Crypto.Protocols.UC

/-- A bit OT realization can be substituted inside the upstream AND protocol. -/
theorem receiver_and {Q R : Type} {π : Protocol 2 (OTInput Bool) (OTOutput Bool) Q R}
    (h : Realizes π (fot Bool)) :
    Realizes (compose ReceiverAnd.inOT π) ReceiverAnd.functionality :=
  Realizes.compose_trans ReceiverAnd.inOT_polyBounded h ReceiverAnd.realizes_receiverAnd

/-- Concrete closed example relative to the ideal SFE resource. -/
theorem receiver_and_sfe :
    Realizes (compose ReceiverAnd.inOT (compose (otInSFEHybrid Bool) (otSFE Bool).toProtocol))
      ReceiverAnd.functionality :=
  receiver_and (realizes_fot_of_otInSFEHybrid Bool)

abbrev Input := SFEInput StartLeak
abbrev Output := SFEOutput Word
abbrev Calls := multiPartySpec 2 2 (OTInput Word) (OTOutput Word)

/-- The first subroutine uses the reduced local share and the second uses
its half-modulus translate. Each computation has only one party's input. -/
def operand (p second : Bool) (l : StartLeak) : Bool :=
  let y := reduce l.B l.input
  bit l.B p (if second then hat l.B y else y)

def table (x : Bool) (m : Word) : OTMessages Word :=
  let t := offers x m
  ⟨t.1, t.2⟩

theorem select_eq (x y : Bool) (m : Word) :
    (table x m).select y = value x y - m :=
  transfer_correct x y m

def senderShare (l : StartLeak) (m n : Word) : Word :=
  let y := reduce l.B l.input
  m + delta l.B y - (offset l.B y - n)

/-- A partial delivery yields no receiver output. Either abort is visible. -/
def collect (r t : Option (OTOutput Word)) : Option Output :=
  match r, t with
  | some .aborted, _ | _, some .aborted => some .aborted
  | some (.delivered a), some (.delivered b) => some (.output (a - (0 - b)))
  | _, _ => none

/-- Sender masks are private samples from Fin 4. Both submissions are
write-once. P₀ can read its own share after sending. P₁ must poll after
both network deliveries. No party receives the other party's share. -/
def gate : MultiHybridProtocol 2 2 Input Output Unit Unit (OTInput Word) (OTOutput Word) :=
  fun _ _ => {
    State := Option Word
    init := pure none
    handle q state := match q with
      | .inl (0, .input l) => match state with
        | some _ => pure (none, state)
        | none => do
          let a ← ProbOracleComp.sample (ProbComp.unifFin 3)
          let b ← ProbOracleComp.sample (ProbComp.unifFin 3)
          let m := BitVec.ofNat 2 a.val
          let n := BitVec.ofNat 2 b.val
          let _ ← ProbOracleComp.query (spec := Calls)
            ⟨0, 0, .send (table (operand false false l) m)⟩
          let _ ← ProbOracleComp.query (spec := Calls)
            ⟨1, 0, .send (table (operand false true l) n)⟩
          return (none, some (senderShare l m n))
      | .inl (1, .input l) => do
        let _ ← ProbOracleComp.query (spec := Calls) ⟨0, 1, .choose (operand true false l)⟩
        let _ ← ProbOracleComp.query (spec := Calls) ⟨1, 1, .choose (operand true true l)⟩
        return (none, state)
      | .inl (0, .query) => pure (state.map SFEOutput.output, state)
      | .inl (1, .query) => do
        let r ← ProbOracleComp.query (spec := Calls) ⟨0, 1, .query⟩
        let t ← ProbOracleComp.query (spec := Calls) ⟨1, 1, .query⟩
        return (collect r t, state)
      | .inr () => pure ((), state) }

/-- At most two private samples and two subroutine calls per activation,
including on unreachable states. This is a call count, not a running time. -/
theorem gate_bounded : gate.PolyBounded 4 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 4, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · fin_cases i <;> cases x <;> cases s <;> first
      | exact .pure _ 4
      | exact (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 2
      | exact (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
          (Machine.isQueryBounded_sample (OracleComp.IsCostBounded.query _)).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ =>
          (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0
  · exact .pure _ 4

/-- Replacing both word OTs inside the gate preserves upstream UC emulation.
The same static corruption set applies to both sessions and the caller. -/
theorem replace_ot {Q R : Type} {π : Protocol 2 (OTInput Word) (OTOutput Word) Q R}
    {p : Polynomial Nat} (hb : π.PolyBounded p) (hπ : Realizes π (fot Word)) :
    Emulates (composeMulti gate π) (composeMulti gate (fot Word).toProtocol) :=
  Realizes.composeMulti gate_bounded hb (fot_polyBounded Word) hπ

/-- Both OTs can use the upstream SFE-to-OT construction. The ideal resource
on the left consists of two isolated copies of otSFE, not plain channels. -/
theorem replace_ot_sfe :
    Emulates (composeMulti gate (compose (otInSFEHybrid Word) (otSFE Word).toProtocol))
      (composeMulti gate (fot Word).toProtocol) :=
  replace_ot (compose_polyBounded (otInSFEHybrid_polyBounded Word)
    (fsfe_polyBounded (otEvalFn Word))) (realizes_fot_of_otInSFEHybrid Word)

/-- Receiver poll after the first release, then the sender and receiver
polls after both releases. -/
abbrev Trace := Option Output × Option Output × Option Output

abbrev Ports := protocolSpec 2 Input Output
  (MultiNetQ 2 Unit (RoutedNetQ 2 (OTInput Word) OTBackdoor))
  (Unit ⊕ RoutedNetR (OTOutput Word) OTBackdoorReply)

/-- Honest inputs and a specific non-aborting schedule, run on the linked
machine itself. The first delivery is followed by a premature poll. -/
def honest (κ : Nat) (q : Wide) : ProbComp Trace :=
  (composeMulti gate (fot Word).toProtocol κ ∅).run do
    let _ ← ProbOracleComp.query (spec := Ports) (.inl (0, .input (localInput false q)))
    let _ ← ProbOracleComp.query (spec := Ports) (.inl (1, .input (localInput true q)))
    let _ ← ProbOracleComp.query (spec := Ports) (.inr (.sub 0 (.inr .deliver)))
    let early ← ProbOracleComp.query (spec := Ports) (.inl (1, .query))
    let _ ← ProbOracleComp.query (spec := Ports) (.inr (.sub 1 (.inr .deliver)))
    let s ← ProbOracleComp.query (spec := Ports) (.inl (0, .query))
    let r ← ProbOracleComp.query (spec := Ports) (.inl (1, .query))
    return (early, s, r)

def delivered (o : Outputs) : Trace := (none, some (.output o.1), some (.output o.2))

-- Expose one linked transition at a time. The independent OT states use
-- the same Fin 2 indices as the protocol's two subroutine calls.
private abbrev network (κ : Nat) := composeMulti gate (fot Word).toProtocol κ ∅
private abbrev Store := Fin 2 → OTState Word
private def initial : Store :=
  Fin.cons ({} : OTState Word) (Fin.cons ({} : OTState Word) (fun i => Fin.elim0 i))

private theorem hinit (κ : Nat) : (network κ).init = pure (none, initial) := rfl

private def sent (l : StartLeak) (m n : Word) : Store :=
  Function.update (Function.update initial 0 {senderMsgs := some (table (operand false false l) m)})
    1 {senderMsgs := some (table (operand false true l) n)}

private def chosen (s : Store) (l : StartLeak) : Store :=
  Function.update (Function.update s 0 {s 0 with receiverChoice := some (operand true false l)})
    1 {s 1 with receiverChoice := some (operand true true l)}

private def release (s : Store) (i : Fin 2) : Store :=
  Function.update s i {s i with delivered := true}

private theorem putSender (κ : Nat) (l : StartLeak) :
    ((network κ).handle (.inl (0, .input l))).run (none, initial) =
      (do
        let a ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let b ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let m := BitVec.ofNat 2 a.val
        let n := BitVec.ofNat 2 b.val
        return (none, some (senderShare l m n), sent l m n)) := rfl

private theorem putReceiver (κ : Nat) (x y : StartLeak) (m n : Word) (w : Option Word) :
    ((network κ).handle (.inl (1, .input y))).run (w, sent x m n) =
      pure (none, w, chosen (sent x m n) y) := rfl

private theorem releaseFirst (κ : Nat) (x y : StartLeak) (m n : Word) (w : Option Word) :
    ((network κ).handle (.inr (.sub 0 (.inr .deliver)))).run (w, chosen (sent x m n) y) =
      pure (.inr (.inr .ack), w, release (chosen (sent x m n) y) 0) := rfl

private theorem releaseSecond (κ : Nat) (x y : StartLeak) (m n : Word) (w : Option Word) :
    ((network κ).handle (.inr (.sub 1 (.inr .deliver)))).run (w, release (chosen (sent x m n) y) 0) =
      pure (.inr (.inr .ack), w, release (release (chosen (sent x m n) y) 0) 1) := rfl

private theorem pollSender (κ : Nat) (w : Option Word) (s : Store) :
    ((network κ).handle (.inl (0, .query))).run (w, s) =
      pure (w.map SFEOutput.output, w, s) := rfl

private theorem pollReceiver (κ : Nat) (w : Option Word) (s : Store) :
    ((network κ).handle (.inl (1, .query))).run (w, s) =
      pure (collect (s 0).receiverOutput (s 1).receiverOutput, w, s) := by
  have h : Function.update (Function.update s 0 (s 0)) 1 (s 1) = s := by
    funext i
    fin_cases i <;> rfl
  change (pure (collect (s 0).receiverOutput (s 1).receiverOutput, w,
      Function.update (Function.update s 0 (s 0)) 1 (s 1)) :
        ProbOracleComp OracleSpec.empty (Option Output × Option Word × Store)) = _
  rw [h]

/-- Exact agreement of programs, including the two independent sampler calls. -/
theorem honest_trace (κ : Nat) (q : Wide) :
    honest κ q = (do
      let m ← ProbComp.unifFin 3
      let n ← ProbComp.unifFin 3
      return delivered (Lift.run false q (BitVec.ofNat 2 m.val) (BitVec.ofNat 2 n.val)).1) := by
  simp only [honest, Machine.run, Machine.link, hinit, Machine.runFrom_bind,
    Machine.runFrom_pure, Machine.runFrom_query]
  erw [ProbOracleComp.sample_pure, pure_bind, putSender]
  rw [← bind_pure_comp]
  simp only [bind_assoc, pure_bind, Machine.closeProgram_bind, Machine.closeProgram_sample]
  refine congrArg (fun k : Fin 4 → ProbComp Trace => ProbComp.unifFin 3 >>= k) ?_
  funext a
  refine congrArg (fun k : Fin 4 → ProbComp Trace => ProbComp.unifFin 3 >>= k) ?_
  funext b
  erw [putReceiver, Machine.closeProgram_pure, pure_bind]
  erw [releaseFirst, Machine.closeProgram_pure, pure_bind, pollReceiver,
    Machine.closeProgram_pure, pure_bind, releaseSecond, Machine.closeProgram_pure,
    pure_bind, pollSender, Machine.closeProgram_pure, pure_bind, pollReceiver,
    Machine.closeProgram_pure, pure_bind]
  rfl

/-- Every supported trace on this schedule with valid inputs has an empty
premature poll and two shares reconstructing the prescribed integer MW. -/
theorem honest_correct (κ : Nat) (q : Wide) (t : Trace)
    (h : t ∈ (honest κ q).eval.support) :
    ∃ o, t = delivered o ∧ Lift.post q o := by
  rw [honest_trace] at h
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at h
  obtain ⟨m, _, n, _, ht⟩ := h
  exact ⟨_, ht, Interactive.complete_correct false q
    (BitVec.ofNat 2 m.val) (BitVec.ofNat 2 n.val)⟩

end Study.GEO.Lift.Upstream
