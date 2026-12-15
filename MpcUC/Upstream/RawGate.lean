import MpcUC.Upstream.UC

/-!
The two-OT gate permits the sender to read its output immediately after
submitting its own input. This differs from an ideal service which withholds
outputs until both inputs arrive. The distinction uses two honest private
calls, no network actions and no access to any secret beyond output presence.
-/
set_option autoImplicit false
namespace Study.GEO.Lift.Upstream.RawGate
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

abbrev raw := composeMulti gate (fot Word).toProtocol

variable {N R U V : Type}

/-- Only the presence of a sender response is tested. -/
def early (x : StartLeak) : Environment 2 Input Output U V :=
  fun _ _ => do
    let _ ← queryParty 0 (.input x)
    let r ← queryParty 0 .query
    return r.isSome

theorem early_bounded (x : StartLeak) :
    (early (U:=U) (V:=V) x).PolyBounded 2 := by
  intro κ z
  rw [Polynomial.eval_ofNat]
  exact (OracleComp.IsCostBounded.query _).bind fun _ =>
    (OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0

/-- Only the protocol is activated by honest private calls. This experiment
has the same law for every simulator, including randomized simulators. -/
noncomputable def firstPoll (π : Protocol 2 Input Output N R)
    (κ : Nat) (C : Finset (Fin 2)) (x : StartLeak) : PMF Bool :=
  (π κ C).init.eval.bind fun s =>
    (Machine.closeEval (((π κ C).handle (.inl (0, .input x))).run s)).bind fun a =>
      (Machine.closeEval (((π κ C).handle (.inl (0, .query))).run a.2)).bind fun r =>
        PMF.pure r.1.isSome

theorem early_eval (π : Protocol 2 Input Output N R)
    (A : ExecAdversary 2 Input Output N R U V) (κ : Nat)
    (C : Finset (Fin 2)) (h : 0 ∉ C) (x : StartLeak) (z : List Bool) :
    (exec π A C (early x) κ z).eval = firstPoll π κ C x := by
  have hi : (execMachine π A κ C).init.eval =
      (π κ C).init.eval.bind fun s => (A κ C).init.eval.bind fun t => PMF.pure (t, s) := by
    change (((π κ C).init >>= fun s => (A κ C).init >>= fun t => pure (t, s)) :
      ProbComp ((A κ C).State × (π κ C).State)).eval = _
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rw [exec, Machine.eval_run_eq_bind_closeEval, hi]
  simp only [early, queryParty, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, execMachine_handle_inl_of_notMem π A κ C h,
    Machine.closeEval_bind, Machine.closeEval_pure, Machine.closeEval_map, PMF.map_bind,
    PMF.pure_map, PMF.bind_map, Function.comp_def, firstPoll]
  erw [PMF.bind_bind]
  refine congrArg (PMF.bind _) ?_
  funext s
  erw [PMF.bind_bind]
  refine Eq.trans ?_ (PMF.bind_const (A κ C).init.eval _)
  refine congrArg (PMF.bind _) ?_
  funext t
  erw [PMF.pure_bind]

private abbrev Store := Fin 2 → OTState Word

private def initial : Store :=
  Fin.cons ({} : OTState Word) (Fin.cons ({} : OTState Word) (fun i => Fin.elim0 i))

private def sent (l : StartLeak) (m n : Word) : Store :=
  Function.update (Function.update initial 0 {senderMsgs := some (table (operand false false l) m)})
    1 {senderMsgs := some (table (operand false true l) n)}

private theorem submit (κ : Nat) (C : Finset (Fin 2)) (h : 0 ∉ C) (l : StartLeak) :
    ((raw κ C).handle (.inl (0, .input l))).run (none, initial) =
      (do
        let a ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let b ← ProbOracleComp.sample (ProbComp.unifFin 3)
        let m := BitVec.ofNat 2 a.val
        let n := BitVec.ofNat 2 b.val
        return (none, some (senderShare l m n), sent l m n)) := by
  have hc : C = ∅ ∨ C = {1} := by
    by_cases h1 : 1 ∈ C
    · right
      ext i
      fin_cases i <;> simp [h, h1]
    · left
      ext i
      fin_cases i <;> simp [h, h1]
  rcases hc with rfl | rfl <;> rfl

private theorem poll (κ : Nat) (C : Finset (Fin 2)) (w : Word) (s : Store) :
    ((raw κ C).handle (.inl (0, .query))).run (some w, s) =
      pure (some (.output w), some w, s) := rfl

theorem raw_early (κ : Nat) (C : Finset (Fin 2)) (h : 0 ∉ C) (x : StartLeak) :
    firstPoll raw κ C x = PMF.pure true := by
  have hi : (raw κ C).init.eval = PMF.pure (none, initial) := rfl
  erw [firstPoll, hi, PMF.pure_bind, submit κ C h, Machine.closeEval_bind, PMF.bind_bind]
  simp only [Machine.closeEval_bind, Machine.closeEval_pure, PMF.bind_bind, PMF.pure_bind]
  let coins := Machine.closeEval (ProbOracleComp.sample (ProbComp.unifFin 3))
  refine Eq.trans ?_ (PMF.bind_const coins _)
  refine congrArg (PMF.bind _) ?_
  funext a
  refine Eq.trans ?_ (PMF.bind_const coins _)
  refine congrArg (PMF.bind _) ?_
  funext b
  erw [poll, Machine.closeEval_pure, PMF.pure_bind]
  rfl

theorem fsfe_waits (f : (Fin 2 → StartLeak) → Fin 2 → Word)
    (κ : Nat) (C : Finset (Fin 2)) (x : StartLeak) :
    firstPoll (fsfe f).toProtocol κ C x = PMF.pure false := by
  have hi : ((fsfe f).toProtocol κ C).init.eval = PMF.pure ({} : SFEState 2 StartLeak) := rfl
  have inp (u : Input) (s : SFEState 2 StartLeak) :
      (((fsfe f).toProtocol κ C).handle (.inl (0, u))).run s =
        pure (SFEState.input f 0 u s) := rfl
  erw [firstPoll, hi, PMF.pure_bind, inp, Machine.closeEval_pure,
    PMF.pure_bind, inp, Machine.closeEval_pure, PMF.pure_bind]
  rfl

/-- The gap is exactly one even with a statically corrupted receiver.
No receiver or network action occurs in the two-call experiment. -/
theorem timing_advantage (F : IdealFunctionality 2 Input Output N R)
    (C : Finset (Fin 2)) (h : 0 ∉ C) (x : StartLeak)
    (A : ExecAdversary 2 Input Output
      (MultiNetQ 2 Unit (RoutedNetQ 2 (OTInput Word) OTBackdoor))
      (Unit ⊕ RoutedNetR (OTOutput Word) OTBackdoorReply) U V)
    (S : ExecAdversary 2 Input Output N R U V) (κ : Nat)
    (waits : firstPoll F.toProtocol κ C x = PMF.pure false) :
    advantage raw F.toProtocol A S C (early x) κ [] = 1 := by
  rw [advantage, early_eval _ _ _ _ h, early_eval _ _ _ _ h, raw_early κ C h, waits]
  simp [Game.succProbability]

/-- This also excludes randomized ideal functionalities with a silent
first sender poll. Only the timing of the ideal output matters. -/
theorem not_realizes_waiting (F : IdealFunctionality 2 Input Output N R)
    (C : Finset (Fin 2)) (h : 0 ∉ C) (x : StartLeak)
    (waits : ∀ κ, firstPoll F.toProtocol κ C x = PMF.pure false) :
    ¬ Realizes raw F := by
  intro secure
  obtain ⟨S, _, _, negligible⟩ := (emulates_iff_emulatesDummy _ _).mp secure
  obtain ⟨ν, hν, bound⟩ := negligible 2
  refine not_negligible_const (c := 1) one_ne_zero (negligible_of_le hν fun κ => ?_)
  have he := bound C (early x) (early_bounded x) κ []
  rw [timing_advantage F C h x _ S κ (waits κ)] at he
  exact he

/-- The ordinary SFE delivery discipline cannot model this gate, for any
deterministic function on the given types. Even the empty corruption set
already forces a difference. -/
theorem not_realizes_fsfe (f : (Fin 2 → StartLeak) → Fin 2 → Word) :
    ¬ Realizes raw (fsfe f) :=
  not_realizes_waiting (fsfe f) ∅ (by simp) ⟨8, 4, 0⟩ fun κ => fsfe_waits f κ ∅ _

end Study.GEO.Lift.Upstream.RawGate
