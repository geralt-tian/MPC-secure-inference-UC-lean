import MpcUC.Upstream.Bridge
import MpcUC.Upstream.Sampling
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# From a local server coupling to Frontier UC

The simulator forwards every routed request to the ideal server. It never sees
a direct party reply. On a network response it applies the online translator.
The state kernel is used only in the proof of equality of executions.
-/
set_option autoImplicit false
noncomputable section
namespace PortUC.Bridge
open Cslib Cslib.Crypto Cslib.Crypto.Protocols.UC

variable {A B N R L X Y M : Type}

def Server.functionality (F : Server A B N L Y) : IdealFunctionality 2 A B N L where
  State := Y
  init _ C := pure (F.init C)
  onInput i a y := pure (F.party i a y)
  onBackdoor b y := (F.net b y).sample

def Server.protocol (P : Server A B N R X) : Protocol 2 A B N R :=
  fun _ C => {
    State := X
    init := pure (P.init C)
    handle
      | .inl (i,a) => fun x => pure (P.party i a x)
      | .inr b => fun x => ProbOracleComp.sample (P.net b x).sample }

def Translator.reply (D : Translator N L R M) (q : RoutedNetQ 2 A N)
    (z : RoutedNetR B L) (m : M) : Draw (RoutedNetR B R × M) :=
  match q, z with
  | _, .inl o => .pure (.inl o, m)
  | .inl _, .inr _ => .pure (.inl none, m)
  | .inr b, .inr l => (D.step b l m).bind fun v => .pure (.inr v.1,v.2)

def Translator.simulator (D : Translator N L R M) (A B : Type) :
    ExecAdversary 2 A B N L (RoutedNetQ 2 A N) (RoutedNetR B R) :=
  fun _ _ => {
    State := M
    init := pure D.init
    handle q m := do
      let z ← queryNet (NetR := RoutedNetR B L) q
      ProbOracleComp.sample (D.reply q z m).sample }

theorem Translator.bound (D : Translator N L R M) (A B : Type) :
    (D.simulator A B).PolyBounded 2 := fun _ _ => by
  rw [Polynomial.eval_ofNat]
  refine ⟨.pure _ 2, fun q m => ?_⟩
  refine (OracleComp.IsCostBounded.query (cost := fun _ => 1) _).bind (m := 1) fun z => ?_
  exact Machine.isQueryBounded_sample (Draw.sample_bound _)

theorem Server.protocol_bounded (P : Server A B N R X) :
    P.protocol.PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨.pure _ 1, fun q x => ?_⟩
  rcases q with ⟨i,a⟩ | b
  · exact .pure _ 1
  · exact Machine.isQueryBounded_sample (Draw.sample_bound _)

theorem Server.functionality_bounded (F : Server A B N L Y) :
    F.functionality.toProtocol.PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨.pure _ 1, fun q y => ?_⟩
  rcases q with ⟨i,a⟩ | b
  · exact Machine.isQueryBounded_sample (.pure _ 1)
  · exact Machine.isQueryBounded_sample (Draw.sample_bound _)

variable {P : Server A B N R X} {F : Server A B N L Y} {D : Translator N L R M}
  {K : M → Y → Draw X}

private theorem Coupling.party_pmf (h : Coupling P F D K) {W : Type}
    (g : Option B → W) (i : Fin 2) (a : A) (m : M) (y : Y) :
    (K m y).pmf.bind (fun x => PMF.pure (g (P.party i a x).1, (P.party i a x).2)) =
      (K m (F.party i a y).2).pmf.map (fun x => (g (F.party i a y).1, x)) := by
  have eq : ((K m y).bind (fun x =>
      .pure (g (P.party i a x).1, (P.party i a x).2))).pmf =
      ((K m (F.party i a y).2).bind fun x => .pure (g (F.party i a y).1, x)).pmf := by
    apply Draw.pmf_eq_of_expect
    intro f
    simp only [Draw.expect_bind, Draw.expect]
    exact h.party i a m y (fun z => f (g z.1,z.2))
  rw [Draw.pmf_bind, Draw.pmf_map] at eq
  exact eq

private theorem Coupling.net_pmf (h : Coupling P F D K) {W : Type}
    (g : R → W) (b : N) (m : M) (y : Y) :
    (K m y).pmf.bind (fun x => (P.net b x).pmf.map fun z => (g z.1,z.2)) =
      (F.net b y).pmf.bind fun z => (D.step b z.1 m).pmf.bind fun v =>
        (K v.2 z.2).pmf.map fun x => (g v.1,x) := by
  have eq : ((K m y).bind (fun x =>
      (P.net b x).bind fun z => .pure (g z.1,z.2))).pmf =
      ((F.net b y).bind fun z => (D.step b z.1 m).bind fun v =>
        (K v.2 z.2).bind fun x => .pure (g v.1,x)).pmf := by
    apply Draw.pmf_eq_of_expect
    intro f
    simp only [Draw.expect_bind, Draw.expect]
    exact h.net b m y (fun z => f (g z.1,z.2))
  simp only [Draw.pmf_bind] at eq
  exact eq

private theorem sim_handle (F : Server A B N L Y) (D : Translator N L R M)
    (κ : Nat) (C : Finset (Fin 2)) (q : RoutedNetQ 2 A N) (m : M) (y : Y) :
    Machine.closeEval (((execMachine F.functionality.toProtocol (D.simulator A B) κ C).handle
        (.inr q)).run (m,y)) =
      (Machine.closeEval (((corruptRouter C (F.functionality.toProtocol κ C)).handle
        (.inr q)).run y)).bind fun z =>
        (D.reply q z.1 m).pmf.map fun v => (v.1, v.2, z.2) := by
  erw [execMachine_handle_inr, Machine.closeEval_map, closeEval_runFrom_liftNet]
  simp only [Translator.simulator, StateT.run, queryNet]
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext z
  erw [ProbOracleComp.runWith_sample, Draw.sample_eval, PMF.map_comp]
  rfl

private theorem sim_init (F : Server A B N L Y) (D : Translator N L R M)
    (κ : Nat) (C : Finset (Fin 2)) :
    (execMachine F.functionality.toProtocol (D.simulator A B) κ C).init =
      pure (D.init,F.init C) := by
  rfl

private def translated (D : Translator N L R M) (K : M → Y → Draw X)
    (q : RoutedNetQ 2 A N) (m : M) (p : PMF (RoutedNetR B L × Y)) :
    PMF (RoutedNetR B R × X) :=
  (p.bind fun z => (D.reply q z.1 m).pmf.map fun v => (v.1, v.2, z.2)).bind
    fun u => (K u.2.1 u.2.2).pmf.map fun x => (u.1,x)

private theorem translatedParty (D : Translator N L R M) (K : M → Y → Draw X)
    (q : RoutedNetQ 2 A N) (m : M) (a : Option B) (y : Y) :
    translated D K q m (PMF.pure (.inl a,y)) =
      (K m y).pmf.map (fun x => (Sum.inl (β := R) a,x)) := by
  simp only [translated, PMF.pure_bind, Translator.reply, Draw.pmf, PMF.pure_map]

private theorem translatedNet (D : Translator N L R M) (K : M → Y → Draw X)
    (b : N) (m : M) (p : PMF (L × Y)) :
    translated (A:=A) (B:=B) D K (.inr b) m (p.map fun z => (.inr z.1,z.2)) =
      p.bind fun z => (D.step b z.1 m).pmf.bind fun v =>
        (K v.2 z.2).pmf.map fun x => (Sum.inr (α := Option B) v.1, x) := by
  simp only [translated, PMF.bind_map, PMF.bind_bind, Translator.reply, Draw.pmf_map, Function.comp_def]

set_option maxHeartbeats 300000 in
/-- No query bound is needed for this exact identity. The environment
may pick a new command after every reply, including a rejected request. -/
theorem Coupling.exec_eq (h : Coupling P F D K) (C : Finset (Fin 2))
    (Z : Environment 2 A B (RoutedNetQ 2 A N) (RoutedNetR B R))
    (κ : Nat) (z : List Bool) :
    (Cslib.Crypto.Protocols.UC.exec P.protocol (dummyAdversary 2 _ _) C Z κ z).eval =
    (Cslib.Crypto.Protocols.UC.exec F.functionality.toProtocol (D.simulator A B) C Z κ z).eval := by
  have idealParty (i : Fin 2) (a : A) (y : Y) :
      Machine.closeEval (((F.functionality.toProtocol κ C).handle (.inl (i,a))).run y) =
        PMF.pure (F.party i a y) :=
    Machine.closeEval_sample (pure (F.party i a y))
  have realParty (i : Fin 2) (a : A) (x : X) :
      Machine.closeEval (((P.protocol κ C).handle (.inl (i,a))).run x) =
        PMF.pure (P.party i a x) :=
    Machine.closeEval_pure _
  have idealNet (b : N) (y : Y) :
      Machine.closeEval (((F.functionality.toProtocol κ C).handle (.inr b)).run y) =
        (F.net b y).pmf :=
    (Machine.closeEval_sample (F.net b y).sample).trans (Draw.sample_eval _)
  have realNet (b : N) (x : X) :
      Machine.closeEval (((P.protocol κ C).handle (.inr b)).run x) =
        (P.net b x).pmf :=
    (Machine.closeEval_sample (P.net b x).sample).trans (Draw.sample_eval _)
  rw [exec_dummyAdversary]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (P.protocol κ C))
    (execMachine F.functionality.toProtocol (D.simulator A B) κ C)
    (fun _ => True) (fun s => (K s.1 s.2).pmf) ?_
    (fun _ _ _ _ _ => trivial) ?_ (fun _ _ => trivial) (Z κ z)
  · intro q s _
    change M × Y at s
    obtain ⟨m,y⟩ := s
    rcases q with ⟨i,a⟩ | ⟨⟨i,a⟩ | b⟩
    · by_cases hi : i ∈ C
      · simp only [corruptRouter_handle_inl_of_mem _ _ hi, StateT.run_pure,
          Machine.closeEval_pure, execMachine_handle_inl_of_mem _ _ _ _ hi]
        exact (PMF.pure_bind ((none : Option B),m,y)
          (fun z => (K z.2.1 z.2.2).pmf.map fun x => (z.1,x))).symm
      · erw [execMachine_handle_inl_of_notMem _ _ _ _ hi, Machine.closeEval_map]
        simp only [corruptRouter_handle_inl_of_notMem _ _ hi]
        refine Eq.trans ?_ ((h.party_pmf id i a m y).trans ?_)
        · apply congrArg (PMF.bind _)
          funext x
          exact realParty i a x
        · symm
          erw [idealParty i a y]
          exact (PMF.bind_map _ _ _).trans (PMF.pure_bind _ _)
    · erw [sim_handle]
      by_cases hi : i ∈ C
      · refine Eq.trans ?_ ((h.party_pmf (Sum.inl (β := R)) i a m y).trans ?_)
        · apply congrArg (PMF.bind _)
          funext x
          erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, realParty i a x]
          exact PMF.pure_map _ _
        · symm
          erw [closeEval_corruptRouter_inr_inl_mem _ _ hi, idealParty i a y]
          erw [PMF.pure_map _ (F.party i a y)]
          exact translatedParty D K (.inl (i,a)) m (F.party i a y).1 (F.party i a y).2
      · symm
        erw [closeEval_corruptRouter_inr_inl_notMem C (F.functionality.toProtocol κ C) hi a y]
        refine Eq.trans (translatedParty D K (.inl (i,a)) m (none : Option B) y) ?_
        symm
        apply congrArg (PMF.bind _)
        funext x
        exact closeEval_corruptRouter_inr_inl_notMem _ _ hi _ _
    · erw [sim_handle]
      refine Eq.trans ?_ ((h.net_pmf (Sum.inr (α := Option B)) b m y).trans ?_)
      · apply congrArg (PMF.bind _)
        funext x
        erw [closeEval_corruptRouter_inr_inr, realNet b x]
        rfl
      · symm
        erw [closeEval_corruptRouter_inr_inr, idealNet b y]
        exact translatedNet (A:=A) (B:=B) D K b m (F.net b y).pmf
  · symm
    erw [sim_init]
    change (PMF.pure (D.init,F.init C)).bind (fun s => (K s.1 s.2).pmf) = PMF.pure (P.init C)
    rw [PMF.pure_bind, h.init]
    rfl

/-- Frontier composes the two-call translator with each adversary.
For every allowed call budget the distinguishing error is exactly zero. -/
theorem Coupling.realizesWithin (h : Coupling P F D K) :
    RealizesWithin P.protocol F.functionality (compSimPoly 2) (fun _ _ _ => 0) := by
  have dummy : EmulatesDummyWithin P.protocol F.functionality.toProtocol 2 (fun _ _ => 0) := by
    refine ⟨D.simulator A B, D.bound A B, fun C Z _ _ κ z => ?_⟩
    rw [advantage, h.exec_eq, Game.advantage_self]
  exact dummy.emulatesWithin

theorem Coupling.realizes (h : Coupling P F D K) :
    Realizes P.protocol F.functionality :=
  h.realizesWithin.emulates fun _ _ => negligible_zero

end PortUC.Bridge
