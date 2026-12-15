import MpcUC.Upstream.Distribution
import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Probability.PMF.Uniform

/-!
A finite coin tree can be sampled by one query to Frontier's uniform oracle.
The tape contains one bit for every internal node. Decoding ignores the
unused subtree, so unbalanced trees keep their exact leaf probabilities.
This is a call bound. The tape size and local computation can be large.
-/
set_option autoImplicit false
namespace PortUC
open Cslib Cslib.Probability.PMF

variable {α : Type}

private structure Tape (α : Type) where
  Bits : Type
  [finite : Fintype Bits]
  [inhabited : Nonempty Bits]
  read : Bits → α

attribute [local instance] Tape.finite Tape.inhabited

private def Draw.tape : Draw α → Tape α
  | .pure x => ⟨Unit, fun _ => x⟩
  | .coin l r => ⟨Bool × l.tape.Bits × r.tape.Bits,
      fun t => if t.1 then r.tape.read t.2.2 else l.tape.read t.2.1⟩

private theorem Draw.tape_eval (d : Draw α) :
    (uniformOfFintype d.tape.Bits).map d.tape.read = d.pmf := by
  induction d with
  | pure x => exact PMF.map_const _ _
  | coin l r hl hr =>
    let read (b : Bool) (t : l.tape.Bits × r.tape.Bits) :=
      if b then r.tape.read t.2 else l.tape.read t.1
    refine (uniformOfFintype_bind_map read).symm.trans ?_
    rw [pmf]
    apply congrArg (PMF.bind _)
    funext b
    cases b
    · rw [← hl, ← uniformOfFintype_prod_map_fst (α := l.tape.Bits) (β := r.tape.Bits),
        PMF.map_comp]
      rfl
    · rw [← hr, ← uniformOfFintype_prod_map_snd (α := l.tape.Bits) (β := r.tape.Bits),
        PMF.map_comp]
      rfl

/-- A single uniform query followed by deterministic tape decoding. -/
noncomputable def Draw.sample (d : Draw α) : ProbComp α :=
  d.tape.read <$> ProbComp.uniform d.tape.Bits

theorem Draw.sample_eval (d : Draw α) : d.sample.eval = d.pmf := by
  rw [sample, ProbComp.eval_map, ProbComp.eval_uniform, tape_eval]

theorem Draw.sample_bound (d : Draw α) : d.sample.IsQueryBounded 1 :=
  (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbComp.isQueryBounded_uniform _)

end PortUC
