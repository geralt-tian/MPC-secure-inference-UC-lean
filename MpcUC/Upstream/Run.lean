import MpcUC.Upstream.Operators
import MpcUC.Upstream.Probe

/-!
# Honest execution of the actual staged Frontier machine

Security is quantified over environments. Correctness is measured separately
on an explicit successful schedule, without assuming that an adversary ever
chooses to finish. This file connects the machine ports to the local trace.
-/
set_option autoImplicit false
noncomputable section
namespace PortUC
open Cslib Cslib.Crypto.Protocols.UC

theorem Draw.All.of_support {α : Type} {d : Draw α} {post : α → Prop}
    (h : d.All post) {x : α} (hx : x ∈ d.pmf.support) : post x := by
  induction d with
  | pure a =>
    rw [Draw.pmf, PMF.mem_support_pure_iff] at hx
    exact hx.symm ▸ (show post a from h)
  | coin l r hl hr =>
    rw [Draw.pmf, PMF.mem_support_bind_iff] at hx
    obtain ⟨b, _, hb⟩ := hx
    change l.All post ∧ r.All post at h
    cases b
    · exact hl h.1 hb
    · exact hr h.2 hb

namespace Bridge.Staged

variable {A B Q E T I J : Type} (decode : A → A → Option Q)
  {spec : Spec Q (B × B) I J} {P : Bool → Port Q (B × B) E T}

abbrev API (A B E T : Type) := protocolSpec 2 (Cmd A) B Net (Reply E T)

def client (p : Bool) (a b : A) : ProbOracleComp (API A B E T) (Trace E T B) := do
  let _ ← ProbOracleComp.query (spec := API A B E T) (.inl (0, .submit a))
  let _ ← ProbOracleComp.query (spec := API A B E T) (.inl (1, .submit b))
  let first ← ProbOracleComp.query (spec := API A B E T) (.inr (.start p))
  let early ← ProbOracleComp.query (spec := API A B E T) (.inl (0, .poll))
  let last ← ProbOracleComp.query (spec := API A B E T) (.inr .finish)
  let l ← ProbOracleComp.query (spec := API A B E T) (.inl (0, .poll))
  let r ← ProbOracleComp.query (spec := API A B E T) (.inl (1, .poll))
  return (first,early,last,l,r)

private theorem machine_eval (S : Server (Cmd A) B Net (Reply E T) (State A B T))
    (κ : Nat) (p : Bool) (a b : A) :
    ((S.protocol κ ∅).run (client p a b)).eval =
      let x := S.party 0 (.submit a) (S.init ∅)
      let y := S.party 1 (.submit b) x.2
      (S.net (.start p) y.2).pmf.bind fun r =>
        let early := S.party 0 .poll r.2
        (S.net .finish early.2).pmf.map fun t =>
          let u := S.party 0 .poll t.2
          let v := S.party 1 .poll u.2
          (r.1, early.1, t.1, u.1, v.1) := by
  let s₀ : (S.protocol κ ∅).State := S.init ∅
  have init : (S.protocol κ ∅).init.eval = PMF.pure s₀ := rfl
  let left (i : Fin 2) (cmd : Cmd A) (x : (S.protocol κ ∅).State) :
      Option B × (S.protocol κ ∅).State := S.party i cmd x
  let right (cmd : Net) (x : (S.protocol κ ∅).State) :
      PMF (Reply E T × (S.protocol κ ∅).State) := (S.net cmd x).pmf
  have partyLaw (i : Fin 2) (cmd : Cmd A) (x : (S.protocol κ ∅).State) :
      Machine.closeEval (((S.protocol κ ∅).handle (.inl (i,cmd))).run x) =
        PMF.pure (left i cmd x) := Machine.closeEval_pure _
  have netLaw (cmd : Net) (x : (S.protocol κ ∅).State) :
      Machine.closeEval (((S.protocol κ ∅).handle (.inr cmd)).run x) =
        right cmd x :=
    (Machine.closeEval_sample (S.net cmd x).sample).trans (Draw.sample_eval _)
  rw [Machine.eval_run_eq_bind_closeEval, init]
  rw [PMF.pure_bind]
  simp only [client, Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    Machine.closeEval_bind, Machine.closeEval_pure, partyLaw, netLaw, PMF.pure_bind,
    PMF.map_bind, PMF.pure_map]
  rfl

theorem run_honest (P : Bool → Port Q (B × B) E T) (κ : Nat) (p : Bool) (a b : A) :
    (((server decode P).protocol κ ∅).run (client p a b)).eval =
      (honest decode P p a b).pmf := by
  rw [machine_eval]
  simp only [honest, Draw.pmf_bind]
  rfl

theorem run_correct (i : Inputs A Q) (c : Certified spec P)
    (κ : Nat) (p : Bool) (q : Q) {z : Trace E T B}
    (hz : z ∈ (((server i.decode P).protocol κ ∅).run
      (client p (i.localInput false q) (i.localInput true q))).eval.support) :
    ∃ o, z = success o ∧ spec.post q o := by
  rw [run_honest] at hz
  exact (honest_post i c p q).of_support hz

theorem Operator.run_correct (o : Operator) (κ : Nat) (p : Bool) (q : o.Q)
    {z : Trace o.E o.T o.B} (hz : z ∈ ((o.protocol κ ∅).run
      (client p (o.inputs.localInput false q) (o.inputs.localInput true q))).eval.support) :
    ∃ v, z = success v ∧ o.spec.post q v := by
  unfold Operator.protocol at hz
  rw [run_honest] at hz
  exact (o.correct p q).of_support hz

end Bridge.Staged
end PortUC
