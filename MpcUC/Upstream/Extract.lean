import MpcUC.Upstream.Distribution

/-!
A refinement supplies a simulator for the entire observed transcript.
A recording observer exposes the early event in its initial state and
the late event in its callback. Testing those two states together retains
their correlation with the caller's output. Options allow empty alphabets.
-/
set_option autoImplicit false
namespace PortUC

variable {Q O E T I J : Type} {P : Port Q O E T} {F : Port Q O I J}

private def recorder (E T : Type) : Observer E T Unit Unit (Option E × Option T) where
  init := .pure (none, none)
  talk s _ := .pure (s, ())
  start _ _ e := .pure ((some e, none), fun _ t => .pure (none, some t))

/-- A single online plan works for every request. Its first event depends
only on I. Its saved continuation receives J at delivery. Neither step reads
the request or the caller's output. -/
theorem Refines.extract_staged (h : Refines P F) :
    ∃ plan : I → Draw (Option E × (J → Draw (Option T))),
      ∀ (q : Q) (f : O × Option E × Option T → Rat),
        (P q).expect (fun z => f (z.1, some z.2.1, some z.2.2)) =
          (F q).expect fun z => (plan z.2.1).expect fun v =>
            (v.2 z.2.2).expect fun t => f (z.1, v.1, t) := by
  obtain ⟨S, _, _, step⟩ := h Unit Unit _ (recorder E T)
  let plan : I → Draw (Option E × (J → Draw (Option T))) := fun i =>
    (S.start (none, none) 0 i).bind fun s =>
      .pure (s.1.1, fun j => (s.2 s.1 j).bind fun t => .pure t.2)
  refine ⟨plan, ?_⟩
  intro q f
  let test : (Option E × Option T) × Slot O (Option E × Option T) → Rat := fun x =>
    match x.2 with
    | .pending o resume => (resume x.1).expect fun v => f (o, x.1.1, v.2)
    | _ => 0
  simpa only [activate, recorder, Draw.expect_bind, Draw.expect, plan, test] using
    step (none, none) 0 q test

private def joinEvents : Option E → Option T → Option (E × T)
  | some e, some t => some (e, t)
  | _, _ => none

/-- A joint PMF on the output and both views, recovered from any refinement.
The simulator is total on all disclosures. The equality implies that none has
zero mass for every request, even if an unreachable disclosure has no view. -/
theorem Refines.extract (h : Refines P F) :
    ∃ sim : I × J → Draw (Option (E × T)), ∀ q,
      (P q).pmf.map (fun z => (z.1, some z.2)) =
        (F q).pmf.bind fun z => (sim z.2).pmf.map (fun v => (z.1, v)) := by
  obtain ⟨plan, law⟩ := h.extract_staged
  let sim : I × J → Draw (Option (E × T)) := fun ij =>
    (plan ij.1).bind fun v => (v.2 ij.2).bind fun t => .pure (joinEvents v.1 t)
  refine ⟨sim, ?_⟩
  intro q
  let real := (P q).bind fun z => Draw.pure (z.1, some z.2)
  let ideal := (F q).bind fun z => (sim z.2).bind fun v => .pure (z.1, v)
  have he : real.pmf = ideal.pmf := by
    apply Draw.pmf_eq_of_expect
    intro f
    simp only [real, ideal, sim, Draw.expect_bind, Draw.expect]
    exact law q (fun v => f (v.1, joinEvents v.2.1 v.2.2))
  simpa only [real, ideal, Draw.pmf_bind, Draw.pmf, PMF.map, Function.comp_def] using he

end PortUC
