import MpcUC.Upstream.Returns
import MpcUC.SeafCombined

/-!
# SEAF numerical guarantees on honest Frontier executions

The client submits both local inputs, starts, polls before finishing and
then obtains the two output shares. All support statements concern this
schedule with no corruption. Error bounds are measured on the encoded
integer grid. They require the signed result to fit the output word.
-/
set_option autoImplicit false
noncomputable section
namespace Study.SEAF.Staged
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Intervals Selectors Precision Combined

section Flags
variable {k h κ : Nat} {p : Bool}

theorem run1 (w : Window k h) {q : Shares k h} {o : Pair Bool}
    (r : Returns (Inputs.pair _) (singlePort w) κ p q o) :
    (o.1 ^^ o.2) = single w (q.1 + q.2) :=
  r.post (alg1_accepted w)

theorem run2 {q : Request} {o : Outputs}
    (r : Returns Request.inputs OT.service κ p q o) :
    joinBits o = expected q.H q.a q.b :=
  r.post OT.accepted

theorem run3 {q : Shares k h} {o : Outputs}
    (r : Returns (Inputs.pair _) (alg3_expanded k h) κ p q o) :
    joinBits o = cate2 h (q.1 + q.2).toInt :=
  r.post (alg3_expanded_accepted k h)

theorem run4 {q : Shares k h} {o : Pair Triple}
    (r : Returns (Inputs.pair _) (alg4_expanded k h) κ p q o) :
    joinTriple o = cate3 h (q.1 + q.2).toInt :=
  r.post (alg4_expanded_accepted k h)

end Flags

variable {A B E T I J : Type}

/-- Distribution of the client trace on the same machine used by the
staged UC theorem, including the unsuccessful early poll. -/
def execution (P : Bool → Port (A × A) (B × B) E T) (κ : Nat) (p : Bool) (q : A × A) :
    PMF (Trace E T B) :=
  (((server pair P).protocol κ ∅).run (client p q.1 q.2)).eval

private theorem execution_eq (P : Bool → Port (A × A) (B × B) E T)
    (κ : Nat) (p : Bool) (q : A × A) :
    execution P κ p q = (P p q).pmf.map (fun t => success t.1) := by
  rw [execution, run_honest, honest_trace pair P p q.1 q.2 (q := q) rfl, Draw.pmf_map]

/-- Transfer a tape-wise bound to the same output pair as the one
certified by the machine postcondition. -/
private theorem supported {s : Spec (A × A) (B × B) I J}
    {P : Bool → Port (A × A) (B × B) E T} (c : Certified s P)
    (κ : Nat) (p : Bool) (q : A × A) {z : Trace E T B}
    (hz : z ∈ (execution P κ p q).support)
    {bound : B × B → Prop} (h : (P p q).All fun t => bound t.1) :
    ∃ o, z = success o ∧ s.post q o ∧ bound o := by
  have machine := run_correct (Inputs.pair A) c κ p q (z := z)
  simp only [Inputs.pair, Bool.false_eq_true, ↓reduceIte] at machine
  obtain ⟨o, rfl, post⟩ := machine hz
  rw [execution_eq, PMF.mem_support_map_iff] at hz
  obtain ⟨t, ht, he⟩ := hz
  have eq : t.1 = o := by
    simp only [success, Prod.mk.injEq, Option.some.injEq] at he
    exact Prod.ext he.2.2.2.1 he.2.2.2.2
  exact ⟨o, rfl, post, eq ▸ h.of_support ht⟩

variable {g : Grid} {c : Config} (a : Affine.Params g c)

abbrev Trace5Out (g : Grid) (c : Config) :=
  Trace (W g.bits × Affine.Tape g c) (Words g.bits) (W g.bits)

abbrev Trace6Out (g : Grid) (c : Config) :=
  Trace ((View6 g.bits × Trace5 g c) × Trace3 g) (W g.bits) (W g.bits)

abbrev Trace7Out (g : Grid) (c : Config) :=
  Trace ((View7 g.bits × Trace5 g c) × Trace4 g) (W g.bits) (W g.bits)

/-- Even a biased or input-dependent rounding law is preserved exactly.
The first output share is independently uniform given the rounding bit. -/
theorem run5_law (κ : Nat) (p : Bool) (q : Words g.bits) :
    execution (Affine.service a) κ p q =
      (a.noise (Affine.mul a q).toInt).pmf.bind fun b =>
        (uniform g.bits).pmf.map fun r => success (r, Affine.result a q b - r) := by
  rw [execution_eq]
  have h := congrArg (PMF.map (success (E:=W g.bits × Affine.Tape g c) (T:=Words g.bits)))
    (((Affine.accepted a).refines p).sameOutput.pmf_eq q)
  simp only [PMF.map_comp, Function.comp_def] at h
  rw [h]
  simp only [Affine.spec, Shared.spec, Spec.ofShares, Shared.sample, Affine.program,
    Draw.pmf_bind, Draw.pmf, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]
  rfl

/-- A successful run uses a rounding bit supported by the supplied noise law. -/
theorem run5 (κ : Nat) (p : Bool) (q : Words g.bits) {z : Trace5Out g c}
    (hz : z ∈ (execution (Affine.service a) κ p q).support) :
    ∃ o, z = success o ∧ ∃ b ∈ (a.noise (Affine.mul a q).toInt).pmf.support,
      join o = Affine.result a q b := by
  rw [run5_law, PMF.mem_support_bind_iff] at hz
  obtain ⟨b, hb, hz⟩ := hz
  rw [PMF.mem_support_map_iff] at hz
  obtain ⟨r, _, e⟩ := hz
  refine ⟨_, e.symm, b, hb, ?_⟩
  simp only [join, BitVec.add_comm r, BitVec.sub_add_cancel]

theorem run6 (b : Bool) (κ : Nat) (p : Bool) (q : Pair (Local6 g.bits)) {z : Trace6Out g c}
    (hz : z ∈ (execution (service6 a b) κ p q).support) :
    ∃ o, z = success o ∧ join o = target6 g.h (core a b) q ∧
      join o = BitVec.ofInt g.bits (value6 a b q) :=
  supported (accepted6 a b) κ p q hz (eval6 a b p q)

theorem run7 (b odd fold : Bool) (κ : Nat) (p : Bool) (q : Pair (Local7 g.bits))
    {z : Trace7Out g c} (hz : z ∈ (execution (service7 a b odd fold) κ p q).support) :
    ∃ o, z = success o ∧ join o = target7 g.h odd fold (core a b) q ∧
      join o = BitVec.ofInt g.bits (value7 a b odd fold q) :=
  supported (accepted7 a b odd fold) κ p q hz (eval7 a b odd fold p q)

variable {target : Int → Int} {ε : Nat} {ps : List Config}
  (choice : choose g target ε ps = some c)

/-- The extra unit accounts for approximate truncation on the fitted interval. -/
theorem fitted5_error (noise : Int → Draw Bool) (κ : Nat) (p : Bool) (q : Words g.bits)
    (inside : left g ≤ (join q).toInt ∧ (join q).toInt < left g + 2^g.h)
    (fits : Fits g (target (join q).toInt) (ε+1))
    {z : Trace5Out g c}
    (hz : z ∈ (execution (Affine.service (Affine.fitted choice noise)) κ p q).support) :
    ∃ o, z = success o ∧ ((join o).toInt - target (join q).toInt).natAbs ≤ ε+1 := by
  obtain ⟨o, ho, b, _, he⟩ := run5 _ κ p q hz
  refine ⟨o, ho, ?_⟩
  rw [he]
  apply Affine.fitted_error choice noise q b inside
  intro v hv
  unfold Affine.x at hv
  unfold Fits join at fits
  omega

theorem fitted6_error (b : Bool) (grid : g.negative = true)
    (κ : Nat) (p : Bool) (q : Pair (Local6 g.bits)) (el er : Nat)
    (lo : arg6 q < -2^g.h → ((q.1.left + q.2.left).toInt - target (arg6 q)).natAbs ≤ el)
    (hi : 0 ≤ arg6 q → ((q.1.right + q.2.right).toInt - target (arg6 q)).natAbs ≤ er)
    (fit : Fits g (target (arg6 q)) (max (ε+1) (max el er)))
    {z : Trace6Out g c}
    (hz : z ∈ (execution (service6 (fitted b choice) b) κ p q).support) :
    ∃ o, z = success o ∧ ((join o).toInt - target (arg6 q)).natAbs ≤ max (ε+1) (max el er) := by
  obtain ⟨o,ho,_,he⟩ := supported (accepted6 (fitted b choice) b) κ p q hz
    (bound := fun o => ((join o).toInt - target (arg6 q)).natAbs ≤ max (ε+1) (max el er))
    (Combined.fitted6_error b choice grid p q el er lo hi fit)
  exact ⟨o,ho,he⟩

/-- The adjusted fold can shift the argument by one grid point. The
adjacent-value hypothesis charges that displacement separately. -/
theorem fitted7_error (b : Bool) (grid : g.negative = false) (odd : Bool)
    (κ : Nat) (p : Bool) (q : Pair (Local7 g.bits)) (tail jump : Nat)
    (parity : target (arg7 q) = signedOutput odd (arg7 q) (target (foldInput false (arg7 q))))
    (adjacent : -2^g.h ≤ arg7 q → arg7 q < 0 →
      (target (-(arg7 q)-1) - target (-(arg7 q))).natAbs ≤ jump)
    (outside : ¬(-2^g.h ≤ arg7 q ∧ arg7 q < 2^g.h) →
      ((q.1.outer + q.2.outer).toInt - target (foldInput false (arg7 q))).natAbs ≤ tail)
    (fit : Fits g (target (arg7 q)) (max tail (ε+1+jump)))
    {z : Trace7Out g c}
    (hz : z ∈ (execution (service7 (fitted b choice) b odd true) κ p q).support) :
    ∃ o, z = success o ∧ ((join o).toInt - target (arg7 q)).natAbs ≤ max tail (ε+1+jump) := by
  obtain ⟨o,ho,_,he⟩ := supported (accepted7 (fitted b choice) b odd true) κ p q hz
    (bound := fun o => ((join o).toInt - target (arg7 q)).natAbs ≤ max tail (ε+1+jump))
    (Combined.fitted7_error b choice grid odd p q tail jump parity adjacent outside fit)
  exact ⟨o,ho,he⟩

end Study.SEAF.Staged
