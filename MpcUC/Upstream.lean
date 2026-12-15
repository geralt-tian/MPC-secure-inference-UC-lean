import MpcUC.Upstream.SeafGMW
import MpcUC.Upstream.GeoGMW
import MpcUC.Papers
import MpcUC.Upstream.Composition
import MpcUC.Upstream.Comparison
import MpcUC.Upstream.GeoRun
import MpcUC.Upstream.SeafRun
import MpcUC.Upstream.Error

/-! CSLib, Frontier and Mathlib results for the inference library. -/
set_option autoImplicit false
namespace Study.Papers
open PortUC Cslib.Probability.PMF

/-- The actual finite coin generator of this project satisfies CSLib's
posterior definition of secrecy, including for non-uniform priors. -/
theorem posterior (w : Nat) :
    (Upstream.Sharing.scheme (uniform w).pmf (uniform_maskLaw w)).PerfectlyPrivate :=
  Upstream.Sharing.perfectlyPrivate _ _

/-- A downstream randomized observation of the output shares has zero
CSLib statistical distance. It need not be a deterministic projection. -/
theorem downstream {B : Type} [Fintype B] (p : Bool) (q : SEAF.Request ⊕ GEO.Request)
    (k : (SEAF.Outputs ⊕ GEO.Outputs) → PMF B) :
    dist (((paired p q).pmf.map Prod.fst).bind k)
      (((Mixed.ideal p q).pmf.map Prod.fst).bind k) = 0 := by
  have h := accepted.output_dist_zero p q
  exact le_antisymm ((dist_bind_le _ _ k).trans (le_of_eq h)) dist_nonneg

end Study.Papers
