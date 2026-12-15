import MpcUC.Routes
import MpcUC.Caller
import MpcUC.Registry
import MpcUC.Context

/-! The party p is selected once for the entire experiment. -/
set_option autoImplicit false
namespace Study
open PortUC

theorem SEAF.uc (p : Bool) : Emulates (SEAF.realPort p) (SEAF.stagedIdeal p) :=
  SEAF.base.uc p

theorem GEO.uc (p : Bool) : Emulates (GEO.realPort p) (GEO.stagedIdeal p) :=
  GEO.base.uc p

namespace Mixed

def real (p : Bool) := route (SEAF.realPort p) (GEO.realPort p)
def middle (p : Bool) := route (SEAF.stagedIdeal p) (GEO.realPort p)
def ideal (p : Bool) := route (SEAF.stagedIdeal p) (GEO.stagedIdeal p)

/-- First replace just SEAF, keeping GEO unchanged for every invocation. -/
theorem replace_seaf (p : Bool) : Emulates (real p) (middle p) :=
  SEAF.base.replaceLeft (GEO.realPort p) p

/-- The second step keeps the ideal SEAF component unchanged. -/
theorem replace_geo (p : Bool) : Emulates (middle p) (ideal p) :=
  GEO.base.replaceRight (SEAF.stagedIdeal p) p

/-- The same simulator works for every adaptive mixed schedule. -/
theorem uc (p : Bool) : Emulates (real p) (ideal p) :=
  (replace_seaf p).trans (replace_geo p)

end Mixed
end Study
