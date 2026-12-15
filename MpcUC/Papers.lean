import MpcUC.Core
import MpcUC.Acceptance
import MpcUC.SeafCombined
import MpcUC.SeafInteractive
import MpcUC.GeoAlgorithm1
import MpcUC.GeoInteractive
import MpcUC.GeoDivision
import MpcUC.GeoTables

/-! Joint use of the two case studies. The same party is observed throughout. -/
set_option autoImplicit false
namespace Study.Papers
open PortUC

def paired (p : Bool) := route (SEAF.OT.service p) (GEO.Algorithm1.service p)

/-- The corrected three-branch MW implementation can replace the exact
comparison backend without changing the reference functionality. -/
theorem accepted : Certified Mixed.spec paired :=
  SEAF.OT.accepted.route GEO.Algorithm1.accepted

theorem replace (p : Bool) : Substitutable (paired p) (Mixed.ideal p) :=
  accepted.substitute p

/-- A third operator needs its own certificate, with no new joint simulator. -/
theorem extend {Q O I J E T : Type} {s : Spec Q O I J} {P : Bool → Port Q O E T}
    (h : Certified s P) (p : Bool) :
    Substitutable (route (paired p) (P p)) (route (Mixed.ideal p) (s.ideal p)) :=
  (accepted.route h).substitute p

/-- At the individual ideal-call level, route SEAF Algorithm 2 and GEO
Algorithm 2, then lift to interleaved session identifiers. -/
theorem messages (p : Bool) :
    Interactive.Emulates
      ((SEAF.Messages.realMachine p).route (GEO.Lift.Interactive.real p)).sessions
      ((SEAF.Messages.idealMachine p).route (GEO.Lift.Interactive.ideal p)).sessions :=
  ((SEAF.Messages.simulation p).route (GEO.Lift.Interactive.simulation p)).sessions.uc

end Study.Papers
