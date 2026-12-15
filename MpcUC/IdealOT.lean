import MpcUC.LocalLaw

/-!
The ideal one-out-of-two transfer functionality, with roles fixed per call.
The sender's local transcript includes its pair of offered values. The
receiver's local transcript includes its choice and only the chosen value.
The function specifies the reply. It does not implement a network OT.
-/
set_option autoImplicit false
namespace PortUC.IdealOT

variable {α : Type}

abbrev Offer (α : Type) := α × α

def receive (pair : Offer α) (choice : Bool) : α :=
  if choice then pair.2 else pair.1

end PortUC.IdealOT
