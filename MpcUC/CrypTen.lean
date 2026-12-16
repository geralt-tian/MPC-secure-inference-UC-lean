import MpcUC.CrypTen.Accuracy
import MpcUC.CrypTen.BeaverTiming
import MpcUC.CrypTen.Convolution
import MpcUC.CrypTen.Layout
import MpcUC.CrypTen.Mux
import MpcUC.CrypTen.Outer
import MpcUC.CrypTen.Reduction
import MpcUC.CrypTen.Square
import MpcUC.CrypTen.Wrap

/-!
# CrypTen algorithm models

Public entry points use the six-level prefix circuit with 13 packed
Beaver AND calls. For their correctness statements use Compare.signed,
Activation.relu_signed_output and Activation.abs_signed with
`a := binaryBeaver`. The layer theorems already fix that adder.
See docs/CRYPTEN.md for ideal resources and disclosure schedules.
-/
set_option autoImplicit false
namespace CrypTen
open Cslib.Crypto.Protocols.UC

theorem lt_secure :
    Realizes (Compare.operator binaryBeaver).protocol (Compare.operator binaryBeaver).ideal :=
  Compare.secure binaryBeaver

theorem relu_secure :
    Realizes (Activation.operator binaryBeaver .relu).protocol
      (Activation.operator binaryBeaver .relu).ideal :=
  Activation.secure binaryBeaver .relu

theorem abs_secure :
    Realizes (Activation.operator binaryBeaver .abs).protocol
      (Activation.operator binaryBeaver .abs).ideal :=
  Activation.secure binaryBeaver .abs

end CrypTen
