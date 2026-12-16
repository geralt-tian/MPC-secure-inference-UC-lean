import MpcUC.CrypTen.Accuracy
import MpcUC.CrypTen.BeaverTiming
import MpcUC.CrypTen.Clamp
import MpcUC.CrypTen.Convolution
import MpcUC.CrypTen.Extrema
import MpcUC.CrypTen.FixedProduct
import MpcUC.CrypTen.Layout
import MpcUC.CrypTen.Mux
import MpcUC.CrypTen.Outer
import MpcUC.CrypTen.Reduction
import MpcUC.CrypTen.RoundTrip
import MpcUC.CrypTen.Scatter
import MpcUC.CrypTen.Sign
import MpcUC.CrypTen.Square
import MpcUC.CrypTen.TotalEquality
import MpcUC.CrypTen.Wrap

/-!
# CrypTen algorithm models

The concrete entry points below use the six-level prefix circuit with 13 packed
Beaver AND calls. For their correctness statements use Compare.signed,
Activation.relu_signed_output and Activation.abs_signed with
`a := binaryBeaver`. The layer theorems already fix that adder. For unrestricted
signed comparisons use TotalOrder and TotalEquality. The original
subtraction-based contracts retain their distinct overflow conditions.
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
