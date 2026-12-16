import MpcUC

/-!
Run with `lake env lean Demo.lean`. The evaluations below execute finite
word maps and a local schedule, separately from the UC existence proofs.
-/
set_option autoImplicit false
-- The same real protocol, two candidate simulators, one private request.
-- Only run diagnostics on synthetic inputs. Witnesses include both shares.
section
open Examples.PrivateAnd
#eval contract.mismatch real plan false (true,false)
#eval contract.mismatch real badPlan false (true,false)
#eval ((real false (true,false)).mass witness,
       (contract.replay badPlan false (true,false)).mass witness)
end

open Study

-- SEAF 2 packs [nonnegative, equals minus one] into one two-bit word.
#eval (SEAF.Circuit.dreluNegone 7 (100#8, 155#8)).toNat
#eval (SEAF.Circuit.dreluNegone 7 (100#8, 156#8)).toNat

-- GEO 1 on two decompositions of the same signed plaintext zero.
#eval (GEO.Circuit.impl1 3 6 (0#4, 0#4)).toNat
#eval (GEO.Circuit.impl1 3 6 (1#4, 15#4)).toNat

-- ReLU on −1 and +7, reconstructed after two private mask contributions.
open Study.Upstream.GMW in
def relu8 (a b : BitVec 8) : Int :=
  let z := unpack (masked (Examples.Relu.impl 8) (submit (a,b) 13 245))
  (z.1 + z.2).toInt

#eval relu8 100 155
#eval relu8 100 163
#eval PortUC.exec (Mixed.real false) Demo.observer (Demo.schedule id)

example : relu8 100 155 = 0 ∧ relu8 100 163 = 7 := by decide +kernel
example : Upstream.GMW.Secure (SEAF.Circuit.dreluNegone 7) (SEAF.Circuit.dreluNegoneRef 7) :=
  SEAF.Circuit.alg2 7
example : Upstream.GMW.Secure (GEO.Circuit.impl1 3 6) (GEO.Circuit.ref1 3 6) :=
  GEO.Circuit.alg1 3 6

-- Reuse an existing local certificate through the staged machine interface.
open PortUC.Bridge.Staged

def flags := bundle SEAF.Request.inputs SEAF.OT.accepted

example : Cslib.Crypto.Protocols.UC.Realizes flags.protocol flags.ideal :=
  flags.realization

-- This is evaluated on the finite tree. The theorem run_honest identifies
-- its PMF with that of the actual Frontier client.
def flagsCheck (q : SEAF.Request) : Rat :=
  (honest SEAF.Request.decode SEAF.OT.service false
    (SEAF.Request.localInput false q) (SEAF.Request.localInput true q)).expect fun z =>
      match z with
      | (.early none, none, .late none, some a, some b) =>
        if SEAF.Intervals.joinBits (a,b) == SEAF.expected q.H q.a q.b then 1 else 0
      | _ => 0

#eval flagsCheck Demo.seaf
example : flagsCheck Demo.seaf = 1 := by decide +kernel

namespace Demo.CrypTenLayer
open CrypTen CrypTen.Bilinear CrypTen.Convolution

-- Concrete tapes check tensor indexing and reconstruction independently
-- of the distributional theorems. Neither party starts with the clear pair.
def x : Mat 64 3 3 := !![1,2,3; 4,5,6; 7,8,9]
def y : Mat 64 2 2 := !![1,2; 3,4]
def q : Request (Mat 64 3 3) (Mat 64 2 2) := ((x+x,y+y),(-x,-y))
def t : Coins (Mat 64 3 3) (Mat 64 2 2) := ((-x,y), (x,-y))
def o := (conv2d 64 3 3 2 2).outputs q t y
def pixels := ((o.1 + o.2) 0 0, (o.1 + o.2) 0 1, (o.1 + o.2) 1 0, (o.1 + o.2) 1 1)
#eval pixels
example : pixels = (37,47,67,77) := by decide +kernel

def a : Mat 8 2 3 := !![1,2,3; 4,5,6]
def b : Mat 8 3 2 := !![7,8; 9,10; 11,12]
def m := (matmul 8 2 3 2).outputs ((a+a,b+b),(-a,-b)) ((-a,b),(a,-b)) !![255,118; 92,37]
def entries := ((m.1 + m.2) 0 0, (m.1 + m.2) 0 1, (m.1 + m.2) 1 0, (m.1 + m.2) 1 1)
#eval entries
example : entries = (58,64,139,154) := by decide +kernel

-- A carry into the sign bit. The sound selector uses the sign of x itself.
example : SPK.add 0x7fffffffffffffff 1 = BitVec.intMin 64 := by decide +kernel
example : Logic.relu (BitVec.intMin 64) = 0 := by decide +kernel

-- The same raw dot product can produce two different rounded ReLU results.
def half : Rescale.Divisor 64 := ⟨2, by decide⟩
def outputs := (Layer.Scaled.rounded half 2 1, Layer.Scaled.rounded half 2 2)
#eval outputs
example : outputs = (0,1) := by decide +kernel

-- Whether we can interpret the arithmetic selector as a Boolean is explicit.
example : Mux.target ((5, 7, 3), (-4, 1, 6)) = 8 := by decide +kernel
example : Mux.target ((5, 7, 3), (-5, 1, 6)) = 9 := by decide +kernel
example : Extremum.target .upper ((1, 7), (-3, -6)) = 1 := by decide +kernel
example : SignedWrap.bad (-1) 0 = 0 := by decide +kernel
example : SignedWrap.bad 0 (BitVec.intMin 64) = 1 := by decide +kernel

end Demo.CrypTenLayer
