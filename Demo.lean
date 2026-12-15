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
