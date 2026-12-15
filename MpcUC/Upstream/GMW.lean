import CslibFrontier.Crypto.Protocols.UC.Constructions.GMW2PC.Concrete
import CslibFrontier.Foundations.Data.BitString.BitVec
import MpcUC.Upstream.Synthesis
import MpcUC.Upstream.Distribution

/-!
A reference backend for fixed-width two-party operators. The parties append
private mask contributions to their inputs. The deterministic functionality
returns additive shares, with the first share equal to the sum of those masks.
Uniformity is a separate statement requiring fresh randomness from the caller.
The underlying GMW protocol uses Frontier's passive ideal-OT model. No claim
about the gate count, or about a different protocol for the same map, follows.
-/
set_option autoImplicit false
namespace Study.Upstream.GMW
open Cslib Cslib.Circuits Cslib.Crypto.Protocols Cslib.Crypto.Protocols.UC
open PortUC

abbrev WordFn (n k : Nat) := BitVec n × BitVec n → BitVec k
abbrev Inputs (n k : Nat) := Fin 2 → BitString (n+k)
abbrev Outputs (k : Nat) := Fin 2 → BitString k
abbrev Netlist (n k : Nat) := Circuit Boolean.signature (2*(n+k)) (2*k)

variable {n k : Nat}

def encode (x : BitVec n) (r : BitVec k) : BitString (n+k) :=
  Fin.append (BitString.equivBitVec.symm x) (BitString.equivBitVec.symm r)

def read (x : BitString (n+k)) : BitVec n × BitVec k :=
  (BitString.equivBitVec (fun i => x (Fin.castAdd k i)),
   BitString.equivBitVec (fun j => x (Fin.natAdd n j)))

@[simp] theorem read_encode (x : BitVec n) (r : BitVec k) :
    read (n:=n) (k:=k) (encode x r) = (x,r) := by
  simp only [read, encode, Fin.append_left, Fin.append_right, Equiv.apply_symm_apply]

def submit (q : BitVec n × BitVec n) (r s : BitVec k) : Inputs n k :=
  Fin.cases (encode q.1 r) (fun _ => encode q.2 s)

def masked (f : WordFn n k) (x : Inputs n k) : Outputs k :=
  let a := read (n:=n) (k:=k) (x 0)
  let b := read (n:=n) (k:=k) (x 1)
  let m := a.2 + b.2
  fun i => BitString.equivBitVec.symm (if i = 0 then m else f (a.1,b.1) - m)

def unpack (o : Outputs k) : BitVec k × BitVec k :=
  (BitString.equivBitVec (o 0), BitString.equivBitVec (o 1))

theorem shares (f : WordFn n k) (q : BitVec n × BitVec n) (r s : BitVec k) :
    unpack (masked f (submit q r s)) = (r+s, f q - (r+s)) := by
  have l : submit q r s 0 = encode q.1 r := rfl
  have u : submit q r s 1 = encode q.2 s := rfl
  simp only [unpack, masked, l, u, read_encode, Equiv.apply_symm_apply, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide]

theorem reconstruct (f : WordFn n k) (q : BitVec n × BitVec n) (r s : BitVec k) :
    let z := unpack (masked f (submit q r s))
    z.1 + z.2 = f q := by
  rw [shares]
  exact Sharing.add_shares _ _

/-- For either party, fix that party's contribution. A fresh independent
contribution from the peer gives the same joint shares as our ideal sampler. -/
theorem fresh (f : WordFn n k) (q : BitVec n × BitVec n) (p : Bool) (r : BitVec k) :
    (uniform k).pmf.map (fun t =>
      unpack (masked f (if p then submit q t r else submit q r t))) =
    (uniform k).pmf.map (fun m => (m, f q - m)) := by
  rw [← Draw.pmf_map, ← Draw.pmf_map]
  apply Draw.pmf_eq_of_expect
  intro test
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, Draw.expect_bind, Draw.expect, shares]
  · simp_rw [BitVec.add_comm r _]
    exact uniform_add r (fun m => test (m, f q - m))
  · exact uniform_add r (fun m => test (m, f q - m))

/-- The same circuit must compute the implementation and realize the
independently specified masked map. A separate equality pins its semantics
even when the environment does not request delivery. -/
def Secure (impl ref : WordFn n k) : Prop :=
  ∃ c : Netlist n k, MPC.circuitFunctionality 2 (n+k) k c = masked impl ∧
    MPC.circuitFunctionality 2 (n+k) k c = masked ref ∧
    Realizes (GMW2PC.gmwPassiveProtocol c) (fsfe (masked ref))

theorem synthesize (impl : WordFn n k) :
    ∃ c : Netlist n k, MPC.circuitFunctionality 2 (n+k) k c = masked impl := by
  let packed : BitString (2*(n+k)) → BitString (2*k) := fun x =>
    BitString.blocksEquiv.symm (masked impl (BitString.blocksEquiv x))
  obtain ⟨c,h⟩ := boolean_circuit packed
  refine ⟨c, ?_⟩
  funext x
  change BitString.block (c.eval Boolean.interpretation (BitString.blocksEquiv.symm x)) = _
  rw [h]
  simp only [packed, Equiv.apply_symm_apply, BitString.block_blocksEquiv_symm]

theorem certify {impl ref : WordFn n k} (h : ∀ q, impl q = ref q) : Secure impl ref := by
  obtain ⟨c,hc⟩ := synthesize impl
  have eq := hc.trans (congrArg masked (funext h))
  refine ⟨c,hc,eq,?_⟩
  have uc := GMW2PC.gmwPassiveProtocol_realizes c
  rw [eq] at uc
  exact uc

theorem Secure.correct {impl ref : WordFn n k} (h : Secure impl ref)
    (q : BitVec n × BitVec n) : impl q = ref q := by
  obtain ⟨c, hi, hr, _⟩ := h
  have e := hi.symm.trans hr
  rw [← reconstruct impl q 0 0, e]
  exact reconstruct ref q 0 0

/-- Reuse an outer realization proof after replacing one ideal masked
operator by its passive GMW implementation. -/
theorem Secure.compose {impl ref : WordFn n k} (h : Secure impl ref)
    {In Out Q R B D : Type} {F : IdealFunctionality 2 In Out B D}
    {ρ : HybridProtocol 2 In Out Q R (SFEInput (BitString (n+k))) (SFEOutput (BitString k))}
    {b : Polynomial Nat} (bound : ρ.PolyBounded b)
    (outer : Realizes (UC.compose ρ (fsfe (masked ref)).toProtocol) F) :
    ∃ c : Netlist n k, MPC.circuitFunctionality 2 (n+k) k c = masked impl ∧
      Realizes (UC.compose ρ (GMW2PC.gmwPassiveProtocol c)) F := by
  obtain ⟨c, hc, _, uc⟩ := h
  exact ⟨c, hc, Realizes.compose_trans bound uc outer⟩

end Study.Upstream.GMW
