import MpcUC.CrypTen.FixedProduct

/-!
# A nonempty reduction over shared words

The public order is a first index followed by a list of further indices.
A singleton simply returns its original shares. Every subsequent step
applies a binary protocol that freshly shares its result, carrying the
local intermediate share and the gate's entire transcript to completion.
Indices may repeat. The simulator receives only the local input vector
at start and its final output share at finish.

Raw product uses the word ring. Fixed product rescales after each
multiplication in the specified order, including when a raw word wraps.
-/
set_option autoImplicit false
namespace CrypTen.Product
open PortUC PortUC.Bridge PortUC.Bridge.Staged
open Cslib.Crypto.Protocols.UC
open Contract (own)

structure Gate where
  op : Word → Word → Word
  E : Type
  T : Type
  real : Bool → Port TwoInputs Shares E T
  plan : Bool → Shares → Draw (E × (Word → T))
  joint : (fresh (fun q => op (left q) (right q))).Matches real plan

def raw : Gate :=
  ⟨(· * ·), _, _, Beaver.real 64, Beaver.plan 64, Beaver.joint 64⟩

def fixed (s : Nat) : Gate :=
  ⟨fun x y => (x*y).sshiftRight s, _, _, FixedProduct.real FixedProduct.mul s,
    FixedProduct.plan FixedProduct.mul s, FixedProduct.joint FixedProduct.mul s⟩

abbrev Input (I : Type) := I → Word
abbrev Request (I : Type) := Input I × Input I

variable {I : Type}

def entry (q : Request I) (i : I) := q.1 i + q.2 i

/-- In addition to a joint law, the reduction needs a sampler for the
observed local result and a reconstruction rule for the next stage. -/
structure Program (I : Type) where
  value : Request I → Word
  contract : Contract (Input I) (Request I) Word
  inputs : contract.inputs = Inputs.pair (Input I)
  recon : ∀ q o, contract.post q o → join o = value q
  mask : Bool → Input I → Draw Word
  localLaw : ∀ p q (f : Word → Rat),
    (contract.sample q).expect (fun o => f (own p o)) =
      (mask p (own p q)).expect f
  E : Type
  T : Type
  real : Bool → Port (Request I) Shares E T
  plan : Bool → Input I → Draw (E × (Word → T))
  joint : contract.Matches real plan

def first (i : I) : Program I where
  value q := entry q i
  contract := Local.contract (fun _ (x : Input I) => x i)
  inputs := rfl
  recon := by
    intro q o h
    change o = (q.1 i,q.2 i) at h
    rw [h]
    rfl
  mask _ x := .pure (x i)
  localLaw := by intro p q f; cases p <;> rfl
  E := Input I
  T := Word
  real := Local.real (fun _ (x : Input I) => x i)
  plan := Local.plan
  joint := Local.joint _

def wire (i : I) (_ : Bool) (x : Input I) (b : Word) : Shares := (b, x i)

variable (g : Gate)

def step (a : Program I) (i : I) : Program I where
  value q := g.op (a.value q) (entry q i)
  contract := fresh (fun q => g.op (a.value q) (entry q i))
  inputs := rfl
  recon _ _ h := h
  mask := localMask
  localLaw := marginal _
  E := Input I
  T := Sequential.Record Word a.E a.T g.E g.T
  real := Sequential.link (wire i) a.real g.real
  plan := Sequential.plan (wire i) a.mask a.plan g.plan
  joint := by
    refine Sequential.joint _ (wire i) a.mask a.joint g.joint a.inputs rfl rfl a.localLaw ?_
    intro q v h
    change (uniform 64).bind (fun r =>
      Draw.pure (r, g.op (join v) (entry q i) - r)) = _
    rw [a.recon q v h]
    rfl

def fold (i : I) (is : List I) := is.foldl (step g) (first i)

variable (i : I) (is : List I)

def reference (q : Request I) : Word :=
  (is.map (entry q)).foldl g.op (entry q i)

private theorem value_aux (q : Request I) (a : Program I) :
    (is.foldl (step g) a).value q = (is.map (entry q)).foldl g.op (a.value q) := by
  induction is generalizing a with
  | nil => rfl
  | cons j js ih => exact ih (step g a j)

theorem value (q : Request I) : (fold g i is).value q = reference g i is q :=
  value_aux g is q (first i)

theorem singleton (q : Request I) :
    (fold g i []).contract.sample q = .pure (q.1 i, q.2 i) := rfl

private theorem fresh_aux (a : Program I) (j : I) :
    (is.foldl (step g) (step g a j)).contract =
      fresh (is.foldl (step g) (step g a j)).value := by
  induction is generalizing a j with
  | nil => rfl
  | cons h t ih => exact ih (step g a j) h

theorem nonsingleton (j : I) :
    (fold g i (j::is)).contract = fresh (reference g i (j::is)) := by
  rw [← funext (value g i (j::is))]
  exact fresh_aux g is (first i) j

theorem certified : Certified (fold g i is).contract.spec (fold g i is).real :=
  (fold g i is).contract.certify (fold g i is).joint

def operator := (fold g i is).contract.operator (certified g i is)

theorem secure : Realizes (operator g i is).protocol (operator g i is).ideal :=
  (operator g i is).realization

def Completed (κ : Nat) (p : Bool) (q : Request I) (v : Word) : Prop :=
  (∃ o, Returns (Inputs.pair (Input I)) (fold g i is).real κ p q o) ∧
  (∀ o, Returns (Inputs.pair (Input I)) (fold g i is).real κ p q o → join o = v)

theorem honest (κ : Nat) (p : Bool) (q : Request I) :
    Completed g i is κ p q (reference g i is q) := by
  let a := fold g i is
  have ret := a.contract.honest (P := a.real) (certified g i is).correct κ p q
  rw [a.inputs] at ret
  exact ⟨ret.1, fun o h => (a.recon q o (ret.2 o h)).trans (value g i is q)⟩

theorem raw_secure :
    Realizes (operator raw i is).protocol (operator raw i is).ideal :=
  secure raw i is

private theorem fold_mul (xs : List Word) (x : Word) :
    xs.foldl (· * ·) x = x * xs.prod := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih => rw [List.foldl_cons, ih, List.prod_cons, mul_assoc]

theorem raw_reference (q : Request I) :
    reference raw i is q = ((i::is).map (entry q)).prod := by
  rw [List.map_cons, List.prod_cons]
  exact fold_mul _ _

theorem raw_honest (κ : Nat) (p : Bool) (q : Request I) :
    Completed raw i is κ p q ((i::is).map (entry q)).prod := by
  rw [← raw_reference i is q]
  exact honest raw i is κ p q

/-- The integer reference applies the signed interpretation to each
ring product first, then takes the Euclidean floor and re-encodes. -/
def floorStep (s : Nat) (x y : Word) : Word :=
  BitVec.ofInt 64 ((x*y).toInt / (2 : Int)^s)

theorem floor_step (s : Nat) : (fixed s).op = floorStep s := by
  funext x y
  change (x*y).sshiftRight s = BitVec.ofInt 64 ((x*y).toInt / (2 : Int)^s)
  rw [← ViaBinary.signed_shift s (x*y), BitVec.ofInt_toInt]
  rfl

theorem fixed_secure (s : Nat) :
    Realizes (operator (fixed s) i is).protocol (operator (fixed s) i is).ideal :=
  secure (fixed s) i is

theorem fixed_honest (s : Nat) (κ : Nat) (p : Bool) (q : Request I) :
    Completed (fixed s) i is κ p q ((is.map (entry q)).foldl (floorStep s) (entry q i)) := by
  rw [← floor_step s]
  exact honest (fixed s) i is κ p q

/-- At scale two, re-associating factors can change the rounded result.
The order in the public list is part of the fixed-point specification. -/
theorem order_witness :
    floorStep 1 (floorStep 1 1 1) 4 = 0 ∧
    floorStep 1 1 (floorStep 1 1 4) = 1 ∧
    floorStep 1 (floorStep 1 4 1) 1 = 1 := by decide +kernel

end CrypTen.Product
