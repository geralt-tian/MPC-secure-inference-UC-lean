import Cslib.Crypto.Protocols.SecretSharing.Defs
import Mathlib.Data.FinEnum

/-!
Two-party additive sharing modulo 2^w in CSLib's secret-sharing interface.
For either party the restricted distribution is independent of the secret.
The posterior statement is CSLib's theorem for every prior and every
view of positive probability. This concerns one sharing with a fresh mask.
-/
set_option autoImplicit false
namespace Study.Upstream.Sharing

open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability.PMF

variable {w : Nat}

/-- The reflection symmetry needed from the randomness distribution. -/
def MaskLaw (μ : PMF (BitVec w)) : Prop :=
  ∀ x : BitVec w, μ.map (fun r => x - r) = μ

def shares (r x : BitVec w) (p : Bool) : BitVec w :=
  if p then x - r else r

def authorized (s : Finset Bool) : Prop := false ∈ s ∧ true ∈ s

/-- Reconstruction uses both shares. The value off the authorized domain
is arbitrary and is never used in the correctness assertion. -/
def recover (s : Finset Bool) (v : s → BitVec w) : BitVec w :=
  if h : false ∈ s ∧ true ∈ s then v ⟨false, h.1⟩ + v ⟨true, h.2⟩ else 0

theorem add_shares (r x : BitVec w) : shares r x false + shares r x true = x := by
  change r + (x - r) = x
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

private def repeatMask (s : Finset Bool) (r : BitVec w) (_ : s) : BitVec w := r

/-- A singleton has the mask law. For the empty coalition this pushforward
is concentrated on the unique empty view. -/
theorem view_as_mask (μ : PMF (BitVec w)) (h : MaskLaw μ) (s : Finset Bool)
    (hs : ¬ authorized s) (x : BitVec w) :
    viewDistOf μ shares s x = μ.map (repeatMask s) := by
  unfold viewDistOf
  by_cases ht : true ∈ s
  · have only (i : s) : i.val = true := by
      rcases i with ⟨p, hp⟩
      cases p
      · exact (hs ⟨hp, ht⟩).elim
      · rfl
    have eq : (fun r : BitVec w => fun i : s => shares r x i.val) =
        repeatMask s ∘ (fun r => x - r) := by
      funext r i
      rw [only i]
      rfl
    rw [eq, ← PMF.map_comp, h x]
  · have only (i : s) : i.val = false := by
      rcases i with ⟨p, hp⟩
      cases p
      · rfl
      · exact (ht hp).elim
    have eq : (fun r : BitVec w => fun i : s => shares r x i.val) = repeatMask s := by
      funext r i
      rw [only i]
      rfl
    rw [eq]

/-- Both parties are needed to reconstruct. All other views are private. -/
def scheme (μ : PMF (BitVec w)) (h : MaskLaw μ) :
    Scheme (BitVec w) (BitVec w) Bool (BitVec w) where
  gen := μ
  share := shares
  reconstruct := recover
  authorized := authorized
  authorized_mono := by
    intro s t hst hs
    have sub : s ⊆ t := hst
    exact ⟨sub hs.1, sub hs.2⟩
  correct := by
    intro r x s hs
    unfold recover
    rw [dite_eq_left (show false ∈ s ∧ true ∈ s from hs)]
    exact add_shares r x
  view_indist := by
    intro s hs x y
    exact (view_as_mask μ h s hs x).trans (view_as_mask μ h s hs y).symm

variable (μ : PMF (BitVec w)) (h : MaskLaw μ)

theorem reconstruct (r x : BitVec w) :
    (scheme μ h).reconstruct {false, true} ((scheme μ h).view {false, true} r x) = x :=
  (scheme μ h).reconstruct_view_eq_secret r x
    (show authorized {false, true} by simp [authorized])

theorem singleton_unauthorized (p : Bool) : ¬ authorized {p} := by
  cases p <;> simp [authorized]

theorem private_singleton (p : Bool) (x y : BitVec w) :
    (scheme μ h).viewDist {p} x = (scheme μ h).viewDist {p} y :=
  (scheme μ h).viewDist_eq_of_not_authorized
    (singleton_unauthorized p) x y

theorem perfectlyPrivate : (scheme μ h).PerfectlyPrivate :=
  (scheme μ h).perfectlyPrivate

theorem posterior_singleton (p : Bool) (prior : PMF (BitVec w))
    (v : ({p} : Finset Bool) → BitVec w)
    (hv : v ∈ (prior.bind ((scheme μ h).viewDist {p})).support) :
    (scheme μ h).posteriorSecretDist {p} prior v hv = prior :=
  perfectlyPrivate μ h {p} (singleton_unauthorized p) prior v hv

private theorem involution (x r : BitVec w) : x - (x - r) = r := by
  calc
    _ = (r + (x - r)) - (x - r) := by rw [BitVec.add_comm r, BitVec.sub_add_cancel]
    _ = r := BitVec.add_sub_cancel _ _

/-- CSLib's uniform PMF satisfies the symmetry for all widths, including zero. -/
theorem uniform_mask (w : Nat) : MaskLaw (uniformOfFintype (BitVec w)) := by
  intro x
  let reflect : BitVec w ≃ BitVec w :=
    ⟨fun r => x - r, fun r => x - r, involution x, involution x⟩
  exact uniformOfFintype_map_equiv reflect

noncomputable def uniformScheme (w : Nat) :
    Scheme (BitVec w) (BitVec w) Bool (BitVec w) :=
  scheme (uniformOfFintype (BitVec w)) (uniform_mask w)

theorem uniform_perfectlyPrivate (w : Nat) : (uniformScheme w).PerfectlyPrivate :=
  (uniformScheme w).perfectlyPrivate

end Study.Upstream.Sharing
