import MpcUC.LocalLaw

/-! Uniform additive masks at arbitrary word widths, with no probability axioms. -/
set_option autoImplicit false
namespace PortUC

private def bits : Nat → Draw Nat
  | 0 => .pure 0
  | w + 1 => .coin (bits w) ((bits w).bind fun n => .pure (2^w + n))

/-- Exactly w independent coin flips. -/
def uniform (w : Nat) : Draw (BitVec w) :=
  (bits w).bind fun n => .pure (BitVec.ofNat w n)

private def scale : Nat → Rat → Rat
  | 0, r => r
  | w+1, r => scale w r / 2

private theorem scale_add (w : Nat) (a b : Rat) :
    scale w (a+b) = scale w a + scale w b := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [scale, ih]; grind

private theorem average (w : Nat) (f : Nat → Rat) :
    (bits w).expect f = scale w (((List.range (2^w)).map f).sum) := by
  induction w generalizing f with
  | zero => simp [bits, Draw.expect, scale, Rat.add_zero]
  | succ w ih =>
    rw [Nat.pow_succ, Nat.mul_two, List.range_add]
    simp only [bits, Draw.expect, Draw.expect_bind, ih, List.map_append, List.sum_append,
      List.map_map, scale, scale_add, Function.comp_def]

variable {α β : Type} {w : Nat}

private theorem nodup_map {xs : List α} (h : xs.Nodup) (f : α → β)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp h
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      exact hx ((inj y (by simp [hy]) x (by simp) he) ▸ hy)
    · exact ih ht (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))

private def words (w : Nat) := (List.range (2^w)).map (BitVec.ofNat w)

private theorem nodup_words (w : Nat) : (words w).Nodup := by
  apply nodup_map List.nodup_range
  intro x hx y hy e
  have h := congrArg BitVec.toNat e
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (List.mem_range.mp hx),
    Nat.mod_eq_of_lt (List.mem_range.mp hy)] using h

private theorem mem_words (x : BitVec w) : x ∈ words w :=
  List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr x.isLt, by simp⟩

private theorem avg_words (w : Nat) (f : BitVec w → Rat) :
    (uniform w).expect f = scale w (((words w).map f).sum) := by
  simp only [uniform, Draw.expect_bind, Draw.expect, average, words, List.map_map,
    Function.comp_def]

/-- Reindex all masks by any bijection. -/
theorem uniform_perm (g inv : BitVec w → BitVec w)
    (left : ∀ x, inv (g x) = x) (right : ∀ x, g (inv x) = x) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (g r)) = (uniform w).expect f := by
  have hnd := nodup_map (nodup_words w) g
    (fun x _ y _ e => (left x).symm.trans ((congrArg inv e).trans (left y)))
  have perm : ((words w).map g).Perm (words w) := by
    apply (List.perm_ext_iff_of_nodup hnd (nodup_words w)).mpr
    exact fun x => ⟨fun _ => mem_words x,
      fun _ => List.mem_map.mpr ⟨inv x, mem_words _, right x⟩⟩
  rw [avg_words, avg_words, ← perm_sum perm f, List.map_map]
  rfl

theorem uniform_sub (x : BitVec w) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (x - r)) = (uniform w).expect f := by
  have inv (r : BitVec w) : x - (x - r) = r := by
    calc
      _ = (r + (x - r)) - (x - r) := by rw [BitVec.add_comm r, BitVec.sub_add_cancel]
      _ = r := BitVec.add_sub_cancel _ _
  exact uniform_perm (fun r => x-r) (fun r => x-r) inv inv f

theorem uniform_add (x : BitVec w) (f : BitVec w → Rat) :
    (uniform w).expect (fun r => f (r + x)) = (uniform w).expect f :=
  uniform_perm (fun r => r+x) (fun r => r-x) (fun r => BitVec.add_sub_cancel r x)
    (fun r => BitVec.sub_add_cancel r x) f

end PortUC
