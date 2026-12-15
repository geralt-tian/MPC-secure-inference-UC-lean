import Std

/-!
SEAF §4.2.2, finite reference optimizer for Algorithm 5. The target is an
integer-valued reference in output ULPs on the encoded input grid. Unlike
a continuous affine fit this objective includes floor division. Enumeration
is a specification for small instances, independent of external solvers.
-/
set_option autoImplicit false
namespace Study.SEAF.Precision

structure Grid where
  bits : Nat
  f : Nat
  h : Nat
  s : Nat
  negative : Bool
  security : Nat
  hs : s ≤ h
  hw : h < bits
  fw : f < bits

structure Config where
  fa : Nat
  fd : Nat
  deriving DecidableEq

structure Row where
  a : Int
  d : Int
  deriving DecidableEq

variable (g : Grid) (target : Int → Int)

def width : Nat := 2^(g.h-g.s)
def left : Int := if g.negative then -2^g.h else 0
def point (u : Nat) : Int := left g + u
def index (x : Int) : Nat := (x % 2^g.h).toNat / width g

theorem partition (u : Nat) (hu : u < 2^g.h) :
    index g (point g u) = u / width g ∧ u / width g < 2^g.s ∧
    u % width g < width g ∧ u / width g * width g + u % width g = u := by
  have hd : 0 < width g := Nat.pow_pos (by decide)
  have hx : (u : Int) < 2^g.h := by simpa using Int.ofNat_lt.mpr hu
  have hi : (point g u) % 2^g.h = u := by
    unfold point left
    split
    · rw [Int.add_comm, ← Int.sub_eq_add_neg, Int.sub_emod_right]
      exact Int.emod_eq_of_lt (by omega) hx
    · rw [Int.zero_add]
      exact Int.emod_eq_of_lt (by omega) hx
  refine ⟨by simp [index, hi], (Nat.div_lt_iff_lt_mul hd).mpr ?_,
    Nat.mod_lt _ hd, Nat.div_add_mod' _ _⟩
  rw [Nat.mul_comm, width, Nat.pow_sub_mul_pow _ g.hs]
  exact hu

/-- Cost proxy in Eq. (8), using the paper's signed widths. -/
def cost (p : Config) : Nat :=
  let la := p.fa + 1
  let ld := p.fd + 1
  (2*g.security + 2^g.s + 2*g.bits + la + 4)*la + ld*2^g.s +
    15*g.security + 3*g.bits - g.f + (g.security+14)*(g.h-g.s)

def affine (p : Config) (r : Row) (x δ : Int) : Int :=
  r.a*x / 2^p.fa + r.d*2^(g.f-p.fd) + δ

private def peak (n : Nat) (f : Nat → Nat) : Nat :=
  (List.range n).foldr (fun i m => max (f i) m) 0

private theorem peak_le {n ε : Nat} {f : Nat → Nat} :
    peak n f ≤ ε ↔ ∀ i < n, f i ≤ ε := by
  have aux (l : List Nat) :
      l.foldr (fun i m => max (f i) m) 0 ≤ ε ↔ ∀ i ∈ l, f i ≤ ε := by
    induction l with
    | nil => simp
    | cons i l ih => simp [Nat.max_le, ih]
  simp only [peak, aux, List.mem_range]

def rowError (p : Config) (i : Nat) (r : Row) : Nat :=
  peak (width g) fun j =>
    let x := point g (i * width g + j)
    (affine g p r x 0 - target x).natAbs

def gridError (p : Config) (tab : Nat → Row) : Nat :=
  peak (2^g.s) fun i => rowError g target p i (tab i)

private def coeffs (b : Nat) : List Int :=
  (List.range (2 * 2^b - 1)).map fun (i : Nat) => (i : Int) + 1 - 2^b

private theorem coeff_mem (b : Nat) (v : Int) :
    v ∈ coeffs b ↔ -2^b < v ∧ v < 2^b := by
  have hp : 0 < (2:Nat)^b := Nat.pow_pos (by decide)
  have hv : ((2:Nat)^b : Int) = 2^b := by simp
  simp only [coeffs, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro h
    exact ⟨(v + 2^b - 1).toNat, by omega, by omega⟩

def valid (p : Config) (r : Row) : Prop :=
  (-2^p.fa < r.a ∧ r.a < 2^p.fa) ∧ (-2^p.fd < r.d ∧ r.d < 2^p.fd)

private def rows (p : Config) : List Row :=
  (coeffs p.fa).flatMap fun a => (coeffs p.fd).map fun d => ⟨a,d⟩

private theorem row_mem (p : Config) (r : Row) : r ∈ rows p ↔ valid p r := by
  cases r
  simp [rows, coeff_mem, valid]

private theorem nonempty (p : Config) : rows p ≠ [] := by
  have ha : 0 < (2:Int)^p.fa := Int.pow_pos (by decide)
  have hd : 0 < (2:Int)^p.fd := Int.pow_pos (by decide)
  have h := (row_mem p ⟨0,0⟩).mpr (by unfold valid; dsimp; omega)
  exact List.ne_nil_of_mem h

/-- Coefficients can differ across rows but precisions cannot. -/
def fit (p : Config) (i : Nat) : Row :=
  (rows p).minOn (rowError g target p i) (nonempty p)

theorem row_minimax (p : Config) (i : Nat) :
    valid p (fit g target p i) ∧ ∀ r, valid p r →
      rowError g target p i (fit g target p i) ≤ rowError g target p i r :=
  ⟨(row_mem p _).mp List.minOn_mem,
   fun r hr => List.apply_minOn_le_of_mem ((row_mem p r).mpr hr)⟩

theorem grid_minimax (p : Config) (tab : Nat → Row) (ok : ∀ i < 2^g.s, valid p (tab i)) :
    gridError g target p (fit g target p) ≤ gridError g target p tab := by
  apply peak_le.mpr
  intro i hi
  exact Nat.le_trans ((row_minimax g target p i).2 _ (ok i hi))
    (peak_le.mp (Nat.le_refl (gridError g target p tab)) i hi)

def feasible (ε : Nat) (p : Config) : Bool :=
  decide (0 < p.fa ∧ p.fa ≤ g.f ∧ 0 < p.fd ∧ p.fd ≤ g.f ∧
    gridError g target p (fit g target p) ≤ ε)

/-- Testing just the fitted table is complete for this finite row space. -/
theorem feasible_iff (ε : Nat) (p : Config) :
    feasible g target ε p = true ↔ 0 < p.fa ∧ p.fa ≤ g.f ∧ 0 < p.fd ∧ p.fd ≤ g.f ∧
      ∃ tab, (∀ i < 2^g.s, valid p (tab i)) ∧ gridError g target p tab ≤ ε := by
  simp only [feasible, decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,d,fit g target p,fun i _ => (row_minimax g target p i).1,e⟩
  · rintro ⟨a,b,c,d,tab,ok,e⟩
    exact ⟨a,b,c,d,Nat.le_trans (grid_minimax g target p tab ok) e⟩

def choose (ε : Nat) (ps : List Config) : Option Config :=
  (ps.filter (feasible g target ε)).minOn? (cost g)

variable {g target} {ε : Nat} {ps : List Config} {p : Config}

theorem chosen_feasible (h : choose g target ε ps = some p) :
    p ∈ ps ∧ 0 < p.fa ∧ p.fa ≤ g.f ∧ 0 < p.fd ∧ p.fd ≤ g.f ∧
      gridError g target p (fit g target p) ≤ ε := by
  have e := List.mem_filter.mp (List.minOn?_mem h)
  exact ⟨e.1, of_decide_eq_true e.2⟩

/-- Compare against every valid table at every listed admissible precision. -/
theorem chosen_optimal (h : choose g target ε ps = some p)
    (q : Config) (hq : q ∈ ps) (ha : 0 < q.fa ∧ q.fa ≤ g.f)
    (hd : 0 < q.fd ∧ q.fd ≤ g.f) (tab : Nat → Row)
    (ok : ∀ i < 2^g.s, valid q (tab i)) (err : gridError g target q tab ≤ ε) :
    cost g p ≤ cost g q := by
  have hm : q ∈ ps.filter (feasible g target ε) := List.mem_filter.mpr
    ⟨hq, decide_eq_true ⟨ha.1,ha.2,hd.1,hd.2,Nat.le_trans (grid_minimax g target q tab ok) err⟩⟩
  unfold choose at h
  rw [List.minOn?_eq_some_minOn (List.ne_nil_of_mem hm)] at h
  rw [← Option.some.inj h]
  exact List.apply_minOn_le_of_mem hm

theorem no_choice : choose g target ε ps = none ↔ ∀ q ∈ ps, feasible g target ε q = false := by
  simp [choose, List.minOn?_eq_ite, List.filter_eq_nil_iff]

/-- Any signed grid input, including the left endpoint. The extra unit
accounts for an additive truncation perturbation of magnitude at most one. -/
theorem chosen_error (h : choose g target ε ps = some p) (x δ : Int)
    (hx : left g ≤ x ∧ x < left g + 2^g.h) (hδ : -1 ≤ δ ∧ δ ≤ 1) :
    (affine g p (fit g target p (index g x)) x δ - target x).natAbs ≤ ε+1 := by
  let u := (x - left g).toNat
  have he : point g u = x := by unfold point u; omega
  have hu : u < 2^g.h := by
    apply Int.ofNat_lt.mp
    have hx' : (u:Int) < 2^g.h := by unfold u; omega
    simpa using hx'
  obtain ⟨hi, hr, hj, hgrid⟩ := partition g u hu
  rw [he] at hi
  have h0 := (chosen_feasible h).2.2.2.2.2
  have h1 := peak_le.mp (peak_le.mp h0 _ hr) _ hj
  simp only [hgrid, he] at h1
  rw [hi]
  unfold affine at *
  omega

/-- Four negative inputs, two rows. The cheapest precision cannot represent
the target exactly. A cheaper feasible setting beats the first listed one. -/
theorem regression :
    let demo : Grid := ⟨5,2,2,1,true,128,by decide,by decide,by decide⟩
    choose demo (fun _ => 1) 0 [⟨1,1⟩] = none ∧
    choose demo (fun _ => 1) 0 [⟨2,2⟩,⟨1,1⟩,⟨1,2⟩] = some ⟨1,2⟩ := by
  decide +kernel

end Study.SEAF.Precision
