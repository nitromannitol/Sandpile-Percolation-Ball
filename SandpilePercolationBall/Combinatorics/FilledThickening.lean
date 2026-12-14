import SandpilePercolationBall.Combinatorics.MinimalCut
import SandpilePercolationBall.Percolation.SparseFailuresCount

/-!
# Filled thickenings of sets of tile indices

Let `C` be a finite set of sites of `ℤ^d` (in the application, tile indices) that is connected
for sup-distance adjacency of range two. Its *thickening* `thicken C` is the set of sites at sup
distance at most one from `C`. The *filled thickening* `filledThickening C` is obtained by
filling the finite nearest-neighbour holes of the thickening: it is the complement of the
unbounded nearest-neighbour component of the complement of `thicken C`.

Concretely, every site of `thicken C` lies in the box `[-R, R]^d` with `R = fillRadius C`. A site
is *exterior* (`IsExterior C x`) if a nearest-neighbour path avoiding `thicken C` joins it to a
site outside this box, and `filledThickening C` is the set of sites of the box that are not
exterior. For `d ≥ 2` the complement of the box is connected, so the exterior sites form the
unbounded component of the complement of `thicken C`.

## Main statements

* `SandpileBall.thicken_subset_filledThickening`: the filled thickening contains the thickening.
* `SandpileBall.isConnectedFor_filledThickening`: the filled thickening is connected for
  nearest-neighbour adjacency.
* `SandpileBall.isConnectedOn_compl_filledThickening`: for `d ≥ 2`, so is its complement.
* `SandpileBall.isExterior_iff_of_fillRadius_le`: for `d ≥ 2`, exterior sites are those joined
  outside the thickening to sites outside any box containing the thickening; so the definition
  does not depend on the choice of the box.
* `SandpileBall.innerEnd_mem_thicken`, `SandpileBall.supSeparated_outerEnd`: the endpoint in the
  filled thickening of a boundary bond lies within sup distance one of `C`, and the other endpoint
  lies at sup distance at least two from `C`.
* `SandpileBall.isConnectedFor_plaquetteAdj_edgeBoundary_filledThickening`: the edge boundary of
  the filled thickening is plaquette connected.
* `SandpileBall.two_mul_diam_filledThickening_add_one_le`,
  `SandpileBall.card_pow_filledThickening_le`: the number `N` of boundary bonds controls the
  diameter and, by lattice isoperimetry, the volume of the filled thickening.
* `SandpileBall.card_image_edgeBoundary_filledThickening_le`: the boundaries of size `N` of the
  filled thickenings of connected sets meeting the box `[-C_* N, C_* N]^d` number at most
  `(2C_* + 3)^d (N + 1)^d plaquetteConst d ^ N`.

Each boundary bond is oriented from its endpoint in the set (`innerEnd`) to its endpoint outside
the set (`outerEnd`), so `#(edgeBoundary F)` is the number of outgoing oriented edges of `F`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Nearest-neighbour paths -/

section Paths

private theorem unitVec_apply (i k : Fin d) : unitVec i k = if k = i then 1 else 0 :=
  Pi.single_apply i 1 k

private theorem add_unitVec_apply (x : Site d) (i k : Fin d) :
    (x + unitVec i) k = x k + if k = i then 1 else 0 := by
  rw [Pi.add_apply, unitVec_apply]

private theorem sub_unitVec_apply (x : Site d) (i k : Fin d) :
    (x - unitVec i) k = x k - if k = i then 1 else 0 := by
  rw [Pi.sub_apply, unitVec_apply]

theorem LatticeAdj.abs_sub_le_one {x y : Site d} (h : LatticeAdj x y) (k : Fin d) :
    |x k - y k| ≤ 1 := by
  obtain ⟨i, rfl | rfl⟩ := h <;> rw [add_unitVec_apply] <;> split_ifs <;> simp

/-- Nearest-neighbour adjacency is sup-distance adjacency of range one. -/
theorem LatticeAdj.supAdj {x y : Site d} (h : LatticeAdj x y) : supAdj 1 x y := by
  refine ⟨?_, fun k => by exact_mod_cast h.abs_sub_le_one k⟩
  obtain ⟨i, rfl | rfl⟩ := h
  · exact (add_unitVec_ne_self x i).symm
  · exact add_unitVec_ne_self y i

/-- Nearest-neighbour paths inside a set can be reversed. -/
theorem reflTransGen_latticeAdj_symm {S : Set (Site d)} {x y : Site d}
    (h : Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ LatticeAdj a b) x y) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ LatticeAdj a b) y x := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

/-- A step from `x` towards `y` in one coordinate where they differ. -/
private theorem exists_step_toward {x y : Site d} {k : Fin d} (hk : x k ≠ y k) :
    ∃ x' : Site d, LatticeAdj x x' ∧
      (∀ j, (x j ≤ x' j ∧ x' j ≤ y j ∨ y j ≤ x' j ∧ x' j ≤ x j) ∧
        (x' j - y j).natAbs ≤ (x j - y j).natAbs) ∧
      (x' k - y k).natAbs < (x k - y k).natAbs := by
  rcases lt_or_gt_of_ne hk with h | h
  · refine ⟨x + unitVec k, ⟨k, .inl rfl⟩, fun j => ?_, ?_⟩
    · rw [add_unitVec_apply]
      split_ifs with hj
      · subst hj
        omega
      · simp only [add_zero]
        exact ⟨by omega, le_rfl⟩
    · simp only [add_unitVec_apply, ↓reduceIte]
      omega
  · refine ⟨x - unitVec k, ⟨k, .inr (sub_add_cancel x _).symm⟩, fun j => ?_, ?_⟩
    · rw [sub_unitVec_apply]
      split_ifs with hj
      · subst hj
        omega
      · simp only [sub_zero]
        exact ⟨by omega, le_rfl⟩
    · simp only [sub_unitVec_apply, ↓reduceIte]
      omega

/-- **Monotone paths.** If `S` contains every site lying coordinatewise between `x` and `y`, then
`x` and `y` are joined by a nearest-neighbour path inside `S`. -/
theorem reflTransGen_of_forall_between {S : Set (Site d)} {x y : Site d}
    (hS : ∀ z : Site d, (∀ k, x k ≤ z k ∧ z k ≤ y k ∨ y k ≤ z k ∧ z k ≤ x k) → z ∈ S) :
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ LatticeAdj a b) x y := by
  suffices key : ∀ n : ℕ, ∀ x : Site d, ∑ k, (x k - y k).natAbs ≤ n →
      (∀ z : Site d, (∀ k, x k ≤ z k ∧ z k ≤ y k ∨ y k ≤ z k ∧ z k ≤ x k) → z ∈ S) →
      Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ LatticeAdj a b) x y from
    key _ x le_rfl hS
  intro n
  induction n with
  | zero =>
    intro x hx _
    have hxy : x = y := funext fun k => by
      have := (sum_eq_zero_iff.1 (Nat.le_zero.1 hx)) k (mem_univ k)
      omega
    exact hxy ▸ .refl
  | succ n ih =>
    intro x hx hS
    by_cases hxy : x = y
    · exact hxy ▸ .refl
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    obtain ⟨x', hadj, hbetw, hlt⟩ := exists_step_toward hk
    have hsum : ∑ j, (x' j - y j).natAbs < ∑ j, (x j - y j).natAbs :=
      sum_lt_sum (fun j _ => (hbetw j).2) ⟨k, mem_univ k, hlt⟩
    refine .head ⟨hS x fun j => by omega, hS x' fun j => (hbetw j).1, hadj⟩
      (ih x' (by omega) fun z hz => hS z fun j => ?_)
    have h₁ := hz j
    have h₂ := (hbetw j).1
    omega

/-- Two sites agreeing in a coordinate in which they lie outside `[-R, R]` are joined by a
nearest-neighbour path outside the box `[-R, R]^d`. -/
private theorem reflTransGen_compl_boxFinset_of_apply_eq {R : ℕ} {x y : Site d} {i : Fin d}
    (hx : (R : ℤ) < |x i|) (hxy : x i = y i) :
    Relation.ReflTransGen (fun a b => a ∈ (↑(boxFinset (d := d) R) : Set (Site d))ᶜ ∧
      b ∈ (↑(boxFinset (d := d) R) : Set (Site d))ᶜ ∧ LatticeAdj a b) x y :=
  reflTransGen_of_forall_between fun z hz => by
    have hzi : z i = x i := by
      have := hz i
      omega
    simp only [Set.mem_compl_iff, mem_coe, mem_boxFinset, not_forall, not_le]
    exact ⟨i, hzi ▸ hx⟩

/-- **The complement of a box is connected** for `d ≥ 2`. -/
theorem isConnectedOn_compl_boxFinset (hd : 2 ≤ d) (R : ℕ) :
    IsConnectedOn LatticeAdj (↑(boxFinset (d := d) R) : Set (Site d))ᶜ := by
  have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
  intro x hx y hy
  simp only [Set.mem_compl_iff, mem_coe, mem_boxFinset, not_forall, not_le] at hx hy
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hk⟩ := exists_ne i
    have hR : (R : ℤ) < |((R : ℤ) + 1)| := by
      rw [abs_of_pos (by positivity)]
      omega
    have h₁ := reflTransGen_compl_boxFinset_of_apply_eq (y := Function.update x k (R + 1)) hi
      (Function.update_of_ne hk.symm _ _).symm
    have h₂ := reflTransGen_compl_boxFinset_of_apply_eq (y := Function.update y k (R + 1)) hj
      (Function.update_of_ne hk.symm _ _).symm
    have h₃ := reflTransGen_compl_boxFinset_of_apply_eq (x := Function.update x k (R + 1))
      (y := Function.update y k (R + 1)) (i := k) (by simpa using hR) (by simp)
    exact h₁.trans (h₃.trans (reflTransGen_latticeAdj_symm h₂))
  · have h₁ := reflTransGen_compl_boxFinset_of_apply_eq (y := Function.update x j (y j)) hi
      (Function.update_of_ne hij _ _).symm
    have h₂ := reflTransGen_compl_boxFinset_of_apply_eq (x := Function.update x j (y j)) (y := y)
      (i := j) (by simpa using hj) (by simp)
    exact h₁.trans h₂

end Paths

/-! ### The thickening -/

section Thicken

variable {C : Finset (Site d)} {x : Site d}

/-- The thickening of a finite set `C` of sites: the sites at sup distance at most one from
`C`. -/
def thicken (C : Finset (Site d)) : Finset (Site d) := C.biUnion fun c => boxFinsetAt c 1

theorem mem_thicken : x ∈ thicken C ↔ ∃ c ∈ C, ∀ i, |x i - c i| ≤ 1 := by
  simp [thicken, mem_boxFinsetAt]

theorem subset_thicken (C : Finset (Site d)) : C ⊆ thicken C :=
  fun c hc => mem_thicken.2 ⟨c, hc, fun i => by simp⟩

/-- A site outside the thickening is at sup distance at least two from every point of `C`. -/
theorem supSeparated_of_notMem_thicken (hx : x ∉ thicken C) {c : Site d} (hc : c ∈ C) :
    SupSeparated 1 x c := by
  by_contra h
  refine hx (mem_thicken.2 ⟨c, hc, fun i => ?_⟩)
  by_contra hi
  exact h ⟨i, by exact_mod_cast not_le.1 hi⟩

/-- **The thickening is connected.** If `C` is connected for sup-distance adjacency of range two,
its thickening is connected for nearest-neighbour adjacency. -/
theorem isConnectedFor_thicken (hC : IsConnectedFor (supAdj 2) C) :
    IsConnectedFor LatticeAdj (thicken C) := by
  -- A site within sup distance one of `c ∈ C` is joined to `c` inside the thickening.
  have hbox : ∀ c ∈ C, ∀ x : Site d, (∀ i, |x i - c i| ≤ 1) →
      Relation.ReflTransGen (fun a b => a ∈ (↑(thicken C) : Set (Site d)) ∧
        b ∈ (↑(thicken C) : Set (Site d)) ∧ LatticeAdj a b) x c := by
    intro c hc x hx
    refine reflTransGen_of_forall_between fun z hz => mem_thicken.2 ⟨c, hc, fun i => ?_⟩
    have h₁ := hz i
    have h₂ := abs_le.1 (hx i)
    rw [abs_le]
    constructor <;> omega
  -- Two points of `C` at sup distance at most two are joined through a common neighbour.
  have hstep : ∀ a b, a ∈ C ∧ b ∈ C ∧ supAdj 2 a b →
      Relation.ReflTransGen (fun a b => a ∈ (↑(thicken C) : Set (Site d)) ∧
        b ∈ (↑(thicken C) : Set (Site d)) ∧ LatticeAdj a b) a b := by
    rintro a b ⟨ha, hb, -, hab⟩
    set m : Site d := fun k => (a k + b k) / 2
    have hm : ∀ i, |m i - a i| ≤ 1 ∧ |m i - b i| ≤ 1 := fun i => by
      have h := abs_le.1 (show |a i - b i| ≤ 2 by exact_mod_cast hab i)
      simp only [m, abs_le]
      omega
    exact (reflTransGen_latticeAdj_symm (hbox a ha m fun i => (hm i).1)).trans
      (hbox b hb m fun i => (hm i).2)
  have hchain : ∀ c c', Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ supAdj 2 a b) c c' →
      Relation.ReflTransGen (fun a b => a ∈ (↑(thicken C) : Set (Site d)) ∧
        b ∈ (↑(thicken C) : Set (Site d)) ∧ LatticeAdj a b) c c' := by
    intro c c' h
    induction h with
    | refl => exact .refl
    | tail _ hbd ih => exact ih.trans (hstep _ _ hbd)
  intro x hx y hy
  obtain ⟨c, hc, hxc⟩ := mem_thicken.1 hx
  obtain ⟨c', hc', hyc'⟩ := mem_thicken.1 hy
  exact (hbox c hc x hxc).trans ((hchain c c' (hC c hc c' hc')).trans
    (reflTransGen_latticeAdj_symm (hbox c' hc' y hyc')))

/-- A radius `R` such that the thickening of `C` lies in the box `[-R, R]^d`. -/
def fillRadius (C : Finset (Site d)) : ℕ := C.sup l1Norm + 1

theorem thicken_subset_boxFinset (C : Finset (Site d)) :
    thicken C ⊆ boxFinset (fillRadius C) := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := mem_thicken.1 hx
  refine mem_boxFinset.2 fun i => ?_
  have h₁ : ((c i).natAbs : ℤ) ≤ ((C.sup l1Norm : ℕ) : ℤ) := by
    exact_mod_cast (natAbs_le_l1Norm c i).trans (le_sup hc)
  rw [Int.natCast_natAbs] at h₁
  have h₂ := abs_le.1 (hxc i)
  have h₃ := le_abs_self (c i)
  have h₄ := neg_abs_le (c i)
  rw [fillRadius, abs_le]
  push_cast
  constructor <;> linarith

end Thicken

/-! ### The filled thickening -/

section Fill

variable {C : Finset (Site d)} {x y : Site d}

/-- A site is exterior to the filled thickening of `C` if a nearest-neighbour path avoiding the
thickening of `C` joins it to a site outside the box `[-R, R]^d`, `R = fillRadius C`, which
contains the thickening. -/
def IsExterior (C : Finset (Site d)) (x : Site d) : Prop :=
  ∃ y ∉ boxFinset (fillRadius C), Relation.ReflTransGen (fun a b =>
    a ∈ (↑(thicken C) : Set (Site d))ᶜ ∧ b ∈ (↑(thicken C) : Set (Site d))ᶜ ∧ LatticeAdj a b) x y

theorem isExterior_of_notMem_boxFinset (hx : x ∉ boxFinset (fillRadius C)) : IsExterior C x :=
  ⟨x, hx, .refl⟩

/-- Exterior sites lie outside the thickening. -/
theorem IsExterior.notMem_thicken (hx : IsExterior C x) : x ∉ thicken C := by
  obtain ⟨y, hy, h⟩ := hx
  rcases h.cases_head with rfl | ⟨z, hxz, -⟩
  · exact fun h => hy (thicken_subset_boxFinset C h)
  · exact hxz.1

/-- A neighbour outside the thickening of an exterior site is exterior. -/
theorem IsExterior.of_latticeAdj (hy : IsExterior C y) (hx : x ∉ thicken C)
    (hxy : LatticeAdj x y) : IsExterior C x := by
  obtain ⟨z, hz, h⟩ := hy
  exact ⟨z, hz, .head ⟨hx, IsExterior.notMem_thicken (C := C) ⟨z, hz, h⟩, hxy⟩ h⟩

open scoped Classical in
/-- **The filled thickening** of a finite set `C` of sites: the thickening `thicken C` together
with the finite nearest-neighbour holes of its complement. It consists of the sites of the box
`[-R, R]^d`, `R = fillRadius C`, that are not exterior. -/
noncomputable def filledThickening (C : Finset (Site d)) : Finset (Site d) :=
  {x ∈ boxFinset (fillRadius C) | ¬IsExterior C x}

theorem mem_filledThickening : x ∈ filledThickening C ↔ ¬IsExterior C x := by
  classical
  rw [filledThickening, mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  by_contra hx
  exact h (isExterior_of_notMem_boxFinset hx)

theorem notMem_filledThickening : x ∉ filledThickening C ↔ IsExterior C x := by
  rw [mem_filledThickening, not_not]

theorem filledThickening_subset_boxFinset (C : Finset (Site d)) :
    filledThickening C ⊆ boxFinset (fillRadius C) := by
  classical
  exact filter_subset _ _

theorem thicken_subset_filledThickening (C : Finset (Site d)) :
    thicken C ⊆ filledThickening C :=
  fun _ hx => mem_filledThickening.2 fun h => h.notMem_thicken hx

theorem subset_filledThickening (C : Finset (Site d)) : C ⊆ filledThickening C :=
  (subset_thicken C).trans (thicken_subset_filledThickening C)

/-- A site of the filled thickening with a neighbour outside it lies in the thickening. -/
theorem mem_thicken_of_latticeAdj (hx : x ∈ filledThickening C) (hy : y ∉ filledThickening C)
    (hxy : LatticeAdj x y) : x ∈ thicken C := by
  by_contra hxT
  exact mem_filledThickening.1 hx ((notMem_filledThickening.1 hy).of_latticeAdj hxT hxy)

/-- A site outside the filled thickening is at sup distance at least two from `C`. -/
theorem supSeparated_of_notMem_filledThickening (hy : y ∉ filledThickening C) {c : Site d}
    (hc : c ∈ C) : SupSeparated 1 y c :=
  supSeparated_of_notMem_thicken (fun h => hy (thicken_subset_filledThickening C h)) hc

/-- **The filled thickening is connected.** If `C` is connected for sup-distance adjacency of
range two, its filled thickening is connected for nearest-neighbour adjacency: from a site of a
hole, walking in a coordinate direction reaches the thickening before leaving the hole. -/
theorem isConnectedFor_filledThickening (hd : 0 < d) (hC : IsConnectedFor (supAdj 2) C) :
    IsConnectedFor LatticeAdj (filledThickening C) := by
  set i : Fin d := ⟨0, hd⟩
  set F := filledThickening C
  set R : ℤ := (fillRadius C : ℤ)
  have hT : ∀ n : ℕ, ∀ x ∈ F, R - x i < n → ∃ t ∈ thicken C,
      Relation.ReflTransGen (fun a b => a ∈ (↑F : Set (Site d)) ∧ b ∈ (↑F : Set (Site d)) ∧
        LatticeAdj a b) x t := by
    intro n
    induction n with
    | zero =>
      intro x hx hlt
      refine absurd (isExterior_of_notMem_boxFinset fun h => ?_) (mem_filledThickening.1 hx)
      have := abs_le.1 (mem_boxFinset.1 h i)
      push_cast at hlt
      omega
    | succ n ih =>
      intro x hx hlt
      by_cases hxT : x ∈ thicken C
      · exact ⟨x, hxT, .refl⟩
      have hx' : x + unitVec i ∈ F := mem_filledThickening.2 fun h =>
        mem_filledThickening.1 hx (h.of_latticeAdj hxT ⟨i, .inl rfl⟩)
      obtain ⟨t, ht, hpath⟩ := ih _ hx' (by
        simp only [add_unitVec_apply, ↓reduceIte]
        push_cast at hlt
        omega)
      exact ⟨t, ht, .head ⟨hx, hx', i, .inl rfl⟩ hpath⟩
  have hTF : ∀ a b, Relation.ReflTransGen (fun a b => a ∈ (↑(thicken C) : Set (Site d)) ∧
      b ∈ (↑(thicken C) : Set (Site d)) ∧ LatticeAdj a b) a b →
      Relation.ReflTransGen (fun a b => a ∈ (↑F : Set (Site d)) ∧ b ∈ (↑F : Set (Site d)) ∧
        LatticeAdj a b) a b := fun a b h =>
    Relation.ReflTransGen.mono (fun u v huv => ⟨thicken_subset_filledThickening C huv.1,
      thicken_subset_filledThickening C huv.2.1, huv.2.2⟩) _ _ h
  intro x hx y hy
  obtain ⟨t, ht, hxt⟩ := hT ((R - x i).toNat + 1) x hx (by omega)
  obtain ⟨t', ht', hyt'⟩ := hT ((R - y i).toNat + 1) y hy (by omega)
  exact hxt.trans ((hTF t t' (isConnectedFor_thicken hC t ht t' ht')).trans
    (reflTransGen_latticeAdj_symm hyt'))

/-- **The complement of the filled thickening is connected** for `d ≥ 2`: it consists of the
exterior sites, which are joined to the connected complement of the box `[-R, R]^d`. -/
theorem isConnectedOn_compl_filledThickening (hd : 2 ≤ d) (C : Finset (Site d)) :
    IsConnectedOn LatticeAdj (↑(filledThickening C) : Set (Site d))ᶜ := by
  have hmem : ∀ x, x ∈ (↑(filledThickening C) : Set (Site d))ᶜ ↔ IsExterior C x := fun x => by
    rw [Set.mem_compl_iff, mem_coe, notMem_filledThickening]
  -- A path avoiding the thickening towards a site outside the box runs through exterior sites.
  have hpath : ∀ x y, y ∉ boxFinset (fillRadius C) →
      Relation.ReflTransGen (fun a b => a ∈ (↑(thicken C) : Set (Site d))ᶜ ∧
        b ∈ (↑(thicken C) : Set (Site d))ᶜ ∧ LatticeAdj a b) x y →
      Relation.ReflTransGen (fun a b => a ∈ (↑(filledThickening C) : Set (Site d))ᶜ ∧
        b ∈ (↑(filledThickening C) : Set (Site d))ᶜ ∧ LatticeAdj a b) x y := by
    intro x y hy h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head hac hcy ih =>
      exact .head ⟨(hmem _).2 ⟨y, hy, .head hac hcy⟩, (hmem _).2 ⟨y, hy, hcy⟩, hac.2.2⟩ ih
  intro x hx y hy
  obtain ⟨x', hx', hxx'⟩ := (hmem x).1 hx
  obtain ⟨y', hy', hyy'⟩ := (hmem y).1 hy
  have hbox : Relation.ReflTransGen (fun a b => a ∈ (↑(filledThickening C) : Set (Site d))ᶜ ∧
      b ∈ (↑(filledThickening C) : Set (Site d))ᶜ ∧ LatticeAdj a b) x' y' :=
    Relation.ReflTransGen.mono (fun a b h => ⟨(hmem a).2 ⟨a, h.1, .refl⟩,
    (hmem b).2 ⟨b, h.2.1, .refl⟩, h.2.2⟩) _ _
    (isConnectedOn_compl_boxFinset hd (fillRadius C) x' hx' y' hy')
  exact (hpath x x' hx' hxx').trans (hbox.trans (reflTransGen_latticeAdj_symm
    (hpath y y' hy' hyy')))

/-- **The exterior does not depend on the box.** For `d ≥ 2` and every `R ≥ fillRadius C`, a site
is exterior exactly when a nearest-neighbour path avoiding the thickening of `C` joins it to a
site outside the box `[-R, R]^d`. Hence the exterior sites are those joined to arbitrarily distant
sites, that is, the unbounded component of the complement of the thickening, and the filled
thickening is its complement. -/
theorem isExterior_iff_of_fillRadius_le (hd : 2 ≤ d) {R : ℕ} (hR : fillRadius C ≤ R) :
    IsExterior C x ↔ ∃ y ∉ boxFinset R, Relation.ReflTransGen (fun a b =>
      a ∈ (↑(thicken C) : Set (Site d))ᶜ ∧ b ∈ (↑(thicken C) : Set (Site d))ᶜ ∧
        LatticeAdj a b) x y := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    set y' : Site d := fun _ => (R : ℤ) + 1
    have hout : ∀ r : ℕ, r ≤ R → y' ∉ boxFinset r := fun r hr h => by
      have := abs_le.1 (mem_boxFinset.1 h ⟨0, by omega⟩)
      simp only [y'] at this
      omega
    have hyy' := isConnectedOn_compl_boxFinset hd (fillRadius C) y hy y' (hout _ hR)
    refine ⟨y', hout R le_rfl, hxy.trans (Relation.ReflTransGen.mono (fun a b h => ?_) _ _ hyy')⟩
    exact ⟨fun ha => h.1 (thicken_subset_boxFinset C ha),
      fun hb => h.2.1 (thicken_subset_boxFinset C hb), h.2.2⟩
  · rintro ⟨y, hy, hxy⟩
    exact ⟨y, fun h => hy (boxFinset_mono hR h), hxy⟩

end Fill

/-! ### Inner and outer endpoints of boundary bonds -/

section Endpoints

variable {F : Finset (Site d)} {b : Bond d}

/-- The inner endpoint of a bond with respect to `F`: for a bond of the edge boundary of `F`,
its endpoint in `F`. -/
def innerEnd (F : Finset (Site d)) (b : Bond d) : Site d :=
  if b.1 ∈ F then b.1 else b.1 + unitVec b.2

/-- The outer endpoint of a bond with respect to `F`: for a bond of the edge boundary of `F`,
its endpoint outside `F`. -/
def outerEnd (F : Finset (Site d)) (b : Bond d) : Site d :=
  if b.1 ∈ F then b.1 + unitVec b.2 else b.1

theorem innerEnd_mem (hb : b ∈ edgeBoundary F) : innerEnd F b ∈ F := by
  rw [mem_edgeBoundary] at hb
  unfold innerEnd
  split_ifs with h
  · exact h
  · tauto

theorem outerEnd_notMem (hb : b ∈ edgeBoundary F) : outerEnd F b ∉ F := by
  rw [mem_edgeBoundary] at hb
  unfold outerEnd
  split_ifs with h
  · tauto
  · exact h

theorem latticeAdj_innerEnd_outerEnd (F : Finset (Site d)) (b : Bond d) :
    LatticeAdj (innerEnd F b) (outerEnd F b) := by
  unfold innerEnd outerEnd
  split_ifs
  · exact ⟨b.2, .inl rfl⟩
  · exact ⟨b.2, .inr rfl⟩

/-- The base point of a bond is within sup distance one of its inner endpoint. -/
theorem abs_fst_sub_innerEnd_le_one (F : Finset (Site d)) (b : Bond d) (k : Fin d) :
    |b.1 k - innerEnd F b k| ≤ 1 := by
  unfold innerEnd
  split_ifs
  · simp
  · rw [add_unitVec_apply]
    split_ifs <;> simp

/-- **Inner endpoints.** The inner endpoint of a boundary bond of the filled thickening of `C`
lies in the thickening, that is, within sup distance one of `C`. -/
theorem innerEnd_mem_thicken {C : Finset (Site d)} (hb : b ∈ edgeBoundary (filledThickening C)) :
    innerEnd (filledThickening C) b ∈ thicken C :=
  mem_thicken_of_latticeAdj (innerEnd_mem hb) (outerEnd_notMem hb)
    (latticeAdj_innerEnd_outerEnd _ b)

/-- **Outer endpoints.** The outer endpoint of a boundary bond of the filled thickening of `C`
lies at sup distance at least two from every point of `C`. -/
theorem supSeparated_outerEnd {C : Finset (Site d)}
    (hb : b ∈ edgeBoundary (filledThickening C)) {c : Site d} (hc : c ∈ C) :
    SupSeparated 1 (outerEnd (filledThickening C) b) c :=
  supSeparated_of_notMem_filledThickening (outerEnd_notMem hb) hc

end Endpoints

/-! ### The boundary of the filled thickening -/

section Boundary

variable {C : Finset (Site d)}

/-- **The boundary is a minimal cut.** For `d ≥ 2` and `C` connected for sup-distance adjacency
of range two, the edge boundary of the filled thickening of `C` is plaquette connected. -/
theorem isConnectedFor_plaquetteAdj_edgeBoundary_filledThickening (hd : 2 ≤ d)
    (hC : IsConnectedFor (supAdj 2) C) :
    IsConnectedFor PlaquetteAdj (edgeBoundary (filledThickening C)) :=
  isConnectedFor_plaquetteAdj_edgeBoundary (isConnectedFor_filledThickening (by omega) hC)
    (isConnectedOn_compl_filledThickening hd C)

/-- The filled thickening is connected for sup-distance adjacency of range one. -/
theorem isConnectedFor_supAdj_filledThickening (hd : 0 < d) (hC : IsConnectedFor (supAdj 2) C) :
    IsConnectedFor (supAdj 1) (filledThickening C) :=
  (isConnectedFor_filledThickening hd hC).mono fun _ _ h => h.supAdj

/-- **Diameter.** For `d ≥ 2`, the filled thickening of a nonempty set `C` connected for
sup-distance adjacency of range two has sup-norm diameter `D` with `2(D + 1) ≤ N`, where `N` is
the number of boundary bonds. -/
theorem two_mul_diam_filledThickening_add_one_le (hd : 2 ≤ d)
    (hC : IsConnectedFor (supAdj 2) C) (hne : C.Nonempty) :
    2 * (Metric.diam (↑(filledThickening C) : Set (Site d)) + 1) ≤
      #(edgeBoundary (filledThickening C)) :=
  diam_le_edgeBoundary hd (isConnectedFor_supAdj_filledThickening (by omega) hC)
    (hne.mono (subset_filledThickening C))

/-- **Volume.** For `d ≥ 2`, the number `N` of boundary bonds of the filled thickening `F`
satisfies the isoperimetric inequality `2d |F|^(1 - 1/d) ≤ N`. -/
theorem card_pow_filledThickening_le (hd : 2 ≤ d) (C : Finset (Site d)) :
    2 * d * (#(filledThickening C) : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
      #(edgeBoundary (filledThickening C)) :=
  card_pow_le_edgeBoundary_of_two_le hd _

/-- Every boundary bond of the filled thickening of a connected set `C` containing a site `c` is
based within sup distance `N` of `c`, where `N` is the number of boundary bonds. -/
theorem abs_fst_sub_le_card_edgeBoundary_filledThickening (hd : 2 ≤ d)
    (hC : IsConnectedFor (supAdj 2) C) {c : Site d} (hc : c ∈ C) {b : Bond d}
    (hb : b ∈ edgeBoundary (filledThickening C)) (k : Fin d) :
    |b.1 k - c k| ≤ #(edgeBoundary (filledThickening C)) := by
  have h₁ := (isConnectedFor_supAdj_filledThickening (by omega) hC).two_mul_abs_sub_add_one_le hd
    (innerEnd_mem hb) (subset_filledThickening C hc) k
  have h₂ := abs_fst_sub_innerEnd_le_one (filledThickening C) b k
  have h₃ := abs_sub_le (b.1 k) (innerEnd (filledThickening C) b k) (c k)
  have h₄ := abs_nonneg (innerEnd (filledThickening C) b k - c k)
  linarith

/-- The edge boundary of the filled thickening of a nonempty connected set is nonempty. -/
theorem edgeBoundary_filledThickening_nonempty (hd : 2 ≤ d) (hC : IsConnectedFor (supAdj 2) C)
    (hne : C.Nonempty) : (edgeBoundary (filledThickening C)).Nonempty := by
  obtain ⟨c, hc⟩ := hne
  have h := (isConnectedFor_supAdj_filledThickening (by omega) hC).two_mul_abs_sub_add_one_le hd
    (subset_filledThickening C hc) (subset_filledThickening C hc) ⟨0, by omega⟩
  rw [sub_self, abs_zero, zero_add, mul_one] at h
  rw [← card_pos]
  exact_mod_cast (by omega : (0 : ℤ) < #(edgeBoundary (filledThickening C)))

/-- **Counting the boundaries.** For `d ≥ 2`, consider a family `𝒞` of sets connected for
sup-distance adjacency of range two, each meeting the box `[-R, R]^d`, whose filled thickenings
have `N` boundary bonds. These boundaries take at most `(2(R + N) + 1)^d plaquetteConst d ^ N`
values. -/
theorem card_image_edgeBoundary_filledThickening_le_of_boxFinset (hd : 2 ≤ d)
    {𝒞 : Finset (Finset (Site d))} {N R : ℕ}
    (h𝒞 : ∀ C ∈ 𝒞, IsConnectedFor (supAdj 2) C ∧ (∃ c ∈ C, c ∈ boxFinset R) ∧
      #(edgeBoundary (filledThickening C)) = N) :
    #(𝒞.image fun C => edgeBoundary (filledThickening C)) ≤
      (2 * (R + N) + 1) ^ d * plaquetteConst d ^ N := by
  classical
  have himg : 𝒞.image (fun C => edgeBoundary (filledThickening C)) =
      (𝒞.image filledThickening).image edgeBoundary := by
    rw [image_image]
    rfl
  rw [himg]
  refine card_image_edgeBoundary_le fun F hF => ?_
  obtain ⟨C, hC𝒞, rfl⟩ := mem_image.1 hF
  obtain ⟨hC, ⟨c, hc, hcR⟩, hN⟩ := h𝒞 C hC𝒞
  refine ⟨isConnectedFor_filledThickening (by omega) hC, isConnectedOn_compl_filledThickening hd C,
    hN, ?_⟩
  obtain ⟨b, hb⟩ := edgeBoundary_filledThickening_nonempty hd hC ⟨c, hc⟩
  refine ⟨b, hb, mem_boxFinset.2 fun k => ?_⟩
  have h₁ := abs_fst_sub_le_card_edgeBoundary_filledThickening hd hC hc hb k
  have h₂ := mem_boxFinset.1 hcR k
  have h₃ := abs_add_le (b.1 k - c k) (c k)
  rw [sub_add_cancel, hN] at *
  push_cast
  linarith

/-- **Counting the boundaries near the root.** For `d ≥ 2`, the edge boundaries with `N` bonds of
the filled thickenings of sets connected for sup-distance adjacency of range two and meeting the
box `[-C_* N, C_* N]^d` take at most `(2 C_* + 3)^d (N + 1)^d plaquetteConst d ^ N` values. -/
theorem card_image_edgeBoundary_filledThickening_le (hd : 2 ≤ d)
    {𝒞 : Finset (Finset (Site d))} {N Cstar : ℕ}
    (h𝒞 : ∀ C ∈ 𝒞, IsConnectedFor (supAdj 2) C ∧ (∃ c ∈ C, c ∈ boxFinset (Cstar * N)) ∧
      #(edgeBoundary (filledThickening C)) = N) :
    #(𝒞.image fun C => edgeBoundary (filledThickening C)) ≤
      (2 * Cstar + 3) ^ d * (N + 1) ^ d * plaquetteConst d ^ N := by
  refine (card_image_edgeBoundary_filledThickening_le_of_boxFinset hd h𝒞).trans ?_
  rw [← mul_pow]
  gcongr
  nlinarith

end Boundary

end SandpileBall
