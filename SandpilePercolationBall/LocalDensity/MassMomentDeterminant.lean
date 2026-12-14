import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.LinearAlgebra.Hadamard
import SandpilePercolationBall.LocalDensity.Heights

/-!
# Killed potentials of integer charges: denominators and the determinant

Let `D` be a finite set of sites of the infinite cluster `V`. The Laplacian with zero exterior
values on `D` is given by the integer matrix `L_D = dirichletMatrix ω D`, indexed by `D`, whose
entry `L_D x y` is the Laplacian at `x` of the indicator of `y`: the degree of `x` on the diagonal,
and minus the number of open bonds joining `x` and `y` off the diagonal (zero or one).

* *Invertibility.* `det L_D ≠ 0`, since a function vanishing off `D` and harmonic on `D` vanishes
  (`eq_of_laplacian_eq`).
* *Hadamard's bound.* Every row of `L_D` has squared Euclidean norm at most
  `(2 d)² + 2 d ≤ (2 d + 1)²`, so `|det L_D| ≤ (2 d + 1) ^ #D`.
* *Integrality.* For an integer charge `f`, the killed potential `w = G_D f` satisfies
  `det L_D · w(x) ∈ ℤ` at every site (Cramer's rule).
* *Lower bound.* The Laplacian of `w` at any site `y` is an integer combination of the values of
  `w` on `D`. If it is nonzero, it is therefore at least `1 / |det L_D|` in absolute value. At a
  site `y` outside `D` (an *exterior flux*), it is at most `2 d` times the largest value of `|w|` at
  the open neighbours of `y` in `D`; hence this largest value is at least
  `1 / (2 d (2 d + 1) ^ #D)`.

To handle the `2 d` neighbours of a site uniformly we index them by `p = (i, s) : Fin d × Bool`:
`neighbour x p` is `x + eᵢ` or `x - eᵢ`, joined to `x` by the bond `neighbourBond x p`.

## Main definitions

* `neighbour x p`, `neighbourBond x p`: the neighbours of a site and the bonds leading to them.
* `openBondCount ω x y`: the number of open bonds joining `x` and `y`.
* `dirichletMatrix ω D`: the integer matrix of the Laplacian with zero exterior values on `D`.

## Main statements

* `laplacian_eq_sum_neighbour`: the Laplacian as a sum over the `2 d` neighbours.
* `neighbour_injective`, `openBondCount_le_one`, `openBondCount_eq_ite`.
* `dirichletMatrix_apply_self`, `dirichletMatrix_apply_of_ne`: the entries of `L_D`.
* `dirichletMatrix_map_mulVec`: `L_D` applied to a function vanishing off `D` is its Laplacian.
* `det_dirichletMatrix_ne_zero`, `abs_det_dirichletMatrix_le`: `det L_D ≠ 0` and
  `|det L_D| ≤ (2 d + 1) ^ #D`.
* `exists_int_det_mul_killedPotential_eq`: integrality of `det L_D · G_D f`.
* `one_le_abs_det_mul_abs_laplacian_killedPotential`: a nonzero Laplacian value of `G_D f` is at
  least `1 / |det L_D|`.
* `one_le_two_mul_pow_mul_of_notMem`: an exterior flux of `G_D f` that is nonzero forces
  `1 ≤ 2 d (2 d + 1) ^ #D · max |G_D f|` over the open neighbours of the exterior site.
-/

namespace SandpileBall

open Finset Matrix

variable {d : ℕ} {ω : Config d}

/-! ### The neighbours of a site -/

section Neighbour

/-- The lattice neighbour of `x` in the direction `p = (i, s)`: `x + eᵢ` if `s = true` and
`x - eᵢ` if `s = false`. -/
def neighbour (x : Site d) (p : Fin d × Bool) : Site d :=
  if p.2 then x + unitVec p.1 else x - unitVec p.1

/-- The bond joining `x` to `neighbour x p`: `(x, i)` if `s = true` and `(x - eᵢ, i)` if
`s = false`. -/
def neighbourBond (x : Site d) (p : Fin d × Bool) : Bond d :=
  if p.2 then (x, p.1) else (x - unitVec p.1, p.1)

@[simp] theorem neighbour_true (x : Site d) (i : Fin d) :
    neighbour x (i, true) = x + unitVec i := rfl

@[simp] theorem neighbour_false (x : Site d) (i : Fin d) :
    neighbour x (i, false) = x - unitVec i := rfl

@[simp] theorem neighbourBond_true (x : Site d) (i : Fin d) :
    neighbourBond x (i, true) = (x, i) := rfl

@[simp] theorem neighbourBond_false (x : Site d) (i : Fin d) :
    neighbourBond x (i, false) = (x - unitVec i, i) := rfl

/-- A sum over the `2 d` directions `(i, s)`, written as a sum over `i` of the two terms. -/
theorem sum_neighbour_directions {M : Type*} [AddCommMonoid M] (F : Fin d × Bool → M) :
    ∑ p, F p = ∑ i, (F (i, true) + F (i, false)) := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

/-- The Laplacian at `x` as a sum over the `2 d` neighbours of `x`. -/
theorem laplacian_eq_sum_neighbour {G : Type*} [AddCommGroup G] (ω : Config d)
    (h : Site d → G) (x : Site d) :
    laplacian ω h x =
      ∑ p : Fin d × Bool, if ω (neighbourBond x p) then h x - h (neighbour x p) else 0 := by
  rw [sum_neighbour_directions]
  rfl

/-- The degree of `x` is the number of directions `p` whose bond `neighbourBond x p` is open. -/
theorem degree_eq_sum_neighbour (ω : Config d) (x : Site d) :
    degree ω x = ∑ p : Fin d × Bool, if ω (neighbourBond x p) then 1 else 0 := by
  rw [sum_neighbour_directions]
  rfl

/-- The unit vectors are pairwise distinct. -/
theorem unitVec_injective : Function.Injective (unitVec : Fin d → Site d) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [unitVec, hij] at this

/-- The `2 d` neighbours of a site are pairwise distinct. -/
theorem neighbour_injective (x : Site d) : Function.Injective (neighbour x) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  cases s <;> cases t <;> simp only [neighbour_true, neighbour_false] at h
  · rw [sub_right_inj] at h
    rw [unitVec_injective h]
  · have := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, unitVec, Pi.single_apply, ↓reduceIte] at this
    split_ifs at this <;> omega
  · have := congrFun h j
    simp only [Pi.sub_apply, Pi.add_apply, unitVec, Pi.single_apply, ↓reduceIte] at this
    split_ifs at this <;> omega
  · rw [add_right_inj] at h
    rw [unitVec_injective h]

/-- A site is not its own neighbour. -/
theorem neighbour_ne_self (x : Site d) (p : Fin d × Bool) : neighbour x p ≠ x := by
  obtain ⟨i, s⟩ := p
  cases s
  · rw [neighbour_false, Ne, sub_eq_self]
    exact unitVec_ne_zero i
  · exact add_unitVec_ne_self x i

/-- The neighbour of `x` across an open bond is an open neighbour of `x`. -/
theorem openAdj_neighbour {x : Site d} {p : Fin d × Bool} (h : ω (neighbourBond x p) = true) :
    OpenAdj ω x (neighbour x p) := by
  obtain ⟨i, s⟩ := p
  cases s
  · exact openAdj_sub_unitVec h
  · exact openAdj_add_unitVec h

/-- Every open neighbour of `x` is the neighbour of `x` across an open bond. -/
theorem exists_neighbour_of_openAdj {x y : Site d} (h : OpenAdj ω x y) :
    ∃ p, ω (neighbourBond x p) = true ∧ neighbour x p = y := by
  obtain ⟨i, ⟨rfl, hω⟩ | ⟨rfl, hω⟩⟩ := h
  · exact ⟨(i, true), hω, rfl⟩
  · refine ⟨(i, false), ?_, ?_⟩
    · rwa [neighbourBond_false, add_sub_cancel_right]
    · exact add_sub_cancel_right y (unitVec i)

/-- Crossing the bond in direction `(i, s)` and then in direction `(i, !s)` returns to `x`. -/
theorem neighbour_neighbour_not (x : Site d) (i : Fin d) (s : Bool) :
    neighbour (neighbour x (i, s)) (i, !s) = x := by
  cases s
  · exact sub_add_cancel x (unitVec i)
  · exact add_sub_cancel_right x (unitVec i)

/-- The bond crossed in direction `(i, !s)` from `neighbour x (i, s)` is the bond crossed in
direction `(i, s)` from `x`. -/
theorem neighbourBond_neighbour_not (x : Site d) (i : Fin d) (s : Bool) :
    neighbourBond (neighbour x (i, s)) (i, !s) = neighbourBond x (i, s) := by
  cases s
  · rfl
  · simp only [neighbour_true, Bool.not_true, neighbourBond_false, add_sub_cancel_right,
      neighbourBond_true]

/-- **Bound on the Laplacian.** If `|h x - h z| ≤ M` at every open neighbour `z` of `x`, with
`M ≥ 0`, then `|laplacian ω h x| ≤ 2 d M`. -/
theorem abs_laplacian_le_two_mul_mul_of_forall {h : Site d → ℝ} {x : Site d} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ z, OpenAdj ω x z → |h x - h z| ≤ M) :
    |laplacian ω h x| ≤ 2 * d * M := by
  rw [laplacian_eq_sum_neighbour]
  calc |∑ p : Fin d × Bool, if ω (neighbourBond x p) then h x - h (neighbour x p) else 0|
      ≤ ∑ p : Fin d × Bool, |if ω (neighbourBond x p) then h x - h (neighbour x p) else 0| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin d × Bool, M := by
        refine sum_le_sum fun p _ => ?_
        split_ifs with hp
        · exact hb _ (openAdj_neighbour hp)
        · rwa [abs_zero]
    _ = 2 * d * M := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        ring

end Neighbour

/-! ### Open bonds between two sites -/

section OpenBondCount

/-- The number of open bonds joining `x` and `y`. It is at most one (`openBondCount_le_one`),
and equal to one exactly when `x` and `y` are open neighbours (`openBondCount_eq_ite`). -/
def openBondCount (ω : Config d) (x y : Site d) : ℕ :=
  #{p : Fin d × Bool | ω (neighbourBond x p) = true ∧ neighbour x p = y}

/-- At most one open bond joins two sites. -/
theorem openBondCount_le_one (ω : Config d) (x y : Site d) : openBondCount ω x y ≤ 1 := by
  refine card_le_one.2 fun p hp q hq => neighbour_injective x ?_
  rw [(mem_filter.1 hp).2.2, (mem_filter.1 hq).2.2]

/-- No open bond joins a site to itself. -/
theorem openBondCount_self (ω : Config d) (x : Site d) : openBondCount ω x x = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ h => neighbour_ne_self x p h.2)

open Classical in
/-- Exactly one open bond joins two open neighbours, and none joins two other sites. -/
theorem openBondCount_eq_ite (ω : Config d) (x y : Site d) :
    openBondCount ω x y = if OpenAdj ω x y then 1 else 0 := by
  split_ifs with h
  · obtain ⟨p, hp, hpy⟩ := exists_neighbour_of_openAdj h
    exact le_antisymm (openBondCount_le_one ω x y)
      (card_pos.2 ⟨p, mem_filter.2 ⟨mem_univ p, hp, hpy⟩⟩)
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ hp => h ?_)
    rw [← hp.2]
    exact openAdj_neighbour hp.1

/-- The open bonds joining `x` to the sites of a finite set `D` number at most `degree ω x`. -/
theorem sum_openBondCount_le (ω : Config d) (D : Finset (Site d)) (x : Site d) :
    ∑ y ∈ D, openBondCount ω x y ≤ degree ω x := by
  rw [degree_eq_sum_neighbour]
  unfold openBondCount
  simp only [card_filter]
  rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : ω (neighbourBond x p) = true
  · simp only [hp, true_and, ↓reduceIte]
    rw [sum_ite_eq]
    split_ifs <;> simp
  · simp [hp]

end OpenBondCount

/-! ### The matrix of the Laplacian with zero exterior values -/

section DirichletMatrix

variable {D : Finset (Site d)}

/-- The Laplacian at `x` of the indicator of `y`: the degree of `x` if `x = y`, and minus the
number of open bonds joining `x` and `y` otherwise. -/
theorem laplacian_single_apply (ω : Config d) (x y : Site d) :
    laplacian ω (Pi.single y (1 : ℤ)) x =
      (if x = y then (degree ω x : ℤ) else 0) - openBondCount ω x y := by
  rw [laplacian_eq_sum_neighbour, degree_eq_sum_neighbour, openBondCount, card_filter]
  have h : ∀ p : Fin d × Bool,
      (if ω (neighbourBond x p) then (Pi.single y (1 : ℤ) : Site d → ℤ) x -
          (Pi.single y (1 : ℤ) : Site d → ℤ) (neighbour x p) else 0) =
      (if x = y then (if ω (neighbourBond x p) then 1 else 0) else 0) -
        ((if ω (neighbourBond x p) = true ∧ neighbour x p = y then 1 else 0 : ℕ) : ℤ) := by
    intro p
    by_cases hx : x = y
    · subst hx
      have hn : neighbour x p ≠ x := neighbour_ne_self x p
      by_cases hp : ω (neighbourBond x p) = true <;> simp [hp, hn]
    · by_cases hp : ω (neighbourBond x p) = true <;> by_cases hn : neighbour x p = y <;>
        simp [hp, hx, hn]
  rw [sum_congr rfl fun p _ => h p, sum_sub_distrib]
  congr 1
  · split_ifs <;> simp
  · push_cast
    rfl

/-- The integer matrix of the Laplacian with zero exterior values on a finite set `D`: the entry
`(x, y)` is the Laplacian at `x` of the indicator of `y`. It is the degree of `x` on the diagonal
(`dirichletMatrix_apply_self`), and minus the number of open bonds joining `x` and `y` off the
diagonal (`dirichletMatrix_apply_of_ne`). -/
def dirichletMatrix (ω : Config d) (D : Finset (Site d)) : Matrix D D ℤ :=
  Matrix.of fun x y => laplacian ω (Pi.single (y : Site d) 1) x

theorem dirichletMatrix_apply (x y : D) :
    dirichletMatrix ω D x y = (if x = y then (degree ω x : ℤ) else 0) - openBondCount ω x y := by
  rw [dirichletMatrix, of_apply, laplacian_single_apply]
  simp only [Subtype.coe_inj]

/-- The diagonal entries of `L_D` are the degrees. -/
theorem dirichletMatrix_apply_self (x : D) : dirichletMatrix ω D x x = degree ω x := by
  simp only [dirichletMatrix_apply, ↓reduceIte, openBondCount_self, Nat.cast_zero, sub_zero]

/-- The off-diagonal entries of `L_D` are minus the numbers of open bonds. -/
theorem dirichletMatrix_apply_of_ne {x y : D} (h : x ≠ y) :
    dirichletMatrix ω D x y = -openBondCount ω x y := by
  simp only [dirichletMatrix_apply, h, ↓reduceIte, zero_sub]

/-- Every row of `L_D` has squared Euclidean norm at most `(2 d)² + 2 d ≤ (2 d + 1)²`. -/
theorem sum_dirichletMatrix_sq_le (x : D) :
    ∑ y, dirichletMatrix ω D x y ^ 2 ≤ ((2 * d + 1 : ℕ) : ℤ) ^ 2 := by
  have hpt : ∀ y : D, dirichletMatrix ω D x y ^ 2 ≤
      (if x = y then (degree ω x : ℤ) ^ 2 else 0) + openBondCount ω x y := by
    intro y
    by_cases hxy : x = y
    · subst hxy
      simp only [dirichletMatrix_apply_self, ↓reduceIte, openBondCount_self, Nat.cast_zero,
        add_zero, le_refl]
    · simp only [dirichletMatrix_apply_of_ne hxy, hxy, ↓reduceIte, zero_add, neg_sq]
      have h1 := openBondCount_le_one ω x y
      obtain h | h : openBondCount ω x y = 0 ∨ openBondCount ω x y = 1 := by omega
      · rw [h]; norm_num
      · rw [h]; norm_num
  have hdeg : degree ω x ≤ 2 * d := degree_le_two_mul ω x
  have hcount : ∑ y : D, (openBondCount ω x y : ℤ) ≤ degree ω x := by
    rw [Finset.sum_coe_sort D fun y => (openBondCount ω x y : ℤ)]
    exact_mod_cast sum_openBondCount_le ω D x
  calc ∑ y, dirichletMatrix ω D x y ^ 2
      ≤ ∑ y : D, ((if x = y then (degree ω x : ℤ) ^ 2 else 0) + openBondCount ω x y) :=
        sum_le_sum fun y _ => hpt y
    _ ≤ (degree ω x : ℤ) ^ 2 + degree ω x := by
        rw [sum_add_distrib, sum_ite_eq]
        simp only [mem_univ, ↓reduceIte]
        exact add_le_add le_rfl hcount
    _ ≤ ((2 * d + 1 : ℕ) : ℤ) ^ 2 := by
        have h : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast hdeg
        have h0 : (0 : ℤ) ≤ degree ω x := Nat.cast_nonneg _
        push_cast
        nlinarith

/-- **Hadamard's bound for the Dirichlet Laplacian.** `|det L_D| ≤ (2 d + 1) ^ #D`. -/
theorem abs_det_dirichletMatrix_le (ω : Config d) (D : Finset (Site d)) :
    |(dirichletMatrix ω D).det| ≤ (2 * d + 1) ^ D.card := by
  have h := abs_det_int_le_pow_of_sum_sq_le (A := dirichletMatrix ω D) (c := 2 * d + 1)
    sum_dirichletMatrix_sq_le
  rw [Fintype.card_coe] at h
  exact_mod_cast h

/-- **Hadamard's bound for the Dirichlet Laplacian**, real form. -/
theorem abs_det_dirichletMatrix_le_real (ω : Config d) (D : Finset (Site d)) :
    |((dirichletMatrix ω D).det : ℝ)| ≤ (2 * d + 1) ^ D.card := by
  rw [← Int.cast_abs]
  exact_mod_cast abs_det_dirichletMatrix_le ω D

/-- The Laplacian commutes with the cast from the integers to a ring. -/
theorem laplacian_intCast_apply_of_ring {R : Type*} [Ring R] (g : Site d → ℤ) (y : Site d) :
    laplacian ω (fun z => (g z : R)) y = ((laplacian ω g y : ℤ) : R) := by
  unfold laplacian
  push_cast
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The Laplacian at any site `y` of a function `w` vanishing off `D` is the integer combination
`∑_{x ∈ D} (L 1_x)(y) · w x` of its values on `D`. -/
theorem laplacian_eq_sum_of_eq_zero {R : Type*} [CommRing R] {w : Site d → R}
    (hw : ∀ z, z ∉ D → w z = 0) (y : Site d) :
    laplacian ω w y = ∑ x ∈ D, ((laplacian ω (Pi.single x (1 : ℤ)) y : ℤ) : R) * w x := by
  have hw' : w = fun z => ∑ x ∈ D, w x * (((Pi.single x (1 : ℤ) : Site d → ℤ) z : ℤ) : R) := by
    funext z
    simp only [Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite, mul_one,
      mul_zero]
    rw [sum_ite_eq]
    split_ifs with hz
    · rfl
    · exact hw z hz
  conv_lhs => rw [hw']
  rw [laplacian_finset_sum_apply]
  refine sum_congr rfl fun x _ => ?_
  rw [laplacian_const_mul_apply, laplacian_intCast_apply_of_ring, mul_comm]

/-- `L_D` applied to the restriction to `D` of a function vanishing off `D` is the restriction of
its Laplacian. -/
theorem dirichletMatrix_map_mulVec {R : Type*} [CommRing R] {w : Site d → R}
    (hw : ∀ z, z ∉ D → w z = 0) :
    (dirichletMatrix ω D).map (Int.cast : ℤ → R) *ᵥ (fun y : D => w y) =
      fun x : D => laplacian ω w x := by
  funext x
  rw [laplacian_eq_sum_of_eq_zero hw]
  simp only [mulVec, dotProduct, map_apply, dirichletMatrix, of_apply]
  exact Finset.sum_coe_sort D fun y => ((laplacian ω (Pi.single y 1) x : ℤ) : R) * w y

/-- **Invertibility.** On a finite set of sites of the infinite cluster, `det L_D ≠ 0`. -/
theorem det_dirichletMatrix_ne_zero (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) :
    (dirichletMatrix ω D).det ≠ 0 := by
  intro h0
  have h : ((dirichletMatrix ω D).map (Int.cast : ℤ → ℝ)).det = 0 := by
    rw [← Int.cast_det, h0, Int.cast_zero]
  obtain ⟨v, hv, hLv⟩ := exists_mulVec_eq_zero_iff.2 h
  set w : Site d → ℝ := fun z => if hz : z ∈ D then v ⟨z, hz⟩ else 0 with hw_def
  have hw : ∀ z, z ∉ D → w z = 0 := fun z hz => by simp [hw_def, hz]
  have hwv : (fun y : D => w y) = v := funext fun y => by simp [hw_def, y.2]
  have hL : ∀ x ∈ D, laplacian ω w x = laplacian ω (0 : Site d → ℝ) x := by
    intro x hx
    have := congrFun (dirichletMatrix_map_mulVec (ω := ω) hw) ⟨x, hx⟩
    rw [hwv, hLv] at this
    rw [← this, laplacian_zero]
    rfl
  have hw0 := eq_of_laplacian_eq hD hw (fun _ _ => rfl) hL
  apply hv
  rw [← hwv, hw0]
  rfl

/-- **Integrality of killed potentials.** On a finite set `D` of sites of the infinite cluster,
the killed potential `G_D f` of an integer charge `f`, multiplied by `det L_D`, is an integer at
every site. -/
theorem exists_int_det_mul_killedPotential_eq (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℤ) :
    ∃ z : Site d → ℤ, ∀ x,
      ((dirichletMatrix ω D).det : ℝ) * killedPotential ω D (fun y => (f y : ℝ)) x = z x := by
  set w := killedPotential ω D fun y => (f y : ℝ)
  have hw : ∀ z, z ∉ D → w z = 0 := fun z hz => killedPotential_eq_zero_of_notMem _ hz
  have hx : (dirichletMatrix ω D).map (Int.cast : ℤ → ℝ) *ᵥ (fun y : D => w y) =
      fun x : D => ((f x : ℤ) : ℝ) := by
    rw [dirichletMatrix_map_mulVec hw]
    funext x
    exact laplacian_killedPotential hD _ x.2
  obtain ⟨z, hz⟩ := exists_int_mul_eq_of_cramer _ (fun x : D => f x) hx
  refine ⟨fun x => if hx : x ∈ D then z ⟨x, hx⟩ else 0, fun x => ?_⟩
  by_cases hxD : x ∈ D
  · simp only [hxD, ↓reduceDIte]
    exact hz ⟨x, hxD⟩
  · simp only [hxD, ↓reduceDIte, hw x hxD, mul_zero, Int.cast_zero]

/-- **Lower bound for nonzero Laplacian values.** On a finite set `D` of sites of the infinite
cluster, the Laplacian at any site `y` of the killed potential `G_D f` of an integer charge is an
integer combination of the values of `G_D f`, whose denominators divide `det L_D`. If it is
nonzero, then `1 ≤ |det L_D| · |L (G_D f) (y)|`. -/
theorem one_le_abs_det_mul_abs_laplacian_killedPotential
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (f : Site d → ℤ) {y : Site d}
    (hy : laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y ≠ 0) :
    1 ≤ |((dirichletMatrix ω D).det : ℝ)| *
      |laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y| := by
  set w := killedPotential ω D fun x => (f x : ℝ)
  have hw : ∀ z, z ∉ D → w z = 0 := fun z hz => killedPotential_eq_zero_of_notMem _ hz
  have hx : (dirichletMatrix ω D).map (Int.cast : ℤ → ℝ) *ᵥ (fun x : D => w x) =
      fun x : D => ((f x : ℤ) : ℝ) := by
    rw [dirichletMatrix_map_mulVec hw]
    funext x
    exact laplacian_killedPotential hD _ x.2
  have hsum : laplacian ω w y =
      ∑ x : D, ((laplacian ω (Pi.single (x : Site d) (1 : ℤ)) y : ℤ) : ℝ) * w x := by
    rw [laplacian_eq_sum_of_eq_zero hw y]
    exact (Finset.sum_coe_sort D fun x => ((laplacian ω (Pi.single x 1) y : ℤ) : ℝ) * w x).symm
  rw [hsum] at hy ⊢
  exact one_le_abs_det_mul_abs_sum _ (det_dirichletMatrix_ne_zero hD) (fun x : D => f x) hx
    (fun x : D => laplacian ω (Pi.single (x : Site d) (1 : ℤ)) y) hy

/-- **Exterior fluxes of killed potentials.** Let `D` be a finite set of sites of the infinite
cluster, `f` an integer charge and `w = G_D f`. If at a site `y ∉ D` the exterior flux `L w (y)`
is nonzero, and `|w| ≤ M` at the open neighbours of `y` in `D`, then
`1 ≤ 2 d |det L_D| M`. -/
theorem one_le_two_mul_abs_det_mul_of_notMem (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℤ) {y : Site d} (hyD : y ∉ D)
    (hy : laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y ≠ 0) {M : ℝ}
    (hM : ∀ x ∈ D, OpenAdj ω y x → |killedPotential ω D (fun x => (f x : ℝ)) x| ≤ M) :
    1 ≤ 2 * d * |((dirichletMatrix ω D).det : ℝ)| * M := by
  set w := killedPotential ω D fun x => (f x : ℝ)
  have hw : ∀ z, z ∉ D → w z = 0 := fun z hz => killedPotential_eq_zero_of_notMem _ hz
  -- Some open neighbour of `y` carries a nonzero value, so `M ≥ 0`.
  have hM0 : 0 ≤ M := by
    by_contra hneg
    apply hy
    have : laplacian ω w y = laplacian ω (0 : Site d → ℝ) y := by
      refine laplacian_congr (hw y hyD) fun z hz => ?_
      by_cases hzD : z ∈ D
      · exact absurd ((abs_nonneg _).trans (hM z hzD hz)) hneg
      · exact hw z hzD
    rw [this, laplacian_zero]
    rfl
  have hb : ∀ z, OpenAdj ω y z → |w y - w z| ≤ M := by
    intro z hz
    rw [hw y hyD, zero_sub, abs_neg]
    by_cases hzD : z ∈ D
    · exact hM z hzD hz
    · rwa [hw z hzD, abs_zero]
  have h1 := one_le_abs_det_mul_abs_laplacian_killedPotential hD f hy
  have h2 := abs_laplacian_le_two_mul_mul_of_forall hM0 hb
  calc (1 : ℝ) ≤ |((dirichletMatrix ω D).det : ℝ)| * |laplacian ω w y| := h1
    _ ≤ |((dirichletMatrix ω D).det : ℝ)| * (2 * d * M) :=
        mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = 2 * d * |((dirichletMatrix ω D).det : ℝ)| * M := by ring

/-- **Exterior fluxes of killed potentials**, with Hadamard's bound: under the hypotheses of
`one_le_two_mul_abs_det_mul_of_notMem`, `1 ≤ 2 d (2 d + 1) ^ #D M`, that is, the values of
`G_D f` at the open neighbours of `y` are not all below `1 / (2 d (2 d + 1) ^ #D)`. -/
theorem one_le_two_mul_pow_mul_of_notMem (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f : Site d → ℤ) {y : Site d} (hyD : y ∉ D)
    (hy : laplacian ω (killedPotential ω D fun x => (f x : ℝ)) y ≠ 0) {M : ℝ}
    (hM : ∀ x ∈ D, OpenAdj ω y x → |killedPotential ω D (fun x => (f x : ℝ)) x| ≤ M) :
    1 ≤ 2 * d * (2 * d + 1) ^ D.card * M := by
  have h := one_le_two_mul_abs_det_mul_of_notMem hD f hyD hy hM
  have hM0 : 0 ≤ M := by
    by_contra hneg
    have : 2 * d * |((dirichletMatrix ω D).det : ℝ)| * M ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hneg)
    linarith
  calc (1 : ℝ) ≤ 2 * d * |((dirichletMatrix ω D).det : ℝ)| * M := h
    _ ≤ 2 * d * (2 * d + 1) ^ D.card * M := by
        gcongr
        exact abs_det_dirichletMatrix_le_real ω D

end DirichletMatrix

end SandpileBall
