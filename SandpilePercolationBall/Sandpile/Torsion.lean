import SandpilePercolationBall.LocalDensity.Recurrent
import SandpilePercolationBall.Percolation.Laplacian

/-!
# The Dirichlet problem and the torsion function on a finite set

Let `D` be a finite set of sites of the infinite cluster `V`. The Laplacian with zero exterior
values is injective on functions on `D` (`eq_zero_of_laplacian_eq_zero`), hence bijective, since
these functions form a finite-dimensional real vector space. So for every real `g` there is
exactly one real function vanishing off `D` whose Laplacian equals `g` on `D`.

The *torsion function* `τ_D = torsion ω D` is the solution for `g = 1`: it vanishes off `D` and
`laplacian ω τ_D = 1` on `D`. By the minimum principle `τ_D ≥ 0`, and `τ_D > 0` on `D`, since a
zero of a nonnegative function is a minimum, where the Laplacian is nonpositive.

We also record the maximum principle in the form used for comparison arguments: a subharmonic
function on a finite set `A ⊆ V` is bounded on `A` by its bounds at the open neighbours of `A`
outside `A`.

## Main definitions

* `torsion ω D`: the torsion function of `D`.

## Main results

* `exists_laplacian_eq`, `eq_of_laplacian_eq`: existence and uniqueness for the Dirichlet
  problem with zero exterior values.
* `torsion_eq_zero_of_notMem`, `laplacian_torsion`, `eq_torsion`: characterization of `τ_D`.
* `torsion_nonneg`, `torsion_pos`, `torsion_mono`: `0 ≤ τ_D`, `0 < τ_D` on `D`, and `τ_D` is
  monotone in `D`.
* `le_of_laplacian_nonpos`: the maximum principle on a finite set with boundary bound.
-/

namespace SandpileBall

open Finset

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)}

/-! ### The sign of the Laplacian at an extremum -/

section Extremum

variable {G : Type*} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]

/-- At a site `x` where `f` is at most its values at the open neighbours, the Laplacian of `f`
is nonpositive. -/
theorem laplacian_apply_nonpos_of_le {f : Site d → G} {x : Site d}
    (h : ∀ y, OpenAdj ω x y → f x ≤ f y) : laplacian ω f x ≤ 0 := by
  unfold laplacian
  refine Finset.sum_nonpos fun i _ => add_nonpos ?_ ?_
  · split_ifs with hω
    · exact sub_nonpos.2 (h _ (openAdj_add_unitVec hω))
    · exact le_rfl
  · split_ifs with hω
    · exact sub_nonpos.2 (h _ (openAdj_sub_unitVec hω))
    · exact le_rfl

/-- At a site `x` where `f` is at least its values at the open neighbours, the Laplacian of `f`
is nonnegative. -/
theorem laplacian_apply_nonneg_of_le {f : Site d → G} {x : Site d}
    (h : ∀ y, OpenAdj ω x y → f y ≤ f x) : 0 ≤ laplacian ω f x := by
  unfold laplacian
  refine Finset.sum_nonneg fun i _ => add_nonneg ?_ ?_
  · split_ifs with hω
    · exact sub_nonneg.2 (h _ (openAdj_add_unitVec hω))
    · exact le_rfl
  · split_ifs with hω
    · exact sub_nonneg.2 (h _ (openAdj_sub_unitVec hω))
    · exact le_rfl

end Extremum

/-! ### The maximum principle with boundary values -/

section MaximumPrinciple

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Maximum principle.** Let `A` be a finite set of sites of the infinite cluster and `f` a
function with `laplacian ω f ≤ 0` on `A`. If `f ≤ M` at every open neighbour of `A` outside `A`,
then `f ≤ M` on `A`.

The function equal to `f - M` on `A` and to `min (f - M) 0` off `A` is nonpositive off `A`, and
has the Laplacian of `f` on `A`, so it is nonpositive by `nonpos_of_laplacian_nonpos`. -/
theorem le_of_laplacian_nonpos {A : Finset (Site d)}
    (hA : (A : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → G} {M : G}
    (hL : ∀ x ∈ A, laplacian ω f x ≤ 0) (hbd : ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∉ A → f y ≤ M)
    {x : Site d} (hx : x ∈ A) : f x ≤ M := by
  set g : Site d → G := fun y => if y ∈ A then f y - M else min (f y - M) 0 with hg
  have hgA : ∀ y ∈ A, g y = f y - M := fun y hy => by simp [hg, hy]
  have hgL : ∀ y ∈ A, laplacian ω g y ≤ 0 := by
    intro y hy
    have hcongr : laplacian ω g y = laplacian ω (fun z => f z - M) y := by
      refine laplacian_congr (hgA y hy) fun z hyz => ?_
      by_cases hz : z ∈ A
      · exact hgA z hz
      · simp only [hg, hz, ↓reduceIte]
        exact min_eq_left (sub_nonpos.2 (hbd y hy z hyz hz))
    rw [hcongr, laplacian_sub_apply, laplacian_const, sub_zero]
    exact hL y hy
  have := nonpos_of_laplacian_nonpos hA (f := g)
    (fun y hy => by simp only [hg, hy, ↓reduceIte]; exact min_le_right _ _) hgL x
  rw [hgA x hx] at this
  exact sub_nonpos.1 this

end MaximumPrinciple

/-! ### The Dirichlet problem with zero exterior values -/

section Dirichlet

/-- The extension by zero of a real function on `D`. -/
private noncomputable def extendByZeroReal (D : Finset (Site d)) (g : D → ℝ) : Site d → ℝ :=
  fun x => if h : x ∈ D then g ⟨x, h⟩ else 0

private theorem extendByZeroReal_of_mem (g : D → ℝ) {x : Site d} (hx : x ∈ D) :
    extendByZeroReal D g x = g ⟨x, hx⟩ := by
  simp [extendByZeroReal, hx]

private theorem extendByZeroReal_of_notMem (g : D → ℝ) {x : Site d} (hx : x ∉ D) :
    extendByZeroReal D g x = 0 := by
  simp [extendByZeroReal, hx]

/-- The zero-exterior Laplacian on `D`, as a real-linear map on real functions on `D`. -/
private noncomputable def dirichletLaplacianReal (ω : Config d) (D : Finset (Site d)) :
    (D → ℝ) →ₗ[ℝ] D → ℝ where
  toFun g x := laplacian ω (extendByZeroReal D g) x
  map_add' g g' := by
    have : extendByZeroReal D (g + g') = extendByZeroReal D g + extendByZeroReal D g' := by
      funext x
      simp only [extendByZeroReal, Pi.add_apply]
      split_ifs <;> simp
    funext x
    rw [this, laplacian_add]
    rfl
  map_smul' c g := by
    have : extendByZeroReal D (c • g) = fun x => c * extendByZeroReal D g x := by
      funext x
      simp only [extendByZeroReal, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    funext x
    simp only [this, laplacian_const_mul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]

/-- **Uniqueness for the Dirichlet problem.** Let `D` be a finite set of sites of the infinite
cluster. Two real functions vanishing off `D` whose Laplacians agree on `D` are equal. -/
theorem eq_of_laplacian_eq (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f f' : Site d → ℝ}
    (hf : ∀ x, x ∉ D → f x = 0) (hf' : ∀ x, x ∉ D → f' x = 0)
    (hL : ∀ x ∈ D, laplacian ω f x = laplacian ω f' x) : f = f' := by
  have h := eq_zero_of_laplacian_eq_zero hD (f := fun x => f x - f' x)
    (fun x hx => by rw [hf x hx, hf' x hx, sub_zero])
    (fun x hx => by rw [laplacian_sub_apply, hL x hx, sub_self])
  funext x
  exact sub_eq_zero.1 (congrFun h x)

/-- **Existence for the Dirichlet problem.** Let `D` be a finite set of sites of the infinite
cluster. For every real `g` there is a real function vanishing off `D` whose Laplacian equals
`g` on `D`. The zero-exterior Laplacian is injective on the finite-dimensional space of real
functions on `D`, hence surjective. -/
theorem exists_laplacian_eq (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (g : Site d → ℝ) :
    ∃ f : Site d → ℝ, (∀ x, x ∉ D → f x = 0) ∧ ∀ x ∈ D, laplacian ω f x = g x := by
  have hinj : Function.Injective (dirichletLaplacianReal ω D) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    have hz := eq_zero_of_laplacian_eq_zero hD (f := extendByZeroReal D h)
      (fun x hx => extendByZeroReal_of_notMem h hx) (fun x hx => congrFun hh ⟨x, hx⟩)
    funext y
    have := congrFun hz y
    rwa [extendByZeroReal_of_mem h y.2] at this
  obtain ⟨h, hh⟩ := LinearMap.injective_iff_surjective.1 hinj fun x : D => g x
  exact ⟨extendByZeroReal D h, fun x hx => extendByZeroReal_of_notMem h hx,
    fun x hx => congrFun hh ⟨x, hx⟩⟩

end Dirichlet

/-! ### The torsion function -/

section Torsion

open Classical in
/-- The torsion function of a finite set `D`: the real function vanishing off `D` whose
Laplacian is `1` on `D`. When `D` is a set of sites of the infinite cluster, this function
exists and is unique (`laplacian_torsion`, `eq_torsion`); otherwise the definition returns `0`
if there is no such function. -/
noncomputable def torsion (ω : Config d) (D : Finset (Site d)) : Site d → ℝ :=
  if h : ∃ f : Site d → ℝ, (∀ x, x ∉ D → f x = 0) ∧ ∀ x ∈ D, laplacian ω f x = 1 then
    h.choose
  else 0

/-- The torsion function vanishes off `D`. -/
theorem torsion_eq_zero_of_notMem {x : Site d} (hx : x ∉ D) : torsion ω D x = 0 := by
  unfold torsion
  split_ifs with h
  · exact h.choose_spec.1 x hx
  · rfl

/-- The Laplacian of the torsion function of `D` is `1` on `D`. -/
theorem laplacian_torsion (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {x : Site d}
    (hx : x ∈ D) : laplacian ω (torsion ω D) x = 1 := by
  have h : ∃ f : Site d → ℝ, (∀ x, x ∉ D → f x = 0) ∧ ∀ x ∈ D, laplacian ω f x = 1 :=
    exists_laplacian_eq hD fun _ => 1
  unfold torsion
  split_ifs
  exact h.choose_spec.2 x hx

/-- **Characterization of the torsion function.** A real function vanishing off `D` whose
Laplacian is `1` on `D` is the torsion function of `D`. -/
theorem eq_torsion (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f : Site d → ℝ}
    (hf : ∀ x, x ∉ D → f x = 0) (hL : ∀ x ∈ D, laplacian ω f x = 1) : f = torsion ω D :=
  eq_of_laplacian_eq hD hf (fun _ hx => torsion_eq_zero_of_notMem hx)
    fun x hx => by rw [hL x hx, laplacian_torsion hD hx]

/-- The torsion function is nonnegative. -/
theorem torsion_nonneg (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (x : Site d) :
    0 ≤ torsion ω D x :=
  nonneg_of_laplacian_nonneg hD (fun _ hy => (torsion_eq_zero_of_notMem hy).ge)
    (fun _ hy => (laplacian_torsion hD hy).symm ▸ zero_le_one) x

/-- The torsion function is positive on `D`. -/
theorem torsion_pos (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {x : Site d} (hx : x ∈ D) :
    0 < torsion ω D x := by
  refine (torsion_nonneg hD x).lt_of_ne fun h0 => ?_
  have := laplacian_apply_nonpos_of_le (ω := ω) (f := torsion ω D) (x := x)
    fun y _ => h0 ▸ torsion_nonneg hD y
  rw [laplacian_torsion hD hx] at this
  exact absurd this (not_le.2 zero_lt_one)

/-- The torsion function is monotone in the set: if `D ⊆ D'` are finite sets of sites of the
infinite cluster, then `τ_D ≤ τ_{D'}`. -/
theorem torsion_mono {D' : Finset (Site d)} (hD' : (D' : Set (Site d)) ⊆ infiniteCluster ω)
    (hDD' : D ⊆ D') : torsion ω D ≤ torsion ω D' := by
  have hD : (D : Set (Site d)) ⊆ infiniteCluster ω := (Finset.coe_subset.2 hDD').trans hD'
  intro x
  have := nonneg_of_laplacian_nonneg hD (f := fun y => torsion ω D' y - torsion ω D y)
    (fun y hy => by
      rw [torsion_eq_zero_of_notMem hy, sub_zero]
      exact torsion_nonneg hD' y)
    (fun y hy => by
      rw [laplacian_sub_apply, laplacian_torsion hD' (hDD' hy), laplacian_torsion hD hy,
        sub_self]) x
  exact sub_nonneg.1 this

end Torsion

end SandpileBall
