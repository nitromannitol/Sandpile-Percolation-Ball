import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Green.Flip

/-!
# Green potentials of a changed graph

Let `ω₁` and `ω₂` differ on finitely many bonds, all with endpoints in the infinite cluster `V`
of `ω₁`, and let `g` be the Green function of `ω₁`. For a bond `e = (x, i)` let
`D_e u = u(x) - u(x + eᵢ)` and `σ_e = [ω₁ e] - [ω₂ e]`. Let `u` vanish off a finite set, and let
`-Δ_{ω₂} u` vanish on `V` off a finite set `T ⊆ V`. Then on `V`

  `u = ∑_{y ∈ T} (-Δ_{ω₂} u)(y) g(·, y) + ∑_e σ_e (D_e u) (g(·, x) - g(·, x + eᵢ))`,

the last sum running over the bonds where `ω₁` and `ω₂` differ. A linear map that annihilates
every function agreeing with `u` on `V` turns this into a linear relation between the images of
the functions `g(·, y)` and `g(·, x) - g(·, x + eᵢ)` (`sum_obs_green_flip_eq_zero`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- The representation of `u` on `V` by the Green function of `ω₁` when finitely many bonds are
changed: `u = ∑_{y ∈ T} g(·, y) (-Δ_{ω₂} u)(y) + ∑_e σ_e (D_e u) (g(·, x) - g(·, x + eᵢ))`, the
last sum running over the changed bonds `e = (x, i)`. -/
private theorem eq_sum_green_add_sum_flipSign (hd : 2 ≤ d) {a : ℝ} {ω₁ ω₂ : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω₁ g)
    {Δ : Finset (Bond d)} (hΔ : ∀ e ∉ Δ, ω₁ e = ω₂ e)
    (hΔV : ∀ e ∈ Δ, e.1 ∈ infiniteCluster ω₁ ∧ e.1 + unitVec e.2 ∈ infiniteCluster ω₁)
    {u : Site d → ℝ} {U : Finset (Site d)} (hU : ∀ x ∉ U, u x = 0)
    {T : Finset (Site d)} (hTV : (T : Set (Site d)) ⊆ infiniteCluster ω₁)
    (hLT : ∀ y ∈ infiniteCluster ω₁, y ∉ T → laplacian ω₂ u y = 0)
    {x : Site d} (hx : x ∈ infiniteCluster ω₁) :
    u x = ∑ y ∈ T, g x y * laplacian ω₂ u y +
      ∑ e ∈ Δ, flipSign ω₂ ω₁ e * bondDiff u e * (g x e.1 - g x (e.1 + unitVec e.2)) := by
  classical
  set S : Finset (Site d) := T ∪ Δ.biUnion fun e => {e.1, e.1 + unitVec e.2}
  have hflip : ∀ z, laplacian ω₁ u z =
      laplacian ω₂ u z + ∑ e ∈ Δ, flipSign ω₂ ω₁ e * bondDiff u e * bondDipole e z :=
    laplacian_eq_add_sum_flipSign (fun e he => hΔ e he) u
  have hmem : ∀ e ∈ Δ, e.1 ∈ S ∧ e.1 + unitVec e.2 ∈ S := fun e he =>
    ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, by simp⟩),
      Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨e, he, by simp⟩)⟩
  have hSV : (S : Set (Site d)) ⊆ infiniteCluster ω₁ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hyT | hyB
    · exact hTV hyT
    · obtain ⟨e, he, hye⟩ := Finset.mem_biUnion.1 hyB
      rcases Finset.mem_insert.1 hye with hye | hye
      · rw [hye]
        exact (hΔV e he).1
      · rw [Finset.mem_singleton.1 hye]
        exact (hΔV e he).2
  have hLS : ∀ y ∈ infiniteCluster ω₁, y ∉ S → laplacian ω₁ u y = 0 := by
    intro y hy hyS
    rw [hflip, hLT y hy fun h => hyS (Finset.mem_union_left _ h), zero_add]
    refine Finset.sum_eq_zero fun e he => ?_
    have h₁ : y ≠ e.1 := by
      rintro rfl
      exact hyS (hmem e he).1
    have h₂ : y ≠ e.1 + unitVec e.2 := by
      rintro rfl
      exact hyS (hmem e he).2
    rw [bondDipole, dipole_eq_zero h₁ h₂, mul_zero]
  have hfin : {z | z ∈ infiniteCluster ω₁ ∧ u z ≠ 0}.Finite :=
    U.finite_toSet.subset fun z hz => by
      by_contra h
      exact hz.2 (hU z h)
  rw [hg.eq_sum_mul_laplacian hd hfin hSV hLS hx]
  simp only [hflip, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · exact (Finset.sum_subset Finset.subset_union_left fun y hy hyT => by
      rw [hLT y (hSV hy) hyT, mul_zero]).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← sum_mul_dipole (hmem e he).1 (hmem e he).2 (g x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bondDipole]
    ring

/-- Let `O` be a linear map that annihilates every function agreeing with `u` on the infinite
cluster of `ω₁`. With `T`, `σ_e` and `D_e u` as above,
`∑_{y ∈ T} (-Δ_{ω₂} u)(y) O(g(·, y)) + ∑_e σ_e (D_e u) O(g(·, x) - g(·, x + eᵢ)) = 0`. -/
theorem sum_obs_green_flip_eq_zero (hd : 2 ≤ d) {a : ℝ} {ω₁ ω₂ : Config d}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω₁ g)
    {Δ : Finset (Bond d)} (hΔ : ∀ e ∉ Δ, ω₁ e = ω₂ e)
    (hΔV : ∀ e ∈ Δ, e.1 ∈ infiniteCluster ω₁ ∧ e.1 + unitVec e.2 ∈ infiniteCluster ω₁)
    {u : Site d → ℝ} {U : Finset (Site d)} (hU : ∀ x ∉ U, u x = 0)
    {T : Finset (Site d)} (hTV : (T : Set (Site d)) ⊆ infiniteCluster ω₁)
    (hLT : ∀ y ∈ infiniteCluster ω₁, y ∉ T → laplacian ω₂ u y = 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (O : (Site d → ℝ) →ₗ[ℝ] E)
    (hO : ∀ h : Site d → ℝ, (∀ x ∈ infiniteCluster ω₁, h x = u x) → O h = 0) :
    ∑ y ∈ T, laplacian ω₂ u y • O (fun x => g x y) +
      ∑ e ∈ Δ, (flipSign ω₂ ω₁ e * bondDiff u e) •
        O (fun x => g x e.1 - g x (e.1 + unitVec e.2)) = 0 := by
  have hrep : ∀ x ∈ infiniteCluster ω₁,
      (∑ y ∈ T, laplacian ω₂ u y • (fun z => g z y) +
        ∑ e ∈ Δ, (flipSign ω₂ ω₁ e * bondDiff u e) •
          (fun z => g z e.1 - g z (e.1 + unitVec e.2))) x = u x := by
    intro x hx
    rw [eq_sum_green_add_sum_flipSign hd hg hΔ hΔV hU hTV hLT hx]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have := hO _ hrep
  simpa only [map_add, map_sum, map_smul] using this

end SandpileBall
