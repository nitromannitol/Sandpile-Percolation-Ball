/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Uniqueness.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Comparison
import RandomSandpile.Periodic.OneScale
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff


open SandpileBall

/-!
# Uniqueness of the limit (Proposition 7.3)

Let `B` be positive definite, `Γ` a downward closed set of matrices, and `(u₁, f₁)`, `(u₂, f₂)` two
pairs satisfying conditions (i) and (ii) of Theorem 1.1 of the note on periodic digraphs. Then
`u₁ = u₂` off the origin and `f₁ = f₂` almost everywhere.

## Proof

After the change of variables `X = B^{1/2} Y` (`ChangeOfVariables.lean`), the operator is the
Laplacian, the tests hold with `Γ̃ = B^{1/2} Γ B^{1/2}`, which is downward closed, and
`F₀ = Ñ₂ - Ñ₁` is continuous, vanishes outside a ball, equals `ũ₁ - ũ₂` off the origin and satisfies
`Δ F₀ ≥ -K` weakly. Lemma 7.2 (`OneScale.lean`) gives the one-scale approximations of `ũ₂`, and the
comparison for the Laplacian (`le_of_satisfiesQuadraticTests`) gives `ũ₁ ≤ ũ₂` off the origin.
Exchanging the pairs gives `u₁ = u₂` off the origin. Then the two potentials `Φ * f_l` agree off the
origin, hence everywhere by continuity, and their weak equations `-B : D² (Φ * f_l) = f_l` give
`∫ (f₁ - f₂) φ = 0` for every test function `φ`, so `f₁ = f₂` almost everywhere.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology

variable {d : ℕ}

namespace IsLimitPotential

/-- **Proposition 7.3, one inequality.** If `(u₁, f₁)` and `(u₂, f₂)` satisfy conditions (i) and
(ii) of Theorem 1.1, then `u₁ ≤ u₂` off the origin. -/
theorem le_off_zero_of_satisfiesQuadraticTests (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    {hB : B.PosDef} {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ) {K : ℝ}
    {u₁ f₁ u₂ f₂ : Space d → ℝ} (h₁ : IsLimitPotential hB K u₁ f₁)
    (h₂ : IsLimitPotential hB K u₂ f₂) (t₁ : SatisfiesQuadraticTests Γ u₁)
    (t₂ : SatisfiesQuadraticTests Γ u₂) {X : Space d} (hX : X ≠ 0) : u₁ X ≤ u₂ X := by
  have hY : (ellipticSqrtEquiv hB).symm X ≠ 0 := by
    intro h0
    apply hX
    simpa using congrArg (ellipticSqrtEquiv hB) h0
  have key := RandomSandpile.le_of_satisfiesQuadraticTests hd
    (fun S₁ S₂ hS hsub => conjGammaSet_downward_closed hB hΓ hS hsub) h₁.nonneg_bound
    (h₁.continuous_sub_newtonPotential hd h₂) (h₁.exists_eq_zero_sub_newtonPotential h₂)
    (h₁.isWeakSubharmonicOn_sub_newtonPotential_add_sq hd h₂)
    (fun Y hY => h₁.sub_newtonPotential_eq_sub_comp_sqrtEquiv h₂ hY)
    (fun Y hY => h₂.nonneg_comp_sqrtEquiv hY) (h₁.continuousOn_comp_sqrtEquiv hd)
    (h₂.ae_exists_quadPolyOn_approx hd) (t₁.comp_sqrtEquiv hB) (t₂.comp_sqrtEquiv hB) _ hY
  simpa using key

/-- **Proposition 7.3.** If `(u₁, f₁)` and `(u₂, f₂)` satisfy conditions (i) and (ii) of
Theorem 1.1 for a downward closed `Γ`, then `u₁ = u₂` off the origin and `f₁ = f₂` almost
everywhere. -/
theorem eq_of_satisfiesQuadraticTests (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    {hB : B.PosDef} {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ) {K : ℝ}
    {u₁ f₁ u₂ f₂ : Space d → ℝ} (h₁ : IsLimitPotential hB K u₁ f₁)
    (h₂ : IsLimitPotential hB K u₂ f₂) (t₁ : SatisfiesQuadraticTests Γ u₁)
    (t₂ : SatisfiesQuadraticTests Γ u₂) :
    (∀ X, X ≠ 0 → u₁ X = u₂ X) ∧ f₁ =ᵐ[volume] f₂ := by
  have hu : ∀ X, X ≠ 0 → u₁ X = u₂ X := fun X hX =>
    le_antisymm (le_off_zero_of_satisfiesQuadraticTests hd hΓ h₁ h₂ t₁ t₂ hX)
      (le_off_zero_of_satisfiesQuadraticTests hd hΓ h₂ h₁ t₂ t₁ hX)
  refine ⟨hu, ?_⟩
  have hb₁ : ∃ C, ∀ Y, |f₁ Y| ≤ C := ⟨K, h₁.abs_density_le⟩
  have hb₂ : ∃ C, ∀ Y, |f₂ Y| ≤ C := ⟨K, h₂.abs_density_le⟩
  -- the two potentials agree off the origin, hence everywhere
  have hN : ellipticNewtonPotential hB f₁ = ellipticNewtonPotential hB f₂ := by
    have hc₁ := (contDiff_one_ellipticNewtonPotential hd hB h₁.1 hb₁
      h₁.hasCompactSupport_density).continuous
    have hc₂ := (contDiff_one_ellipticNewtonPotential hd hB h₂.1 hb₂
      h₂.hasCompactSupport_density).continuous
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Space d) := inferInstance
    refine Continuous.ext_on (dense_compl_singleton (0 : Space d)) hc₁ hc₂ fun X hX => ?_
    have e₁ := h₁.2.2.2.2.1 X hX
    have e₂ := h₂.2.2.2.2.1 X hX
    rw [hu X hX] at e₁
    linarith
  -- the weak equations
  have hw₁ := isWeakEllipticEqOn_ellipticNewtonPotential hd hB h₁.1 hb₁
    h₁.hasCompactSupport_density
  have hw₂ := isWeakEllipticEqOn_ellipticNewtonPotential hd hB h₂.1 hb₂
    h₂.hasCompactSupport_density
  have hloc : ∀ f : Space d → ℝ, Measurable f → (∀ Y, |f Y| ≤ K) →
      LocallyIntegrable f volume := by
    intro f hf hfK
    refine locallyIntegrable_iff.2 fun s hs => ?_
    refine Integrable.mono' (integrableOn_const (C := K) hs.measure_lt_top.ne)
      hf.aestronglyMeasurable.restrict (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs]
    exact hfK Y
  refine ae_eq_of_integral_contDiff_smul_eq (hloc f₁ h₁.1 h₁.abs_density_le)
    (hloc f₂ h₂.1 h₂.abs_density_le) fun φ hφ hφc => ?_
  have e₁ := hw₁ φ hφ hφc (Set.subset_univ _)
  have e₂ := hw₂ φ hφ hφc (Set.subset_univ _)
  rw [hN] at e₁
  have hneg : ∀ f : Space d → ℝ, ∫ X, (-f) X * φ X = -∫ X, φ X • f X := fun f => by
    rw [← integral_neg]
    congr 1
    funext X
    simp only [Pi.neg_apply, smul_eq_mul]
    ring
  rw [hneg] at e₁ e₂
  linarith

end IsLimitPotential

end RandomSandpile
