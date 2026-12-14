import SandpilePercolationBall.Continuum.HessianL2
import SandpilePercolationBall.Continuum.Mollifier
import SandpilePercolationBall.Continuum.IdentificationGrowth

/-!
# `L²` bounds for the Hessian of mollified weak solutions

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, let
`κ Δ W = -g` in the sense of distributions on a set `O` (`IsWeakLaplacianEqOn κ W (-g) O μ`), with
`W` locally integrable, and let `W_δ = mollify μ δ W` and `g_δ = mollify μ δ g` be the
mollifications at scale `δ > 0`.

* `IsWeakLaplacianEqOn.laplacian_mollify_eq`: `κ Δ W_δ(x) = -g_δ(x)` whenever
  `closedBall x δ ⊆ O`. Indeed `Δ W_δ(x) = ∫ W Δ[ρ_δ(x - ·)]`, and `ρ_δ(x - ·)` is an admissible
  test function.
* `interior_hessian_L2_le_mollify`: if `κ ≠ 0` and `B_{2ρ + δ}(X₀) ⊆ O`, then for every linear form
  `A`,
  `∫_{B_ρ(X₀)} ∑ᵢⱼ (∂ᵢ∂ⱼW_δ)² ≤ C (κ⁻² ∫_{B_{2ρ}(X₀)} g_δ² + ρ⁻² ∫_{B_{2ρ}(X₀)} ‖DW_δ - A‖²)`,
  with the constant `C` of `interior_hessian_L2_le`, which depends only on `E`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The mollification of a weak solution of `κ Δ W = -g` solves `κ Δ W_δ = -g_δ` pointwise at every
`x` with `closedBall x δ ⊆ O`. -/
theorem IsWeakLaplacianEqOn.laplacian_mollify_eq {κ δ : ℝ} {W g : E → ℝ} {O : Set E}
    (h : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (hW : LocallyIntegrable W μ)
    (hδ : 0 < δ) {x : E} (hx : closedBall x δ ⊆ O) :
    κ * Δ (mollify μ δ W) x = -mollify μ δ g x := by
  have hweak := h (fun s => mollifier μ δ (x - s)) (contDiff_mollifier_comp_sub δ x)
    (hasCompactSupport_mollifier_comp_sub hδ x)
    ((tsupport_mollifier_comp_sub_subset hδ x).trans hx)
  rw [laplacian_mollify hδ hW x, mollify_apply, ← integral_const_mul, ← integral_neg]
  calc ∫ t, κ * (W t * Δ (fun s => mollifier μ δ (x - s)) t) ∂μ
      = ∫ t, W t * (κ * Δ (fun s => mollifier μ δ (x - s)) t) ∂μ := by
        congr 1
        funext t
        ring
    _ = ∫ t, -g t * mollifier μ δ (x - t) ∂μ := hweak
    _ = ∫ t, -(g t * mollifier μ δ (x - t)) ∂μ := by simp_rw [neg_mul]

/-- **Interior `L²` estimate for the Hessian of mollified weak solutions.** There is a constant
`C`, depending only on `E`, such that the following holds. Let `κ Δ W = -g` weakly on `O`, with
`W` locally integrable and `κ ≠ 0`, let `δ, ρ > 0` with `B_{2ρ + δ}(X₀) ⊆ O`, and let `A` be a
linear form. Then the mollifications `W_δ`, `g_δ` satisfy
`∫_{B_ρ(X₀)} ∑ᵢⱼ (∂ᵢ∂ⱼW_δ)² ≤ C (κ⁻² ∫_{B_{2ρ}(X₀)} g_δ² + ρ⁻² ∫_{B_{2ρ}(X₀)} ‖DW_δ - A‖²)`. -/
theorem interior_hessian_L2_le_mollify {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OrthonormalBasis ι ℝ E) {κ δ ρ : ℝ} {W g : E → ℝ} {O : Set E}
      (A : E →L[ℝ] ℝ) (X₀ : E), IsWeakLaplacianEqOn κ W (fun X => -g X) O μ →
      LocallyIntegrable W μ → κ ≠ 0 → 0 < δ → 0 < ρ → ball X₀ (2 * ρ + δ) ⊆ O →
      ∫ x in ball X₀ ρ, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ (mollify μ δ W)) x (b i) (b j) ^ 2 ∂μ ≤
        C * ((∫ x in ball X₀ (2 * ρ), mollify μ δ g x ^ 2 ∂μ) / κ ^ 2 +
          (∫ x in ball X₀ (2 * ρ), ‖fderiv ℝ (mollify μ δ W) x - A‖ ^ 2 ∂μ) / ρ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := interior_hessian_L2_le (μ := μ) (ι := ι) (E := E)
  refine ⟨C, hC0, fun b κ δ ρ W g O A X₀ h hW hκ hδ hρ hO => ?_⟩
  have hΔ : ∫ x in ball X₀ (2 * ρ), Δ (mollify μ δ W) x ^ 2 ∂μ =
      (∫ x in ball X₀ (2 * ρ), mollify μ δ g x ^ 2 ∂μ) / κ ^ 2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    have hxO : closedBall x δ ⊆ O := fun y hy => hO (by
      rw [mem_ball] at hx ⊢
      rw [mem_closedBall] at hy
      linarith [dist_triangle y x X₀])
    have hx' := h.laplacian_mollify_eq hW hδ hxO
    rw [eq_div_iff (pow_ne_zero 2 hκ)]
    calc Δ (mollify μ δ W) x ^ 2 * κ ^ 2 = (κ * Δ (mollify μ δ W) x) ^ 2 := by ring
      _ = mollify μ δ g x ^ 2 := by rw [hx', neg_sq]
  rw [← hΔ]
  exact hC b A X₀ hρ (contDiff_mollify hδ hW)

end SandpileBall
