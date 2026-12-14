import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import SandpilePercolationBall.Lattice.Basic

/-!
# Calculus facts for rescaled `C²` functions

Two elementary calculus facts about functions on Euclidean space are collected here.

* A function of class `C²` has a derivative which is bounded and Lipschitz on every closed ball
  (`exists_norm_fderiv_le_and_sub_le`).
* For a differentiable function `F` and a scale `R`, the rescaled function
  `V ↦ R² F(V / R)` is differentiable, and its derivative at `V` is `R DF(V / R)`
  (`differentiable_sq_mul_comp_inv_smul`, `fderiv_sq_mul_comp_inv_smul`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- A function of class `C²` has a bounded and Lipschitz derivative on every closed ball. -/
theorem exists_norm_fderiv_le_and_sub_le {F : Space d → ℝ} (hF : ContDiff ℝ 2 F)
    (X₀ : Space d) (r : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ X ∈ Metric.closedBall X₀ r, ‖fderiv ℝ F X‖ ≤ B) ∧
      ∀ X ∈ Metric.closedBall X₀ r, ∀ X' ∈ Metric.closedBall X₀ r,
        ‖fderiv ℝ F X - fderiv ℝ F X'‖ ≤ B * ‖X - X'‖ := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hc : IsCompact (Metric.closedBall X₀ r) := isCompact_closedBall X₀ r
  obtain ⟨B₁, hB₁⟩ := hc.exists_bound_of_continuousOn
    (h1.continuous (𝕜 := ℝ)).continuousOn.norm
  obtain ⟨B₂, hB₂⟩ := hc.exists_bound_of_continuousOn
    ((h1.continuous_fderiv (by norm_num)).continuousOn)
  refine ⟨max (max B₁ B₂) 0, le_max_right _ _, fun X hX => ?_, fun X hX X' hX' => ?_⟩
  · have := hB₁ X hX
    rw [norm_norm] at this
    exact this.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have hdiff : ∀ x ∈ Metric.closedBall X₀ r, DifferentiableAt ℝ (fderiv ℝ F) x :=
      fun x _ => (h1.differentiable (by norm_num)) x
    have hb : ∀ x ∈ Metric.closedBall X₀ r,
        ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ max (max B₁ B₂) 0 :=
      fun x hx => (hB₂ x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    exact (convex_closedBall X₀ r).norm_image_sub_le_of_norm_fderiv_le hdiff hb hX' hX

private theorem hasFDerivAt_sq_mul_comp_inv_smul {F : Space d → ℝ} (hF : Differentiable ℝ F)
    (R : ℝ) (V : Space d) :
    HasFDerivAt (fun V : Space d => R ^ 2 * F (R⁻¹ • V))
      (R ^ 2 • (fderiv ℝ F (R⁻¹ • V)).comp (R⁻¹ • ContinuousLinearMap.id ℝ (Space d))) V := by
  have h1 : HasFDerivAt (fun V : Space d => R⁻¹ • V)
      (R⁻¹ • ContinuousLinearMap.id ℝ (Space d)) V :=
    (hasFDerivAt_id V).const_smul R⁻¹
  exact ((hF (R⁻¹ • V)).hasFDerivAt.comp V h1).const_mul (R ^ 2)

/-- The rescaled function `V ↦ R² F(V / R)` is differentiable. -/
theorem differentiable_sq_mul_comp_inv_smul {F : Space d → ℝ} (hF : Differentiable ℝ F)
    (R : ℝ) : Differentiable ℝ fun V : Space d => R ^ 2 * F (R⁻¹ • V) :=
  fun V => (hasFDerivAt_sq_mul_comp_inv_smul hF R V).differentiableAt

/-- The derivative of `V ↦ R² F(V / R)` is `R DF(V / R)`. -/
theorem fderiv_sq_mul_comp_inv_smul {F : Space d → ℝ} (hF : Differentiable ℝ F) {R : ℝ}
    (hR : R ≠ 0) (V : Space d) :
    fderiv ℝ (fun V : Space d => R ^ 2 * F (R⁻¹ • V)) V = R • fderiv ℝ F (R⁻¹ • V) := by
  rw [(hasFDerivAt_sq_mul_comp_inv_smul hF R V).fderiv]
  ext W
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  field_simp

end SandpileBall
