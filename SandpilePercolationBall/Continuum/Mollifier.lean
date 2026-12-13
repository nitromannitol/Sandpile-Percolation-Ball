import SandpilePercolationBall.Continuum.LaplacianCalculus
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Radial mollifiers

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`.
For `δ > 0` the mollifier `ρ_δ = mollifier μ δ` is the function
`y ↦ c_δ · smoothTransition (1 - ‖y‖² / δ²)`, normalized by `c_δ` so that `∫ ρ_δ dμ = 1`. It is
smooth, nonnegative, radial (a function of `‖y‖²`), positive on `ball 0 δ` and zero outside it.

The mollification of a locally integrable `W` is the convolution
`mollify μ δ W x = ∫ W(t) ρ_δ(x - t) dμ(t)`. It is smooth, its Laplacian is obtained by letting `Δ`
fall on the kernel (`laplacian_mollify`), and it is uniformly close to `W` wherever `W` has small
oscillation on balls of radius `δ` (`abs_mollify_sub_le`).
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped Convolution

namespace SandpileBall

/-- The radial profile `s ↦ smoothTransition (1 - s / δ²)` of the mollifier, a function of
`s = ‖y‖²`. It is positive for `s < δ²` and vanishes for `s ≥ δ²`. -/
noncomputable def bumpProfile (δ s : ℝ) : ℝ :=
  Real.smoothTransition (1 - s / δ ^ 2)

theorem bumpProfile_nonneg (δ s : ℝ) : 0 ≤ bumpProfile δ s :=
  Real.smoothTransition.nonneg _

theorem bumpProfile_eq_zero {δ s : ℝ} (hδ : 0 < δ) (hs : δ ^ 2 ≤ s) : bumpProfile δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, one_le_div (by positivity)]; exact hs)

theorem bumpProfile_pos {δ s : ℝ} (hδ : 0 < δ) (hs : s < δ ^ 2) : 0 < bumpProfile δ s :=
  Real.smoothTransition.pos_of_pos (by rw [sub_pos, div_lt_one (by positivity)]; exact hs)

theorem continuous_bumpProfile (δ : ℝ) : Continuous (bumpProfile δ) :=
  Real.smoothTransition.continuous.comp (continuous_const.sub (continuous_id.div_const _))

section Basic

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (μ : Measure E)

/-- The radial mollifier `ρ_δ`: smooth, nonnegative, positive on `ball 0 δ`, zero outside it, and of
total mass `1` with respect to `μ` (when `μ` is a Haar measure and `δ > 0`). -/
noncomputable def mollifier (δ : ℝ) (y : E) : ℝ :=
  (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ * bumpProfile δ (‖y‖ ^ 2)

/-- The mollification `x ↦ ∫ W(t) ρ_δ(x - t) dμ(t)` of `W`, i.e. the convolution `W ⋆ ρ_δ`. -/
noncomputable def mollify (δ : ℝ) (W : E → ℝ) : E → ℝ :=
  W ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] mollifier μ δ

variable {μ}

theorem mollifier_nonneg (δ : ℝ) (y : E) : 0 ≤ mollifier μ δ y :=
  mul_nonneg (inv_nonneg.2 (integral_nonneg fun _ => bumpProfile_nonneg _ _))
    (bumpProfile_nonneg _ _)

theorem mollifier_eq_zero {δ : ℝ} (hδ : 0 < δ) {y : E} (hy : δ ≤ ‖y‖) : mollifier μ δ y = 0 := by
  rw [mollifier, bumpProfile_eq_zero hδ (pow_le_pow_left₀ hδ.le hy 2), mul_zero]

theorem mollifier_neg (δ : ℝ) (y : E) : mollifier μ δ (-y) = mollifier μ δ y := by
  simp [mollifier]

theorem support_mollifier_subset {δ : ℝ} (hδ : 0 < δ) :
    support (mollifier μ δ : E → ℝ) ⊆ ball 0 δ := fun y hy => by
  by_contra h
  exact hy (mollifier_eq_zero hδ (by simpa using h))

theorem tsupport_mollifier_subset {δ : ℝ} (hδ : 0 < δ) :
    tsupport (mollifier μ δ : E → ℝ) ⊆ closedBall 0 δ :=
  closure_minimal ((support_mollifier_subset hδ).trans ball_subset_closedBall) isClosed_closedBall

theorem tsupport_mollifier_comp_sub_subset {δ : ℝ} (hδ : 0 < δ) (x : E) :
    tsupport (fun s => mollifier μ δ (x - s)) ⊆ closedBall x δ := by
  refine closure_minimal (fun s hs => ?_) isClosed_closedBall
  have h := support_mollifier_subset (μ := μ) hδ hs
  rw [mem_ball_zero_iff] at h
  rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
  exact h.le

theorem mollify_apply (δ : ℝ) (W : E → ℝ) (x : E) :
    mollify μ δ W x = ∫ t, W t * mollifier μ δ (x - t) ∂μ :=
  rfl

theorem mollify_neg (δ : ℝ) (W : E → ℝ) : mollify μ δ (-W) = -mollify μ δ W := by
  funext x
  simp [mollify_apply, integral_neg]

end Basic

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_bumpProfile_norm_sq {n : ℕ∞} (δ : ℝ) :
    ContDiff ℝ n fun y : E => bumpProfile δ (‖y‖ ^ 2) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

variable [MeasurableSpace E] {μ : Measure E}

theorem contDiff_mollifier {n : ℕ∞} (δ : ℝ) : ContDiff ℝ n (mollifier μ δ : E → ℝ) :=
  contDiff_const.mul (contDiff_bumpProfile_norm_sq δ)

theorem continuous_mollifier (δ : ℝ) : Continuous (mollifier μ δ : E → ℝ) :=
  (contDiff_mollifier (n := 0) δ).continuous

theorem contDiff_mollifier_comp_sub {n : ℕ∞} (δ : ℝ) (x : E) :
    ContDiff ℝ n fun s => mollifier μ δ (x - s) :=
  (contDiff_mollifier δ).comp (contDiff_const.sub contDiff_id)

end Smooth

section Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem hasCompactSupport_bumpProfile_norm_sq {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport fun y : E => bumpProfile δ (‖y‖ ^ 2) :=
  HasCompactSupport.intro (isCompact_closedBall 0 δ) fun y hy => bumpProfile_eq_zero hδ
    (pow_le_pow_left₀ hδ.le (le_of_lt (by simpa using hy)) 2)

variable [MeasurableSpace E] {μ : Measure E}

theorem hasCompactSupport_mollifier {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (mollifier μ δ : E → ℝ) :=
  (isCompact_closedBall 0 δ).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mollifier_subset hδ)

theorem hasCompactSupport_mollifier_comp_sub {δ : ℝ} (hδ : 0 < δ) (x : E) :
    HasCompactSupport fun s => mollifier μ δ (x - s) :=
  (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_mollifier_comp_sub_subset hδ x)

variable [BorelSpace E] [μ.IsAddHaarMeasure]

variable (μ) in
theorem integral_bumpProfile_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < ∫ y, bumpProfile δ (‖y‖ ^ 2) ∂μ :=
  Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    ((continuous_bumpProfile δ).comp (continuous_norm.pow 2))
    (hasCompactSupport_bumpProfile_norm_sq hδ) (fun y => bumpProfile_nonneg _ _)
    (by simp [bumpProfile])

theorem mollifier_pos {δ : ℝ} (hδ : 0 < δ) {y : E} (hy : ‖y‖ < δ) : 0 < mollifier μ δ y :=
  mul_pos (inv_pos.2 (integral_bumpProfile_pos μ hδ))
    (bumpProfile_pos hδ (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero))

theorem integrable_mollifier {δ : ℝ} (hδ : 0 < δ) : Integrable (mollifier μ δ : E → ℝ) μ :=
  (continuous_mollifier δ).integrable_of_hasCompactSupport (hasCompactSupport_mollifier hδ)

theorem integral_mollifier {δ : ℝ} (hδ : 0 < δ) : ∫ y, mollifier μ δ y ∂μ = 1 := by
  simp_rw [mollifier]
  rw [integral_const_mul, inv_mul_cancel₀ (integral_bumpProfile_pos μ hδ).ne']

/-! ### Mollification -/

theorem mollify_eq_integral_sub (δ : ℝ) (W : E → ℝ) (x : E) :
    mollify μ δ W x = ∫ t, W (x - t) * mollifier μ δ t ∂μ :=
  convolution_mul_swap

theorem mollify_eq_integral_add (δ : ℝ) (W : E → ℝ) (x : E) :
    mollify μ δ W x = ∫ y, W (x + y) * mollifier μ δ y ∂μ := by
  rw [mollify_eq_integral_sub, ← integral_neg_eq_self]
  simp_rw [sub_neg_eq_add, mollifier_neg]

theorem integrable_mollify_integrand {δ : ℝ} (hδ : 0 < δ) {W : E → ℝ}
    (hW : LocallyIntegrable W μ) (x : E) :
    Integrable (fun t => W (x - t) * mollifier μ δ t) μ := by
  have h := (hasCompactSupport_mollifier (μ := μ) hδ).convolutionExists_right
    (ContinuousLinearMap.mul ℝ ℝ) hW (continuous_mollifier δ) x
  simpa using convolutionExistsAt_iff_integrable_swap.mp h

omit [μ.IsAddHaarMeasure] in
theorem contDiff_mollify {n : ℕ∞} {δ : ℝ} (hδ : 0 < δ) {W : E → ℝ}
    (hW : LocallyIntegrable W μ) : ContDiff ℝ n (mollify μ δ W) :=
  (hasCompactSupport_mollifier hδ).contDiff_convolution_right _ hW (contDiff_mollifier δ)

theorem mollify_const {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (x : E) : mollify μ δ (fun _ => c) x = c := by
  rw [mollify_eq_integral_sub, integral_const_mul, integral_mollifier hδ, mul_one]

/-- If `f` and `g` differ by at most `ε` on `closedBall x δ`, then so do their mollifications
at `x`. -/
theorem abs_mollify_sub_mollify_le {δ : ℝ} (hδ : 0 < δ) {f g : E → ℝ}
    (hf : LocallyIntegrable f μ) (hg : LocallyIntegrable g μ) {x : E} {ε : ℝ}
    (h : ∀ t ∈ closedBall (0 : E) δ, |f (x - t) - g (x - t)| ≤ ε) :
    |mollify μ δ f x - mollify μ δ g x| ≤ ε := by
  rw [mollify_eq_integral_sub, mollify_eq_integral_sub,
    ← integral_sub (integrable_mollify_integrand hδ hf x) (integrable_mollify_integrand hδ hg x)]
  calc |∫ t, (f (x - t) * mollifier μ δ t - g (x - t) * mollifier μ δ t) ∂μ|
      ≤ ∫ t, ε * mollifier μ δ t ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le ((integrable_mollifier (μ := μ) hδ).const_mul ε)
          (Eventually.of_forall fun t => ?_)
        rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (mollifier_nonneg δ t)]
        by_cases ht : t ∈ closedBall (0 : E) δ
        · exact mul_le_mul_of_nonneg_right (h t ht) (mollifier_nonneg δ t)
        · rw [mem_closedBall_zero_iff, not_le] at ht
          rw [mollifier_eq_zero hδ ht.le, mul_zero, mul_zero]
    _ = ε := by rw [integral_const_mul, integral_mollifier hδ, mul_one]

/-- If `f` oscillates by at most `ε` on `closedBall x δ`, then `|f_δ(x) - f(x)| ≤ ε`. -/
theorem abs_mollify_sub_le {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : LocallyIntegrable f μ)
    {x : E} {ε : ℝ} (h : ∀ t ∈ closedBall (0 : E) δ, |f (x - t) - f x| ≤ ε) :
    |mollify μ δ f x - f x| ≤ ε := by
  have h' := abs_mollify_sub_mollify_le hδ hf (locallyIntegrable_const (μ := μ) (f x)) (x := x) h
  rwa [mollify_const hδ] at h'

/-! ### The Laplacian of a convolution -/

/-- Directional derivatives fall on the smooth kernel of a convolution. -/
theorem fderiv_convolution_mul_apply {W ρ : E → ℝ} (hW : LocallyIntegrable W μ)
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 1 ρ) (x v : E) :
    fderiv ℝ (W ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] ρ) x v =
      (W ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun t => fderiv ℝ ρ t v) x := by
  rw [(hρc.hasFDerivAt_convolution_right _ hW hρ x).fderiv, convolution_def, convolution_def,
    ContinuousLinearMap.integral_apply ((hρc.fderiv ℝ).convolutionExists_right
      ((ContinuousLinearMap.mul ℝ ℝ).precompR E) hW (hρ.continuous_fderiv one_ne_zero) x)]
  rfl

/-- The Laplacian of `W ⋆ ρ` is `W ⋆ Δρ` for a `C²` kernel `ρ` with compact support. -/
theorem laplacian_convolution_mul {W ρ : E → ℝ} (hW : LocallyIntegrable W μ)
    (hρc : HasCompactSupport ρ) (hρ : ContDiff ℝ 2 ρ) (x : E) :
    Δ (W ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] ρ) x = ∫ t, W t * Δ ρ (x - t) ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  set L := ContinuousLinearMap.mul ℝ ℝ
  have hρ1 : ContDiff ℝ 1 ρ := hρ.of_le (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ ρ) := hρ.fderiv_right (by norm_num)
  have hWρ : ContDiff ℝ 2 (W ⋆[L, μ] ρ) := hρc.contDiff_convolution_right L hW hρ
  have hdiff : Differentiable ℝ (fderiv ℝ (W ⋆[L, μ] ρ)) :=
    (hWρ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2 : ∀ v, fderiv ℝ (fderiv ℝ (W ⋆[L, μ] ρ)) x v v =
      (W ⋆[L, μ] fun t => fderiv ℝ (fderiv ℝ ρ) t v v) x := by
    intro v
    have h1 : (fun y => fderiv ℝ (W ⋆[L, μ] ρ) y v) = W ⋆[L, μ] fun t => fderiv ℝ ρ t v :=
      funext fun y => fderiv_convolution_mul_apply hW hρc hρ1 y v
    have h3 : (fun t => fderiv ℝ (fun s => fderiv ℝ ρ s v) t v) =
        fun t => fderiv ℝ (fderiv ℝ ρ) t v v :=
      funext fun t => fderiv_fderiv_apply_eq ((hD.differentiable one_ne_zero) t) v v
    rw [← fderiv_fderiv_apply_eq (hdiff x), h1,
      fderiv_convolution_mul_apply hW (hρc.fderiv_apply ℝ v) (hD.clm_apply contDiff_const), h3]
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ ρ)) := hD.continuous_fderiv one_ne_zero
  have hcs2 : HasCompactSupport (fderiv ℝ (fderiv ℝ ρ)) := (hρc.fderiv ℝ).fderiv ℝ
  rw [laplacian_eq_sum_fderiv_fderiv b]
  simp_rw [h2, convolution_def]
  rw [← integral_finsetSum]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [L, laplacian_eq_sum_fderiv_fderiv b ρ, Finset.mul_sum]
  · intro i _
    refine HasCompactSupport.convolutionExists_right L ?_ hW
      ((hc2.clm_apply continuous_const).clm_apply continuous_const) x
    exact hcs2.mono' fun y hy => subset_tsupport _ fun h => hy (by simp [h])

/-- The Laplacian of the mollification: `Δ (W ⋆ ρ_δ)(x) = ∫ W(t) Δ[ρ_δ(x - ·)](t) dt`. -/
theorem laplacian_mollify {δ : ℝ} (hδ : 0 < δ) {W : E → ℝ} (hW : LocallyIntegrable W μ)
    (x : E) :
    Δ (mollify μ δ W) x = ∫ t, W t * Δ (fun s => mollifier μ δ (x - s)) t ∂μ := by
  rw [mollify, laplacian_convolution_mul hW (hasCompactSupport_mollifier hδ)
    (contDiff_mollifier δ)]
  simp_rw [laplacian_comp_const_sub (contDiff_mollifier δ)]

end Haar

end SandpileBall
