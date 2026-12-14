import SandpilePercolationBall.Continuum.HessianL2
import SandpilePercolationBall.Continuum.HarmonicEstimates
import SandpilePercolationBall.Continuum.MeanValueBounds
import SandpilePercolationBall.Continuum.Mollifier
import SandpilePercolationBall.Continuum.LaplacianCalculus
import SandpilePercolationBall.Lattice.Basic

/-!
# Mollification estimates and elementary linear algebra

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `mollify μ δ W = W ⋆ ρ_δ` be the mollification by the radial mollifier `ρ_δ = mollifier μ δ`
of `Mollifier.lean`, which is supported in `closedBall 0 δ` and bounded by
`c_δ⁻¹ = (∫ bumpProfile δ (‖z‖²))⁻¹`.

* `mollify_sub`: mollification is additive on locally integrable functions.
* `abs_mollify_le_of_ae_abs_le`, `abs_mollify_le_mul_setIntegral`: the bounds
  `|W_δ(x)| ≤ sup_{B̄_δ(x)} |W|` and `|W_δ(x)| ≤ c_δ⁻¹ ∫_{B̄_δ(x)} |W|`.
* `fderiv_mollify_apply`, `fderiv_fderiv_mollify_apply`: for `v` of class `C¹` (resp. `C²`),
  derivatives commute with mollification, `∂ₚ v_δ = (∂ₚ v)_δ` and `∂ₚ∂_q v_δ = (∂ₚ∂_q v)_δ`.
* `norm_fderiv_fderiv_mollify_le`, `abs_fderiv_mollify_apply_le`: the resulting bounds on the
  first and second derivatives of `v_δ`.
* `mollifierMax`, `inv_integral_bumpProfile_eq`: on `ℝ^d`, `c_δ⁻¹ = mollifierMax d / δ^d`.
* `norm_le_sqrt_sum_sq_apply`, `norm_sq_le_sum_sum_sq`: the operator norm is bounded by the
  Hilbert–Schmidt norm computed in an orthonormal basis.
* `norm_fderiv_sub_fderiv_le`, `abs_sub_sub_fderiv_le`: first-order Taylor estimates on a convex
  set for a `C²` function with bounded second derivative.
* `clm_apply_eq_sum_single`: expansion of a linear form on `ℝ^d` in the standard basis.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

section Mollify

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Mollification is additive: `(f - g)_δ = f_δ - g_δ`. -/
theorem mollify_sub {δ : ℝ} (hδ : 0 < δ) {f g : E → ℝ} (hf : LocallyIntegrable f μ)
    (hg : LocallyIntegrable g μ) (x : E) :
    mollify μ δ (fun t => f t - g t) x = mollify μ δ f x - mollify μ δ g x := by
  simp only [mollify_eq_integral_sub]
  rw [← integral_sub (integrable_mollify_integrand hδ hf x) (integrable_mollify_integrand hδ hg x)]
  simp only [sub_mul]

/-- If `|f| ≤ B` almost everywhere on `closedBall x δ`, then `|f_δ(x)| ≤ B`. -/
theorem abs_mollify_le_of_ae_abs_le {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf : LocallyIntegrable f μ) {x : E} {B : ℝ}
    (h : ∀ᵐ t ∂μ, t ∈ closedBall x δ → |f t| ≤ B) : |mollify μ δ f x| ≤ B := by
  have hfi : Integrable (fun t => f t * mollifier μ δ (x - t)) μ :=
    (hasCompactSupport_mollifier (μ := μ) hδ).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hf (continuous_mollifier δ) x
  rw [mollify_apply]
  calc |∫ t, f t * mollifier μ δ (x - t) ∂μ| ≤ ∫ t, |f t * mollifier μ δ (x - t)| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ t, B * mollifier μ δ (x - t) ∂μ := by
        refine integral_mono_ae hfi.abs ((integrable_mollifier_sub (μ := μ) hδ x).const_mul B) ?_
        filter_upwards [h] with t ht
        rw [abs_mul, abs_of_nonneg (mollifier_nonneg δ _)]
        by_cases htx : t ∈ closedBall x δ
        · exact mul_le_mul_of_nonneg_right (ht htx) (mollifier_nonneg δ _)
        · rw [mem_closedBall, dist_eq_norm, not_le, ← norm_neg, neg_sub] at htx
          rw [mollifier_eq_zero hδ htx.le, mul_zero, mul_zero]
    _ = B := by rw [integral_const_mul, integral_mollifier_sub hδ, mul_one]

/-- The mollification at `x` is controlled by the `L¹` norm on `closedBall x δ`:
`|f_δ(x)| ≤ c_δ⁻¹ ∫_{B̄_δ(x)} |f|`, where `c_δ = ∫ bumpProfile δ (‖z‖²)`. -/
theorem abs_mollify_le_mul_setIntegral {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} (hf : Continuous f)
    (x : E) :
    |mollify μ δ f x| ≤
      (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ * ∫ t in closedBall x δ, |f t| ∂μ := by
  set c := (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹
  have hzero : ∀ t, t ∉ closedBall x δ → f t * mollifier μ δ (x - t) = 0 := fun t ht => by
    rw [mem_closedBall, dist_eq_norm, not_le, ← norm_neg, neg_sub] at ht
    rw [mollifier_eq_zero hδ ht.le, mul_zero]
  rw [mollify_apply, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le
    ((hf.abs.const_mul c).continuousOn.integrableOn_compact (isCompact_closedBall x δ))
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifier_nonneg δ _), mul_comm]
  exact mul_le_mul_of_nonneg_right (mollifier_le_inv δ _) (abs_nonneg _)

/-- For `v` of class `C¹`, directional derivatives commute with mollification:
`∂ₚ (v_δ) = (∂ₚ v)_δ`. -/
theorem fderiv_mollify_apply {δ : ℝ} (hδ : 0 < δ) {v : E → ℝ} (hv : ContDiff ℝ 1 v)
    (x p : E) : fderiv ℝ (mollify μ δ v) x p = mollify μ δ (fun t => fderiv ℝ v t p) x := by
  have hIBP := integral_mul_fderiv_apply_eq_neg (μ := μ)
    (contDiff_mollifier_comp_sub (μ := μ) δ x) hv (hasCompactSupport_mollifier_comp_sub hδ x) p
  rw [fderiv_comp_const_sub ((contDiff_mollifier (μ := μ) (n := 1) δ).differentiable
    one_ne_zero) x] at hIBP
  simp only [neg_apply, neg_mul, integral_neg, neg_neg] at hIBP
  rw [mollify, fderiv_convolution_mul_apply hv.continuous.locallyIntegrable
    (hasCompactSupport_mollifier hδ) (contDiff_mollifier δ) x p, convolution_def, mollify_apply]
  simp only [ContinuousLinearMap.mul_apply']
  simp_rw [mul_comm (v _), ← hIBP, mul_comm (mollifier μ δ _)]

/-- For `v` of class `C²`, second derivatives commute with mollification:
`D²(v_δ)(x)(p, q) = (D²v(·)(p, q))_δ(x)`. -/
theorem fderiv_fderiv_mollify_apply {δ : ℝ} (hδ : 0 < δ) {v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (x p q : E) :
    fderiv ℝ (fderiv ℝ (mollify μ δ v)) x p q =
      mollify μ δ (fun t => fderiv ℝ (fderiv ℝ v) t p q) x := by
  have hm : ContDiff ℝ 2 (mollify μ δ v) := contDiff_mollify hδ hv.continuous.locallyIntegrable
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hDv : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hvq : ContDiff ℝ 1 fun t => fderiv ℝ v t q := hDv.clm_apply contDiff_const
  have h1 : (fun y => fderiv ℝ (mollify μ δ v) y q) = mollify μ δ fun t => fderiv ℝ v t q :=
    funext fun y => fderiv_mollify_apply hδ hv1 y q
  have h2 : (fun t => fderiv ℝ (fun s => fderiv ℝ v s q) t p) =
      fun t => fderiv ℝ (fderiv ℝ v) t p q :=
    funext fun t => fderiv_fderiv_apply_eq (hDv.differentiable one_ne_zero t) q p
  rw [← fderiv_fderiv_apply_eq
    ((hm.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x) q p, h1,
    fderiv_mollify_apply hδ hvq x p, h2]

/-- The second derivative of `v_δ` at `x` is controlled by the `L¹` norm of `D²v` on
`closedBall x δ`: `‖D²(v_δ)(x)‖ ≤ c_δ⁻¹ ∫_{B̄_δ(x)} ‖D²v‖`. -/
theorem norm_fderiv_fderiv_mollify_le {δ : ℝ} (hδ : 0 < δ) {v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (x : E) :
    ‖fderiv ℝ (fderiv ℝ (mollify μ δ v)) x‖ ≤
      (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ *
        ∫ t in closedBall x δ, ‖fderiv ℝ (fderiv ℝ v) t‖ ∂μ := by
  set c := (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹
  set I := ∫ t in closedBall x δ, ‖fderiv ℝ (fderiv ℝ v) t‖ ∂μ
  have hc : 0 ≤ c := inv_nonneg.2 (integral_nonneg fun _ => bumpProfile_nonneg _ _)
  have hI : 0 ≤ I := integral_nonneg fun t => norm_nonneg (fderiv ℝ (fderiv ℝ v) t)
  have hD2 := (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hn : Continuous fun t => ‖fderiv ℝ (fderiv ℝ v) t‖ := hD2.norm
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc hI) fun p => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have hpq : Continuous fun t => fderiv ℝ (fderiv ℝ v) t p q :=
    (hD2.clm_apply continuous_const).clm_apply continuous_const
  rw [Real.norm_eq_abs, fderiv_fderiv_mollify_apply hδ hv]
  refine (abs_mollify_le_mul_setIntegral hδ hpq x).trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← integral_mul_const]
  refine integral_mono (hpq.abs.continuousOn.integrableOn_compact (isCompact_closedBall x δ))
    ((hn.mul_const _).continuousOn.integrableOn_compact (isCompact_closedBall x δ))
    fun t => ?_
  rw [← Real.norm_eq_abs, ← mul_assoc]
  exact ((fderiv ℝ (fderiv ℝ v) t p).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ v) t).le_opNorm p) (norm_nonneg q))

/-- If `‖Dv‖ ≤ B` on `closedBall x δ`, then `|D(v_δ)(x) p| ≤ B ‖p‖`. -/
theorem abs_fderiv_mollify_apply_le {δ : ℝ} (hδ : 0 < δ) {v : E → ℝ} (hv : ContDiff ℝ 1 v)
    {x : E} {B : ℝ} (h : ∀ t ∈ closedBall x δ, ‖fderiv ℝ v t‖ ≤ B) (p : E) :
    |fderiv ℝ (mollify μ δ v) x p| ≤ B * ‖p‖ := by
  rw [fderiv_mollify_apply hδ hv]
  refine abs_mollify_le_of_ae_abs_le hδ
    ((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).locallyIntegrable
    (Eventually.of_forall fun t ht => ?_)
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ v t).le_opNorm p).trans (mul_le_mul_of_nonneg_right (h t ht) (norm_nonneg p))

end Mollify

section MollifierConst

/-- The normalizing constant `(∫ bumpProfile 1 (‖z‖²))⁻¹` of the mollifier at scale `1` on
`ℝ^d`. -/
noncomputable def mollifierMax (d : ℕ) : ℝ := (∫ z : Space d, bumpProfile 1 (‖z‖ ^ 2))⁻¹

/-- The constant `mollifierMax d` is positive. -/
theorem mollifierMax_pos (d : ℕ) : 0 < mollifierMax d :=
  inv_pos.2 (integral_bumpProfile_pos _ one_pos)

/-- On `ℝ^d` the normalizing constant of the mollifier at scale `δ` is
`(∫ bumpProfile δ (‖z‖²))⁻¹ = mollifierMax d / δ^d`. -/
theorem inv_integral_bumpProfile_eq {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (∫ z : Space d, bumpProfile δ (‖z‖ ^ 2))⁻¹ = mollifierMax d / δ ^ d := by
  rw [integral_bumpProfile_norm_sq_eq hδ,
    show Module.finrank ℝ (Space d) = d from finrank_euclideanSpace_fin, mul_inv, mollifierMax,
    div_eq_inv_mul]

end MollifierConst

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The operator norm of a continuous linear map is bounded by its Hilbert–Schmidt norm in an
orthonormal basis: `‖f‖ ≤ √(∑ᵢ ‖f eᵢ‖²)`. -/
theorem norm_le_sqrt_sum_sq_apply {ι F : Type*} [Fintype ι] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (b : OrthonormalBasis ι ℝ E) (f : E →L[ℝ] F) :
    ‖f‖ ≤ √(∑ i, ‖f (b i)‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  have hx : f x = ∑ i, inner ℝ (b i) x • f (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp [map_sum, map_smul]
  have hnorm : √(∑ i, ‖inner ℝ (b i) x‖ ^ 2) = ‖x‖ := by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_eq]
    simp [b.repr_apply_apply]
  calc ‖f x‖ ≤ ∑ i, ‖inner ℝ (b i) x‖ * ‖f (b i)‖ := by
        rw [hx]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_smul]
    _ ≤ √(∑ i, ‖inner ℝ (b i) x‖ ^ 2) * √(∑ i, ‖f (b i)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(∑ i, ‖f (b i)‖ ^ 2) * ‖x‖ := by rw [hnorm, mul_comm]

omit [FiniteDimensional ℝ E] in
/-- The operator norm of a bilinear form is bounded by its Hilbert–Schmidt norm in an
orthonormal basis: `‖D‖² ≤ ∑ᵢ ∑ⱼ D(eᵢ, eⱼ)²`. -/
theorem norm_sq_le_sum_sum_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (D : E →L[ℝ] E →L[ℝ] ℝ) : ‖D‖ ^ 2 ≤ ∑ i, ∑ j, D (b i) (b j) ^ 2 := by
  have hsq : ∀ (g : E →L[ℝ] ℝ), ‖g‖ ^ 2 ≤ ∑ j, g (b j) ^ 2 := fun g => by
    have h := pow_le_pow_left₀ (norm_nonneg g) (norm_le_sqrt_sum_sq_apply b g) 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have h := pow_le_pow_left₀ (norm_nonneg D) (norm_le_sqrt_sum_sq_apply b D) 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)] at h
  exact h.trans (Finset.sum_le_sum fun i _ => hsq (D (b i)))

omit [FiniteDimensional ℝ E] in
/-- If `‖D²f‖ ≤ B` on a convex set `s`, then `Df` is `B`-Lipschitz on `s`. -/
theorem norm_fderiv_sub_fderiv_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {s : Set E}
    (hs : Convex ℝ s) {B : ℝ} (hB : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) {z x : E}
    (hz : z ∈ s) (hx : x ∈ s) : ‖fderiv ℝ f x - fderiv ℝ f z‖ ≤ B * ‖x - z‖ :=
  hs.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y) hB hz hx

omit [FiniteDimensional ℝ E] in
/-- **First-order Taylor estimate.** If `‖D²f‖ ≤ B` on a convex set `s` containing `z` and `x`,
then `|f(x) - f(z) - Df(z)(x - z)| ≤ B ‖x - z‖²`. -/
theorem abs_sub_sub_fderiv_le {f : E → ℝ} (hf : ContDiff ℝ 2 f) {s : Set E} (hs : Convex ℝ s)
    {B : ℝ} (hB : ∀ y ∈ s, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ B) {z x : E} (hz : z ∈ s) (hx : x ∈ s) :
    |f x - f z - fderiv ℝ f z (x - z)| ≤ B * ‖x - z‖ ^ 2 := by
  set L := fderiv ℝ f z
  have hB0 : 0 ≤ B := (norm_nonneg (fderiv ℝ (fderiv ℝ f) z)).trans (hB z hz)
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hg : ∀ y, HasFDerivAt (fun y => f y - L y) (fderiv ℝ f y - L) y := fun y =>
    (hdf y).hasFDerivAt.sub L.hasFDerivAt
  have hseg : segment ℝ z x ⊆ s := hs.segment_subset hz hx
  have h := (convex_segment z x).norm_image_sub_le_of_norm_fderiv_le
    (f := fun y => f y - L y) (C := B * ‖x - z‖) (fun y _ => (hg y).differentiableAt)
    (fun y hy => by
      rw [(hg y).fderiv]
      exact (norm_fderiv_sub_fderiv_le hf hs hB hz (hseg hy)).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hy) hB0))
    (left_mem_segment ℝ z x) (right_mem_segment ℝ z x)
  rw [← Real.norm_eq_abs, map_sub]
  calc ‖f x - f z - (L x - L z)‖ = ‖f x - L x - (f z - L z)‖ := by congr 1; ring
    _ ≤ B * ‖x - z‖ * ‖x - z‖ := h
    _ = B * ‖x - z‖ ^ 2 := by ring

/-- A linear form on `ℝ^d` expanded in the standard basis: `f x = ∑ₗ xₗ f(eₗ)`. -/
theorem clm_apply_eq_sum_single {d : ℕ} (f : Space d →L[ℝ] ℝ) (x : Space d) :
    f x = ∑ l, x l * f (EuclideanSpace.single l 1) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x]
  simp [map_sum, map_smul]

end Linear

end SandpileBall
