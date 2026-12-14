import SandpilePercolationBall.Continuum.MeanValueBounds
import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Convergence of mollifications

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `f_δ = mollify μ δ f` be the mollification of `f` by the radial mollifier `ρ_δ` of
`Mollifier.lean`. This file proves the three standard convergence statements as `δ → 0⁺`.

* `eventually_abs_mollify_sub_le`: if `f` is continuous on a neighbourhood of a compact set `K`,
  then `f_δ → f` uniformly on `K`.
* `abs_mollify_sub_le_mul_setAverage`: the pointwise error `|f_δ(x) - f(x)|` is bounded by a
  constant independent of `δ` times the mean oscillation `⨍_{B(x, δ)} |f - f(x)|`.
* `ae_tendsto_mollify`: for locally integrable `f`, `f_δ(x) → f(x)` at almost every `x`; this
  follows from the previous bound and the Lebesgue differentiation theorem.
* `tendsto_setIntegral_abs_mollify_sub`: for essentially bounded `f`, `f_δ → f` in `L¹(K)` for
  every compact `K`, by dominated convergence.
-/

open MeasureTheory Set Filter Topology Metric Module

namespace SandpileBall

section Approx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Mollifications of a function continuous on a neighbourhood of a compact set converge to it
uniformly on that set. -/
theorem eventually_abs_mollify_sub_le {f : E → ℝ} {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContinuousOn f U) (hfl : LocallyIntegrable f μ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ K, |mollify μ δ f x - f x| ≤ ε := by
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  have huc := (hK.cthickening (r := r)).uniformContinuousOn_of_continuous (hf.mono hrU)
  obtain ⟨η, hη, hfη⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  refine mem_of_superset (Ioo_mem_nhdsGT (lt_min hr hη)) fun δ hδ x hx => ?_
  refine abs_mollify_sub_le hδ.1 hfl fun t ht => ?_
  rw [mem_closedBall_zero_iff] at ht
  have hdist : dist (x - t) x = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
  have h1 : x - t ∈ cthickening r K := mem_cthickening_of_dist_le _ x r K hx
    (by rw [hdist]; exact ht.trans (hδ.2.le.trans (min_le_left _ _)))
  have h2 := hfη (x - t) h1 x (self_subset_cthickening K hx)
    (by rw [hdist]; exact ht.trans_lt (hδ.2.trans_le (min_le_right _ _)))
  rw [Real.dist_eq] at h2
  exact h2.le

/-- The mollification error at `x` is bounded by a constant independent of `δ` times the mean
oscillation of `f` around `f x` on `closedBall x δ`. -/
theorem abs_mollify_sub_le_mul_setAverage {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ}
    (hf : LocallyIntegrable f μ) (x : E) :
    |mollify μ δ f x - f x| ≤ (μ.real (closedBall (0 : E) 1) / ∫ z, bumpProfile 1 (‖z‖ ^ 2) ∂μ) *
      ⨍ y in closedBall x δ, ‖f y - f x‖ ∂μ := by
  set c₁ := ∫ z, bumpProfile 1 (‖z‖ ^ 2) ∂μ
  have hc₁ : 0 < c₁ := integral_bumpProfile_pos μ one_pos
  set B := closedBall x δ
  have hint : Integrable (fun t => f t * mollifier μ δ (x - t)) μ := by
    have h := (hasCompactSupport_mollifier (μ := μ) hδ).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hf (continuous_mollifier δ) x
    simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply'] using h
  have hB : IntegrableOn (fun t => ‖f t - f x‖) B μ :=
    ((hf.integrableOn_isCompact (isCompact_closedBall x δ)).sub
      (integrableOn_const (C := f x) measure_closedBall_lt_top.ne)).norm
  have heq : mollify μ δ f x - f x =
      ∫ t, (f t * mollifier μ δ (x - t) - f x * mollifier μ δ (x - t)) ∂μ := by
    rw [integral_sub hint ((integrable_mollifier_sub hδ x).const_mul (f x)), integral_const_mul,
      integral_mollifier_sub hδ x, mul_one, mollify_apply]
  have hle : |mollify μ δ f x - f x| ≤ (δ ^ finrank ℝ E * c₁)⁻¹ * ∫ t in B, ‖f t - f x‖ ∂μ := by
    rw [heq, ← Real.norm_eq_abs, ← integral_bumpProfile_norm_sq_eq hδ,
      ← integral_indicator measurableSet_closedBall, ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((hB.integrable_indicator measurableSet_closedBall).const_mul _)
      (Eventually.of_forall fun t => ?_)
    rw [← sub_mul, norm_mul, Real.norm_of_nonneg (mollifier_nonneg δ _)]
    by_cases ht : t ∈ B
    · rw [indicator_of_mem ht, mul_comm]
      exact mul_le_mul_of_nonneg_right (mollifier_le_inv δ _) (norm_nonneg _)
    · rw [indicator_of_notMem ht, mul_zero, mollifier_eq_zero hδ, mul_zero]
      rw [mem_closedBall, dist_eq_norm, not_le] at ht
      rw [← norm_neg, neg_sub]
      exact ht.le
  have hμB : μ.real B = δ ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) :=
    Measure.addHaar_real_closedBall' μ x hδ.le
  have hB1 : 0 < μ.real (closedBall (0 : E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ 0 one_pos).ne' measure_closedBall_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, hμB]
  refine hle.trans_eq ?_
  field_simp

/-- Mollifications of a locally integrable function converge to it almost everywhere. -/
theorem ae_tendsto_mollify {f : E → ℝ} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun δ => mollify μ δ f x) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf 1] with x hx
  have h := hx (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (eventually_mem_nhdsWithin.mono fun δ hδ => mem_closedBall_self (by simpa using hδ.le))
  set C := μ.real (closedBall (0 : E) 1) / ∫ z, bumpProfile 1 (‖z‖ ^ 2) ∂μ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ?_) (by simpa using h.const_mul C)
  exact abs_mollify_sub_le_mul_setAverage hδ hf x

/-- If `|f| ≤ M` almost everywhere, then `|f_δ| ≤ M` everywhere. -/
theorem abs_mollify_le_of_ae_abs_le' {δ : ℝ} (hδ : 0 < δ) {f : E → ℝ} {M : ℝ}
    (hM : ∀ᵐ x ∂μ, |f x| ≤ M) (x : E) : |mollify μ δ f x| ≤ M := by
  rw [mollify_apply, ← Real.norm_eq_abs]
  calc ‖∫ t, f t * mollifier μ δ (x - t) ∂μ‖ ≤ ∫ t, M * mollifier μ δ (x - t) ∂μ := by
        refine norm_integral_le_of_norm_le ((integrable_mollifier_sub hδ x).const_mul M) ?_
        filter_upwards [hM] with t ht
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mollifier_nonneg δ _)]
        exact mul_le_mul_of_nonneg_right ht (mollifier_nonneg δ _)
    _ = M := by rw [integral_const_mul, integral_mollifier_sub hδ x, mul_one]

/-- Mollifications of an essentially bounded function converge to it in `L¹` on compact sets. -/
theorem tendsto_setIntegral_abs_mollify_sub {f : E → ℝ} (hf : AEStronglyMeasurable f μ)
    {M : ℝ} (hM : ∀ᵐ x ∂μ, |f x| ≤ M) {K : Set E} (hK : IsCompact K) :
    Tendsto (fun δ => ∫ x in K, |mollify μ δ f x - f x| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hfl : LocallyIntegrable f μ := (locallyIntegrable_iff).2 fun k hk =>
    Measure.integrableOn_of_bounded hk.measure_lt_top.ne hf
      (ae_restrict_of_ae (hM.mono fun x hx => by rwa [Real.norm_eq_abs]))
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict K)
    (F := fun δ x => |mollify μ δ f x - f x|) (f := fun _ => (0 : ℝ)) (l := 𝓝[>] (0 : ℝ))
    (fun _ => 2 * M)
    (eventually_mem_nhdsWithin.mono fun δ hδ =>
      (continuous_abs.comp_aestronglyMeasurable
        ((contDiff_mollify (n := 0) hδ hfl).continuous.aestronglyMeasurable.sub hf)).restrict)
    (eventually_mem_nhdsWithin.mono fun δ hδ => ae_restrict_of_ae (hM.mono fun x hx => by
      rw [Real.norm_eq_abs, abs_abs, two_mul]
      exact (abs_sub _ _).trans (add_le_add (abs_mollify_le_of_ae_abs_le' hδ hM x) hx)))
    (integrableOn_const hK.measure_lt_top.ne)
    (ae_restrict_of_ae ((ae_tendsto_mollify hfl).mono fun x hx => by
      simpa using (hx.sub_const (f x)).abs))
  simpa using h

end Approx

end SandpileBall
