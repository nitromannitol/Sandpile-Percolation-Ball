import SandpilePercolationBall.Continuum.WeakHarmonic

/-!
# Bounds on the radial mollifier and a localized sub-mean value inequality

Let `E` be a finite-dimensional real inner product space of dimension `n` with an additive Haar
measure `μ`, and let `ρ_δ = mollifier μ δ` be the radial mollifier of `Mollifier.lean`, i.e.
`ρ_δ(y) = c_δ⁻¹ smoothTransition (1 - ‖y‖² / δ²)` with
`c_δ = ∫ smoothTransition (1 - ‖z‖² / δ²) dz`.

* `integral_bumpProfile_norm_sq_eq`: the normalizing constant scales as `c_δ = δⁿ c_1`.
* `mollifier_le_inv`, `inv_mul_le_mollifier`: `ρ_δ ≤ c_δ⁻¹` everywhere, and
  `c_δ⁻¹ smoothTransition s ≤ ρ_δ(w)` whenever `s ≤ 1 - ‖w‖² / δ²`.
* `mollifier_le_mul_mollifier`: comparison of two mollifiers at different scales,
  `ρ_r(y) ≤ (R / r)ⁿ / smoothTransition s · ρ_R(w)` whenever `0 < s ≤ 1 - ‖w‖² / R²`.
* `IsWeakSubharmonicOn.le_integral_mul_mollifier`: if `W` is continuous and weakly subharmonic on
  `closedBall z (3 R)`, then `W(z) ≤ ∫ W(t) ρ_R(z - t) dt`. Unlike
  `IsWeakSubharmonicOn.le_mollify`, no global integrability of `W` is required.
-/

open MeasureTheory Laplacian Set Filter Topology Metric Function Module

namespace SandpileBall

/-! ### Pointwise bounds on the mollifier -/

theorem bumpProfile_le_one (δ s : ℝ) : bumpProfile δ s ≤ 1 :=
  Real.smoothTransition.le_one _

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {μ : Measure E}

/-- The mollifier is bounded by its normalizing factor. -/
theorem mollifier_le_inv (δ : ℝ) (y : E) :
    mollifier μ δ y ≤ (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ :=
  mul_le_of_le_one_right (inv_nonneg.2 (integral_nonneg fun _ => bumpProfile_nonneg _ _))
    (bumpProfile_le_one _ _)

/-- A lower bound for the mollifier on a smaller ball. -/
theorem inv_mul_le_mollifier (δ : ℝ) {w : E} {s : ℝ} (hs : s ≤ 1 - ‖w‖ ^ 2 / δ ^ 2) :
    (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ * Real.smoothTransition s ≤ mollifier μ δ w :=
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone hs)
    (inv_nonneg.2 (integral_nonneg fun _ => bumpProfile_nonneg _ _))

end Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The normalizing constant of the mollifier scales as `c_δ = δⁿ c_1`. -/
theorem integral_bumpProfile_norm_sq_eq {δ : ℝ} (hδ : 0 < δ) :
    ∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ = δ ^ finrank ℝ E * ∫ z, bumpProfile 1 (‖z‖ ^ 2) ∂μ := by
  have h := Measure.integral_comp_smul μ (fun z : E => bumpProfile δ (‖z‖ ^ 2)) δ
  have h2 : ∀ z : E, bumpProfile δ (‖δ • z‖ ^ 2) = bumpProfile 1 (‖z‖ ^ 2) := fun z => by
    simp only [bumpProfile, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
    congr 1
    field_simp
  simp_rw [h2] at h
  rw [h, smul_eq_mul, abs_of_pos (by positivity), ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- **Comparison of mollifiers at two scales.** If `0 < s ≤ 1 - ‖w‖² / R²`, then
`ρ_r(y) ≤ (R / r)ⁿ / smoothTransition s · ρ_R(w)` for every `y`. -/
theorem mollifier_le_mul_mollifier {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (y : E) {w : E} {s : ℝ}
    (hs : s ≤ 1 - ‖w‖ ^ 2 / R ^ 2) (hs0 : 0 < s) :
    mollifier μ r y ≤
      (R / r) ^ finrank ℝ E / Real.smoothTransition s * mollifier μ R w := by
  set n := finrank ℝ E
  set c₁ := ∫ z, bumpProfile 1 (‖z‖ ^ 2) ∂μ
  have hc₁ : 0 < c₁ := integral_bumpProfile_pos μ one_pos
  have hst : 0 < Real.smoothTransition s := Real.smoothTransition.pos_of_pos hs0
  calc mollifier μ r y ≤ (r ^ n * c₁)⁻¹ := by
        rw [← integral_bumpProfile_norm_sq_eq hr]
        exact mollifier_le_inv r y
    _ = (R / r) ^ n / Real.smoothTransition s * ((R ^ n * c₁)⁻¹ * Real.smoothTransition s) := by
        rw [div_pow]
        field_simp
    _ ≤ (R / r) ^ n / Real.smoothTransition s * mollifier μ R w := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← integral_bumpProfile_norm_sq_eq hR]
        exact inv_mul_le_mollifier R hs

/-! ### Integrals against the mollifier -/

theorem integral_mollifier_sub {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ t, mollifier μ δ (x - t) ∂μ = 1 := by
  have h := mollify_const (μ := μ) hδ 1 x
  rw [mollify_apply] at h
  simpa using h

theorem integrable_mollifier_sub {δ : ℝ} (hδ : 0 < δ) (x : E) :
    Integrable (fun t => mollifier μ δ (x - t)) μ :=
  (contDiff_mollifier_comp_sub (n := 0) δ x).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_mollifier_comp_sub hδ x)

/-- A function continuous on `closedBall z R` is integrable against `ρ_R(z - ·)`. -/
theorem integrable_mul_mollifier_sub {W : E → ℝ} {z : E} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn W (closedBall z R)) :
    Integrable (fun t => W t * mollifier μ R (z - t)) μ :=
  integrable_mul_of_continuousOn hc (contDiff_mollifier_comp_sub (n := 0) R z).continuous
    (hasCompactSupport_mollifier_comp_sub hR z) (tsupport_mollifier_comp_sub_subset hR z)

/-- **Localized weak sub-mean value property.** A function that is continuous and weakly
subharmonic on `closedBall z (3 R)` satisfies `W(z) ≤ ∫ W(t) ρ_R(z - t) dt`. -/
theorem IsWeakSubharmonicOn.le_integral_mul_mollifier {W : E → ℝ} {z : E} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn W (closedBall z (3 * R)))
    (h : IsWeakSubharmonicOn W (closedBall z (3 * R)) μ) :
    W z ≤ ∫ t, W t * mollifier μ R (z - t) ∂μ := by
  set K := closedBall z (3 * R)
  set V := K.indicator W
  have hVloc : LocallyIntegrable V μ :=
    ((hc.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall).locallyIntegrable
  have hVeq : EqOn V W K := fun x hx => indicator_of_mem hx W
  have h1 := (h.indicator subset_rfl subset_rfl).le_mollify hR hVloc (hc.congr hVeq)
  rw [hVeq (mem_closedBall_self (by positivity)), mollify_apply] at h1
  refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun t => ?_))
  by_cases ht : t ∈ K
  · simp only [hVeq ht]
  · have htR : R ≤ ‖z - t‖ := by
      rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub, not_le] at ht
      linarith
    simp only [mollifier_eq_zero hR htR, mul_zero]

end SandpileBall
