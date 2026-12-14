import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Small-interval bounds from a sinc-squared majorant

For `t > 0`, the function `x ↦ sinc (π t x) ^ 2`, where `Real.sinc y = sin y / y`, is the Fourier
transform of the triangle `τ ↦ t⁻¹ (1 - |τ| / t)` supported on `[-t, t]`:
`sinc (π t x) ^ 2 = ∫_{-t}^{t} t⁻¹ (1 - |τ| / t) cos (2 π τ x) dτ`.
It dominates the indicator of `|x| ≤ 1 / (2t)` up to the factor `π ^ 2 / 4`, by Jordan's
inequality `sin y ≥ 2 y / π` on `[0, π / 2]`.

Taking expectations, the probability that a real random variable `X` lies in `[-1/(2t), 1/(2t)]`
is controlled by its characteristic function on the band `τ₀ ≤ |τ| ≤ t`: low frequencies
`|τ| < τ₀` contribute at most `2 τ₀ / t`, and the remaining ones at most the uniform bound `η`
on `‖E e^{2πiτX}‖`.

## Main statements

* `SandpileBall.sinc_sq_eq_integral`: the Fourier representation of `sinc (π t x) ^ 2`.
* `SandpileBall.indicator_le_sinc_sq`: `1_{|x| ≤ 1/(2t)} ≤ (π ^ 2 / 4) sinc (π t x) ^ 2`.
* `SandpileBall.integral_sinc_sq_le_of_char_bound`:
  `E[sinc (π t X) ^ 2] ≤ 2 τ₀ / t + η`.
* `SandpileBall.prob_abs_le_of_char_bound`:
  `P(|X| ≤ 1/(2t)) ≤ (π ^ 2 / 2) (τ₀ / t + η)`, under `‖E e^{2πiτX}‖ ≤ η` for `τ₀ ≤ |τ| ≤ t`.
-/

open MeasureTheory Set Real

namespace SandpileBall

/-! ### The Fourier representation of `sinc ^ 2` -/

/-- For `t > 0` and `a ≠ 0`, `∫_0^t (1 - τ / t) cos (a τ) dτ = (1 - cos (a t)) / (t a²)`. -/
lemma integral_one_sub_div_mul_cos {t a : ℝ} (ht : 0 < t) (ha : a ≠ 0) :
    ∫ τ in (0 : ℝ)..t, (1 - τ / t) * cos (a * τ) = (1 - cos (a * t)) / (t * a ^ 2) := by
  have hderiv : ∀ τ ∈ uIcc 0 t, HasDerivAt
      (fun τ ↦ (1 - τ / t) * sin (a * τ) / a - cos (a * τ) / (t * a ^ 2))
      ((1 - τ / t) * cos (a * τ)) τ := by
    intro τ _
    have hlin : HasDerivAt (fun τ ↦ a * τ) a τ := by
      simpa using (hasDerivAt_id τ).const_mul a
    have h1 : HasDerivAt (fun τ ↦ 1 - τ / t) (-(1 / t)) τ := by
      simpa using ((hasDerivAt_id τ).div_const t).const_sub 1
    have h2 := (((h1.mul hlin.sin).div_const a).sub (hlin.cos.div_const (t * a ^ 2)))
    convert h2 using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [div_self ht.ne', sub_self, zero_mul, zero_div, mul_zero, cos_zero, sin_zero,
    zero_sub, sub_zero]
  field_simp
  ring

/-- For `t > 0`, `∫_0^t (1 - τ / t) / t dτ = 1 / 2`. -/
lemma integral_one_sub_div_div {t : ℝ} (ht : 0 < t) :
    ∫ τ in (0 : ℝ)..t, (1 - τ / t) / t = 1 / 2 := by
  have hderiv : ∀ τ ∈ uIcc 0 t, HasDerivAt (fun τ ↦ (τ - τ ^ 2 / (2 * t)) / t)
      ((1 - τ / t) / t) τ := by
    intro τ _
    have hsq : HasDerivAt (fun τ ↦ τ ^ 2) (2 * τ) τ := by simpa using hasDerivAt_pow 2 τ
    have h := (((hasDerivAt_id' τ).sub (hsq.div_const (2 * t))).div_const t)
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  field_simp
  ring

/-- The **Fourier representation of `sinc ^ 2`**: for `t > 0` and real `x`,
`sinc (π t x) ^ 2 = ∫_{-t}^{t} t⁻¹ (1 - |τ| / t) cos (2 π τ x) dτ`, where
`Real.sinc y = sin y / y`. -/
theorem sinc_sq_eq_integral (t x : ℝ) (ht : 0 < t) :
    sinc (π * t * x) ^ 2 = ∫ τ in -t..t, (1 - |τ| / t) / t * cos (2 * π * τ * x) := by
  set g : ℝ → ℝ := fun τ ↦ (1 - |τ| / t) / t * cos (2 * π * τ * x) with hg
  have hg_cont : Continuous g := by fun_prop
  have hneg : ∫ τ in -t..0, g τ = ∫ τ in (0 : ℝ)..t, g τ := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) g
    rw [neg_zero] at h
    rw [← h]
    congr 1
    ext τ
    simp only [hg, abs_neg]
    congr 1
    rw [← cos_neg]
    ring_nf
  have hpos : ∫ τ in (0 : ℝ)..t, g τ =
      (1 / t) * ∫ τ in (0 : ℝ)..t, (1 - τ / t) * cos ((2 * π * x) * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le ht.le] at hτ
    simp only [hg, abs_of_nonneg hτ.1]
    ring_nf
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hg_cont.intervalIntegrable _ _)
    (hg_cont.intervalIntegrable _ _), hneg, hpos]
  rcases eq_or_ne x 0 with rfl | hx
  · have h := integral_one_sub_div_div ht
    simp only [mul_zero, zero_mul, cos_zero, mul_one, sinc_zero, one_pow] at h ⊢
    rw [← intervalIntegral.integral_const_mul]
    have : ∫ τ in (0 : ℝ)..t, 1 / t * (1 - τ / t) = ∫ τ in (0 : ℝ)..t, (1 - τ / t) / t := by
      congr 1
      ext τ
      ring
    rw [this, h]
    norm_num
  · have hpx : π * t * x ≠ 0 := by positivity
    have h2px : 2 * π * x ≠ 0 := by positivity
    rw [integral_one_sub_div_mul_cos ht h2px, sinc_of_ne_zero hpx]
    have hcos : cos (2 * π * x * t) = 1 - 2 * sin (π * t * x) ^ 2 := by
      rw [sin_sq_eq_half_sub]
      ring_nf
    rw [hcos]
    field_simp
    ring

/-! ### The indicator majorant -/

/-- Jordan's inequality in sinc form: `2 / π ≤ sinc y` for `|y| ≤ π / 2`. -/
lemma two_div_pi_le_sinc {y : ℝ} (hy : |y| ≤ π / 2) : 2 / π ≤ sinc y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [sinc_zero, div_le_one pi_pos]
    linarith [two_le_pi]
  · rw [sinc_of_ne_zero hy0]
    have habs : sin y / y = sin |y| / |y| := by
      rcases abs_choice y with h | h <;> rw [h]
      rw [sin_neg, neg_div_neg_eq]
    rw [habs, le_div_iff₀ (abs_pos.mpr hy0)]
    exact mul_le_sin (abs_nonneg y) hy

/-- The **sinc-squared majorant** of an interval: for `t > 0`,
`1_{|x| ≤ 1/(2t)} ≤ (π ^ 2 / 4) sinc (π t x) ^ 2`. -/
theorem indicator_le_sinc_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (if |x| ≤ 1 / (2 * t) then (1 : ℝ) else 0) ≤ π ^ 2 / 4 * sinc (π * t * x) ^ 2 := by
  split_ifs with hx
  · have hy : |π * t * x| ≤ π / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos ht]
      calc π * t * |x| ≤ π * t * (1 / (2 * t)) := by gcongr
        _ = π / 2 := by field_simp
    have h := two_div_pi_le_sinc hy
    have h0 : 0 ≤ 2 / π := by positivity
    calc (1 : ℝ) = π ^ 2 / 4 * (2 / π) ^ 2 := by field_simp; ring
      _ ≤ π ^ 2 / 4 * sinc (π * t * x) ^ 2 := by gcongr
  · positivity

/-! ### Small-interval probabilities -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- `ω ↦ sinc (π t X ω) ^ 2` is integrable, being measurable and bounded by `1`. -/
lemma integrable_sinc_sq_comp [IsFiniteMeasure μ] (hX : Measurable X) (t : ℝ) :
    Integrable (fun ω ↦ sinc (π * t * X ω) ^ 2) μ := by
  refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, sq_le_one_iff_abs_le_one, abs_abs]
  exact abs_sinc_le_one _

/-- `P(|X| ≤ 1/(2t)) ≤ (π ^ 2 / 4) E[sinc (π t X) ^ 2]` for `t > 0`. -/
theorem measureReal_abs_le_le_integral_sinc_sq [IsFiniteMeasure μ] (hX : Measurable X) {t : ℝ}
    (ht : 0 < t) :
    μ.real {ω | |X ω| ≤ 1 / (2 * t)} ≤ π ^ 2 / 4 * ∫ ω, sinc (π * t * X ω) ^ 2 ∂μ := by
  have hs : MeasurableSet {ω | |X ω| ≤ 1 / (2 * t)} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [← integral_indicator_one hs, ← integral_const_mul]
  refine integral_mono ((integrable_const 1).indicator hs)
    ((integrable_sinc_sq_comp hX t).const_mul _) fun ω ↦ ?_
  have h := indicator_le_sinc_sq ht (X ω)
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply]
  exact h

/-- Fubini applied to `sinc_sq_eq_integral`:
`E[sinc (π t X) ^ 2] = ∫_{-t}^{t} t⁻¹ (1 - |τ| / t) E[cos (2 π τ X)] dτ`. -/
theorem integral_sinc_sq_eq [IsFiniteMeasure μ] (hX : Measurable X) {t : ℝ} (ht : 0 < t) :
    ∫ ω, sinc (π * t * X ω) ^ 2 ∂μ =
      ∫ τ in -t..t, (1 - |τ| / t) / t * ∫ ω, cos (2 * π * τ * X ω) ∂μ := by
  have hle : -t ≤ t := by linarith
  simp_rw [sinc_sq_eq_integral t _ ht, intervalIntegral.integral_of_le hle]
  rw [integral_integral_swap]
  · congr 1
    ext τ
    exact integral_const_mul _ _
  · have hw : Integrable (fun τ : ℝ ↦ |(1 - |τ| / t) / t|) (volume.restrict (Ioc (-t) t)) :=
      (by fun_prop : Continuous fun τ : ℝ ↦ |(1 - |τ| / t) / t|).integrableOn_Ioc
    refine (hw.comp_snd μ).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · exact (by fun_prop : Measurable (Function.uncurry fun (ω : Ω) (τ : ℝ) ↦
        (1 - |τ| / t) / t * cos (2 * π * τ * X ω))).aestronglyMeasurable
    · simp only [Function.uncurry_def, Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

/-- The average of `cos (2 π τ X)` is the real part of the characteristic function. -/
lemma integral_cos_eq_re [IsFiniteMeasure μ] (hX : Measurable X) (τ : ℝ) :
    ∫ ω, cos (2 * π * τ * X ω) ∂μ =
      (∫ ω, Complex.exp (2 * π * Complex.I * τ * X ω) ∂μ).re := by
  have hint : Integrable (fun ω ↦ Complex.exp (2 * π * Complex.I * τ * X ω)) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ ?_)
    have : (2 * π * Complex.I * τ * X ω : ℂ) = ((2 * π * τ * X ω : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have h := integral_re hint
  simp only [RCLike.re_to_complex] at h
  rw [← h]
  congr 1
  ext ω
  have : (2 * π * Complex.I * τ * X ω : ℂ) = ((2 * π * τ * X ω : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- If `‖E e^{2πiτX}‖ ≤ η` on the band `τ₀ ≤ |τ| ≤ t`, then `E[sinc (π t X) ^ 2] ≤ 2 τ₀ / t + η`.
The frequencies `|τ| < τ₀` are bounded trivially. -/
theorem integral_sinc_sq_le_of_char_bound [IsProbabilityMeasure μ] (hX : Measurable X)
    {t τ₀ η : ℝ} (ht : 0 < t) (hτ₀ : 0 ≤ τ₀) (hη : 0 ≤ η)
    (hchar : ∀ τ : ℝ, τ₀ ≤ |τ| → |τ| ≤ t →
      ‖∫ ω, Complex.exp (2 * π * Complex.I * τ * X ω) ∂μ‖ ≤ η) :
    ∫ ω, sinc (π * t * X ω) ^ 2 ∂μ ≤ 2 * τ₀ / t + η := by
  have hle : -t ≤ t := by linarith
  have hw_cont : Continuous fun τ : ℝ ↦ (1 - |τ| / t) / t := by fun_prop
  have hw_int : ∫ τ in Ioc (-t) t, (1 - |τ| / t) / t = 1 := by
    have h := sinc_sq_eq_integral t 0 ht
    simp only [mul_zero, sinc_zero, one_pow, cos_zero, mul_one] at h
    rw [← intervalIntegral.integral_of_le hle, ← h]
  set s : Set ℝ := Ioo (-τ₀) τ₀ with hs
  rw [integral_sinc_sq_eq hX ht, intervalIntegral.integral_of_le hle]
  have hbound : ∀ᵐ τ ∂(volume.restrict (Ioc (-t) t)),
      ‖(1 - |τ| / t) / t * ∫ ω, cos (2 * π * τ * X ω) ∂μ‖ ≤
        1 / t * s.indicator 1 τ + η * ((1 - |τ| / t) / t) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
    have hτt : |τ| ≤ t := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hw0 : 0 ≤ (1 - |τ| / t) / t := by
      have : |τ| / t ≤ 1 := (div_le_one ht).mpr hτt
      have : 0 ≤ 1 - |τ| / t := by linarith
      positivity
    have hw1 : (1 - |τ| / t) / t ≤ 1 / t := by
      gcongr
      have : 0 ≤ |τ| / t := by positivity
      linarith
    have hc1 : |∫ ω, cos (2 * π * τ * X ω) ∂μ| ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := μ)
        (f := fun ω ↦ cos (2 * π * τ * X ω)) (C := 1) (ae_of_all _ fun ω ↦ abs_cos_le_one _)
      simpa using h
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    by_cases hτs : τ ∈ s
    · rw [indicator_of_mem hτs, Pi.one_apply, mul_one]
      have : 0 ≤ η * ((1 - |τ| / t) / t) := by positivity
      calc (1 - |τ| / t) / t * |∫ ω, cos (2 * π * τ * X ω) ∂μ|
          ≤ (1 - |τ| / t) / t * 1 := by gcongr
        _ ≤ 1 / t + η * ((1 - |τ| / t) / t) := by linarith
    · rw [indicator_of_notMem hτs, mul_zero, zero_add, mul_comm η]
      have hτ₀τ : τ₀ ≤ |τ| := by
        by_contra hlt
        push Not at hlt
        exact hτs (abs_lt.mp hlt)
      gcongr
      rw [integral_cos_eq_re hX]
      exact (Complex.abs_re_le_norm _).trans (hchar τ hτ₀τ hτt)
  have hi1 : Integrable (fun τ ↦ 1 / t * s.indicator 1 τ) (volume.restrict (Ioc (-t) t)) :=
    ((integrable_const 1).indicator measurableSet_Ioo).const_mul _
  have hi2 : Integrable (fun τ ↦ η * ((1 - |τ| / t) / t)) (volume.restrict (Ioc (-t) t)) :=
    (hw_cont.integrableOn_Ioc).const_mul _
  refine (le_abs_self _).trans ((norm_integral_le_of_norm_le
    (g := fun τ ↦ 1 / t * s.indicator 1 τ + η * ((1 - |τ| / t) / t)) (hi1.add hi2) hbound).trans ?_)
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_indicator_one measurableSet_Ioo, hw_int, measureReal_restrict_apply measurableSet_Ioo]
  have hvol : volume.real (s ∩ Ioc (-t) t) ≤ 2 * τ₀ := by
    calc volume.real (s ∩ Ioc (-t) t) ≤ volume.real s :=
          measureReal_mono inter_subset_left (by simp [hs])
      _ = 2 * τ₀ := by
          rw [hs, Real.volume_real_Ioo_of_le (by linarith)]
          ring
  calc 1 / t * volume.real (s ∩ Ioc (-t) t) + η * 1 ≤ 1 / t * (2 * τ₀) + η * 1 := by gcongr
    _ = 2 * τ₀ / t + η := by ring

/-- **Small-interval bound from the characteristic function.** Let `X` be a real random variable
on a probability space and `0 < t`, `0 ≤ τ₀`, `0 ≤ η`. If `‖E e^{2πiτX}‖ ≤ η` for all frequencies
`τ₀ ≤ |τ| ≤ t`, then `P(|X| ≤ 1/(2t)) ≤ (π ^ 2 / 2) (τ₀ / t + η)`.

The proof gives the slightly sharper `(π ^ 2 / 4) (2 τ₀ / t + η)`, see
`measureReal_abs_le_le_integral_sinc_sq` and `integral_sinc_sq_le_of_char_bound`. -/
theorem prob_abs_le_of_char_bound [IsProbabilityMeasure μ] (hX : Measurable X)
    {t τ₀ η : ℝ} (ht : 0 < t) (hτ₀ : 0 ≤ τ₀) (hη : 0 ≤ η)
    (hchar : ∀ τ : ℝ, τ₀ ≤ |τ| → |τ| ≤ t →
      ‖∫ ω, Complex.exp (2 * π * Complex.I * τ * X ω) ∂μ‖ ≤ η) :
    μ.real {ω | |X ω| ≤ 1 / (2 * t)} ≤ π ^ 2 / 2 * (τ₀ / t + η) := by
  have h : 0 ≤ π ^ 2 / 4 * η := by positivity
  calc μ.real {ω | |X ω| ≤ 1 / (2 * t)} ≤ π ^ 2 / 4 * ∫ ω, sinc (π * t * X ω) ^ 2 ∂μ :=
        measureReal_abs_le_le_integral_sinc_sq hX ht
    _ ≤ π ^ 2 / 4 * (2 * τ₀ / t + η) := by
        gcongr
        exact integral_sinc_sq_le_of_char_bound hX ht hτ₀ hη hchar
    _ = π ^ 2 / 2 * (τ₀ / t + η) - π ^ 2 / 4 * η := by ring
    _ ≤ π ^ 2 / 2 * (τ₀ / t + η) := by linarith

/-- `prob_abs_le_of_char_bound` for the `ℝ≥0∞`-valued measure. -/
theorem measure_abs_le_of_char_bound [IsProbabilityMeasure μ] (hX : Measurable X)
    {t τ₀ η : ℝ} (ht : 0 < t) (hτ₀ : 0 ≤ τ₀) (hη : 0 ≤ η)
    (hchar : ∀ τ : ℝ, τ₀ ≤ |τ| → |τ| ≤ t →
      ‖∫ ω, Complex.exp (2 * π * Complex.I * τ * X ω) ∂μ‖ ≤ η) :
    μ {ω | |X ω| ≤ 1 / (2 * t)} ≤ ENNReal.ofReal (π ^ 2 / 2 * (τ₀ / t + η)) := by
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (prob_abs_le_of_char_bound hX ht hτ₀ hη hchar)

end SandpileBall
