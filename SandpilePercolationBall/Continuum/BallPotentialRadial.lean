import SandpilePercolationBall.Continuum.LaplacianCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The weak Laplacian of a radial `C¹` function with a kink

Let `E` be a real inner product space of dimension `n`, with an additive Haar measure `μ`.

* `integral_mul_laplacian_eq_neg_integral_mul_fderiv_self`: if `Ψ` is differentiable with
  `∇Ψ(y) = k(y) y` for a continuous `k`, then `∫ Ψ Δφ = -∫ k(y) Dφ(y)[y] dy` for every `φ` of
  class `C²` with compact support.
* `hasDerivAt_integral_comp_smul_mul`: the radial derivative `Dφ(y)[y]` is the derivative at
  `t = 1` of the dilation `t ↦ φ(t y)`, also after integration against a continuous weight.
* `integral_mul_laplacian_of_hasFDerivAt_div_max_pow`: if `∇Ψ(y) = κ y / max(b, |y|)^n` with
  `b > 0`, then `∫ Ψ Δφ = (n κ / b^n) ∫_{B_b} φ`, i.e. `Δ Ψ = (n κ / b^n) 1_{B_b}` weakly.

The last function `Ψ` is only `C¹` across the sphere `|y| = b`, so the second integration by
parts cannot be carried out classically. Instead, by the substitution `z = t y`,
`∫ φ(t y) κ / max(b, |y|)^n dy = ∫ φ(z) κ / max(t b, |z|)^n dz` for `t > 0`. The right-hand side is
Lipschitz in `t`, and differentiable at `t = 1` for every `z` off the null sphere `|z| = b`, with
derivative `-(n κ / b^n) φ(z) 1_{|z| < b}`; differentiation under the integral sign concludes.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Integration by parts against a radial `C¹` function -/

/-- **Integration by parts against a radial `C¹` function.** If `∇Ψ(y) = k(y) y` with `k`
continuous, then `∫ Ψ Δφ = -∫ k(y) Dφ(y)[y] dy` for every `φ` of class `C²` with compact
support. -/
theorem integral_mul_laplacian_eq_neg_integral_mul_fderiv_self {Ψ k : E → ℝ}
    (hΨ : ∀ y, HasFDerivAt Ψ (k y • innerSL ℝ y) y) (hk : Continuous k) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ y, Ψ y * Δ φ y ∂μ = -∫ y, k y * fderiv ℝ φ y y ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun y => (hΨ y).continuousAt
  have hΨ' : ∀ y v, fderiv ℝ Ψ y v = k y * ⟪y, v⟫ := fun y v => by
    rw [(hΨ y).fderiv]
    simp
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  -- the directional derivatives `fᵢ = ∂ᵢφ`
  set f : Fin (Module.finrank ℝ E) → E → ℝ := fun i y => fderiv ℝ φ y (b i)
  have hf : ∀ i, ContDiff ℝ 1 (f i) := fun i => hφ1.clm_apply contDiff_const
  have hfc : ∀ i, HasCompactSupport (f i) := fun i => hφc.fderiv_apply ℝ (b i)
  have hf' : ∀ i y, fderiv ℝ (f i) y (b i) = fderiv ℝ (fderiv ℝ φ) y (b i) (b i) := fun i y =>
    fderiv_fderiv_apply_eq ((hφ1.differentiable one_ne_zero) y) (b i) (b i)
  have hf'c : ∀ i, Continuous fun y => fderiv ℝ (f i) y (b i) := fun i =>
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hf'cs : ∀ i, HasCompactSupport fun y => fderiv ℝ (f i) y (b i) := fun i =>
    (hfc i).fderiv_apply ℝ (b i)
  have int1 : ∀ i, Integrable (fun y => fderiv ℝ Ψ y (b i) * f i y) μ := by
    intro i
    simp_rw [hΨ']
    exact ((hk.mul (continuous_id.inner continuous_const)).mul
      (hf i).continuous).integrable_of_hasCompactSupport (hfc i).mul_left
  have int2 : ∀ i, Integrable (fun y => Ψ y * fderiv ℝ (f i) y (b i)) μ := fun i =>
    (hΨc.mul (hf'c i)).integrable_of_hasCompactSupport (hf'cs i).mul_left
  have hIBP : ∀ i, ∫ y, Ψ y * fderiv ℝ (f i) y (b i) ∂μ =
      -∫ y, fderiv ℝ Ψ y (b i) * f i y ∂μ := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int1 i) (int2 i)
      ((hΨc.mul (hf i).continuous).integrable_of_hasCompactSupport (hfc i).mul_left)
      (fun y _ => (hΨ y).differentiableAt) (fun y _ => ((hf i).differentiable one_ne_zero) y)
  -- `k(y) Dφ(y)[y] = ∑ᵢ ∂ᵢΨ(y) ∂ᵢφ(y)`
  have hsum : ∀ y, k y * fderiv ℝ φ y y = ∑ i, fderiv ℝ Ψ y (b i) * f i y := by
    intro y
    have hy := congrArg (fderiv ℝ φ y) (b.sum_repr' y)
    rw [map_sum] at hy
    simp only [map_smul, smul_eq_mul] at hy
    simp only [hΨ', f]
    rw [← hy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
    ring
  have hΔ : ∀ y, Ψ y * Δ φ y = ∑ i, Ψ y * fderiv ℝ (f i) y (b i) := by
    intro y
    rw [laplacian_eq_sum_fderiv_fderiv b, Finset.mul_sum]
    simp_rw [hf']
  calc ∫ y, Ψ y * Δ φ y ∂μ = ∑ i, ∫ y, Ψ y * fderiv ℝ (f i) y (b i) ∂μ := by
        simp_rw [hΔ]
        exact integral_finsetSum _ fun i _ => int2 i
    _ = ∑ i, -∫ y, fderiv ℝ Ψ y (b i) * f i y ∂μ := Finset.sum_congr rfl fun i _ => hIBP i
    _ = -∫ y, k y * fderiv ℝ φ y y ∂μ := by
        rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun i _ => int1 i]
        simp_rw [hsum]

/-! ### Dilations -/

/-- **Radial derivatives as derivatives of dilations.** For `φ` of class `C¹` with compact
support and a continuous weight `k`, the function `t ↦ ∫ φ(t y) k(y) dy` has derivative
`∫ Dφ(y)[y] k(y) dy` at `t = 1`. -/
theorem hasDerivAt_integral_comp_smul_mul {φ k : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hk : Continuous k) :
    HasDerivAt (fun t : ℝ => ∫ y, φ (t • y) * k y ∂μ) (∫ y, fderiv ℝ φ y y * k y ∂μ) 1 := by
  obtain ⟨R, hR₀, hR⟩ := hφc.isCompact.isBounded.subset_closedBall_lt 0 (0 : E)
  have hDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hDφ.bounded_above_of_compact_support (hφc.fderiv ℝ)
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) (2 * R)).exists_bound_of_continuousOn
    hk.continuousOn
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self (by positivity)))
  have hderiv : ∀ t y, HasDerivAt (fun t : ℝ => φ (t • y) * k y)
      (fderiv ℝ φ (t • y) y * k y) t := by
    intro t y
    have h1 : HasDerivAt (fun t : ℝ => t • y) y t := by
      simpa using (hasDerivAt_id t).smul_const y
    exact (((hφ.differentiable one_ne_zero) (t • y)).hasFDerivAt.comp_hasDerivAt t h1).mul_const
      (k y)
  have hbound : ∀ y, ∀ t ∈ ball (1 : ℝ) (1 / 2), ‖fderiv ℝ φ (t • y) y * k y‖ ≤
      (closedBall (0 : E) (2 * R)).indicator (fun _ => C * (2 * R) * K) y := by
    intro y t ht
    rw [Real.ball_eq_Ioo] at ht
    have ht₀ : 1 / 2 < t := by linarith [ht.1]
    by_cases hy : y ∈ closedBall (0 : E) (2 * R)
    · rw [indicator_of_mem hy, norm_mul]
      have hy' : ‖y‖ ≤ 2 * R := mem_closedBall_zero_iff.1 hy
      calc ‖fderiv ℝ φ (t • y) y‖ * ‖k y‖ ≤ (C * ‖y‖) * K := by
            gcongr
            · exact ((fderiv ℝ φ (t • y)).le_opNorm y).trans
                (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _))
            · exact hK y hy
        _ ≤ C * (2 * R) * K := by gcongr
    · rw [indicator_of_notMem hy]
      have hy' : 2 * R < ‖y‖ := by simpa using hy
      have hty : t • y ∉ tsupport φ := fun h => by
        have h' := mem_closedBall_zero_iff.1 (hR h)
        rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h'
        have : 1 / 2 * ‖y‖ < t * ‖y‖ := mul_lt_mul_of_pos_right ht₀ (by linarith)
        linarith
      simp [fderiv_of_notMem_tsupport ℝ hty]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (1 : ℝ))
    (F := fun t y => φ (t • y) * k y) (F' := fun t y => fderiv ℝ φ (t • y) y * k y)
    (bound := (closedBall (0 : E) (2 * R)).indicator fun _ => C * (2 * R) * K)
    (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))
    (Eventually.of_forall fun t =>
      ((hφ.continuous.comp (continuous_const_smul t)).mul hk).aestronglyMeasurable)
    (by
      simp only [one_smul]
      exact (hφ.continuous.mul hk).integrable_of_hasCompactSupport hφc.mul_right)
    (((hDφ.comp (continuous_const_smul (1 : ℝ))).clm_apply continuous_id).mul
      hk).aestronglyMeasurable
    (Eventually.of_forall hbound)
    ((integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall)
    (Eventually.of_forall fun y t _ => hderiv t y)
  simpa only [one_smul] using hmain.2

/-- Dilation of an integral: `∫ f(t y) g(y) dy = t^{-n} ∫ f(z) g(z / t) dz` for `t > 0`. -/
theorem integral_comp_smul_mul_eq {f g : E → ℝ} {t : ℝ} (ht : 0 < t) :
    ∫ y, f (t • y) * g y ∂μ =
      (t ^ Module.finrank ℝ E)⁻¹ * ∫ z, f z * g (t⁻¹ • z) ∂μ := by
  have h := Measure.integral_comp_smul μ (fun z => f z * g (t⁻¹ • z)) t
  simp only [inv_smul_smul₀ ht.ne'] at h
  rw [h, abs_of_pos (inv_pos.2 (pow_pos ht _)), smul_eq_mul]

/-! ### The weight `κ / max(t b, |z|)^n` -/

/-- A Lipschitz bound for `u ↦ u^{-n}` on `[m, ∞)`. -/
theorem abs_inv_pow_sub_inv_pow_le {m u v : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v)
    (n : ℕ) : |(u ^ n)⁻¹ - (v ^ n)⁻¹| ≤ n * m⁻¹ ^ (n + 1) * |u - v| := by
  have hu₀ : 0 < u := hm.trans_le hu
  have hv₀ : 0 < v := hm.trans_le hv
  have h₁ : |u⁻¹ - v⁻¹| ≤ m⁻¹ ^ 2 * |u - v| := by
    have hmuv : m * m ≤ u * v := mul_le_mul hu hv hm.le hu₀.le
    rw [inv_sub_inv hu₀.ne' hv₀.ne', abs_div, abs_of_pos (mul_pos hu₀ hv₀), abs_sub_comm,
      div_eq_inv_mul, sq, ← mul_inv]
    gcongr
  have h₂ : max |u⁻¹| |v⁻¹| ≤ m⁻¹ := by
    rw [abs_of_pos (inv_pos.2 hu₀), abs_of_pos (inv_pos.2 hv₀)]
    exact max_le (inv_anti₀ hm hu) (inv_anti₀ hm hv)
  rcases n with _ | n
  · simp
  · rw [← inv_pow, ← inv_pow]
    refine (abs_pow_sub_pow_le _ _ _).trans ?_
    rw [Nat.add_sub_cancel]
    calc |u⁻¹ - v⁻¹| * ((n + 1 : ℕ) : ℝ) * max |u⁻¹| |v⁻¹| ^ n
        ≤ (m⁻¹ ^ 2 * |u - v|) * ((n + 1 : ℕ) : ℝ) * m⁻¹ ^ n := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * m⁻¹ ^ (n + 1 + 1) * |u - v| := by ring

/-- The weight `t ↦ κ / max(t b, r)^n` is Lipschitz on `(1/2, 3/2)`, with constant
`|κ| n (2 / b)^{n+1} b`. -/
theorem abs_div_max_pow_sub_div_max_pow_le {b : ℝ} (hb : 0 < b) (κ r : ℝ) (n : ℕ)
    {t s : ℝ} (ht : t ∈ ball (1 : ℝ) (1 / 2)) (hs : s ∈ ball (1 : ℝ) (1 / 2)) :
    |κ / max (t * b) r ^ n - κ / max (s * b) r ^ n| ≤
      |κ| * (n * (b / 2)⁻¹ ^ (n + 1) * b) * |t - s| := by
  rw [Real.ball_eq_Ioo] at ht hs
  have hb2 : 0 < b / 2 := by positivity
  have hu : b / 2 ≤ max (t * b) r := le_max_of_le_left (by
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ t by linarith [ht.1]) hb.le
    linarith)
  have hv : b / 2 ≤ max (s * b) r := le_max_of_le_left (by
    have := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ s by linarith [hs.1]) hb.le
    linarith)
  have hmax : |max (t * b) r - max (s * b) r| ≤ b * |t - s| := by
    refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [← sub_mul, abs_mul, abs_of_pos hb, mul_comm]
  simp_rw [div_eq_mul_inv κ]
  rw [← mul_sub, abs_mul, mul_assoc]
  gcongr
  refine (abs_inv_pow_sub_inv_pow_le hb2 hu hv n).trans ?_
  rw [mul_assoc (n * (b / 2)⁻¹ ^ (n + 1) : ℝ)]
  gcongr

variable [Nontrivial E]

/-- **Derivative of the dilated weight.** For `φ` continuous with compact support, `b > 0` and
any `κ`, the derivative at `t = 1` of `t ↦ ∫ φ(z) κ / max(t b, |z|)^n dz` is
`-(n κ / b^n) ∫_{B_b} φ`. -/
theorem hasDerivAt_integral_mul_div_max_pow {φ : E → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {b : ℝ} (hb : 0 < b) (κ : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ∫ z, φ z * (κ / max (t * b) ‖z‖ ^ n) ∂μ)
      (-(n * κ / b ^ n) * ∫ z in ball (0 : E) b, φ z ∂μ) 1 := by
  set L : ℝ := |κ| * (n * (b / 2)⁻¹ ^ (n + 1) * b)
  set F' : E → ℝ := (ball (0 : E) b).indicator fun z => -(n * κ / b ^ n) * φ z
  have hmeas : ∀ t : ℝ, AEStronglyMeasurable (fun z => φ z * (κ / max (t * b) ‖z‖ ^ n)) μ :=
    fun t => (hφ.measurable.mul (measurable_const.div
      ((measurable_const.max measurable_norm).pow_const n))).aestronglyMeasurable
  have hcont1 : Continuous fun z : E => φ z * (κ / max (1 * b) ‖z‖ ^ n) :=
    hφ.mul (continuous_const.div ((continuous_const.max continuous_norm).pow n) fun z =>
      pow_ne_zero _ (lt_max_of_lt_left (by linarith)).ne')
  -- pointwise derivative off the sphere `|z| = b`
  have hdiff : ∀ z : E, ‖z‖ ≠ b →
      HasDerivAt (fun t : ℝ => φ z * (κ / max (t * b) ‖z‖ ^ n)) (F' z) 1 := by
    intro z hz
    rcases hz.lt_or_gt with hz | hz
    · have hF' : F' z = φ z * (κ / b ^ n * -(n : ℝ)) := by
        simp only [F', indicator_of_mem (mem_ball_zero_iff.2 hz)]
        ring
      rw [hF']
      have h1 : HasDerivAt (fun t : ℝ => φ z * (κ / b ^ n * (t ^ n)⁻¹))
          (φ z * (κ / b ^ n * -(n : ℝ))) 1 := by
        have := (((hasDerivAt_pow n (1 : ℝ)).inv (by simp)).const_mul (κ / b ^ n)).const_mul
          (φ z)
        simpa using this
      refine h1.congr_of_eventuallyEq ?_
      have hopen : IsOpen {t : ℝ | ‖z‖ < t * b} :=
        isOpen_lt continuous_const (continuous_id.mul continuous_const)
      filter_upwards [hopen.mem_nhds (show ‖z‖ < 1 * b by linarith),
        lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht ht₀
      have ht' : ‖z‖ < t * b := ht
      rw [max_eq_left ht'.le, mul_pow, div_mul_eq_div_div]
      ring
    · have hF' : F' z = 0 := indicator_of_notMem (by simpa using hz.le) _
      rw [hF']
      refine (hasDerivAt_const (1 : ℝ) (φ z * (κ / ‖z‖ ^ n))).congr_of_eventuallyEq ?_
      have hopen : IsOpen {t : ℝ | t * b < ‖z‖} :=
        isOpen_lt (continuous_id.mul continuous_const) continuous_const
      filter_upwards [hopen.mem_nhds (show 1 * b < ‖z‖ by linarith)] with t ht
      have ht' : t * b < ‖z‖ := ht
      rw [max_eq_right ht'.le]
  have hsphere : ∀ᵐ z ∂μ, z ∉ sphere (0 : E) b :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere μ 0 b)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (x₀ := (1 : ℝ))
    (F := fun t z => φ z * (κ / max (t * b) ‖z‖ ^ n)) (F' := F')
    (bound := fun z => ‖φ z‖ * L)
    (ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2)) (Eventually.of_forall hmeas)
    (hcont1.integrable_of_hasCompactSupport hφc.mul_right)
    ((hφ.const_mul _).aestronglyMeasurable.indicator measurableSet_ball)
    (Eventually.of_forall fun z => LipschitzOnWith.of_dist_le_mul fun t ht s hs => by
      rw [Real.coe_nnabs, abs_of_nonneg (by positivity), Real.dist_eq, Real.dist_eq, ← mul_sub,
        abs_mul, ← Real.norm_eq_abs (φ z), mul_assoc]
      gcongr
      exact abs_div_max_pow_sub_div_max_pow_le hb κ ‖z‖ n ht hs)
    ((hφ.norm.mul continuous_const).integrable_of_hasCompactSupport hφc.norm.mul_right)
    (hsphere.mono fun z hz => hdiff z (by simpa using hz))
  convert hmain.2 using 1
  rw [integral_indicator measurableSet_ball, integral_const_mul]

/-- **The weak Laplacian of a radial `C¹` function with a kink.** Let `b > 0` and `κ` be real
numbers, and let `Ψ` be differentiable with `∇Ψ(y) = κ y / max(b, |y|)^n`, where `n` is the
dimension. Then `∫ Ψ Δφ = (n κ / b^n) ∫_{B_b} φ` for every `φ` of class `C²` with compact
support: `Δ Ψ = (n κ / b^n) 1_{B_b}` in the sense of distributions. -/
theorem integral_mul_laplacian_of_hasFDerivAt_div_max_pow {Ψ : E → ℝ} {b : ℝ} (hb : 0 < b)
    (κ : ℝ) (hΨ : ∀ y, HasFDerivAt Ψ ((κ / max b ‖y‖ ^ Module.finrank ℝ E) • innerSL ℝ y) y)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ y, Ψ y * Δ φ y ∂μ =
      Module.finrank ℝ E * κ / b ^ Module.finrank ℝ E * ∫ y in ball (0 : E) b, φ y ∂μ := by
  set n := Module.finrank ℝ E
  set k : E → ℝ := fun y => κ / max b ‖y‖ ^ n
  have hk : Continuous k := continuous_const.div ((continuous_const.max continuous_norm).pow n)
    fun y => pow_ne_zero _ (lt_max_of_lt_left hb).ne'
  rw [integral_mul_laplacian_eq_neg_integral_mul_fderiv_self (μ := μ) hΨ hk hφ hφc]
  -- the dilation `F(t) = ∫ φ(t y) k(y) dy` and its two expressions
  have hF := hasDerivAt_integral_comp_smul_mul (μ := μ) (hφ.of_le (by norm_num)) hφc hk
  have hG := hasDerivAt_integral_mul_div_max_pow (μ := μ) hφ.continuous hφc hb κ n
  have hFG : (fun t : ℝ => ∫ y, φ (t • y) * k y ∂μ) =ᶠ[𝓝 1]
      fun t : ℝ => ∫ z, φ z * (κ / max (t * b) ‖z‖ ^ n) ∂μ := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [integral_comp_smul_mul_eq ht, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [k, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have hmax : max (t * b) ‖z‖ = t * max b (t⁻¹ * ‖z‖) := by
      rw [mul_max_of_nonneg _ _ ht.le, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hmax, mul_pow]
    have : 0 < max b (t⁻¹ * ‖z‖) := lt_max_of_lt_left hb
    field_simp
    simp only [n]
    ring
  have huniq := (hF.congr_of_eventuallyEq hFG.symm).unique hG
  have hcomm : ∫ y, k y * fderiv ℝ φ y y ∂μ = ∫ y, fderiv ℝ φ y y * k y ∂μ := by
    simp_rw [mul_comm (k _)]
  rw [hcomm, huniq]
  ring

end SandpileBall
