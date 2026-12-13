import SandpilePercolationBall.Continuum.Mollifier
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The mean value property for radial weights

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and let
`h` be of class `C²` on a neighbourhood of `closedBall x r`. For a continuous radial weight
`η(y) = q(‖y‖²)` vanishing outside `closedBall 0 r`:

* if `Δ h = 0` near `closedBall x r`, then `∫ h(x + y) η(y) dy = h(x) ∫ η`
  (`integral_add_mul_radial_eq`, and `integral_add_mul_eq_of_laplacian_eq_zero` for weights given
  as `η(y) = η₀(‖y‖)`);
* if `Δ h ≥ 0` near `closedBall x r` and `η ≥ 0`, then `h(x) ∫ η ≤ ∫ h(x + y) η(y) dy`
  (`mul_integral_le_integral_add_mul_radial`).

## Proof

Set `F(t) = ∫ h(x + t y) η(y) dy`. Then `F'(t) = ∫ Dh(x + t y)[y] η(y) dy`. The vector field
`y η(y)` is the gradient of the compactly supported radial function
`Ψ(y) = ½ ∫_{r²}^{‖y‖²} q` (`radialPotential`), so an integration by parts in each direction of an
orthonormal basis gives `F'(t) = -t ∫ Δh(x + t y) Ψ(y) dy` (`integral_fderiv_mul_radial_eq`).
Since `Ψ ≤ 0` when `q ≥ 0`, the mean value theorem on `[0, 1]` yields both statements. A smooth
cutoff reduces to the case where `h` is globally `C²` with compact support.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace SandpileBall

section RadialPotential

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial potential `Ψ(y) = ½ ∫_R^{‖y‖²} q(s) ds`, whose gradient is `q(‖y‖²) y`. -/
noncomputable def radialPotential (q : ℝ → ℝ) (R : ℝ) (y : E) : ℝ :=
  (1 / 2) * ∫ s in R..‖y‖ ^ 2, q s

theorem radialPotential_eq_zero {q : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) {y : E} (hy : r ≤ ‖y‖) :
    radialPotential q (r ^ 2) y = 0 := by
  rw [radialPotential, intervalIntegral.integral_of_le (pow_le_pow_left₀ hr hy 2),
    setIntegral_eq_zero_of_forall_eq_zero fun s hs => hqr s hs.1, mul_zero]

theorem radialPotential_nonpos {q : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hq0 : ∀ s, 0 ≤ q s)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) (y : E) : radialPotential q (r ^ 2) y ≤ 0 := by
  rcases le_or_gt r ‖y‖ with hy | hy
  · rw [radialPotential_eq_zero hr hqr hy]
  · rw [radialPotential, intervalIntegral.integral_symm]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.2
      (intervalIntegral.integral_nonneg (pow_le_pow_left₀ (norm_nonneg y) hy.le 2)
        fun s _ => hq0 s))

variable [InnerProductSpace ℝ E]

theorem hasFDerivAt_radialPotential {q : ℝ → ℝ} (hq : Continuous q) (R : ℝ) (y : E) :
    HasFDerivAt (radialPotential q R) (q (‖y‖ ^ 2) • innerSL ℝ y) y := by
  have h1 : HasDerivAt (fun u => (1 / 2 : ℝ) * ∫ s in R..u, q s) ((1 / 2) * q (‖y‖ ^ 2))
      (‖y‖ ^ 2) :=
    ((hq.integral_hasStrictDerivAt R (‖y‖ ^ 2)).hasDerivAt).const_mul _
  refine (h1.comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, Nat.cast_ofNat,
    innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul]
  ring

theorem fderiv_radialPotential_apply {q : ℝ → ℝ} (hq : Continuous q) (R : ℝ) (y v : E) :
    fderiv ℝ (radialPotential q R) y v = q (‖y‖ ^ 2) * ⟪y, v⟫ := by
  rw [(hasFDerivAt_radialPotential hq R y).fderiv]
  simp

theorem continuous_radialPotential {q : ℝ → ℝ} (hq : Continuous q) (R : ℝ) :
    Continuous (radialPotential q R : E → ℝ) :=
  continuous_iff_continuousAt.2 fun y => (hasFDerivAt_radialPotential hq R y).continuousAt

variable [FiniteDimensional ℝ E]

theorem hasCompactSupport_radialPotential {q : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) : HasCompactSupport (radialPotential q (r ^ 2) : E → ℝ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun y hy =>
    radialPotential_eq_zero hr hqr (by simp at hy; exact hy.le)

theorem hasCompactSupport_comp_norm_sq {q : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) : HasCompactSupport fun y : E => q (‖y‖ ^ 2) :=
  HasCompactSupport.intro (isCompact_closedBall 0 r) fun y hy =>
    hqr _ (pow_lt_pow_left₀ (by simpa using hy) hr two_ne_zero)

end RadialPotential

section MeanValue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The integration by parts identity behind the mean value property:
`∫ Dg(x + t y)[y] q(‖y‖²) dy = -t ∫ Δg(x + t y) Ψ(y) dy`, where `∇Ψ(y) = q(‖y‖²) y`. -/
theorem integral_fderiv_mul_radial_eq {g : E → ℝ} (hg : ContDiff ℝ 2 g) {q : ℝ → ℝ}
    (hq : Continuous q) {r : ℝ} (hr : 0 ≤ r) (hqr : ∀ s, r ^ 2 < s → q s = 0) (x : E) (t : ℝ) :
    ∫ y, fderiv ℝ g (x + t • y) y * q (‖y‖ ^ 2) ∂μ =
      -t * ∫ y, Δ g (x + t • y) * radialPotential q (r ^ 2) y ∂μ := by
  set Ψ : E → ℝ := radialPotential q (r ^ 2)
  set b := stdOrthonormalBasis ℝ E
  have hA : ∀ y : E, HasFDerivAt (fun y => x + t • y) (t • ContinuousLinearMap.id ℝ E) y :=
    fun y => ((hasFDerivAt_id y).const_smul t).const_add x
  have hAc : Continuous fun y : E => x + t • y := by fun_prop
  have hg1 : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hD1 : Continuous (fderiv ℝ g) := hg1.continuous
  have hD2 : Continuous (fderiv ℝ (fderiv ℝ g)) := hg1.continuous_fderiv one_ne_zero
  have hdD : Differentiable ℝ (fderiv ℝ g) := hg1.differentiable one_ne_zero
  have hΨ : ∀ y, HasFDerivAt Ψ (q (‖y‖ ^ 2) • innerSL ℝ y) y :=
    hasFDerivAt_radialPotential hq _
  have hΨ' : ∀ y v, fderiv ℝ Ψ y v = q (‖y‖ ^ 2) * ⟪y, v⟫ :=
    fderiv_radialPotential_apply hq _
  have hΨc : Continuous Ψ := continuous_radialPotential hq _
  have hΨcs : HasCompactSupport Ψ := hasCompactSupport_radialPotential hr hqr
  have hηcs : HasCompactSupport fun y : E => q (‖y‖ ^ 2) := hasCompactSupport_comp_norm_sq hr hqr
  have hηc : Continuous fun y : E => q (‖y‖ ^ 2) := hq.comp (continuous_norm.pow 2)
  -- the directional derivatives `fᵢ(y) = Dg(x + t y)[bᵢ]` and their derivatives
  set f : Fin (Module.finrank ℝ E) → E → ℝ := fun i y => fderiv ℝ g (x + t • y) (b i)
  have hf : ∀ i y, HasFDerivAt (f i) (t • (fderiv ℝ (fderiv ℝ g) (x + t • y)).flip (b i)) y := by
    intro i y
    have h1 : HasFDerivAt (fun z => fderiv ℝ g z (b i))
        ((fderiv ℝ (fderiv ℝ g) (x + t • y)).flip (b i)) (x + t • y) := by
      refine ((hdD (x + t • y)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (b i) (x + t • y))).congr_fderiv ?_
      ext w
      simp
    refine (h1.comp y (hA y)).congr_fderiv ?_
    ext w
    simp
  have hf' : ∀ i y, fderiv ℝ (f i) y (b i) =
      t * fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) := fun i y => by
    rw [(hf i y).fderiv]
    simp
  have hfc : ∀ i, Continuous (f i) := fun i => (hD1.comp hAc).clm_apply continuous_const
  have hD2c : ∀ i, Continuous fun y => fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) :=
    fun i => ((hD2.comp hAc).clm_apply continuous_const).clm_apply continuous_const
  -- integrability of the terms
  have int1 : ∀ i, Integrable (fun y => f i y * fderiv ℝ Ψ y (b i)) μ := by
    intro i
    simp_rw [hΨ']
    exact Continuous.integrable_of_hasCompactSupport
      ((hfc i).mul (hηc.mul (continuous_id.inner continuous_const))) hηcs.mul_right.mul_left
  have int2 : ∀ i, Integrable (fun y => fderiv ℝ (f i) y (b i) * Ψ y) μ := by
    intro i
    simp_rw [hf']
    exact ((continuous_const.mul (hD2c i)).mul hΨc).integrable_of_hasCompactSupport hΨcs.mul_left
  have int3 : ∀ i, Integrable (fun y => f i y * Ψ y) μ := fun i =>
    ((hfc i).mul hΨc).integrable_of_hasCompactSupport hΨcs.mul_left
  have int4 : ∀ i, Integrable
      (fun y => fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * Ψ y) μ := fun i =>
    ((hD2c i).mul hΨc).integrable_of_hasCompactSupport hΨcs.mul_left
  -- integration by parts in each direction
  have hIBP : ∀ i, ∫ y, f i y * fderiv ℝ Ψ y (b i) ∂μ =
      -∫ y, fderiv ℝ (f i) y (b i) * Ψ y ∂μ := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (int2 i) (int1 i) (int3 i)
      (fun y _ => (hf i y).differentiableAt) (fun y _ => (hΨ y).differentiableAt)
  -- `Dg(z)[y] q(‖y‖²) = ∑ᵢ Dg(z)[bᵢ] ∂ᵢΨ(y)`
  have hsum : ∀ y, fderiv ℝ g (x + t • y) y * q (‖y‖ ^ 2) =
      ∑ i, f i y * fderiv ℝ Ψ y (b i) := by
    intro y
    have hy := congrArg (fderiv ℝ g (x + t • y)) (b.sum_repr' y)
    rw [map_sum] at hy
    simp only [map_smul, smul_eq_mul] at hy
    simp only [hΨ', f]
    rw [← hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]
    ring
  calc ∫ y, fderiv ℝ g (x + t • y) y * q (‖y‖ ^ 2) ∂μ
      = ∫ y, ∑ i, f i y * fderiv ℝ Ψ y (b i) ∂μ := integral_congr_ae (Eventually.of_forall hsum)
    _ = ∑ i, ∫ y, f i y * fderiv ℝ Ψ y (b i) ∂μ := integral_finsetSum _ fun i _ => int1 i
    _ = ∑ i, -(t * ∫ y, fderiv ℝ (fderiv ℝ g) (x + t • y) (b i) (b i) * Ψ y ∂μ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hIBP i, ← integral_const_mul]
        simp_rw [hf', mul_assoc]
    _ = -t * ∫ y, Δ g (x + t • y) * Ψ y ∂μ := by
        simp_rw [laplacian_eq_sum_fderiv_fderiv b g, Finset.sum_mul]
        rw [integral_finsetSum _ fun i _ => int4 i, Finset.mul_sum, Finset.sum_congr rfl]
        intro i _
        ring

/-- The mean value theorem for `F(t) = ∫ g(x + t y) q(‖y‖²) dy` on `[0, 1]`, for `g` of class `C²`
with compact support. -/
theorem exists_integral_sub_eq_of_contDiff {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hgc : HasCompactSupport g) {q : ℝ → ℝ} (hq : Continuous q) {r : ℝ} (hr : 0 ≤ r)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) (x : E) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∫ y, g (x + y) * q (‖y‖ ^ 2) ∂μ - g x * ∫ y, q (‖y‖ ^ 2) ∂μ =
      -c * ∫ y, Δ g (x + c • y) * radialPotential q (r ^ 2) y ∂μ := by
  set F : ℝ → ℝ := fun t => ∫ y, g (x + t • y) * q (‖y‖ ^ 2) ∂μ
  set F' : ℝ → ℝ := fun t => ∫ y, fderiv ℝ g (x + t • y) y * q (‖y‖ ^ 2) ∂μ
  have hηcs : HasCompactSupport fun y : E => q (‖y‖ ^ 2) := hasCompactSupport_comp_norm_sq hr hqr
  have hηc : Continuous fun y : E => q (‖y‖ ^ 2) := hq.comp (continuous_norm.pow 2)
  have hD1 : Continuous (fderiv ℝ g) := hg.continuous_fderiv two_ne_zero
  obtain ⟨C, hC⟩ := hD1.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hderiv : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t y => g (x + t • y) * q (‖y‖ ^ 2))
      (F' := fun t y => fderiv ℝ g (x + t • y) y * q (‖y‖ ^ 2))
      (bound := fun y => C * ‖y‖ * ‖q (‖y‖ ^ 2)‖) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun s =>
        ((hg.continuous.comp (by fun_prop)).mul hηc).aestronglyMeasurable
    · exact ((hg.continuous.comp (by fun_prop)).mul hηc).integrable_of_hasCompactSupport
        hηcs.mul_left
    · exact (((hD1.comp (by fun_prop)).clm_apply continuous_id).mul hηc).aestronglyMeasurable
    · refine Eventually.of_forall fun y s _ => ?_
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact ((fderiv ℝ g (x + s • y)).le_opNorm y).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg y))
    · exact ((continuous_const.mul continuous_norm).mul hηc.norm).integrable_of_hasCompactSupport
        hηcs.norm.mul_left
    · refine Eventually.of_forall fun y s _ => ?_
      have hlin : HasDerivAt (fun s : ℝ => x + s • y) y s := by
        simpa using ((hasDerivAt_id s).smul_const y).const_add x
      exact ((hg.differentiable two_ne_zero (x + s • y)).hasFDerivAt.comp_hasDerivAt s
        hlin).mul_const _
  obtain ⟨c, hc, hcF⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt) fun t _ => hderiv t
  refine ⟨c, hc, ?_⟩
  have h1 : F 1 = ∫ y, g (x + y) * q (‖y‖ ^ 2) ∂μ := by simp [F]
  have h0 : F 0 = g x * ∫ y, q (‖y‖ ^ 2) ∂μ := by simp [F, integral_const_mul]
  rw [← h1, ← h0, ← integral_fderiv_mul_radial_eq hg hq hr hqr x c]
  change F 1 - F 0 = F' c
  rw [hcF, sub_zero, div_one]

/-- The mean value theorem for `F(t) = ∫ h(x + t y) q(‖y‖²) dy` on `[0, 1]`, for `h` of class `C²`
on a neighbourhood of `closedBall x r`. -/
theorem exists_integral_sub_eq {h : E → ℝ} {U : Set E} (hU : IsOpen U) {x : E} {r : ℝ}
    (hr : 0 ≤ r) (hxU : closedBall x r ⊆ U) (hh : ContDiffOn ℝ 2 h U) {q : ℝ → ℝ}
    (hq : Continuous q) (hqr : ∀ s, r ^ 2 < s → q s = 0) :
    ∃ c ∈ Ioo (0 : ℝ) 1, ∫ y, h (x + y) * q (‖y‖ ^ 2) ∂μ - h x * ∫ y, q (‖y‖ ^ 2) ∂μ =
      -c * ∫ y, Δ h (x + c • y) * radialPotential q (r ^ 2) y ∂μ := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall x r).exists_thickening_subset_open hU hxU
  rw [thickening_closedBall hδ hr] at hδU
  -- a smooth cutoff equal to `1` on `ball x (r + δ / 3)` and supported in `ball x (δ + r)`
  let χ : ContDiffBump x := ⟨r + δ / 3, r + 2 * δ / 3, by positivity, by linarith⟩
  set g : E → ℝ := fun y => χ y * h y
  have hgh : EqOn g h (ball x (r + δ / 3)) := fun y hy => by
    simp [g, χ.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact χ.contDiff.contDiffAt.mul (hh.contDiffAt (hU.mem_nhds hy))
    · have hyχ : y ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        intro hy'
        refine hy (hδU (closedBall_subset_ball ?_ hy'))
        change r + 2 * δ / 3 < δ + r
        linarith
      have h0 : g =ᶠ[𝓝 y] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hyχ).mono fun z hz => by simp [g, hz]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  obtain ⟨c, hc, hcEq⟩ := exists_integral_sub_eq_of_contDiff (μ := μ) hg hgc hq hr hqr x
  refine ⟨c, hc, ?_⟩
  have e1 : ∫ y, g (x + y) * q (‖y‖ ^ 2) ∂μ = ∫ y, h (x + y) * q (‖y‖ ^ 2) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ ≤ r
    · simp only
      rw [hgh (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)]
    · simp only
      rw [hqr _ (pow_lt_pow_left₀ (not_le.1 hy) hr two_ne_zero), mul_zero, mul_zero]
  have e2 : g x = h x := hgh (mem_ball_self (by positivity))
  have e3 : ∫ y, Δ g (x + c • y) * radialPotential q (r ^ 2) y ∂μ =
      ∫ y, Δ h (x + c • y) * radialPotential q (r ^ 2) y ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ < r
    · have hmem : x + c • y ∈ ball x (r + δ / 3) := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc.1]
        have : c * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left (norm_nonneg y) hc.2.le
        linarith
      simp only
      rw [(laplacian_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem) hgh)).eq_of_nhds]
    · simp only
      rw [radialPotential_eq_zero hr hqr (not_lt.1 hy), mul_zero, mul_zero]
  rw [← e1, ← e2, ← e3]
  exact hcEq

/-- **Mean value property.** If `h` is `C²` and harmonic on a neighbourhood of `closedBall x r`
and `q` is continuous with `q(s) = 0` for `s > r²`, then
`∫ h(x + y) q(‖y‖²) dy = h(x) ∫ q(‖y‖²) dy`. -/
theorem integral_add_mul_radial_eq {h : E → ℝ} {U : Set E} (hU : IsOpen U) {x : E} {r : ℝ}
    (hr : 0 ≤ r) (hxU : closedBall x r ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ y ∈ U, Δ h y = 0) {q : ℝ → ℝ} (hq : Continuous q)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) :
    ∫ y, h (x + y) * q (‖y‖ ^ 2) ∂μ = h x * ∫ y, q (‖y‖ ^ 2) ∂μ := by
  obtain ⟨c, hc, hcEq⟩ := exists_integral_sub_eq (μ := μ) hU hr hxU hh hq hqr
  have h0 : ∫ y, Δ h (x + c • y) * radialPotential q (r ^ 2) y ∂μ = 0 := by
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : ‖y‖ < r
    · have hmem : x + c • y ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc.1]
        exact (mul_le_of_le_one_left (norm_nonneg y) hc.2.le).trans hy.le
      simp [hΔ _ (hxU hmem)]
    · simp [radialPotential_eq_zero hr hqr (not_lt.1 hy)]
  rw [h0, mul_zero, sub_eq_zero] at hcEq
  exact hcEq

/-- **Sub-mean value property.** If `h` is `C²` with `Δ h ≥ 0` on a neighbourhood of
`closedBall x r`, and `q ≥ 0` is continuous with `q(s) = 0` for `s > r²`, then
`h(x) ∫ q(‖y‖²) dy ≤ ∫ h(x + y) q(‖y‖²) dy`. -/
theorem mul_integral_le_integral_add_mul_radial {h : E → ℝ} {U : Set E} (hU : IsOpen U) {x : E}
    {r : ℝ} (hr : 0 ≤ r) (hxU : closedBall x r ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ y ∈ U, 0 ≤ Δ h y) {q : ℝ → ℝ} (hq : Continuous q) (hq0 : ∀ s, 0 ≤ q s)
    (hqr : ∀ s, r ^ 2 < s → q s = 0) :
    h x * ∫ y, q (‖y‖ ^ 2) ∂μ ≤ ∫ y, h (x + y) * q (‖y‖ ^ 2) ∂μ := by
  obtain ⟨c, hc, hcEq⟩ := exists_integral_sub_eq (μ := μ) hU hr hxU hh hq hqr
  have h0 : ∫ y, Δ h (x + c • y) * radialPotential q (r ^ 2) y ∂μ ≤ 0 := by
    refine integral_nonpos fun y => ?_
    by_cases hy : ‖y‖ < r
    · have hmem : x + c • y ∈ closedBall x r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hc.1]
        exact (mul_le_of_le_one_left (norm_nonneg y) hc.2.le).trans hy.le
      exact mul_nonpos_of_nonneg_of_nonpos (hΔ _ (hxU hmem)) (radialPotential_nonpos hr hq0 hqr y)
    · simp [radialPotential_eq_zero hr hqr (not_lt.1 hy)]
  have h1 : 0 ≤ -c * ∫ y, Δ h (x + c • y) * radialPotential q (r ^ 2) y ∂μ :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith [hc.1]) h0
  linarith

/-- **Mean value property for radial weights.** Let `h` be `C²` and harmonic on a neighbourhood
`U` of `closedBall x r`, and let `η` be a continuous radial function, `η(y) = η₀(‖y‖)`,
vanishing outside `closedBall 0 r`. Then `∫ h(x + y) η(y) dy = h(x) ∫ η`. -/
theorem integral_add_mul_eq_of_laplacian_eq_zero {h η : E → ℝ} {η₀ : ℝ → ℝ} {U : Set E}
    (hU : IsOpen U) {x : E} {r : ℝ} (hxU : closedBall x r ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ y ∈ U, Δ h y = 0) (hη : Continuous η) (hrad : ∀ y, η y = η₀ ‖y‖)
    (hsupp : support η ⊆ closedBall 0 r) :
    ∫ y, h (x + y) * η y ∂μ = h x * ∫ y, η y ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [Subsingleton.elim y 0]
  rcases lt_or_ge r 0 with hr | hr
  · have hη0 : ∀ y, η y = 0 := fun y => by
      by_contra hne
      have := hsupp hne
      rw [closedBall_eq_empty.2 hr] at this
      exact this
    simp [hη0]
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  set q : ℝ → ℝ := fun s => η (Real.sqrt s • e)
  have hnorm : ∀ s, ‖Real.sqrt s • e‖ = Real.sqrt s := fun s => by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hq : Continuous q := hη.comp (Real.continuous_sqrt.smul continuous_const)
  have hηq : ∀ y, η y = q (‖y‖ ^ 2) := fun y => by
    simp only [q]
    rw [hrad, hrad, hnorm, Real.sqrt_sq (norm_nonneg y)]
  have hqr : ∀ s, r ^ 2 < s → q s = 0 := fun s hs => by
    by_contra hne
    have h1 := hsupp hne
    rw [mem_closedBall_zero_iff, hnorm] at h1
    have h2 : r < Real.sqrt s := (Real.lt_sqrt hr).2 hs
    linarith
  simp_rw [hηq]
  exact integral_add_mul_radial_eq hU hr hxU hh hΔ hq hqr

/-! ### Mollifiers -/

/-- A function that is `C²` and harmonic near `closedBall x δ` equals its mollification at `x`. -/
theorem mollify_eq_of_laplacian_eq_zero {h : E → ℝ} {U : Set E} (hU : IsOpen U) {x : E}
    {δ : ℝ} (hδ : 0 < δ) (hxU : closedBall x δ ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ y ∈ U, Δ h y = 0) : mollify μ δ h x = h x := by
  have key := integral_add_mul_radial_eq (μ := μ) hU hδ.le hxU hh hΔ
    (q := fun s => (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ * bumpProfile δ s)
    (continuous_const.mul (continuous_bumpProfile δ))
    (fun s hs => by simp [bumpProfile_eq_zero hδ hs.le])
  rw [mollify_eq_integral_add]
  change _ = h x * ∫ y, mollifier μ δ y ∂μ at key
  rw [integral_mollifier hδ, mul_one] at key
  exact key

/-- A function that is `C²` and subharmonic near `closedBall x δ` lies below its mollification
at `x`. -/
theorem le_mollify_of_laplacian_nonneg {h : E → ℝ} {U : Set E} (hU : IsOpen U) {x : E}
    {δ : ℝ} (hδ : 0 < δ) (hxU : closedBall x δ ⊆ U) (hh : ContDiffOn ℝ 2 h U)
    (hΔ : ∀ y ∈ U, 0 ≤ Δ h y) : h x ≤ mollify μ δ h x := by
  have key := mul_integral_le_integral_add_mul_radial (μ := μ) hU hδ.le hxU hh hΔ
    (q := fun s => (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)⁻¹ * bumpProfile δ s)
    (continuous_const.mul (continuous_bumpProfile δ))
    (fun s => mul_nonneg (inv_nonneg.2 (integral_nonneg fun _ => bumpProfile_nonneg _ _))
      (bumpProfile_nonneg _ _))
    (fun s hs => by simp [bumpProfile_eq_zero hδ hs.le])
  rw [mollify_eq_integral_add]
  change h x * ∫ y, mollifier μ δ y ∂μ ≤ _ at key
  rw [integral_mollifier hδ, mul_one] at key
  exact key

end MeanValue

end SandpileBall
