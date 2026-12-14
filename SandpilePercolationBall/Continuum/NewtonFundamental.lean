import SandpilePercolationBall.Continuum.NewtonKernel

/-!
# The fundamental solution of `-a Δ`

Let `E` be a real inner product space of dimension `d ≥ 2`, with an additive Haar measure `μ`
normalized by `μ(B₁) = ω_d`, and let `Γ(X) = fundamentalSolution d a |X|` with `a > 0`.

* `locallyIntegrable_fundamentalSolution`: `Γ` is locally integrable on `ℝ^d`.
* `integral_fundamentalSolution_mul_laplacian`: `∫ Γ a Δφ = -φ(0)` for every smooth test function
  `φ` on `ℝ^d`, that is `-a Δ Γ = δ₀` in the sense of distributions.

The versions for a general space `E` carry the suffix `_of_finrank_eq`; they only require `φ` of
class `C²`.

## Proof

The regularized kernels `Γ_ε(X) = Γ(√(|X|² + ε²))` are smooth, so Green's identity on the whole
space gives `∫ Γ_ε a Δφ = ∫ a Δ Γ_ε φ = -∫ η_ε φ` with
`η_ε(x) = ε² / (ω_d (|x|² + ε²)^{(d+2)/2})`. The substitution `x = ε y` turns `∫ η_ε φ` into
`∫ η(y) φ(ε y) dy`, which tends to `φ(0)` by dominated convergence since `∫ η = 1`; the mass of `η`
is computed in polar coordinates (`integral_fun_norm_addHaar`). On the other side, `Γ_ε → Γ`
pointwise away from the origin with `|Γ_ε| ≤ |Γ| + C` on bounded sets, by monotonicity of the
radial profile, so `∫ Γ_ε a Δφ → ∫ Γ a Δφ` by dominated convergence.
-/

open MeasureTheory Real Set Filter Topology Metric Module Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Local integrability -/

/-- The fundamental solution `X ↦ Γ(|X|)` is locally integrable, for any additive Haar measure. -/
theorem locallyIntegrable_fundamentalSolution_of_finrank_eq (hd : 2 ≤ d) (hE : finrank ℝ E = d) :
    LocallyIntegrable (fun X : E => fundamentalSolution d a ‖X‖) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  refine IntegrableOn.mono_set ?_ hR
  rw [integrableOn_fun_norm_addHaar μ (f := fundamentalSolution d a), hE]
  exact integrableOn_pow_smul_fundamentalSolution hd R

/-! ### Green's identity on the whole space -/

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_eq_sum_fderiv (f : E → ℝ) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (stdOrthonormalBasis ℝ E)]
  simp [iteratedFDeriv_two_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_laplacian {f : E → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have h := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  rw [funext (laplacian_eq_sum_fderiv f)]
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_laplacian {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) := by
  refine ((hf.fderiv ℝ).fderiv ℝ).mono fun x hx => ?_
  contrapose hx
  simp [laplacian_eq_sum_fderiv, Function.notMem_support.mp hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma fderiv_fderiv_apply_self {f : E → ℝ} (hf : ContDiff ℝ 1 (fderiv ℝ f)) (v x : E) :
    fderiv ℝ (fderiv ℝ f) x v v = fderiv ℝ (fun y => fderiv ℝ f y v) x v := by
  rw [fderiv_clm_apply ((hf.differentiable one_ne_zero) x) (differentiableAt_const v)]
  simp

/-- Two integrations by parts along a direction `v`. -/
private lemma integral_mul_fderiv_fderiv {f φ : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (v : E) :
    ∫ x, f x * fderiv ℝ (fderiv ℝ φ) x v v ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x v v * φ x ∂μ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hfv : ContDiff ℝ 1 fun x => fderiv ℝ f x v := hf1.clm_apply contDiff_const
  have hφv : ContDiff ℝ 1 fun x => fderiv ℝ φ x v := hφ1.clm_apply contDiff_const
  have hφvc : HasCompactSupport fun x => fderiv ℝ φ x v := hφc.fderiv_apply ℝ v
  have hφvvc : HasCompactSupport fun x => fderiv ℝ (fun y => fderiv ℝ φ y v) x v :=
    hφvc.fderiv_apply ℝ v
  have cfvv : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v :=
    (hfv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cφvv : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ φ y v) x v :=
    (hφv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  simp_rw [fderiv_fderiv_apply_self hf1 v, fderiv_fderiv_apply_self hφ1 v]
  have I1 : ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v ∂μ =
      -∫ x, fderiv ℝ f x v * fderiv ℝ φ x v ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hfv.continuous.mul hφv.continuous).integrable_of_hasCompactSupport hφvc.mul_left)
      ((hf.continuous.mul cφvv).integrable_of_hasCompactSupport hφvvc.mul_left)
      ((hf.continuous.mul hφv.continuous).integrable_of_hasCompactSupport hφvc.mul_left)
      (fun x _ => (hf.differentiable (by norm_num)) x)
      (fun x _ => (hφv.differentiable one_ne_zero) x)
  have I2 : ∫ x, fderiv ℝ f x v * fderiv ℝ φ x v ∂μ =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * φ x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((cfvv.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      ((hfv.continuous.mul hφv.continuous).integrable_of_hasCompactSupport hφvc.mul_left)
      ((hfv.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hfv.differentiable one_ne_zero) x)
      (fun x _ => (hφ.differentiable (by norm_num)) x)
  rw [I1, I2, neg_neg]

/-- Green's second identity on the whole space: `∫ f Δφ = ∫ Δf φ` for `f` of class `C²` and `φ`
of class `C²` with compact support. -/
private lemma integral_mul_laplacian {f φ : E → ℝ} (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, f x * Δ φ x ∂μ = ∫ x, Δ f x * φ x ∂μ := by
  have cf2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have cφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := (hφc.fderiv ℝ).fderiv ℝ
  simp_rw [laplacian_eq_sum_fderiv, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_mul_fderiv_fderiv hf hφ hφc _
  · intro i _
    exact (((cf2.clm_apply continuous_const).clm_apply continuous_const).mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · intro i _
    refine (hf.continuous.mul ((cφ2.clm_apply continuous_const).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
    exact hc2.mono fun x hx => fun h => hx (by simp [h])

/-! ### The approximate identity `-a Δ Γ_ε` -/

/-- The profile `(1 + |y|²)^{-(d+2)/2}` is integrable. -/
theorem integrable_inv_sqrt_norm_sq_add_one_pow (hd : 1 ≤ d) (hE : finrank ℝ E = d) :
    Integrable (fun y : E => (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (integrable_fun_norm_addHaar μ (f := fun r : ℝ => (√(r ^ 2 + 1) ^ (d + 2))⁻¹)).2 ?_
  simp only [hE, smul_eq_mul, ← div_eq_mul_inv]
  exact integrableOn_Ioi_pow_div_sqrt_pow hd

/-- The total mass of `(1 + |y|²)^{-(d+2)/2}` is the volume `ω_d` of the unit ball. -/
theorem integral_inv_sqrt_norm_sq_add_one_pow (hd : 1 ≤ d) (hE : finrank ℝ E = d) :
    ∫ y : E, (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ ∂μ = μ.real (ball 0 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integral_fun_norm_addHaar μ (fun r : ℝ => (√(r ^ 2 + 1) ^ (d + 2))⁻¹)]
  simp only [hE, smul_eq_mul, ← div_eq_mul_inv, nsmul_eq_mul]
  rw [integral_Ioi_pow_div_sqrt_pow hd]
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  field_simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma sqrt_norm_smul_sq_add {ε : ℝ} (hε : 0 < ε) (y : E) :
    √(‖ε • y‖ ^ 2 + ε ^ 2) = ε * √(‖y‖ ^ 2 + 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε,
    show (ε * ‖y‖) ^ 2 + ε ^ 2 = ε ^ 2 * (‖y‖ ^ 2 + 1) by ring,
    sqrt_mul (sq_nonneg ε), sqrt_sq hε.le]

/-- Rescaling the approximate identity `ε² (|x|² + ε²)^{-(d+2)/2}` to scale one. -/
theorem integral_approxIdentity_eq (hE : finrank ℝ E = d) {ε : ℝ} (hε : 0 < ε) (φ : E → ℝ) :
    ∫ x, ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x ∂μ =
      ∫ y, (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ * φ (ε • y) ∂μ := by
  have h := Measure.integral_comp_smul μ
    (fun x => ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x) ε
  have hpos : 0 < ε ^ d := pow_pos hε d
  rw [hE, abs_of_pos (inv_pos.mpr hpos), smul_eq_mul] at h
  rw [show ∫ x, ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x ∂μ =
      ε ^ d * ∫ y, ε ^ 2 / √(‖ε • y‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ (ε • y) ∂μ by
    rw [h]; field_simp, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hs : 0 < √(‖y‖ ^ 2 + 1) := sqrt_pos.mpr (by positivity)
  simp only
  rw [sqrt_norm_smul_sq_add hε, mul_pow, pow_add ε d 2]
  field_simp

/-- The approximate identity `ε² (|x|² + ε²)^{-(d+2)/2}` converges to `ω_d δ₀` as `ε → 0⁺`. -/
theorem tendsto_integral_approxIdentity (hd : 1 ≤ d) (hE : finrank ℝ E = d) {φ : E → ℝ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ x, ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x ∂μ) (𝓝[>] 0)
      (𝓝 (μ.real (ball 0 1) * φ 0)) := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuous hφ
  have hη := integrable_inv_sqrt_norm_sq_add_one_pow (μ := μ) hd hE
  have hηc : Continuous fun y : E => (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun y => (pow_pos (sqrt_pos.mpr (by positivity)) _).ne'
  have hlim : Tendsto (fun ε : ℝ => ∫ y, (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ * φ (ε • y) ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y, (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ * φ 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y => (√(‖y‖ ^ 2 + 1) ^ (d + 2))⁻¹ * C) ?_ ?_ (hη.mul_const C) ?_
    · exact Eventually.of_forall fun ε =>
        (hηc.mul (hφ.comp (continuous_const_smul ε))).aestronglyMeasurable
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun y => ?_
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
      exact mul_le_mul_of_nonneg_left (hC _) (inv_nonneg.mpr (by positivity))
    · refine Eventually.of_forall fun y => tendsto_const_nhds.mul ?_
      have hc : Continuous fun ε : ℝ => φ (ε • y) := hφ.comp (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_mul_const, integral_inv_sqrt_norm_sq_add_one_pow hd hE] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_approxIdentity_eq hE hε φ).symm

/-! ### Convergence of the regularized kernels -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For `0 < ε ≤ 1` and `0 < |x| ≤ R`, `|Γ_ε(x)| ≤ |Γ(|x|)| + |Γ(√(R² + 1))|`. -/
theorem abs_regularizedFundamentalSolution_le (hd : 2 ≤ d) (ha : 0 < a) {ε R : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {x : E} (hx : x ≠ 0) (hxR : ‖x‖ ≤ R) :
    |regularizedFundamentalSolution d a ε x| ≤
      |fundamentalSolution d a ‖x‖| + |fundamentalSolution d a √(R ^ 2 + 1)| := by
  have hx₀ : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hρ : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr (by positivity)
  have hR : 0 < √(R ^ 2 + 1) := sqrt_pos.mpr (by positivity)
  have h₁ : ‖x‖ ≤ √(‖x‖ ^ 2 + ε ^ 2) :=
    calc ‖x‖ = √(‖x‖ ^ 2) := (sqrt_sq (norm_nonneg x)).symm
      _ ≤ √(‖x‖ ^ 2 + ε ^ 2) := sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ε))
  have h₂ : √(‖x‖ ^ 2 + ε ^ 2) ≤ √(R ^ 2 + 1) :=
    sqrt_le_sqrt (add_le_add (pow_le_pow_left₀ (norm_nonneg x) hxR 2) (pow_le_one₀ hε.le hε₁))
  have hanti := antitoneOn_fundamentalSolution (a := a) hd ha
  have u := hanti (mem_Ioi.mpr hx₀) (mem_Ioi.mpr hρ) h₁
  have l := hanti (mem_Ioi.mpr hρ) (mem_Ioi.mpr hR) h₂
  rw [regularizedFundamentalSolution, abs_le]
  constructor
  · linarith [neg_abs_le (fundamentalSolution d a √(R ^ 2 + 1)),
      abs_nonneg (fundamentalSolution d a ‖x‖)]
  · linarith [le_abs_self (fundamentalSolution d a ‖x‖),
      abs_nonneg (fundamentalSolution d a √(R ^ 2 + 1))]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Away from the origin, `Γ_ε(x) → Γ(|x|)` as `ε → 0⁺`. -/
theorem tendsto_regularizedFundamentalSolution {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε => regularizedFundamentalSolution d a ε x) (𝓝[>] 0)
      (𝓝 (fundamentalSolution d a ‖x‖)) := by
  have hc : Tendsto (fun ε : ℝ => √(‖x‖ ^ 2 + ε ^ 2)) (𝓝[>] 0) (𝓝 ‖x‖) := by
    have := ((by fun_prop : Continuous fun ε : ℝ => √(‖x‖ ^ 2 + ε ^ 2)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [sqrt_sq (norm_nonneg x)] using this
  exact (continuousAt_fundamentalSolution (norm_ne_zero_iff.mpr hx)).tendsto.comp hc

/-- `∫ Γ_ε ψ → ∫ Γ ψ` as `ε → 0⁺`, for `ψ` continuous with compact support. -/
theorem tendsto_integral_regularizedFundamentalSolution_mul (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) {ψ : E → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Tendsto (fun ε => ∫ x, regularizedFundamentalSolution d a ε x * ψ x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, fundamentalSolution d a ‖x‖ * ψ x ∂μ)) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  have hint : Integrable (fun x => fundamentalSolution d a ‖x‖ * ψ x) μ :=
    LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (locallyIntegrable_fundamentalSolution_of_finrank_eq hd hE) hψ hψc
  refine tendsto_integral_filter_of_dominated_convergence (fun x =>
    ‖fundamentalSolution d a ‖x‖ * ψ x‖ + |fundamentalSolution d a √(R ^ 2 + 1)| * ‖ψ x‖)
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((contDiff_regularizedFundamentalSolution (n := 0) hε).continuous.mul
      hψ).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    filter_upwards [Measure.ae_ne μ 0] with x hx
    by_cases hxR : ‖x‖ ≤ R
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← add_mul]
      exact mul_le_mul_of_nonneg_right
        (abs_regularizedFundamentalSolution_le hd ha hε.1 hε.2 hx hxR) (abs_nonneg _)
    · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        hxR (mem_closedBall_zero_iff.mp (hR h))
      simp [this]
  · exact hint.norm.add ((hψ.norm.integrable_of_hasCompactSupport hψc.norm).const_mul _)
  · filter_upwards [Measure.ae_ne μ 0] with x hx
    exact (tendsto_regularizedFundamentalSolution hx).mul_const _

/-! ### The weak fundamental solution -/

/-- **The fundamental solution of `-a Δ`.** For an additive Haar measure normalized by
`μ(B₁) = ω_d` and every test function `φ` of class `C²` with compact support,
`∫ Γ(|X|) a Δφ(X) dX = -φ(0)`. -/
theorem integral_fundamentalSolution_mul_laplacian_of_finrank_eq (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (hμ : μ.real (ball 0 1) = unitBallVolume d) (ha : 0 < a)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ X, fundamentalSolution d a ‖X‖ * (a * Δ φ X) ∂μ = -φ 0 := by
  have hω := unitBallVolume_pos d
  have hψ : Continuous fun X => a * Δ φ X := continuous_const.mul (continuous_laplacian hφ)
  have hψc : HasCompactSupport fun X => a * Δ φ X := (hasCompactSupport_laplacian hφc).mul_left
  have h₁ := tendsto_integral_regularizedFundamentalSolution_mul (μ := μ) hd hE ha hψ hψc
  have h₂ := (tendsto_integral_approxIdentity (μ := μ) (by omega) hE hφ.continuous
    hφc).const_mul (-(unitBallVolume d)⁻¹)
  rw [hμ, ← mul_assoc, neg_mul, inv_mul_cancel₀ hω.ne', neg_mul, one_mul] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hG := integral_mul_laplacian (μ := μ)
    (contDiff_regularizedFundamentalSolution (E := E) (d := d) (a := a) hε) hφ hφc
  symm
  calc ∫ x, regularizedFundamentalSolution d a ε x * (a * Δ φ x) ∂μ
      = a * ∫ x, regularizedFundamentalSolution d a ε x * Δ φ x ∂μ := by
        rw [← integral_const_mul]
        congr 1
        funext x
        ring
    _ = a * ∫ x, Δ (regularizedFundamentalSolution (E := E) d a ε) x * φ x ∂μ := by rw [hG]
    _ = a * ∫ x, -(unitBallVolume d * a)⁻¹ *
          (ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x) ∂μ := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        rw [laplacian_regularizedFundamentalSolution hd hE ha hε]
        ring
    _ = -(unitBallVolume d)⁻¹ * ∫ x, ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2) * φ x ∂μ := by
        rw [integral_const_mul]
        field_simp

/-! ### The Euclidean space `ℝ^d` -/

/-- The fundamental solution `X ↦ Γ(|X|)` is locally integrable on `ℝ^d`. -/
theorem locallyIntegrable_fundamentalSolution (hd : 2 ≤ d) :
    LocallyIntegrable fun X : Space d => fundamentalSolution d a ‖X‖ :=
  locallyIntegrable_fundamentalSolution_of_finrank_eq hd finrank_euclideanSpace_fin

/-- **The fundamental solution of `-a Δ` on `ℝ^d`.** For every smooth test function `φ` with
compact support, `∫ Γ(|X|) a Δφ(X) dX = -φ(0)`, i.e. `-a Δ Γ = δ₀` in the sense of
distributions. -/
theorem integral_fundamentalSolution_mul_laplacian (hd : 2 ≤ d) (ha : 0 < a)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, fundamentalSolution d a ‖X‖ * (a * Δ φ X) = -φ 0 :=
  integral_fundamentalSolution_mul_laplacian_of_finrank_eq hd finrank_euclideanSpace_fin rfl ha
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc

end SandpileBall
