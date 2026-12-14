import SandpilePercolationBall.Continuum.NewtonFundamental
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod

/-!
# The Newtonian potential

For a density `σ : ℝ^d → ℝ`, bounded, measurable and with compact support, the Newtonian potential
is `newtonPotential d a σ X = ∫ Γ(|X - Y|) σ(Y) dY`, where `Γ = fundamentalSolution d a`. For
`d ≥ 2` and `a > 0`:

* `continuous_newtonPotential`: the potential is continuous;
* `integral_newtonPotential_mul_laplacian`: `∫ N a Δφ = -∫ σ φ` for every smooth test function `φ`,
  that is `-a Δ N = σ` in the sense of distributions;
* `tendsto_newtonPotential_sub`: `N(X) - (∫ σ) Γ(|X|) → 0` as `X → ∞`.

The versions for a general real inner product space `E` with a normalized additive Haar measure
carry the suffix `_of_finrank_eq`.

## Proof

The weak equation follows from Fubini's theorem and the fundamental solution with pole at `Y`,
obtained from `integral_fundamentalSolution_mul_laplacian_of_finrank_eq` by translation. For
continuity, the potentials of the continuous kernels `Γ_ε` are continuous by dominated convergence,
and they converge to the potential of `Γ` uniformly on compact sets, because `Γ_ε → Γ` in `L¹` on
balls. The behaviour at infinity follows from the Lipschitz bound
`|Γ(r) - Γ(s)| ≤ |r - s| / (d ω_d a m^{d-1})` for `r, s ≥ m`.
-/

open MeasureTheory Real Set Filter Topology Metric Module Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### Integrability of the integrands -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A bounded measurable function with compact support is integrable. -/
private lemma integrable_of_bound {σ : E → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) : Integrable σ μ := by
  obtain ⟨C, hC⟩ := hσb
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport σ)]
  have : IsFiniteMeasure (μ.restrict (tsupport σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hσc.isCompact.measure_lt_top⟩
  exact Integrable.of_bound hσ.aestronglyMeasurable C
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hC Y))

/-- For a locally integrable radial kernel `k(|Z|)` and a bounded density `σ` with compact
support, `Y ↦ k(|X - Y|) σ(Y)` is integrable. -/
private lemma integrable_radial_mul {k : ℝ → ℝ} (hk : LocallyIntegrable (fun Z : E => k ‖Z‖) μ)
    {σ : E → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ)
    (X : E) : Integrable (fun Y => k ‖X - Y‖ * σ Y) μ := by
  obtain ⟨C, hC⟩ := hσb
  obtain ⟨R, hR⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  set g := (closedBall (0 : E) (R + ‖X‖)).indicator fun Z : E => k ‖Z‖
  have hg : Integrable g μ := (integrable_indicator_iff measurableSet_closedBall).2
    (hk.integrableOn_isCompact (isCompact_closedBall 0 _))
  have h := (hg.comp_sub_right X).bdd_mul hσ.aestronglyMeasurable (c := C)
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hC Y))
  refine h.congr (Eventually.of_forall fun Y => ?_)
  by_cases hY : σ Y = 0
  · simp [hY]
  · have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
    have hmem : Y - X ∈ closedBall (0 : E) (R + ‖X‖) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le Y X).trans (by linarith))
    simp only [g, indicator_of_mem hmem, norm_sub_rev Y X]
    ring

/-- Domination for Fubini: `(X, Y) ↦ k(|X - Y|) σ(Y) ψ(X)` is integrable on the product. -/
private lemma integrable_prod_radial {k : ℝ → ℝ} (hkm : Measurable k)
    (hk : LocallyIntegrable (fun Z : E => k ‖Z‖) μ) {σ ψ : E → ℝ} (hσ : Measurable σ)
    (hσi : Integrable σ μ) (hσc : HasCompactSupport σ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    Integrable (fun p : E × E => k ‖p.1 - p.2‖ * σ p.2 * ψ p.1) (μ.prod μ) := by
  obtain ⟨Cψ, hCψ⟩ := hψc.exists_bound_of_continuous hψ
  obtain ⟨Rσ, hRσ⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  obtain ⟨Rψ, hRψ⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : E)
  set g := (closedBall (0 : E) (Rψ + Rσ)).indicator fun Z : E => k ‖Z‖
  have hg : Integrable g μ := (integrable_indicator_iff measurableSet_closedBall).2
    (hk.integrableOn_isCompact (isCompact_closedBall 0 _))
  have hG : Integrable (fun p : E × E => ‖g p.1‖ * ‖σ p.2‖) (μ.prod μ) :=
    hg.norm.mul_prod hσi.norm
  have hGs : Integrable (fun p : E × E => Cψ * (‖g (p.1 - p.2)‖ * ‖σ p.2‖)) (μ.prod μ) :=
    (((measurePreserving_sub_prod μ μ).integrable_comp hG.aestronglyMeasurable).2 hG).const_mul Cψ
  refine hGs.mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact (((hkm.comp (measurable_fst.sub measurable_snd).norm).mul (hσ.comp measurable_snd)).mul
      (hψ.measurable.comp measurable_fst)).aestronglyMeasurable
  · have hC₀ : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ 0)
    by_cases h₁ : σ p.2 = 0
    · simp only [h₁, mul_zero, zero_mul, norm_zero]
      positivity
    by_cases h₂ : ψ p.1 = 0
    · simp only [h₂, mul_zero, norm_zero]
      positivity
    have hy : ‖p.2‖ ≤ Rσ := mem_closedBall_zero_iff.mp (hRσ (subset_tsupport σ h₁))
    have hx : ‖p.1‖ ≤ Rψ := mem_closedBall_zero_iff.mp (hRψ (subset_tsupport ψ h₂))
    have hmem : p.1 - p.2 ∈ closedBall (0 : E) (Rψ + Rσ) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le _ _).trans (by linarith))
    rw [show g (p.1 - p.2) = k ‖p.1 - p.2‖ from indicator_of_mem hmem _, norm_mul, norm_mul]
    calc ‖k ‖p.1 - p.2‖‖ * ‖σ p.2‖ * ‖ψ p.1‖ = ‖ψ p.1‖ * (‖k ‖p.1 - p.2‖‖ * ‖σ p.2‖) := by ring
      _ ≤ Cψ * (‖k ‖p.1 - p.2‖‖ * ‖σ p.2‖) :=
        mul_le_mul_of_nonneg_right (hCψ _) (by positivity)

/-! ### The weak equation -/

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_comp_add_right (f : E → ℝ) (y x : E) :
    Δ (fun z => f (z + y)) x = Δ f (x + y) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_right]

/-- The fundamental solution with pole at `Y`: `∫ Γ(|X - Y|) a Δφ(X) dX = -φ(Y)`. -/
theorem integral_fundamentalSolution_sub_mul_laplacian_of_finrank_eq (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (hμ : μ.real (ball 0 1) = unitBallVolume d) (ha : 0 < a)
    {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (Y : E) :
    ∫ X, fundamentalSolution d a ‖X - Y‖ * (a * Δ φ X) ∂μ = -φ Y := by
  have hφY : HasCompactSupport fun X => φ (X + Y) := hφc.comp_homeomorph (Homeomorph.addRight Y)
  calc ∫ X, fundamentalSolution d a ‖X - Y‖ * (a * Δ φ X) ∂μ
      = ∫ X, fundamentalSolution d a ‖X + Y - Y‖ * (a * Δ φ (X + Y)) ∂μ :=
        (integral_add_right_eq_self (fun X => fundamentalSolution d a ‖X - Y‖ * (a * Δ φ X))
          Y).symm
    _ = ∫ X, fundamentalSolution d a ‖X‖ * (a * Δ (fun Z => φ (Z + Y)) X) ∂μ := by
        simp only [add_sub_cancel_right, laplacian_comp_add_right]
    _ = -φ (0 + Y) := integral_fundamentalSolution_mul_laplacian_of_finrank_eq hd hE hμ ha
        (hφ.comp (contDiff_id.add contDiff_const)) hφY
    _ = -φ Y := by rw [zero_add]

/-- **Weak equation for the Newtonian potential**: `-a Δ (Γ ⋆ σ) = σ` in the sense of
distributions. -/
theorem integral_newtonPotential_mul_laplacian_of_finrank_eq (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (hμ : μ.real (ball 0 1) = unitBallVolume d) (ha : 0 < a) {σ : E → ℝ} (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ X, (∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ) * (a * Δ φ X) ∂μ =
      -∫ X, σ X * φ X ∂μ := by
  have hσi : Integrable σ μ := integrable_of_bound hσ hσb hσc
  have hψ : Continuous fun X => a * Δ φ X := by
    have h := (hφ.continuous_iteratedFDeriv (m := 2) le_rfl)
    rw [show (fun X => a * Δ φ X) = fun X => a * ∑ i, iteratedFDeriv ℝ 2 φ X
      ![stdOrthonormalBasis ℝ E i, stdOrthonormalBasis ℝ E i] by
      rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]]
    fun_prop
  have hψc : HasCompactSupport fun X => a * Δ φ X := by
    refine (hφc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun X hX => ?_
    contrapose hX
    simp [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, Function.notMem_support.mp hX]
  have hF := integrable_prod_radial (μ := μ) (measurable_fundamentalSolution (d := d) (a := a))
    (locallyIntegrable_fundamentalSolution_of_finrank_eq hd hE) hσ hσi hσc hψ hψc
  calc ∫ X, (∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ) * (a * Δ φ X) ∂μ
      = ∫ X, ∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y * (a * Δ φ X) ∂μ ∂μ := by
        simp_rw [integral_mul_const]
    _ = ∫ Y, ∫ X, fundamentalSolution d a ‖X - Y‖ * σ Y * (a * Δ φ X) ∂μ ∂μ :=
        integral_integral_swap hF
    _ = ∫ Y, σ Y * -φ Y ∂μ := by
        congr 1
        funext Y
        rw [← integral_fundamentalSolution_sub_mul_laplacian_of_finrank_eq hd hE hμ ha hφ hφc Y,
          ← integral_const_mul]
        congr 1
        funext X
        ring
    _ = -∫ X, σ X * φ X ∂μ := by
        rw [← integral_neg]
        congr 1
        funext Y
        ring

/-! ### Continuity -/

/-- The radial profile `r ↦ Γ(√(r² + ε²))` of the regularized kernel is continuous. -/
private lemma continuous_regularizedProfile {ε : ℝ} (hε : 0 < ε) :
    Continuous fun r : ℝ => fundamentalSolution d a √(r ^ 2 + ε ^ 2) :=
  continuous_iff_continuousAt.2 fun r =>
    (continuousAt_fundamentalSolution (sqrt_pos.mpr (by positivity)).ne').comp
      (f := fun r : ℝ => √(r ^ 2 + ε ^ 2)) (by fun_prop : Continuous fun r : ℝ =>
        √(r ^ 2 + ε ^ 2)).continuousAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- For a continuous radial kernel `k(|Z|)`, the potential `X ↦ ∫ k(|X - Y|) σ(Y) dY` of a bounded
density `σ` with compact support is continuous. -/
private lemma continuous_integral_radial_mul {k : ℝ → ℝ} (hk : Continuous k) {σ : E → ℝ}
    (hσ : Measurable σ) (hσi : Integrable σ μ) (hσc : HasCompactSupport σ) :
    Continuous fun X => ∫ Y, k ‖X - Y‖ * σ Y ∂μ := by
  obtain ⟨R, hR⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  refine continuous_iff_continuousAt.2 fun X₀ => ?_
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ‖X₀‖ + 1 + R)).exists_bound_of_continuousOn
    hk.continuousOn
  refine continuousAt_of_dominated (bound := fun Y => M * ‖σ Y‖) ?_ ?_ (hσi.norm.const_mul M) ?_
  · exact Eventually.of_forall fun X =>
      (hk.comp (continuous_const.sub continuous_id).norm).aestronglyMeasurable.mul
        hσ.aestronglyMeasurable
  · filter_upwards [ball_mem_nhds X₀ one_pos] with X hX
    refine Eventually.of_forall fun Y => ?_
    by_cases hY : σ Y = 0
    · simp [hY]
    · have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
      have hX' : ‖X - X₀‖ < 1 := mem_ball_iff_norm.mp hX
      have h₁ : ‖X‖ - ‖X₀‖ ≤ ‖X - X₀‖ := norm_sub_norm_le X X₀
      have h₂ : ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le X Y
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hM _ ⟨norm_nonneg _, by linarith⟩) (norm_nonneg _)
  · exact Eventually.of_forall fun Y =>
      ((hk.comp (continuous_id.sub continuous_const).norm).mul continuous_const).continuousAt

/-- The regularized kernels converge to the fundamental solution in `L¹` on every ball. -/
theorem tendsto_setIntegral_norm_sub_regularizedFundamentalSolution (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) (R : ℝ) :
    Tendsto (fun ε => ∫ Z in closedBall (0 : E) R,
      ‖fundamentalSolution d a ‖Z‖ - regularizedFundamentalSolution d a ε Z‖ ∂μ) (𝓝[>] 0)
      (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hΓ := (locallyIntegrable_fundamentalSolution_of_finrank_eq (μ := μ) (a := a) hd
    hE).integrableOn_isCompact (isCompact_closedBall (0 : E) R)
  have key : Tendsto (fun ε => ∫ Z in closedBall (0 : E) R,
      ‖fundamentalSolution d a ‖Z‖ - regularizedFundamentalSolution d a ε Z‖ ∂μ) (𝓝[>] 0)
      (𝓝 (∫ Z in closedBall (0 : E) R, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun Z => 2 * ‖fundamentalSolution d a ‖Z‖‖ + |fundamentalSolution d a √(R ^ 2 + 1)|)
      ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hΓ.aestronglyMeasurable.sub (contDiff_regularizedFundamentalSolution (n := 0)
        hε).continuous.aestronglyMeasurable).norm
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (Measure.ae_ne μ 0)] with Z hZ hZ₀
      have h := abs_regularizedFundamentalSolution_le hd ha hε.1 hε.2 hZ₀
        (mem_closedBall_zero_iff.mp hZ)
      rw [norm_norm]
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith
    · exact (hΓ.norm.const_mul 2).add (integrableOn_const measure_closedBall_lt_top.ne)
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne μ 0)] with Z hZ₀
      simpa using ((tendsto_regularizedFundamentalSolution (d := d) (a := a) hZ₀).const_sub
        (fundamentalSolution d a ‖Z‖)).norm
  rwa [integral_zero] at key

/-- **Continuity of the Newtonian potential** of a bounded measurable density with compact
support. -/
theorem continuous_newtonPotential_of_finrank_eq (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (ha : 0 < a) {σ : E → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) :
    Continuous fun X => ∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ := by
  have hσi : Integrable σ μ := integrable_of_bound hσ hσb hσc
  obtain ⟨C, hC⟩ := hσb
  have hC₀ : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  obtain ⟨Rσ, hRσ⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  have hΓ := locallyIntegrable_fundamentalSolution_of_finrank_eq (μ := μ) (a := a) hd hE
  have key : ∀ R₀ : ℝ, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ X : E, ‖X‖ ≤ R₀ →
      dist (∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ)
        (∫ Y, fundamentalSolution d a √(‖X - Y‖ ^ 2 + ε ^ 2) * σ Y ∂μ) ≤
      C * ∫ Z in closedBall (0 : E) (R₀ + Rσ),
        ‖fundamentalSolution d a ‖Z‖ - regularizedFundamentalSolution d a ε Z‖ ∂μ := by
    intro R₀ ε hε X hX
    have hIε : LocallyIntegrable (fun Z : E => fundamentalSolution d a √(‖Z‖ ^ 2 + ε ^ 2)) μ :=
      ((continuous_regularizedProfile hε.1).comp continuous_norm).locallyIntegrable
    set h := (closedBall (0 : E) (R₀ + Rσ)).indicator fun Z : E =>
      ‖fundamentalSolution d a ‖Z‖ - regularizedFundamentalSolution d a ε Z‖
    have hh : Integrable h μ := (integrable_indicator_iff measurableSet_closedBall).2
      ((hΓ.integrableOn_isCompact (isCompact_closedBall _ _)).sub
        (hIε.integrableOn_isCompact (isCompact_closedBall _ _))).norm
    rw [dist_eq_norm, ← integral_sub (integrable_radial_mul hΓ hσ ⟨C, hC⟩ hσc X)
      (integrable_radial_mul (k := fun r => fundamentalSolution d a √(r ^ 2 + ε ^ 2)) hIε hσ
        ⟨C, hC⟩ hσc X), ← integral_indicator measurableSet_closedBall,
      ← integral_sub_right_eq_self h X, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hh.comp_sub_right X).const_mul C)
      (Eventually.of_forall fun Y => ?_)
    have hh₀ : 0 ≤ h (Y - X) := indicator_nonneg (fun _ _ => norm_nonneg _) _
    by_cases hY : σ Y = 0
    · simp only [hY, mul_zero, sub_zero, norm_zero]
      positivity
    · have hYR : ‖Y‖ ≤ Rσ := mem_closedBall_zero_iff.mp (hRσ (subset_tsupport σ hY))
      have hmem : Y - X ∈ closedBall (0 : E) (R₀ + Rσ) :=
        mem_closedBall_zero_iff.mpr ((norm_sub_le Y X).trans (by linarith))
      simp only [h, indicator_of_mem hmem, regularizedFundamentalSolution, norm_sub_rev Y X]
      rw [← sub_mul, norm_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).trans_le (hC Y)) (norm_nonneg _)
  refine TendstoLocallyUniformly.continuous (p := 𝓝[>] (0 : ℝ))
    (F := fun ε X => ∫ Y, fundamentalSolution d a √(‖X - Y‖ ^ 2 + ε ^ 2) * σ Y ∂μ) ?_ ?_
  · rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    have hlim := (tendsto_setIntegral_norm_sub_regularizedFundamentalSolution (μ := μ) hd hE ha
      (R₀ + Rσ)).const_mul C
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hη), Ioc_mem_nhdsGT one_pos] with ε h₁ h₂ X hX
    exact (key R₀ ε h₂ X (mem_closedBall_zero_iff.mp (hR₀ hX))).trans_lt h₁
  · refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact continuous_integral_radial_mul (k := fun r => fundamentalSolution d a √(r ^ 2 + ε ^ 2))
      (continuous_regularizedProfile hε) hσ hσi hσc

/-! ### Behaviour at infinity -/

/-- Algebraic core of `tendsto_newtonPotential_sub_of_finrank_eq`. -/
private lemma decay_aux {R S κ m : ℝ} {n : ℕ} (hR : 0 ≤ R) (hS : 0 ≤ S) (hκ : 0 < κ)
    (hm : 1 ≤ m) (hn : n ≠ 0) : R / (κ * m ^ n) * S ≤ R * S / κ / m := by
  have hm₀ : 0 < m := by linarith
  rw [div_mul_eq_mul_div, div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hm hn) hκ.le)

/-- **Behaviour at infinity of the Newtonian potential**: `Γ ⋆ σ - (∫ σ) Γ → 0` at infinity. -/
theorem tendsto_newtonPotential_sub_of_finrank_eq (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (ha : 0 < a) {σ : E → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) :
    Tendsto (fun X => (∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ) -
      (∫ Y, σ Y ∂μ) * fundamentalSolution d a ‖X‖) (cocompact E) (𝓝 0) := by
  have hσi : Integrable σ μ := integrable_of_bound hσ hσb hσc
  have hΓ := locallyIntegrable_fundamentalSolution_of_finrank_eq (μ := μ) (a := a) hd hE
  obtain ⟨R, hR₀, hR⟩ := hσc.isCompact.isBounded.subset_closedBall_lt 0 (0 : E)
  have hκ : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hS : 0 ≤ ∫ Y, |σ Y| ∂μ := integral_nonneg fun _ => abs_nonneg _
  refine squeeze_zero_norm' (a := fun X : E =>
    R * (∫ Y, |σ Y| ∂μ) / ((d : ℝ) * unitBallVolume d * a) / (‖X‖ - R)) ?_ ?_
  · filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 1)] with X hX
    have hm : 1 ≤ ‖X‖ - R := by linarith
    have hm₀ : 0 < ‖X‖ - R := by linarith
    have hdiff : (∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ) -
        (∫ Y, σ Y ∂μ) * fundamentalSolution d a ‖X‖ =
        ∫ Y, (fundamentalSolution d a ‖X - Y‖ - fundamentalSolution d a ‖X‖) * σ Y ∂μ := by
      rw [show (∫ Y, σ Y ∂μ) * fundamentalSolution d a ‖X‖ =
          ∫ Y, fundamentalSolution d a ‖X‖ * σ Y ∂μ by rw [integral_const_mul, mul_comm],
        ← integral_sub (integrable_radial_mul hΓ hσ hσb hσc X) (hσi.const_mul _)]
      congr 1
      funext Y
      ring
    rw [hdiff]
    calc ‖∫ Y, (fundamentalSolution d a ‖X - Y‖ - fundamentalSolution d a ‖X‖) * σ Y ∂μ‖
        ≤ ∫ Y, R / ((d : ℝ) * unitBallVolume d * a * (‖X‖ - R) ^ (d - 1)) * |σ Y| ∂μ := by
          refine norm_integral_le_of_norm_le (hσi.abs.const_mul _)
            (Eventually.of_forall fun Y => ?_)
          by_cases hY : σ Y = 0
          · simp [hY]
          have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
          have h₁ : ‖X‖ - R ≤ ‖X - Y‖ := by linarith [norm_sub_norm_le X Y]
          have h₂ : |‖X - Y‖ - ‖X‖| ≤ ‖Y‖ := by
            simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (X - Y) X
          have hL := abs_fundamentalSolution_sub_le (a := a) (s := ‖X‖) hd ha hm₀ h₁
            (by linarith)
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_right (hL.trans ?_) (abs_nonneg _)
          gcongr
          linarith
      _ = R / ((d : ℝ) * unitBallVolume d * a * (‖X‖ - R) ^ (d - 1)) * ∫ Y, |σ Y| ∂μ :=
          integral_const_mul _ _
      _ ≤ R * (∫ Y, |σ Y| ∂μ) / ((d : ℝ) * unitBallVolume d * a) / (‖X‖ - R) :=
          decay_aux hR₀.le hS hκ hm (by omega)
  · exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (-R) tendsto_norm_cocompact_atTop)

/-! ### The Newtonian potential on `ℝ^d` -/

/-- The Newtonian potential `(Γ ⋆ σ)(X) = ∫ Γ(|X - Y|) σ(Y) dY` of a density `σ` on `ℝ^d`. -/
noncomputable def newtonPotential (d : ℕ) (a : ℝ) (σ : Space d → ℝ) (X : Space d) : ℝ :=
  ∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y

variable {σ : Space d → ℝ}

/-- The Newtonian potential of a bounded measurable density with compact support is
continuous. -/
theorem continuous_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Continuous (newtonPotential d a σ) :=
  continuous_newtonPotential_of_finrank_eq hd finrank_euclideanSpace_fin ha hσ hσb hσc

/-- **Weak equation for the Newtonian potential**: `-a Δ (Γ ⋆ σ) = σ` in the sense of
distributions on `ℝ^d`. -/
theorem integral_newtonPotential_mul_laplacian (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) {φ : Space d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, newtonPotential d a σ X * (a * Δ φ X) = -∫ X, σ X * φ X :=
  integral_newtonPotential_mul_laplacian_of_finrank_eq hd finrank_euclideanSpace_fin rfl ha hσ
    hσb hσc (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc

/-- **Behaviour at infinity of the Newtonian potential**: `Γ ⋆ σ - (∫ σ) Γ → 0` at infinity
in `ℝ^d`. -/
theorem tendsto_newtonPotential_sub (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Tendsto (fun X => newtonPotential d a σ X - (∫ Y, σ Y) * fundamentalSolution d a ‖X‖)
      (cocompact (Space d)) (𝓝 0) :=
  tendsto_newtonPotential_sub_of_finrank_eq hd finrank_euclideanSpace_fin ha hσ hσb hσc

end SandpileBall
