import SandpilePercolationBall.Continuum.NewtonPotential
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The Newtonian potential is continuously differentiable

For a density `σ : ℝ^d → ℝ`, bounded, measurable and with compact support, `d ≥ 2` and `a > 0`,
the Newtonian potential `N = newtonPotential d a σ` is of class `C¹`, and its gradient is obtained
by differentiating under the integral sign:

* `hasFDerivAt_newtonPotential`: `∇N(X) = ∫ ∇Γ(X - Y) σ(Y) dY`, where
  `∇Γ(x) = gradFundamentalSolution d a x = -x / (d ω_d a |x|^d)`, so that
  `|∇Γ(x)| = |x|^{1-d} / (d ω_d a)` (`norm_gradFundamentalSolution`);
* `continuous_fderiv_newtonPotential` and `contDiff_one_newtonPotential`.

The versions for a general real inner product space `E` of dimension `d` with an additive Haar
measure carry the suffix `_of_finrank_eq`.

## Proof

The regularized kernels `Γ_ε(X) = Γ(√(|X|² + ε²))` are smooth with bounded gradients
`∇Γ_ε(x) = -x / (d ω_d a (|x|² + ε²)^{d/2})`, so their potentials `N_ε` can be differentiated under
the integral sign. As `ε → 0⁺`, `Γ_ε → Γ` and `∇Γ_ε → ∇Γ` in `L¹` on every ball (dominated
convergence, with `|∇Γ_ε| ≤ |∇Γ|` and `|∇Γ|` locally integrable), hence `N_ε → N` and
`∇N_ε → ∫ ∇Γ(· - Y) σ(Y) dY` uniformly on compact sets. The limit of the derivatives is the
derivative of the limit (`hasFDerivAt_of_tendstoUniformlyOnFilter`), and it is continuous as a
locally uniform limit of continuous functions.
-/

open MeasureTheory Real Set Filter Topology Metric Module InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The gradients of the kernels -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient `∇Γ_ε(x) = -x / (d ω_d a (|x|² + ε²)^{d/2})` of the regularized fundamental
solution `regularizedFundamentalSolution d a ε`. -/
noncomputable def gradRegularizedFundamentalSolution (d : ℕ) (a ε : ℝ) (x : E) : E :=
  (-(d * unitBallVolume d * a * √(‖x‖ ^ 2 + ε ^ 2) ^ d)⁻¹) • x

/-- The gradient `∇Γ(x) = -x / (d ω_d a |x|^d)` of the fundamental solution `x ↦ Γ(|x|)`, with
the value `0` at the origin. -/
noncomputable def gradFundamentalSolution (d : ℕ) (a : ℝ) (x : E) : E :=
  (-(d * unitBallVolume d * a * ‖x‖ ^ d)⁻¹) • x

omit [InnerProductSpace ℝ E] in
theorem regularizedFundamentalSolution_zero (x : E) :
    regularizedFundamentalSolution d a 0 x = fundamentalSolution d a ‖x‖ := by
  simp [regularizedFundamentalSolution]

theorem gradRegularizedFundamentalSolution_zero (x : E) :
    gradRegularizedFundamentalSolution d a 0 x = gradFundamentalSolution d a x := by
  simp [gradRegularizedFundamentalSolution, gradFundamentalSolution]

/-- The constant `d ω_d a` is positive. -/
theorem natCast_mul_unitBallVolume_mul_pos (hd : 1 ≤ d) (ha : 0 < a) :
    0 < (d : ℝ) * unitBallVolume d * a := by
  have := unitBallVolume_pos d
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  positivity

/-- The derivative of the regularized fundamental solution is `v ↦ ⟪∇Γ_ε(x), v⟫`. -/
theorem hasFDerivAt_regularizedFundamentalSolution (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (regularizedFundamentalSolution d a ε)
      (innerSL ℝ (gradRegularizedFundamentalSolution d a ε x)) x := by
  have hdiff : DifferentiableAt ℝ (regularizedFundamentalSolution (E := E) d a ε) x :=
    (contDiff_regularizedFundamentalSolution (n := 1) hε).differentiable one_ne_zero x
  convert hdiff.hasFDerivAt using 1
  ext v
  rw [fderiv_regularizedFundamentalSolution_apply hd hε, innerSL_apply_apply,
    gradRegularizedFundamentalSolution, real_inner_smul_left, real_inner_comm x v]
  ring

theorem norm_gradRegularizedFundamentalSolution (hd : 1 ≤ d) (ha : 0 < a) (ε : ℝ) (x : E) :
    ‖gradRegularizedFundamentalSolution d a ε x‖ =
      ‖x‖ / (d * unitBallVolume d * a * √(‖x‖ ^ 2 + ε ^ 2) ^ d) := by
  have hc := natCast_mul_unitBallVolume_mul_pos hd ha
  rw [gradRegularizedFundamentalSolution, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), inv_mul_eq_div]

/-- `|∇Γ(x)| = |x|^{1-d} / (d ω_d a)`. -/
theorem norm_gradFundamentalSolution (hd : 2 ≤ d) (ha : 0 < a) (x : E) :
    ‖gradFundamentalSolution d a x‖ = (d * unitBallVolume d * a * ‖x‖ ^ (d - 1))⁻¹ := by
  have hc := natCast_mul_unitBallVolume_mul_pos (by omega : 1 ≤ d) ha
  rw [← gradRegularizedFundamentalSolution_zero, norm_gradRegularizedFundamentalSolution
    (by omega) ha]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [show d - 1 ≠ 0 by omega]
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rw [show √(‖x‖ ^ 2 + 0 ^ 2) = ‖x‖ by simp, Nat.add_sub_cancel, pow_succ]
    field_simp

/-- Algebraic core of `norm_gradRegularizedFundamentalSolution_le_of_pos`. -/
private lemma div_le_inv_aux {c t ρ ε : ℝ} {n : ℕ} (hc : 0 < c) (hε : 0 < ε)
    (htρ : t ≤ ρ) (hερ : ε ≤ ρ) : t / (c * ρ ^ (n + 1)) ≤ (c * ε ^ n)⁻¹ := by
  have hρ : 0 < ρ := hε.trans_le hερ
  calc t / (c * ρ ^ (n + 1)) ≤ ρ / (c * ρ ^ (n + 1)) := by gcongr
    _ = (c * ρ ^ n)⁻¹ := by rw [pow_succ]; field_simp
    _ ≤ (c * ε ^ n)⁻¹ := by gcongr

/-- `|∇Γ_ε| ≤ |∇Γ|`. -/
theorem norm_gradRegularizedFundamentalSolution_le (hd : 1 ≤ d) (ha : 0 < a) (ε : ℝ) (x : E) :
    ‖gradRegularizedFundamentalSolution d a ε x‖ ≤ ‖gradFundamentalSolution d a x‖ := by
  have hc := natCast_mul_unitBallVolume_mul_pos hd ha
  rw [← gradRegularizedFundamentalSolution_zero, norm_gradRegularizedFundamentalSolution hd ha,
    norm_gradRegularizedFundamentalSolution hd ha,
    show √(‖x‖ ^ 2 + 0 ^ 2) = ‖x‖ by simp]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine div_le_div_of_nonneg_left (norm_nonneg x) (by positivity) ?_
    gcongr
    exact le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))

/-- For `ε > 0`, `|∇Γ_ε| ≤ 1 / (d ω_d a ε^{d-1})` everywhere. -/
theorem norm_gradRegularizedFundamentalSolution_le_of_pos (hd : 1 ≤ d) (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) (x : E) :
    ‖gradRegularizedFundamentalSolution d a ε x‖ ≤ (d * unitBallVolume d * a * ε ^ (d - 1))⁻¹ := by
  have hc := natCast_mul_unitBallVolume_mul_pos hd ha
  rw [norm_gradRegularizedFundamentalSolution hd ha]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  exact div_le_inv_aux hc hε
    (le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε)))
    (le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)))

theorem continuous_gradRegularizedFundamentalSolution (hd : 1 ≤ d) (ha : 0 < a) {ε : ℝ}
    (hε : 0 < ε) : Continuous (gradRegularizedFundamentalSolution (E := E) d a ε) := by
  have hc := natCast_mul_unitBallVolume_mul_pos hd ha
  have h : Continuous fun x : E => (d : ℝ) * unitBallVolume d * a * √(‖x‖ ^ 2 + ε ^ 2) ^ d :=
    continuous_const.mul ((((continuous_norm.pow 2).add continuous_const).sqrt).pow d)
  exact (h.inv₀ fun x => (mul_pos hc (pow_pos (sqrt_pos.2 (by positivity)) d)).ne').neg.smul
    continuous_id

/-- Away from the origin, `∇Γ_ε(x) → ∇Γ(x)` as `ε → 0⁺`. -/
theorem tendsto_gradRegularizedFundamentalSolution (hd : 1 ≤ d) (ha : 0 < a) {x : E}
    (hx : x ≠ 0) :
    Tendsto (fun ε => gradRegularizedFundamentalSolution d a ε x) (𝓝[>] 0)
      (𝓝 (gradFundamentalSolution d a x)) := by
  have hc := natCast_mul_unitBallVolume_mul_pos hd ha
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  rw [← gradRegularizedFundamentalSolution_zero]
  have h : ContinuousAt (fun ε : ℝ => (d : ℝ) * unitBallVolume d * a * √(‖x‖ ^ 2 + ε ^ 2) ^ d)
      0 := by fun_prop
  refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
  exact (h.inv₀ (mul_pos hc (pow_pos (sqrt_pos.2 (by positivity)) d)).ne').neg.smul
    continuousAt_const

end Kernel

/-! ### Potentials of locally integrable kernels -/

section Potential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A bounded measurable density with compact support is integrable. -/
theorem integrable_of_aestronglyMeasurable_of_abs_le {σ : E → ℝ} (hσ : AEStronglyMeasurable σ μ)
    {C : ℝ} (hσb : ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) [IsFiniteMeasureOnCompacts μ] :
    Integrable σ μ := by
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport σ)]
  have : IsFiniteMeasure (μ.restrict (tsupport σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hσc.isCompact.measure_lt_top⟩
  exact Integrable.of_bound hσ.restrict C
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hσb Y))

/-- For a locally integrable kernel `k` and a bounded density `σ` with compact support,
`Y ↦ σ(Y) k(X - Y)` is integrable. -/
theorem integrable_smul_comp_sub {k : E → F} (hk : LocallyIntegrable k μ) {σ : E → ℝ}
    (hσ : AEStronglyMeasurable σ μ) {C : ℝ} (hσb : ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ)
    (X : E) : Integrable (fun Y => σ Y • k (X - Y)) μ := by
  obtain ⟨R, hR⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  set g := (closedBall (0 : E) (‖X‖ + R)).indicator k
  have hg : Integrable g μ := (integrable_indicator_iff measurableSet_closedBall).2
    (hk.integrableOn_isCompact (isCompact_closedBall 0 _))
  have h := (hg.comp_sub_left X).bdd_smul C hσ
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hσb Y))
  refine h.congr (Eventually.of_forall fun Y => ?_)
  by_cases hY : σ Y = 0
  · simp [hY]
  · have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
    have hmem : X - Y ∈ closedBall (0 : E) (‖X‖ + R) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le X Y).trans (by linarith))
    simp [g, indicator_of_mem hmem]

/-- The potentials of two locally integrable kernels differ by at most `C` times the `L¹` distance
of the kernels on a ball. -/
theorem norm_integral_smul_comp_sub_sub_le {k₁ k₂ : E → F} (hk₁ : LocallyIntegrable k₁ μ)
    (hk₂ : LocallyIntegrable k₂ μ) {σ : E → ℝ} (hσ : AEStronglyMeasurable σ μ) {C R R₀ : ℝ}
    (hσb : ∀ Y, |σ Y| ≤ C) (hσR : ∀ Y, σ Y ≠ 0 → ‖Y‖ ≤ R) {X : E} (hX : ‖X‖ ≤ R₀) :
    ‖∫ Y, σ Y • k₁ (X - Y) ∂μ - ∫ Y, σ Y • k₂ (X - Y) ∂μ‖ ≤
      C * ∫ z in closedBall (0 : E) (R₀ + R), ‖k₁ z - k₂ z‖ ∂μ := by
  have hσc : HasCompactSupport σ := HasCompactSupport.intro (isCompact_closedBall (0 : E) R)
    fun Y hY => by_contra fun h => hY (mem_closedBall_zero_iff.mpr (hσR Y h))
  set h := (closedBall (0 : E) (R₀ + R)).indicator fun z => ‖k₁ z - k₂ z‖
  have hh : Integrable h μ := (integrable_indicator_iff measurableSet_closedBall).2
    ((hk₁.integrableOn_isCompact (isCompact_closedBall _ _)).sub
      (hk₂.integrableOn_isCompact (isCompact_closedBall _ _))).norm
  rw [← integral_sub (integrable_smul_comp_sub hk₁ hσ hσb hσc X)
    (integrable_smul_comp_sub hk₂ hσ hσb hσc X), ← integral_indicator measurableSet_closedBall,
    ← integral_sub_left_eq_self h μ X, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hh.comp_sub_left X).const_mul C)
    (Eventually.of_forall fun Y => ?_)
  have hh₀ : 0 ≤ h (X - Y) := indicator_nonneg (fun _ _ => norm_nonneg _) _
  by_cases hY : σ Y = 0
  · simp only [hY, zero_smul, sub_zero, norm_zero]
    exact mul_nonneg ((abs_nonneg _).trans (hσb Y)) hh₀
  · have hYR := hσR Y hY
    have hmem : X - Y ∈ closedBall (0 : E) (R₀ + R) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le X Y).trans (by linarith))
    simp only [h, indicator_of_mem hmem, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hσb Y) (norm_nonneg _)

/-- If kernels `k i` converge to `k₀` in `L¹` on every ball, their potentials converge locally
uniformly. -/
theorem tendstoLocallyUniformly_integral_smul_comp_sub {ι : Type*} {l : Filter ι}
    {k : ι → E → F} {k₀ : E → F} (hk : ∀ᶠ i in l, LocallyIntegrable (k i) μ)
    (hk₀ : LocallyIntegrable k₀ μ)
    (hlim : ∀ R, Tendsto (fun i => ∫ z in closedBall (0 : E) R, ‖k₀ z - k i z‖ ∂μ) l (𝓝 0))
    {σ : E → ℝ} (hσ : AEStronglyMeasurable σ μ) {C : ℝ} (hσb : ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) :
    TendstoLocallyUniformly (fun i X => ∫ Y, σ Y • k i (X - Y) ∂μ)
      (fun X => ∫ Y, σ Y • k₀ (X - Y) ∂μ) l := by
  obtain ⟨R, hR⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : E)
  have hσR : ∀ Y, σ Y ≠ 0 → ‖Y‖ ≤ R := fun Y hY =>
    mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E)
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have h := (hlim (R₀ + R)).const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hη), hk] with i h₁ h₂ X hX
  rw [dist_eq_norm]
  exact (norm_integral_smul_comp_sub_sub_le hk₀ h₂ hσ hσb hσR
    (mem_closedBall_zero_iff.mp (hR₀ hX))).trans_lt h₁

end Potential

/-! ### Differentiability of the potentials -/

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The gradient `∇Γ` of the fundamental solution is locally integrable. -/
theorem locallyIntegrable_gradFundamentalSolution (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (ha : 0 < a) : LocallyIntegrable (gradFundamentalSolution (E := E) d a) μ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hc := natCast_mul_unitBallVolume_mul_pos (by omega : 1 ≤ d) ha
  have hmeas : AEStronglyMeasurable (gradFundamentalSolution (E := E) d a) μ := by
    unfold gradFundamentalSolution
    fun_prop
  refine (locallyIntegrable_iff).2 fun K hK => ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  refine IntegrableOn.mono_set ?_ hR
  refine (integrable_norm_iff hmeas.restrict).1 ?_
  have h := (integrableOn_fun_norm_addHaar μ
    (f := fun r : ℝ => ((d : ℝ) * unitBallVolume d * a * r ^ (d - 1))⁻¹) (r := R)).2 ?_
  · exact h.congr_fun (fun x _ => (norm_gradFundamentalSolution hd ha x).symm) measurableSet_ball
  · rw [hE]
    refine (integrableOn_const (C := ((d : ℝ) * unitBallVolume d * a)⁻¹)
      measure_Ioo_lt_top.ne).congr_fun (fun r hr => ?_) measurableSet_Ioo
    have hr : 0 < r := hr.1
    rw [smul_eq_mul]
    field_simp

/-- The regularized gradients converge to `∇Γ` in `L¹` on every ball. -/
theorem tendsto_setIntegral_norm_sub_gradRegularizedFundamentalSolution (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) (R : ℝ) :
    Tendsto (fun ε => ∫ z in closedBall (0 : E) R,
      ‖gradFundamentalSolution d a z - gradRegularizedFundamentalSolution d a ε z‖ ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hG := (locallyIntegrable_gradFundamentalSolution (μ := μ) hd hE ha).integrableOn_isCompact
    (isCompact_closedBall (0 : E) R)
  have key : Tendsto (fun ε => ∫ z in closedBall (0 : E) R,
      ‖gradFundamentalSolution d a z - gradRegularizedFundamentalSolution d a ε z‖ ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z in closedBall (0 : E) R, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 * ‖gradFundamentalSolution d a z‖) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hG.aestronglyMeasurable.sub (continuous_gradRegularizedFundamentalSolution
        (d := d) (by omega) ha hε).aestronglyMeasurable).norm
    · refine Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_
      rw [norm_norm]
      have := norm_gradRegularizedFundamentalSolution_le (d := d) (by omega) ha ε z
      calc ‖gradFundamentalSolution d a z - gradRegularizedFundamentalSolution d a ε z‖
          ≤ ‖gradFundamentalSolution d a z‖ + ‖gradRegularizedFundamentalSolution d a ε z‖ :=
            norm_sub_le _ _
        _ ≤ 2 * ‖gradFundamentalSolution d a z‖ := by linarith
    · exact hG.norm.const_mul 2
    · filter_upwards [ae_restrict_of_ae (Measure.ae_ne μ 0)] with z hz
      simpa using ((tendsto_gradRegularizedFundamentalSolution (d := d) (by omega) ha hz).const_sub
        (gradFundamentalSolution d a z)).norm
  rwa [integral_zero] at key

/-- The potential of the regularized kernel is differentiable, with gradient
`∫ ∇Γ_ε(X - Y) σ(Y) dY`. -/
theorem hasFDerivAt_integral_smul_regularizedFundamentalSolution (hd : 2 ≤ d) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) {σ : E → ℝ} (hσ : AEStronglyMeasurable σ μ) {C : ℝ}
    (hσb : ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : E) :
    HasFDerivAt (fun X => ∫ Y, σ Y • regularizedFundamentalSolution d a ε (X - Y) ∂μ)
      (innerSL ℝ (∫ Y, σ Y • gradRegularizedFundamentalSolution d a ε (X - Y) ∂μ)) X := by
  have hgc := continuous_gradRegularizedFundamentalSolution (E := E) (d := d) (by omega) ha hε
  have hint : ∀ X, Integrable (fun Y => σ Y • regularizedFundamentalSolution d a ε (X - Y)) μ :=
    integrable_smul_comp_sub
      (contDiff_regularizedFundamentalSolution (n := 0) hε).continuous.locallyIntegrable hσ hσb
      hσc
  have hintG : Integrable (fun Y => σ Y • gradRegularizedFundamentalSolution d a ε (X - Y)) μ :=
    integrable_smul_comp_sub hgc.locallyIntegrable hσ hσb hσc X
  have hσi := integrable_of_aestronglyMeasurable_of_abs_le hσ hσb hσc
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ) (x₀ := X)
    (F := fun X Y => σ Y • regularizedFundamentalSolution d a ε (X - Y))
    (F' := fun X Y => σ Y • innerSL ℝ (gradRegularizedFundamentalSolution d a ε (X - Y)))
    (bound := fun Y => (d * unitBallVolume d * a * ε ^ (d - 1))⁻¹ * |σ Y|) univ_mem
    (Eventually.of_forall fun X => (hint X).aestronglyMeasurable) (hint X)
    (hσ.smul ((innerSL ℝ).continuous.comp
      (hgc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun Y X' _ => ?_) (hσi.abs.const_mul _)
    (Eventually.of_forall fun Y X' _ => ?_)
  · convert h using 1
    rw [← (innerSL ℝ).integral_comp_comm hintG]
    simp only [map_smul]
  · rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (norm_gradRegularizedFundamentalSolution_le_of_pos (by omega) ha hε _) (abs_nonneg _)
  · have h2 : HasFDerivAt (fun x : E => x - Y) (ContinuousLinearMap.id ℝ E) X' :=
      (hasFDerivAt_id X').sub_const Y
    have h1 := (hasFDerivAt_regularizedFundamentalSolution (a := a) hd hε (X' - Y)).comp X' h2
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (σ Y)

/-- For `ε > 0`, the gradient `∫ ∇Γ_ε(X - Y) σ(Y) dY` of the regularized potential is
continuous. -/
theorem continuous_integral_smul_gradRegularizedFundamentalSolution (hd : 1 ≤ d) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) {σ : E → ℝ} (hσ : AEStronglyMeasurable σ μ) {C : ℝ}
    (hσb : ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Continuous fun X => ∫ Y, σ Y • gradRegularizedFundamentalSolution d a ε (X - Y) ∂μ := by
  have hgc := continuous_gradRegularizedFundamentalSolution (E := E) hd ha hε
  have hσi := integrable_of_aestronglyMeasurable_of_abs_le hσ hσb hσc
  refine continuous_of_dominated
    (bound := fun Y => (d * unitBallVolume d * a * ε ^ (d - 1))⁻¹ * ‖σ Y‖)
    (fun X => hσ.smul (hgc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun X => Eventually.of_forall fun Y => ?_) (hσi.norm.const_mul _)
    (Eventually.of_forall fun Y => continuous_const.smul (hgc.comp
      (continuous_id.sub continuous_const)))
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (norm_gradRegularizedFundamentalSolution_le_of_pos hd ha hε _) (norm_nonneg _)

variable {σ : E → ℝ}

/-- The gradients of the regularized potentials converge locally uniformly to
`∫ ∇Γ(X - Y) σ(Y) dY`. -/
theorem tendstoLocallyUniformly_integral_smul_gradRegularizedFundamentalSolution (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) (hσ : AEStronglyMeasurable σ μ) {C : ℝ}
    (hσb : ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    TendstoLocallyUniformly
      (fun ε X => ∫ Y, σ Y • gradRegularizedFundamentalSolution d a ε (X - Y) ∂μ)
      (fun X => ∫ Y, σ Y • gradFundamentalSolution d a (X - Y) ∂μ) (𝓝[>] 0) := by
  refine tendstoLocallyUniformly_integral_smul_comp_sub ?_
    (locallyIntegrable_gradFundamentalSolution hd hE ha)
    (tendsto_setIntegral_norm_sub_gradRegularizedFundamentalSolution hd hE ha) hσ hσb hσc
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (continuous_gradRegularizedFundamentalSolution (d := d) (by omega) ha hε).locallyIntegrable

/-- The gradient `∫ ∇Γ(X - Y) σ(Y) dY` of the Newtonian potential is continuous. -/
theorem continuous_integral_smul_gradFundamentalSolution_of_finrank_eq (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) (hσ : AEStronglyMeasurable σ μ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Continuous fun X => ∫ Y, σ Y • gradFundamentalSolution d a (X - Y) ∂μ := by
  obtain ⟨C, hC⟩ := hσb
  refine (tendstoLocallyUniformly_integral_smul_gradRegularizedFundamentalSolution hd hE ha hσ
    hC hσc).continuous (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact continuous_integral_smul_gradRegularizedFundamentalSolution (d := d) (by omega) ha hε hσ hC
    hσc

/-- **Differentiability of the Newtonian potential**: the gradient of `Γ ⋆ σ` is
`∫ ∇Γ(X - Y) σ(Y) dY`. -/
theorem hasFDerivAt_integral_fundamentalSolution_mul_of_finrank_eq (hd : 2 ≤ d)
    (hE : finrank ℝ E = d) (ha : 0 < a) (hσ : AEStronglyMeasurable σ μ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : E) :
    HasFDerivAt (fun X => ∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ)
      (innerSL ℝ (∫ Y, σ Y • gradFundamentalSolution d a (X - Y) ∂μ)) X := by
  obtain ⟨C, hC⟩ := hσb
  have hpot : TendstoLocallyUniformly
      (fun ε X => ∫ Y, σ Y • regularizedFundamentalSolution d a ε (X - Y) ∂μ)
      (fun X => ∫ Y, σ Y • fundamentalSolution d a ‖X - Y‖ ∂μ) (𝓝[>] 0) := by
    refine tendstoLocallyUniformly_integral_smul_comp_sub ?_
      (locallyIntegrable_fundamentalSolution_of_finrank_eq hd hE)
      (tendsto_setIntegral_norm_sub_regularizedFundamentalSolution hd hE ha) hσ hC hσc
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (contDiff_regularizedFundamentalSolution (n := 0) hε).continuous.locallyIntegrable
  have hgrad := (innerSL ℝ (E := E)).uniformContinuous.comp_tendstoLocallyUniformly
    (tendstoLocallyUniformly_integral_smul_gradRegularizedFundamentalSolution hd hE ha hσ hC hσc)
  have h := hasFDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ)) (x := X)
    (tendstoLocallyUniformly_iff_filter.1 hgrad X) ?_
    (Eventually.of_forall fun y => hpot.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
  · have hfun : (fun X => ∫ Y, fundamentalSolution d a ‖X - Y‖ * σ Y ∂μ) =
        fun X => ∫ Y, σ Y • fundamentalSolution d a ‖X - Y‖ ∂μ := by
      funext Z
      exact integral_congr_ae (Eventually.of_forall fun Y => by simp [mul_comm])
    rw [hfun]
    exact h
  · filter_upwards [prod_mem_prod self_mem_nhdsWithin univ_mem] with p hp
    exact hasFDerivAt_integral_smul_regularizedFundamentalSolution hd ha hp.1 hσ hC hσc p.2

end Derivative

/-! ### The Newtonian potential on `ℝ^d` -/

variable {σ : Space d → ℝ}

/-- **The Newtonian potential is differentiable**, with gradient
`∇N(X) = ∫ ∇Γ(X - Y) σ(Y) dY`. -/
theorem hasFDerivAt_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : Space d) :
    HasFDerivAt (newtonPotential d a σ)
      (innerSL ℝ (∫ Y, σ Y • gradFundamentalSolution d a (X - Y))) X :=
  hasFDerivAt_integral_fundamentalSolution_mul_of_finrank_eq hd finrank_euclideanSpace_fin ha
    hσ.aestronglyMeasurable hσb hσc X

theorem fderiv_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : Space d) :
    fderiv ℝ (newtonPotential d a σ) X =
      innerSL ℝ (∫ Y, σ Y • gradFundamentalSolution d a (X - Y)) :=
  (hasFDerivAt_newtonPotential hd ha hσ hσb hσc X).fderiv

/-- The gradient `∫ ∇Γ(X - Y) σ(Y) dY` of the Newtonian potential on `ℝ^d` is continuous. -/
theorem continuous_integral_smul_gradFundamentalSolution (hd : 2 ≤ d) (ha : 0 < a)
    (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Continuous fun X => ∫ Y, σ Y • gradFundamentalSolution d a (X - Y) :=
  continuous_integral_smul_gradFundamentalSolution_of_finrank_eq hd finrank_euclideanSpace_fin ha
    hσ.aestronglyMeasurable hσb hσc

/-- **The derivative of the Newtonian potential is continuous.** -/
theorem continuous_fderiv_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Continuous (fderiv ℝ (newtonPotential d a σ)) := by
  rw [funext (fderiv_newtonPotential hd ha hσ hσb hσc)]
  exact (innerSL ℝ).continuous.comp (continuous_integral_smul_gradFundamentalSolution hd ha hσ hσb
    hσc)

/-- **The Newtonian potential is `C¹`.** -/
theorem contDiff_one_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    ContDiff ℝ 1 (newtonPotential d a σ) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, (innerSL ℝ).continuous.comp
    (continuous_integral_smul_gradFundamentalSolution hd ha hσ hσb hσc),
    hasFDerivAt_newtonPotential hd ha hσ hσb hσc⟩

end SandpileBall
