/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/LebesguePointsL2.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar


set_option maxSynthPendingDepth 3

/-!
# Lebesgue points in `L²`

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let `F` be
a finite-dimensional real normed space. Mathlib proves that almost every point is an `L¹` Lebesgue
point of a locally integrable function (`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`, for
closed balls). This file proves:

* the same statement for open balls (`ae_tendsto_average_norm_sub_ball`);
* for an almost everywhere strongly measurable `f : E → F` with `‖f‖²` locally integrable, almost
  every point is an `L²` Lebesgue point: `⨍_{B_r(x)} ‖f y - f x‖² → 0` as `r → 0⁺`
  (`ae_tendsto_average_sq_norm_sub_ball`), also written with `(μ.real (ball x r))⁻¹ * ∫`, and for
  closed balls;
* the `L¹` version `⨍_{B_r(x)} ‖f y - f x‖ → 0` for such `f`.

The proof applies the scalar `L¹` statement to `y ↦ ‖f y - c‖²` for `c` in a countable dense subset
of `F`, and approximates `f x` by such `c`.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F]

section L1

/-- Open and closed balls agree up to a `μ`-null set. -/
theorem closedBall_ae_eq_ball_of_addHaar (x : E) {r : ℝ} (hr : 0 < r) :
    closedBall x r =ᵐ[μ] ball x r := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : closedBall x r = ball x r := by
      ext y
      rw [Subsingleton.elim y x]
      simp [hr, hr.le]
    rw [this]
  refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) (Measure.addHaar_sphere μ x r), ?_⟩
  · rw [mem_sphere]
    exact le_antisymm (mem_closedBall.1 hy.1) (not_lt.1 fun h => hy.2 (mem_ball.2 h))
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- Almost every point is an `L¹` Lebesgue point of a locally integrable function, with averages
over open balls. -/
theorem ae_tendsto_average_norm_sub_ball {f : E → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf 1] with x hx
  have h := hx (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (mem_Ioi.1 hr).le))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [id]
  rw [Measure.restrict_congr_set (closedBall_ae_eq_ball_of_addHaar (μ := μ) x (mem_Ioi.1 hr))]

/-- Almost every point is an `L¹` Lebesgue point of a locally integrable function, with averages
over closed balls. -/
theorem ae_tendsto_average_norm_sub_closedBall {f : E → F} (hf : LocallyIntegrable f μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average_norm_sub_ball hf] with x hx
  refine hx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Measure.restrict_congr_set (closedBall_ae_eq_ball_of_addHaar (μ := μ) x (mem_Ioi.1 hr))]

end L1

section L2

variable {f : E → F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- If `f` is almost everywhere strongly measurable and `‖f‖²` is locally integrable, then
`‖f - c‖²` is integrable on every compact set. -/
theorem integrableOn_sq_norm_sub {K : Set E} (hK : IsCompact K) (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) (c : F) :
    IntegrableOn (fun y => ‖f y - c‖ ^ 2) K μ := by
  have h1 : IntegrableOn (fun y => 2 * ‖f y‖ ^ 2 + 2 * ‖c‖ ^ 2) K μ :=
    ((hf.integrableOn_isCompact hK).const_mul 2).add
      (integrableOn_const hK.measure_lt_top.ne)
  refine Integrable.mono' h1 ?_ (Eventually.of_forall fun y => ?_)
  · exact ((hfm.sub aestronglyMeasurable_const).norm.pow 2).restrict
  · rw [Real.norm_of_nonneg (by positivity)]
    have h2 : ‖f y - c‖ ≤ ‖f y‖ + ‖c‖ := norm_sub_le _ _
    nlinarith [norm_nonneg (f y), norm_nonneg c, norm_nonneg (f y - c),
      sq_nonneg (‖f y‖ - ‖c‖)]

omit [BorelSpace E] in
/-- If `f` is almost everywhere strongly measurable and `‖f‖²` is locally integrable, then
`‖f - c‖²` is locally integrable. -/
theorem locallyIntegrable_sq_norm_sub (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) (c : F) :
    LocallyIntegrable (fun y => ‖f y - c‖ ^ 2) μ :=
  locallyIntegrable_iff.2 fun _ hK => integrableOn_sq_norm_sub hK hfm hf c

omit [BorelSpace E] in
/-- If `‖f‖²` is locally integrable and `f` is almost everywhere strongly measurable, then `f` is
locally integrable. -/
theorem locallyIntegrable_of_sq_norm (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) : LocallyIntegrable f μ := by
  refine locallyIntegrable_iff.2 fun K hK => ?_
  have h1 : IntegrableOn (fun y => ‖f y‖ ^ 2 + 1) K μ :=
    (hf.integrableOn_isCompact hK).add (integrableOn_const hK.measure_lt_top.ne)
  refine Integrable.mono' h1 hfm.restrict (Eventually.of_forall fun y => ?_)
  nlinarith [sq_nonneg (‖f y‖ - 1)]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A hypothesis on compact sets, `∫_K ‖f‖² < ∞` for every compact `K`, gives local integrability
of `‖f‖²`. -/
theorem locallyIntegrable_sq_norm_of_integrableOn
    (h : ∀ K : Set E, IsCompact K → IntegrableOn (fun x => ‖f x‖ ^ 2) K μ) :
    LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ :=
  locallyIntegrable_iff.2 h

omit [BorelSpace E] in
/-- The pointwise-in-`c` bound for the mean of `‖f y - f x‖²` over a ball. -/
theorem setAverage_sq_norm_sub_le (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) (x : E) (c : F) {r : ℝ} (hr : 0 < r) :
    ⨍ y in ball x r, ‖f y - f x‖ ^ 2 ∂μ ≤
      2 * ⨍ y in ball x r, |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| ∂μ + 4 * ‖f x - c‖ ^ 2 := by
  set s := ball x r with hs
  have hKc : IsCompact (closedBall x r) := isCompact_closedBall x r
  have hI : ∀ d : F, IntegrableOn (fun y => ‖f y - d‖ ^ 2) s μ := fun d =>
    (integrableOn_sq_norm_sub hKc hfm hf d).mono_set ball_subset_closedBall
  have hI2 : IntegrableOn (fun y => |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2|) s μ :=
    ((hI c).sub (integrableOn_const (measure_ball_lt_top.ne))).abs
  have hpos : 0 < μ.real s :=
    ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
  have hpt : ∀ y, ‖f y - f x‖ ^ 2 ≤
      2 * |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| + 4 * ‖f x - c‖ ^ 2 := by
    intro y
    have h1 : ‖f y - f x‖ ≤ ‖f y - c‖ + ‖f x - c‖ := by
      calc ‖f y - f x‖ = ‖(f y - c) - (f x - c)‖ := by congr 1; abel
        _ ≤ ‖f y - c‖ + ‖f x - c‖ := norm_sub_le _ _
    have h2 : ‖f y - f x‖ ^ 2 ≤ 2 * ‖f y - c‖ ^ 2 + 2 * ‖f x - c‖ ^ 2 := by
      nlinarith [norm_nonneg (f y - f x), sq_nonneg (‖f y - c‖ - ‖f x - c‖)]
    have h3 := le_abs_self (‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2)
    linarith
  have hsum : IntegrableOn
      (fun y => 2 * |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| + 4 * ‖f x - c‖ ^ 2) s μ :=
    (hI2.const_mul 2).add (integrableOn_const measure_ball_lt_top.ne)
  have hint : ∫ y in s, ‖f y - f x‖ ^ 2 ∂μ ≤
      2 * ∫ y in s, |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| ∂μ + 4 * ‖f x - c‖ ^ 2 * μ.real s := by
    calc ∫ y in s, ‖f y - f x‖ ^ 2 ∂μ
        ≤ ∫ y in s, (2 * |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| + 4 * ‖f x - c‖ ^ 2) ∂μ :=
          setIntegral_mono (hI (f x)) hsum fun y => hpt y
      _ = 2 * ∫ y in s, |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| ∂μ + 4 * ‖f x - c‖ ^ 2 * μ.real s := by
          rw [integral_add (hI2.const_mul 2) (integrableOn_const measure_ball_lt_top.ne),
            integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (μ.real s)]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  calc (μ.real s)⁻¹ * ∫ y in s, ‖f y - f x‖ ^ 2 ∂μ
      ≤ (μ.real s)⁻¹ * (2 * ∫ y in s, |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| ∂μ +
          4 * ‖f x - c‖ ^ 2 * μ.real s) :=
        mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hpos.le)
    _ = 2 * ((μ.real s)⁻¹ * ∫ y in s, |‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2| ∂μ) +
          4 * ‖f x - c‖ ^ 2 := by
        field_simp

/-- Almost every point is an `L²` Lebesgue point (open balls): if `f` is almost everywhere
strongly measurable and `‖f‖²` is locally integrable, then for almost every `x`,
`⨍_{B_r(x)} ‖f y - f x‖² → 0` as `r → 0⁺`. The target `F` only needs to be separable, which holds
for every finite-dimensional real normed space. -/
theorem ae_tendsto_average_sq_norm_sub_ball [TopologicalSpace.SeparableSpace F]
    (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense F
  have hall : ∀ᵐ x ∂μ, ∀ c ∈ D, Tendsto
      (fun r => ⨍ y in ball x r, ‖‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
    (ae_ball_iff hDc).2 fun c _ => ae_tendsto_average_norm_sub_ball
      (locallyIntegrable_sq_norm_sub hfm hf c)
  filter_upwards [hall] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose `c ∈ D` with `4 ‖f x - c‖² < ε / 2`
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ 4 * η ^ 2 < ε / 2 := by
    refine ⟨min 1 (Real.sqrt (ε / 16)), lt_min one_pos (Real.sqrt_pos.2 (by positivity)), ?_⟩
    have h1 : min 1 (Real.sqrt (ε / 16)) ≤ Real.sqrt (ε / 16) := min_le_right _ _
    have h2 : 0 ≤ min 1 (Real.sqrt (ε / 16)) := le_min zero_le_one (Real.sqrt_nonneg _)
    have h3 : Real.sqrt (ε / 16) ^ 2 = ε / 16 := Real.sq_sqrt (by positivity)
    nlinarith [pow_le_pow_left₀ h2 h1 2]
  obtain ⟨c, hcD, hc⟩ := hDd.exists_dist_lt (f x) hη
  have hc2 : 4 * ‖f x - c‖ ^ 2 < ε / 2 := by
    rw [dist_eq_norm] at hc
    have : ‖f x - c‖ ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc.le 2
    linarith
  have hsmall := (Metric.tendsto_nhds.1 (hx c hcD)) (ε / 4) (by positivity)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr0
  have hr0 : 0 < r := hr0
  have hnn : 0 ≤ ⨍ y in ball x r, ‖f y - f x‖ ^ 2 ∂μ := by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ => by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hb := setAverage_sq_norm_sub_le hfm hf x c hr0
  have hr' : ⨍ y in ball x r, ‖‖f y - c‖ ^ 2 - ‖f x - c‖ ^ 2‖ ∂μ < ε / 4 := by
    have := hr
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  simp only [Real.norm_eq_abs] at hr'
  linarith

/-- Almost every point is an `L²` Lebesgue point, with averages written as
`(μ.real (ball x r))⁻¹ * ∫_{ball x r}`. -/
theorem ae_tendsto_inv_mul_setIntegral_sq_norm_sub [TopologicalSpace.SeparableSpace F]
    (hfm : AEStronglyMeasurable f μ) (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => (μ.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y - f x‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average_sq_norm_sub_ball hfm hf] with x hx
  simpa only [setAverage_eq, smul_eq_mul] using hx

/-- Almost every point is an `L²` Lebesgue point, with averages over closed balls. -/
theorem ae_tendsto_average_sq_norm_sub_closedBall [TopologicalSpace.SeparableSpace F]
    (hfm : AEStronglyMeasurable f μ) (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in closedBall x r, ‖f y - f x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [ae_tendsto_average_sq_norm_sub_ball hfm hf] with x hx
  refine hx.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [Measure.restrict_congr_set (closedBall_ae_eq_ball_of_addHaar (μ := μ) x (mem_Ioi.1 hr))]

/-- Almost every point is an `L²` Lebesgue point, for a function with `‖f‖²` integrable on every
compact set. -/
theorem ae_tendsto_average_sq_norm_sub_ball_of_integrableOn [TopologicalSpace.SeparableSpace F]
    (hfm : AEStronglyMeasurable f μ)
    (h : ∀ K : Set E, IsCompact K → IntegrableOn (fun x => ‖f x‖ ^ 2) K μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_average_sq_norm_sub_ball hfm (locallyIntegrable_sq_norm_of_integrableOn h)

/-- The `L¹` corollary: almost every point is an `L¹` Lebesgue point of a function with `‖f‖²`
locally integrable. -/
theorem ae_tendsto_average_norm_sub_ball_of_sq_norm (hfm : AEStronglyMeasurable f μ)
    (hf : LocallyIntegrable (fun x => ‖f x‖ ^ 2) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun r => ⨍ y in ball x r, ‖f y - f x‖ ∂μ) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_average_norm_sub_ball (locallyIntegrable_of_sq_norm hfm hf)

end L2

end SandpileBall
