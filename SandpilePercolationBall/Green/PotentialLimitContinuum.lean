import SandpilePercolationBall.Green.PotentialLimitKernel
import SandpilePercolationBall.Continuum.NewtonPotential

/-!
# Truncated Newtonian potentials

For a bounded measurable density `σ` with compact support on `ℝ^d` (`d ≥ 2`), and the kernel
`Γ_ε = truncatedFundamentalSolution d a ε` obtained from the fundamental solution `Γ` by freezing
its radial profile at radius `ε`, this file proves:

* `integrable_truncatedFundamentalSolution_mul`, `integrable_fundamentalSolution_mul`: the
  integrands `Γ_ε(X - Y) σ(Y)` and `Γ(|X - Y|) σ(Y)` are integrable in `Y`;
* `abs_integral_truncatedFundamentalSolution_sub_le`: the truncated potential is Lipschitz in the
  observation point `X`, with constant `‖σ‖₁ / (d ω_d a ε^{d-1})`;
* `tendsto_setIntegral_abs_fundamentalSolution`: `∫_{B_ρ} |Γ| → 0` as `ρ = 1 / (n + 1) → 0`;
* `abs_newtonPotential_sub_integral_truncated_le`: for `ε ≤ 1`, truncating the kernel at radius
  `ε` changes the Newtonian potential by at most `‖σ‖_∞ ∫_{B_ε} |Γ|`.
-/

open MeasureTheory Real Set Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {σ : Space d → ℝ}

/-- A bounded measurable function with compact support on `ℝ^d` is integrable. -/
theorem integrable_of_abs_le_of_hasCompactSupport (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) : Integrable σ := by
  obtain ⟨C, hC⟩ := hσb
  rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport σ)]
  have : IsFiniteMeasure (volume.restrict (tsupport σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hσc.isCompact.measure_lt_top⟩
  exact Integrable.of_bound hσ.aestronglyMeasurable C
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hC Y))

/-- For a locally integrable radial kernel `k(|Z|)` and a bounded density `σ` with compact
support, `Y ↦ k(|X - Y|) σ(Y)` is integrable. -/
theorem integrable_radial_mul_of_locallyIntegrable {k : ℝ → ℝ}
    (hk : LocallyIntegrable (fun Z : Space d => k ‖Z‖)) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : Space d) :
    Integrable fun Y => k ‖X - Y‖ * σ Y := by
  obtain ⟨C, hC⟩ := hσb
  obtain ⟨R, hR⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : Space d)
  set g := (closedBall (0 : Space d) (R + ‖X‖)).indicator fun Z : Space d => k ‖Z‖
  have hg : Integrable g := (integrable_indicator_iff measurableSet_closedBall).2
    (hk.integrableOn_isCompact (isCompact_closedBall 0 _))
  have h := (hg.comp_sub_right X).bdd_mul hσ.aestronglyMeasurable (c := C)
    (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hC Y))
  refine h.congr (Eventually.of_forall fun Y => ?_)
  by_cases hY : σ Y = 0
  · simp [hY]
  · have hYR : ‖Y‖ ≤ R := mem_closedBall_zero_iff.mp (hR (subset_tsupport σ hY))
    have hmem : Y - X ∈ closedBall (0 : Space d) (R + ‖X‖) :=
      mem_closedBall_zero_iff.mpr ((norm_sub_le Y X).trans (by linarith))
    simp only [g, indicator_of_mem hmem, norm_sub_rev Y X]
    ring

/-- For a bounded density `σ` with compact support, `Y ↦ Γ_ε(X - Y) σ(Y)` is integrable. -/
theorem integrable_truncatedFundamentalSolution_mul {ε : ℝ} (hε : 0 < ε) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : Space d) :
    Integrable fun Y => truncatedFundamentalSolution d a ε (X - Y) * σ Y :=
  integrable_radial_mul_of_locallyIntegrable (k := fun r => fundamentalSolution d a (max r ε))
    (continuous_truncatedFundamentalSolution (a := a) hε).locallyIntegrable hσ hσb hσc X

/-- For a bounded density `σ` with compact support, `Y ↦ Γ(|X - Y|) σ(Y)` is integrable. -/
theorem integrable_fundamentalSolution_mul (hd : 2 ≤ d) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) (X : Space d) :
    Integrable fun Y => fundamentalSolution d a ‖X - Y‖ * σ Y :=
  integrable_radial_mul_of_locallyIntegrable (k := fundamentalSolution d a)
    (locallyIntegrable_fundamentalSolution hd) hσ hσb hσc X

/-- The truncated potential is Lipschitz in the observation point. -/
theorem abs_integral_truncatedFundamentalSolution_sub_le (hd : 2 ≤ d) (ha : 0 < a)
    (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) {ε : ℝ}
    (hε : 0 < ε) (X X' : Space d) :
    |(∫ Y, truncatedFundamentalSolution d a ε (X - Y) * σ Y) -
        ∫ Y, truncatedFundamentalSolution d a ε (X' - Y) * σ Y| ≤
      ‖X - X'‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) * ∫ Y, |σ Y| := by
  have hσi := integrable_of_abs_le_of_hasCompactSupport hσ hσb hσc
  rw [← integral_sub (integrable_truncatedFundamentalSolution_mul hε hσ hσb hσc X)
    (integrable_truncatedFundamentalSolution_mul hε hσ hσb hσc X'),
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hσi.abs.const_mul _) (Eventually.of_forall fun Y => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h := abs_truncatedFundamentalSolution_sub_le (a := a) hd ha hε (X - Y) (X' - Y)
  rw [sub_sub_sub_cancel_right] at h
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- `∫_{B_ρ} |Γ| → 0` as `ρ = 1/(n+1) → 0`. -/
theorem tendsto_setIntegral_abs_fundamentalSolution (hd : 2 ≤ d) :
    Tendsto (fun n : ℕ => ∫ Z in closedBall (0 : Space d) (1 / ((n : ℝ) + 1)),
      |fundamentalSolution d a ‖Z‖|) atTop (𝓝 0) := by
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have h := tendsto_setIntegral_of_antitone (μ := volume)
    (f := fun Z : Space d => |fundamentalSolution d a ‖Z‖|)
    (s := fun n : ℕ => closedBall (0 : Space d) (1 / ((n : ℝ) + 1)))
    (fun n => measurableSet_closedBall)
    (fun m n hmn => closedBall_subset_closedBall
      (one_div_le_one_div_of_le (by positivity) (by simpa using hmn)))
    ⟨0, ((locallyIntegrable_fundamentalSolution (a := a) hd).integrableOn_isCompact
      (isCompact_closedBall _ _)).abs⟩
  have hzero : ∫ Z in ⋂ n : ℕ, closedBall (0 : Space d) (1 / ((n : ℝ) + 1)),
      |fundamentalSolution d a ‖Z‖| = 0 := by
    refine setIntegral_measure_zero _ (measure_mono_null (t := {0}) ?_ (measure_singleton _))
    intro Z hZ
    rw [mem_iInter] at hZ
    have hle : ‖Z‖ ≤ 0 := by
      refine le_of_forall_pos_lt_add fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have := mem_closedBall_zero_iff.mp (hZ n)
      linarith
    exact mem_singleton_iff.mpr (norm_le_zero_iff.mp hle)
  rwa [hzero] at h

/-- Truncating the kernel at radius `ε ≤ 1` changes the Newtonian potential by at most
`C ∫_{B_ε} |Γ|`. -/
theorem abs_newtonPotential_sub_integral_truncated_le (hd : 2 ≤ d) (ha : 0 < a)
    (hσ : Measurable σ) {Cσ : ℝ} (hσb : ∀ Y, |σ Y| ≤ Cσ) (hσc : HasCompactSupport σ) {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (X : Space d) :
    |newtonPotential d a σ X - ∫ Y, truncatedFundamentalSolution d a ε (X - Y) * σ Y| ≤
      Cσ * ∫ Z in closedBall (0 : Space d) ε, |fundamentalSolution d a ‖Z‖| := by
  have hσb' : ∃ C, ∀ Y, |σ Y| ≤ C := ⟨Cσ, hσb⟩
  have hC : 0 ≤ Cσ := (abs_nonneg _).trans (hσb 0)
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  set h : Space d → ℝ :=
    (closedBall (0 : Space d) ε).indicator fun Z => |fundamentalSolution d a ‖Z‖| with hh
  have hhi : Integrable h := (integrable_indicator_iff measurableSet_closedBall).2
    ((locallyIntegrable_fundamentalSolution (a := a) hd).integrableOn_isCompact
      (isCompact_closedBall _ _)).abs
  have hh0 : ∀ Z, 0 ≤ h Z := fun Z => indicator_nonneg (fun _ _ => abs_nonneg _) Z
  have hint : ∫ Y, h (X - Y) =
      ∫ Z in closedBall (0 : Space d) ε, |fundamentalSolution d a ‖Z‖| := by
    rw [integral_sub_left_eq_self h volume X, hh, integral_indicator measurableSet_closedBall]
  unfold newtonPotential
  rw [← integral_sub (integrable_fundamentalSolution_mul hd hσ hσb' hσc X)
    (integrable_truncatedFundamentalSolution_mul hε hσ hσb' hσc X), ← hint,
    ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((hhi.comp_sub_left X).const_mul Cσ) ?_
  filter_upwards [Measure.ae_ne volume X] with Y hY
  have hYX : 0 < ‖X - Y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hY.symm)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hle : ε ≤ ‖X - Y‖
  · rw [truncatedFundamentalSolution_of_le hle, sub_self, abs_zero, zero_mul]
    exact mul_nonneg hC (hh0 _)
  · push Not at hle
    rw [truncatedFundamentalSolution_of_le' hle.le]
    have hmem : X - Y ∈ closedBall (0 : Space d) ε := mem_closedBall_zero_iff.mpr hle.le
    have hhX : h (X - Y) = |fundamentalSolution d a ‖X - Y‖| := indicator_of_mem hmem _
    have hanti := antitoneOn_fundamentalSolution (d := d) hd ha hYX hε hle.le
    have hnn := fundamentalSolution_nonneg hd ha hε hε₁
    rw [abs_of_nonneg (sub_nonneg.mpr hanti), hhX,
      abs_of_nonneg (hnn.trans hanti)]
    calc (fundamentalSolution d a ‖X - Y‖ - fundamentalSolution d a ε) * |σ Y|
        ≤ fundamentalSolution d a ‖X - Y‖ * |σ Y| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ ≤ fundamentalSolution d a ‖X - Y‖ * Cσ :=
          mul_le_mul_of_nonneg_left (hσb Y) (hnn.trans hanti)
      _ = Cσ * fundamentalSolution d a ‖X - Y‖ := mul_comm _ _

end SandpileBall
