import SandpilePercolationBall.Continuum.CriticalSetAux
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Pointwise bounds from bounds on ball integrals

Let `O ⊆ ℝ^d` be open and let `σ` be measurable and bounded on `O`. If every ball `B` whose
closure lies in `O` satisfies `a |B| ≤ ∫_B σ ≤ b |B|`, then `a ≤ σ ≤ b` almost everywhere on `O`
(`ae_mem_Icc_of_forall_setIntegral_ball`). Indeed, at a Lebesgue point `X` of `σ` the averages of
`σ` over the balls `B_r(X)` tend to `σ(X)`, and they lie in `[a, b]` for small `r`.

The file also records the volume of balls, `|B_r(c)| = r^d |B_1(0)|` (`measureReal_ball_eq`), and
a Lipschitz cut-off equal to one on `B̄_r(c)` and vanishing outside `B_s(c)`
(`exists_lipschitzWith_cutoff`).
-/

open MeasureTheory Set Filter Topology Metric Module

namespace SandpileBall

variable {d : ℕ}

/-- The volume of a ball of radius `r > 0` in `ℝ^d` is `r^d` times the volume of the unit ball. -/
theorem measureReal_ball_eq (c : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball c r) = r ^ d * volume.real (ball (0 : Space d) 1) := by
  rw [measureReal_def, measureReal_def, Measure.addHaar_ball_of_pos volume c hr,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The volume of a ball of positive radius is positive. -/
theorem measureReal_ball_pos (c : Space d) {r : ℝ} (hr : 0 < r) : 0 < volume.real (ball c r) :=
  ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne

/-- **A Lipschitz cut-off.** For `0 ≤ r < s` there is a Lipschitz function with values in
`[0, 1]`, equal to one on `B̄_r(c)` and vanishing outside `B_s(c)`. -/
theorem exists_lipschitzWith_cutoff (c : Space d) {r s : ℝ} (hrs : r < s) :
    ∃ (φ : Space d → ℝ) (L : NNReal), LipschitzWith L φ ∧ (∀ X, 0 ≤ φ X ∧ φ X ≤ 1) ∧
      (∀ X ∈ closedBall c r, φ X = 1) ∧ ∀ X, s ≤ dist X c → φ X = 0 := by
  have hsr : 0 < s - r := sub_pos.2 hrs
  refine ⟨fun X => max (min ((s - dist X c) / (s - r)) 1) 0, Real.toNNReal (s - r)⁻¹,
    LipschitzWith.of_dist_le_mul fun X Y => ?_, fun X => ⟨le_max_right _ _, ?_⟩,
    fun X hX => ?_, fun X hX => ?_⟩
  · rw [Real.coe_toNNReal _ (inv_nonneg.2 hsr.le), Real.dist_eq]
    refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), ← sub_div, abs_div, abs_of_pos hsr,
      div_eq_inv_mul, show s - dist X c - (s - dist Y c) = dist Y c - dist X c by ring,
      abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (abs_dist_sub_le X Y c) (inv_nonneg.2 hsr.le)
  · exact max_le (min_le_right _ _) zero_le_one
  · have h : 1 ≤ (s - dist X c) / (s - r) := by
      rw [le_div_iff₀ hsr, one_mul]
      linarith [mem_closedBall.1 hX]
    simp only [min_eq_right h, max_eq_left zero_le_one]
  · have h : (s - dist X c) / (s - r) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hsr.le
    simp only [min_eq_left (h.trans zero_le_one), max_eq_right h]

/-- **Pointwise bounds from bounds on ball integrals.** Let `O` be open and `σ` measurable with
`|σ| ≤ M` almost everywhere on `O`. If `a |B_s(c)| ≤ ∫_{B_s(c)} σ ≤ b |B_s(c)|` whenever
`B̄_s(c) ⊆ O`, then `a ≤ σ ≤ b` almost everywhere on `O`. -/
theorem ae_mem_Icc_of_forall_setIntegral_ball [Nontrivial (Space d)] {O : Set (Space d)}
    (hO : IsOpen O)
    {σ : Space d → ℝ} (hσ : AEStronglyMeasurable σ) {M a b : ℝ}
    (hσM : ∀ᵐ X, X ∈ O → |σ X| ≤ M)
    (h : ∀ c s, 0 < s → closedBall c s ⊆ O →
      a * volume.real (ball c s) ≤ ∫ X in ball c s, σ X ∧
        ∫ X in ball c s, σ X ≤ b * volume.real (ball c s)) :
    ∀ᵐ X, X ∈ O → a ≤ σ X ∧ σ X ≤ b := by
  filter_upwards [ae_tendsto_average_abs_sub_ball hO hσ hσM] with X hX hXO
  have hleb := hX hXO
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO X hXO
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ closedBall X r ⊆ O := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    exact ⟨hr.1, (closedBall_subset_ball hr.2).trans hr₀O⟩
  -- integrability on small balls
  have hint : ∀ r, 0 < r → closedBall X r ⊆ O → IntegrableOn σ (ball X r) := by
    intro r _ hrO
    refine Measure.integrableOn_of_bounded (M := M) measure_ball_lt_top.ne hσ ?_
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hσM] with Y hY hYb
    rw [Real.norm_eq_abs]
    exact hY (hrO (ball_subset_closedBall hYb))
  -- the averages over small balls tend to `σ X`
  have havg : Tendsto (fun r => ⨍ Y in ball X r, σ Y) (𝓝[>] 0) (𝓝 (σ X)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hleb
    filter_upwards [hsmall] with r hr
    have hv := measureReal_ball_pos X hr.1
    have hi := hint r hr.1 hr.2
    have hconst : ∫ Y in ball X r, σ X = volume.real (ball X r) * σ X := by
      rw [setIntegral_const, smul_eq_mul]
    have hdiff : ∫ Y in ball X r, (σ Y - σ X) =
        (∫ Y in ball X r, σ Y) - volume.real (ball X r) * σ X := by
      rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne), hconst]
    have habs : |∫ Y in ball X r, (σ Y - σ X)| ≤ ∫ Y in ball X r, |σ Y - σ X| :=
      abs_integral_le_integral_abs
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
    have e : ((volume.real (ball X r))⁻¹ * ∫ Y in ball X r, σ Y) - σ X =
        (volume.real (ball X r))⁻¹ * ∫ Y in ball X r, (σ Y - σ X) := by
      rw [hdiff]
      field_simp
    rw [e, abs_mul, abs_of_pos (inv_pos.2 hv)]
    exact mul_le_mul_of_nonneg_left habs (inv_nonneg.2 hv.le)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      a ≤ ⨍ Y in ball X r, σ Y ∧ ⨍ Y in ball X r, σ Y ≤ b := by
    filter_upwards [hsmall] with r hr
    have hv := measureReal_ball_pos X hr.1
    obtain ⟨h₁, h₂⟩ := h X r hr.1 hr.2
    rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul]
    exact ⟨(le_div_iff₀ hv).2 h₁, (div_le_iff₀ hv).2 h₂⟩
  exact ⟨ge_of_tendsto havg (hev.mono fun _ h => h.1),
    le_of_tendsto havg (hev.mono fun _ h => h.2)⟩

end SandpileBall
