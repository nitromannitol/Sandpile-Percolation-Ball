import SandpilePercolationBall.Continuum.IdentificationGrowth
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The density vanishes almost everywhere on the zero set

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n` with an
additive Haar measure `μ`, let `O ⊆ E` be open, `a > 0`, and let `U` be continuous and nonnegative
on `O` with `a Δ U = σ` weakly on `O` and `0 ≤ σ ≤ M` almost everywhere on `O`. Assume the
nondegeneracy condition: for some `c > 0` and almost every `X ∈ O` with `σ(X) > 0`, for all small
`ε > 0` there is `Y ∈ ball X ε` with `U(Y) ≥ c ε²`.

**Theorem** (`IsWeakLaplacianEqOn.ae_eq_zero_of_eq_zero`): `σ = 0` almost everywhere on
`{X ∈ O | U X = 0}`.

## Proof

Let `S = {X ∈ O | U X = 0}` and let `X₀ ∈ S` be a Lebesgue density point of `S` with
`σ(X₀) > 0` at which the nondegeneracy condition holds. Fix `δ ∈ (0, 1)` with `C_n (M / a) δ² < c`.
For small `ε`, take `Y ∈ ball X₀ ε` with `U(Y) ≥ c ε²`. If some `W ∈ ball Y (δ ε)` were a zero of
`U` in `O`, quadratic growth at `W` would give `U(Y) ≤ C_n (M / a) (δ ε)² < c ε²`. Hence
`ball Y (δ ε)` misses `S`, so that
`μ (S ∩ closedBall X₀ (2 ε)) ≤ (1 - (δ / 2)ⁿ) μ (closedBall X₀ (2 ε))`, contradicting the density
of `S` at `X₀`.
-/

open MeasureTheory Set Filter Topology Metric Function Module
open scoped ENNReal

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]
  {a M : ℝ} {U σ : E → ℝ} {O : Set E}

/-- **The density vanishes on the zero set.** Let `O` be open, `a > 0`, `U` continuous and
nonnegative on `O` with `a Δ U = σ` weakly on `O`, and `0 ≤ σ ≤ M` almost everywhere on `O`.
If, for some `c > 0`, at almost every `X ∈ O` with `σ(X) > 0` and for all small `ε > 0` there is
`Y ∈ ball X ε` with `c ε² ≤ U(Y)`, then `σ = 0` almost everywhere on `{X ∈ O | U X = 0}`. -/
theorem IsWeakLaplacianEqOn.ae_eq_zero_of_eq_zero (h : IsWeakLaplacianEqOn a U σ O μ)
    (hO : IsOpen O) (ha : 0 < a) (hM : 0 ≤ M) (hUc : ContinuousOn U O)
    (hU0 : ∀ X ∈ O, 0 ≤ U X) (hσ0 : ∀ᵐ X ∂μ, X ∈ O → 0 ≤ σ X)
    (hσM : ∀ᵐ X ∂μ, X ∈ O → σ X ≤ M) {c : ℝ} (hc : 0 < c)
    (hnd : ∀ᵐ X ∂μ, X ∈ O → 0 < σ X → ∀ᶠ ε in 𝓝[>] 0, ∃ Y ∈ ball X ε, c * ε ^ 2 ≤ U Y) :
    ∀ᵐ X ∂μ, X ∈ O → U X = 0 → σ X = 0 := by
  set n := finrank ℝ E
  set S : Set E := {X | X ∈ O ∧ U X = 0}
  have hSm : MeasurableSet S := by
    have hopen : IsOpen (O ∩ U ⁻¹' {0}ᶜ) := hUc.isOpen_inter_preimage hO isOpen_compl_singleton
    have hS : S = O \ (O ∩ U ⁻¹' {0}ᶜ) := by
      ext X
      simp [S]
    rw [hS]
    exact hO.measurableSet.diff hopen.measurableSet
  have hdens : ∀ᵐ X ∂μ, X ∈ S →
      Tendsto (fun r => μ (S ∩ closedBall X r) / μ (closedBall X r)) (𝓝[>] 0) (𝓝 1) :=
    (ae_restrict_iff' hSm).1 (Besicovitch.ae_tendsto_measure_inter_div μ S)
  filter_upwards [hdens, hnd, hσ0] with X₀ hX₀d hX₀nd hX₀σ hX₀O hUX₀
  refine le_antisymm (not_lt.1 fun hpos => ?_) (hX₀σ hX₀O)
  -- the scale ratio `δ`
  set C := quadraticGrowthConst n
  obtain ⟨δ, hδc, hδ0, hδ1⟩ : ∃ δ : ℝ, C * (M / a) * δ ^ 2 < c ∧ 0 < δ ∧ δ < 1 := by
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), C * (M / a) * δ ^ 2 < c :=
      (continuous_const.mul (continuous_pow 2)).continuousAt.eventually_lt continuousAt_const
        (by simpa using hc)
    obtain ⟨δ, hδ, hδ'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨δ, hδ, hδ'.1, hδ'.2⟩
  obtain ⟨η, hη, hηO⟩ := Metric.isOpen_iff.1 hO X₀ hX₀O
  set q : ℝ≥0∞ := ENNReal.ofReal ((δ / 2) ^ n)
  have hq0 : q ≠ 0 := by
    simp only [q, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  -- the density of `S` at `X₀`, at radius `2 ε`
  have htwo : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := ((continuous_const_mul (2 : ℝ)).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mem_Ioi.2 (mul_pos two_pos (mem_Ioi.1 hε))
  have hev := ((hX₀d ⟨hX₀O, hUX₀⟩).comp htwo).eventually
    (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hq0))
  obtain ⟨ε, hεratio, ⟨Y, hY, hcY⟩, hε0, hεη⟩ :=
    (hev.and ((hX₀nd hX₀O hpos).and (Ioo_mem_nhdsGT (show 0 < η / 11 by positivity)))).exists
  simp only [comp_apply] at hεratio
  have hYX₀ : dist Y X₀ < ε := hY
  -- `ball Y (δ ε)` does not meet `S`
  have hdisj : ∀ W ∈ ball Y (δ * ε), W ∉ S := by
    rintro W hW ⟨hWO, hUW⟩
    have hWY : dist W Y < δ * ε := hW
    have hsub : closedBall W (9 * (δ * ε)) ⊆ O := by
      refine (closedBall_subset_ball' ?_).trans hηO
      have h1 := dist_triangle W Y X₀
      have h2 : δ * ε < ε := mul_lt_of_lt_one_left hε0 hδ1
      linarith
    have hgrowth := h.le_mul_sq_of_eq_zero ha hM hUc hU0 hσ0 hσM (mul_pos hδ0 hε0) hsub hUW
      (mem_ball_comm.1 hW)
    have h3 : C * (M / a) * (δ * ε) ^ 2 < c * ε ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hδc (by positivity)
    linarith
  -- the measure estimate
  have hball_sub : ball Y (δ * ε) ⊆ closedBall X₀ (2 * ε) := by
    refine (ball_subset_ball' ?_).trans ball_subset_closedBall
    have h1 : δ * ε < ε := mul_lt_of_lt_one_left hε0 hδ1
    linarith
  have hSsub : S ∩ closedBall X₀ (2 * ε) ⊆ closedBall X₀ (2 * ε) \ ball Y (δ * ε) :=
    fun W hW => ⟨hW.2, fun hWb => hdisj W hWb hW.1⟩
  have hμball : μ (ball Y (δ * ε)) = q * μ (closedBall X₀ (2 * ε)) := by
    rw [Measure.addHaar_ball μ Y (by positivity), Measure.addHaar_closedBall μ X₀ (by positivity),
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 3
    ring
  have hfin : μ (closedBall X₀ (2 * ε)) ≠ ∞ := measure_closedBall_lt_top.ne
  have hle : μ (S ∩ closedBall X₀ (2 * ε)) ≤ (1 - q) * μ (closedBall X₀ (2 * ε)) := by
    calc μ (S ∩ closedBall X₀ (2 * ε)) ≤ μ (closedBall X₀ (2 * ε) \ ball Y (δ * ε)) :=
          measure_mono hSsub
      _ = μ (closedBall X₀ (2 * ε)) - μ (ball Y (δ * ε)) :=
          measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
      _ = (1 - q) * μ (closedBall X₀ (2 * ε)) := by
          rw [hμball, ENNReal.sub_mul fun _ _ => hfin, one_mul]
  exact absurd hεratio (not_lt.2 (ENNReal.div_le_of_le_mul hle))

end SandpileBall
