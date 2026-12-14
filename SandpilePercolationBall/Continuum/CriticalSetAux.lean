import SandpilePercolationBall.Lattice.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Auxiliary facts for the critical set

* `mul_opNorm_le_of_forall_mem_ball`: **an affine map that is small on a well-spread set has a small
  linear part.** If `‖v + L (y - X₀)‖ ≤ τ` for all `y ∈ S`, and `S` meets every ball of radius
  `ρ / 16` centered in `B̄_{ρ/4}(X₀)`, then `ρ ‖L‖ ≤ 16 τ`.
* `nonempty_inter_ball_of_lt_measure_inter_div`: a set occupying more than a fraction
  `1 - (s / t)ⁿ` of `B̄_t(X₀)` meets every ball of radius `s` contained in `B̄_t(X₀)`.
* `ae_tendsto_average_abs_sub_ball`: almost every point of an open set `O` is a Lebesgue point,
  with averages over open balls, of a measurable function that is bounded on `O`.

## Proof

For the first statement, pick `y₀ ∈ S ∩ B_{ρ/16}(X₀)` and, for `‖u‖ ≤ ρ / 4`,
`y ∈ S ∩ B_{ρ/16}(X₀ + u)`; then `L u = (v + L (y - X₀)) - (v + L (y₀ - X₀)) - L w` with
`‖w‖ ≤ ρ / 8`, so `‖L u‖ ≤ 2 τ + ‖L‖ ρ / 8`. By homogeneity `‖L‖ ≤ 8 τ / ρ + ‖L‖ / 2`. The second
statement compares `μ (B_s(c)) = (s / t)ⁿ μ (B̄_t(X₀))`. The third follows from the Lebesgue
differentiation theorem for the uniformly locally doubling measure `volume`
(`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`) applied to `1_O g`, since spheres are
null sets.
-/

open MeasureTheory Set Filter Topology Metric Module
open scoped ENNReal

namespace SandpileBall

/-! ### Affine maps that are small on well-spread sets -/

section Affine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **An affine map that is small on a well-spread set has a small linear part.** If
`‖v + L (y - X₀)‖ ≤ τ` for every `y ∈ S`, and `S` meets every ball of radius `ρ / 16` centered in
`B̄_{ρ/4}(X₀)`, then `ρ ‖L‖ ≤ 16 τ`. -/
theorem mul_opNorm_le_of_forall_mem_ball {L : E →L[ℝ] F} {v : F} {S : Set E} {X₀ : E}
    {ρ τ : ℝ} (hρ : 0 < ρ) (hS : ∀ c ∈ closedBall X₀ (ρ / 4), ∃ y ∈ S, y ∈ ball c (ρ / 16))
    (hτ : ∀ y ∈ S, ‖v + L (y - X₀)‖ ≤ τ) : ρ * ‖L‖ ≤ 16 * τ := by
  obtain ⟨y₀, hy₀S, hy₀⟩ := hS X₀ (mem_closedBall_self (by positivity))
  have hτ0 : 0 ≤ τ := (norm_nonneg _).trans (hτ y₀ hy₀S)
  have key : ∀ u : E, ‖u‖ ≤ ρ / 4 → ‖L u‖ ≤ 2 * τ + ‖L‖ * (ρ / 8) := by
    intro u hu
    obtain ⟨y, hyS, hy⟩ :=
      hS (X₀ + u) (by rwa [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
    have e : L u = (v + L (y - X₀)) - (v + L (y₀ - X₀)) - L ((y - (X₀ + u)) - (y₀ - X₀)) := by
      simp only [map_sub, map_add]
      abel
    have hw : ‖(y - (X₀ + u)) - (y₀ - X₀)‖ ≤ ρ / 8 := by
      have h1 : ‖y - (X₀ + u)‖ < ρ / 16 := by rwa [mem_ball, dist_eq_norm] at hy
      have h2 : ‖y₀ - X₀‖ < ρ / 16 := by rwa [mem_ball, dist_eq_norm] at hy₀
      have := norm_sub_le (y - (X₀ + u)) (y₀ - X₀)
      linarith
    have h3 : ‖(v + L (y - X₀)) - (v + L (y₀ - X₀))‖ ≤ τ + τ :=
      (norm_sub_le _ _).trans (add_le_add (hτ y hyS) (hτ y₀ hy₀S))
    have h4 : ‖L ((y - (X₀ + u)) - (y₀ - X₀))‖ ≤ ‖L‖ * (ρ / 8) :=
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
    rw [e]
    have := norm_sub_le ((v + L (y - X₀)) - (v + L (y₀ - X₀))) (L ((y - (X₀ + u)) - (y₀ - X₀)))
    linarith
  have hbound : ∀ x : E, ‖L x‖ ≤ (8 * τ / ρ + ‖L‖ / 2) * ‖x‖ := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
    set t := ρ / (4 * ‖x‖) with htdef
    have ht : 0 < t := by positivity
    have hu : ‖t • x‖ ≤ ρ / 4 := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, htdef]
      field_simp
      rfl
    have h := key (t • x) hu
    rw [map_smul, norm_smul, Real.norm_of_nonneg ht.le, ← le_div_iff₀' ht] at h
    refine h.trans_eq ?_
    rw [htdef]
    field_simp
    ring
  have h := L.opNorm_le_bound (by positivity) hbound
  have h1 : ρ * ‖L‖ ≤ ρ * (8 * τ / ρ + ‖L‖ / 2) := mul_le_mul_of_nonneg_left h hρ.le
  have e : ρ * (8 * τ / ρ + ‖L‖ / 2) = 8 * τ + ρ * ‖L‖ / 2 := by
    field_simp
  linarith

end Affine

/-! ### Density -/

section Density

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]

/-- A set `Z` occupying more than a fraction `1 - (s / t)ⁿ` of `B̄_t(X₀)`, `n = dim E`, meets every
ball of radius `s` contained in `B̄_t(X₀)`. -/
theorem nonempty_inter_ball_of_lt_measure_inter_div {Z : Set E} {X₀ c : E} {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hsub : ball c s ⊆ closedBall X₀ t)
    (hZ : 1 - ENNReal.ofReal ((s / t) ^ finrank ℝ E) <
      μ (Z ∩ closedBall X₀ t) / μ (closedBall X₀ t)) :
    (Z ∩ ball c s).Nonempty := by
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  set q := ENNReal.ofReal ((s / t) ^ finrank ℝ E)
  have hμball : μ (ball c s) = q * μ (closedBall X₀ t) := by
    rw [Measure.addHaar_ball μ c hs.le, Measure.addHaar_closedBall μ X₀ ht.le, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← mul_pow, div_mul_cancel₀ s ht.ne']
  have hSsub : Z ∩ closedBall X₀ t ⊆ closedBall X₀ t \ ball c s := fun W hW =>
    ⟨hW.2, fun hWb => by
      have : W ∈ Z ∩ ball c s := ⟨hW.1, hWb⟩
      rw [hne] at this
      exact this⟩
  have hfin : μ (closedBall X₀ t) ≠ ∞ := measure_closedBall_lt_top.ne
  have hle : μ (Z ∩ closedBall X₀ t) ≤ (1 - q) * μ (closedBall X₀ t) := by
    calc μ (Z ∩ closedBall X₀ t) ≤ μ (closedBall X₀ t \ ball c s) := measure_mono hSsub
      _ = μ (closedBall X₀ t) - μ (ball c s) :=
          measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne
      _ = (1 - q) * μ (closedBall X₀ t) := by
          rw [hμball, ENNReal.sub_mul fun _ _ => hfin, one_mul]
  exact absurd hZ (not_lt.2 (ENNReal.div_le_of_le_mul hle))

/-- Open and closed balls agree up to a null set. -/
theorem closedBall_ae_eq_ball (X₀ : E) (r : ℝ) : closedBall X₀ r =ᵐ[μ] ball X₀ r := by
  refine ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) (Measure.addHaar_sphere μ X₀ r), ?_⟩
  · rw [mem_sphere]
    exact le_antisymm (mem_closedBall.1 hy.1) (not_lt.1 fun h => hy.2 (mem_ball.2 h))
  · rw [sdiff_eq_empty.2 ball_subset_closedBall, measure_empty]

/-- **Lebesgue points, with averages over open balls.** If `g` is measurable and `|g| ≤ M` almost
everywhere on an open set `O`, then almost every `X₀ ∈ O` satisfies
`⨍_{B_r(X₀)} |g - g(X₀)| → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average_abs_sub_ball {M : ℝ} {g : E → ℝ} {O : Set E} (hO : IsOpen O)
    (hgm : AEStronglyMeasurable g μ) (hg : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M) :
    ∀ᵐ X₀ ∂μ, X₀ ∈ O →
      Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  set f := O.indicator g
  have hf : LocallyIntegrable f μ := by
    intro x
    refine ⟨ball x 1, ball_mem_nhds x one_pos, ?_⟩
    refine Integrable.mono' (integrableOn_const (C := |M|) measure_ball_lt_top.ne)
      (hgm.indicator hO.measurableSet).restrict ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hg] with X hX
    change ‖O.indicator g X‖ ≤ |M|
    by_cases hXO : X ∈ O
    · rw [indicator_of_mem hXO, Real.norm_eq_abs]
      exact (hX hXO).trans (le_abs_self M)
    · rw [indicator_of_notMem hXO, norm_zero]
      exact abs_nonneg M
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf 1] with X₀ hX₀ hX₀O
  have h1 := hX₀ (fun _ => X₀) id tendsto_id (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact mem_closedBall_self (by simpa using (mem_Ioi.1 hr).le))
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO X₀ hX₀O
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  simp only [id]
  rw [Measure.restrict_congr_set (closedBall_ae_eq_ball X₀ r), setAverage_eq, setAverage_eq,
    setIntegral_congr_fun measurableSet_ball fun y hy => ?_]
  have hy' : y ∈ O := hρO (ball_subset_ball hr.2.le hy)
  simp only [f, indicator_of_mem hy', indicator_of_mem hX₀O, Real.norm_eq_abs]

end Density

end SandpileBall
