import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A measurable majorant of a threshold

Let `(B k)` be a sequence of arbitrary, possibly non-measurable, subsets of a finite measure
space, to be thought of as the events `{τ > 2^k}` for some threshold `τ` whose
measurability is not known. If the outer measures decay fast enough that
`∑ₖ 2^((k+1) n) μ(B k) < ∞`, then `τ` admits a measurable majorant `T ≥ 1` with finite
`n`-th moment, valid off a null set.

The construction replaces each `B k` by a measurable hull `A k ⊇ B k` of the same measure and
takes `T = max 1 (supₖ 2^(k+1) 𝟙_{A k})`. The first Borel–Cantelli lemma shows that `T` is
finite almost everywhere, and the pointwise bound `T^n ≤ 1 + ∑ₖ 2^((k+1) n) 𝟙_{A k}` controls
its `n`-th moment.

## Main statements

* `SandpileBall.exists_measurable_majorant`: the measurable majorant.
* `SandpileBall.tsum_two_pow_mul_measure_ne_top`: geometric decay
  `μ(B k) ≤ A 2^(-(n+1) k)` implies the summability hypothesis of the majorant.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace SandpileBall

/-- **A measurable majorant of a threshold.** Let `B k` be arbitrary (possibly non-measurable)
sets with `∑ₖ 2^((k+1) n) μ(B k) < ∞` (outer measure). There is a measurable `T ≥ 1` with
`𝔼[T^n] < ∞` and a null measurable set `N` such that `T ≥ 2^(k+1)` on `B k \ N` for every `k`. -/
theorem exists_measurable_majorant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (B : ℕ → Set Ω) (n : ℕ)
    (hB : ∑' k : ℕ, (2 : ℝ≥0∞) ^ ((k + 1) * n) * μ (B k) ≠ ∞) :
    ∃ T : Ω → ℝ, Measurable T ∧ (∀ ω, 1 ≤ T ω) ∧ Integrable (fun ω => T ω ^ n) μ ∧
      ∃ N : Set Ω, MeasurableSet N ∧ μ N = 0 ∧
        ∀ ω ∉ N, ∀ k : ℕ, ω ∈ B k → (2 : ℝ) ^ (k + 1) ≤ T ω := by
  -- Measurable hulls `A k ⊇ B k` with the same measure, and the dyadic step function `U`.
  set A : ℕ → Set Ω := fun k => toMeasurable μ (B k)
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_toMeasurable μ (B k)
  have hμA : ∀ k, μ (A k) = μ (B k) := fun k => measure_toMeasurable (B k)
  set S : Ω → ℝ≥0∞ := fun ω => ⨆ k, (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ (k + 1)) ω
    with hS
  set U : Ω → ℝ≥0∞ := fun ω => max 1 (S ω) with hU
  have hUm : Measurable U :=
    measurable_const.max (Measurable.iSup fun k => measurable_const.indicator (hAm k))
  have hU1 : ∀ ω, 1 ≤ U ω := fun ω => le_max_left _ _
  have hAU : ∀ ω k, ω ∈ A k → (2 : ℝ≥0∞) ^ (k + 1) ≤ U ω := by
    intro ω k hω
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_iSup (fun j => (A j).indicator (fun _ => (2 : ℝ≥0∞) ^ (j + 1)) ω) k)
    simp [Set.indicator_of_mem hω]
  -- Borel–Cantelli: `U` is finite off `limsup A`.
  have hsum1 : ∑' k, μ (A k) ≠ ∞ := by
    refine ne_top_of_le_ne_top hB (ENNReal.tsum_le_tsum fun k => ?_)
    rw [hμA k]
    exact le_mul_of_one_le_left' (one_le_pow₀ one_le_two)
  have hUfin : ∀ ω, ω ∉ limsup A atTop → U ω ≠ ∞ := by
    intro ω hω
    rw [mem_limsup_iff_frequently_mem, not_frequently] at hω
    obtain ⟨K, hK⟩ := eventually_atTop.1 hω
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞) ^ (K + 1)) (by simp) ?_
    refine max_le (one_le_pow₀ one_le_two) (iSup_le fun k => ?_)
    by_cases hk : K ≤ k
    · simp [hK k hk]
    · exact Set.indicator_apply_le' (fun _ => pow_le_pow_right₀ one_le_two (by omega))
        (fun _ => zero_le)
  -- Pointwise bound on `U ^ n`.
  have hpt : ∀ ω, U ω ^ n ≤
      1 + ∑' k, (A k).indicator (fun _ => (2 : ℝ≥0∞) ^ ((k + 1) * n)) ω := by
    intro ω
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    rcases max_choice 1 (S ω) with h | h
    · simp only [hU, h, one_pow]
      exact le_self_add
    · simp only [hU, h]
      rw [hS, ENNReal.iSup_pow_of_ne_zero hn.ne']
      refine le_add_left (iSup_le fun k => le_trans ?_ (ENNReal.le_tsum k))
      by_cases hω : ω ∈ A k
      · simp [hω, pow_mul]
      · simp [hω, zero_pow hn.ne']
  have hlint : ∫⁻ ω, U ω ^ n ∂μ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_add_left measurable_const, lintegral_one,
      lintegral_tsum fun k => (measurable_const.indicator (hAm k)).aemeasurable]
    simp_rw [lintegral_indicator_const (hAm _), hμA]
    exact ENNReal.add_lt_top.2 ⟨measure_lt_top μ _, hB.lt_top⟩
  have hTU : ∀ ω, ENNReal.ofReal (max 1 (U ω).toReal) ≤ U ω := by
    intro ω
    by_cases htop : U ω = ∞
    · simp [htop]
    · refine ENNReal.ofReal_le_of_le_toReal (max_le ?_ le_rfl)
      simpa using ENNReal.toReal_mono htop (hU1 ω)
  refine ⟨fun ω => max 1 (U ω).toReal, measurable_const.max hUm.ennreal_toReal,
    fun ω => le_max_left _ _, ?_, {ω | U ω = ∞}, hUm (measurableSet_singleton _), ?_, ?_⟩
  · refine ⟨((measurable_const.max hUm.ennreal_toReal).pow_const n).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hlint
    rw [Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ zero_le (hTU ω) n
  · refine measure_mono_null (fun ω hω => ?_) (measure_limsup_atTop_eq_zero hsum1)
    by_contra h
    exact hUfin ω h hω
  · intro ω hω k hk
    have hne : U ω ≠ ∞ := hω
    have h2 := (ENNReal.toReal_le_toReal (by simp) hne).2 (hAU ω k (subset_toMeasurable μ _ hk))
    simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h2
    exact h2.trans (le_max_right _ _)

/-- Geometric decay `μ(B k) ≤ A 2^(-(n+1) k)` gives the summability hypothesis above. -/
theorem tsum_two_pow_mul_measure_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : ℕ → Set Ω) (n : ℕ) {A : ℝ}
    (hB : ∀ k : ℕ, μ (B k) ≤ ENNReal.ofReal (A * ((1 / 2 : ℝ) ^ (n + 1)) ^ k)) :
    ∑' k : ℕ, (2 : ℝ≥0∞) ^ ((k + 1) * n) * μ (B k) ≠ ∞ := by
  have h2 : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
  have key : ∀ k : ℕ, (2 : ℝ≥0∞) ^ ((k + 1) * n) * μ (B k) ≤
      ENNReal.ofReal A * 2 ^ n * 2⁻¹ ^ k := by
    intro k
    refine (mul_le_mul_right (hB k) _).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
    calc (2 : ℝ≥0∞) ^ ((k + 1) * n) * (ENNReal.ofReal A * (2⁻¹ ^ (n + 1)) ^ k)
        = ENNReal.ofReal A * 2 ^ n * 2⁻¹ ^ k * (2 * 2⁻¹) ^ (k * n) := by ring
      _ = ENNReal.ofReal A * 2 ^ n * 2⁻¹ ^ k := by rw [h2, one_pow, mul_one]
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum key)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp)) (by simp)

end SandpileBall
