import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Tails of polynomial times geometric bounds

For `0 ≤ θ < 1` and `k : ℕ`, the series `∑ N, (N + 1)^k θ^N` converges and its tails
`∑_{N ≥ n} (N + 1)^k θ^N` tend to zero (`tendsto_tsum_ge_pow_mul_geometric`).

Consequently, if a sequence of (not necessarily measurable) sets `B N` satisfies
`μ(B N) ≤ K (N + 1)^k θ^N` for a finite measure `μ`, then by countable subadditivity of the outer
measure `μ(⋃_{N ≥ n} B N) → 0` as `n → ∞` (`tendsto_measureReal_iUnion_ge`).
-/

open MeasureTheory Filter Topology

namespace SandpileBall

/-- For `0 ≤ θ < 1`, the series `∑ N, (N + 1)^k θ^N` is summable and its tails
`∑_{N ≥ n} (N + 1)^k θ^N` tend to zero as `n → ∞`. -/
theorem tendsto_tsum_ge_pow_mul_geometric (k : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ : θ < 1) :
    Summable (fun N : ℕ => ((N : ℝ) + 1) ^ k * θ ^ N) ∧
      Tendsto (fun n : ℕ => ∑' N : ℕ, if n ≤ N then ((N : ℝ) + 1) ^ k * θ ^ N else 0)
        atTop (𝓝 0) := by
  have hθn : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg hθ₀]
  refine ⟨?_, ?_⟩
  · have h : ∀ N : ℕ, ∑ m ∈ Finset.range (k + 1), (N : ℝ) ^ m * θ ^ N * (k.choose m : ℝ) =
        ((N : ℝ) + 1) ^ k * θ ^ N := by
      intro N
      rw [add_pow, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [one_pow, mul_one]
      ring
    exact (summable_sum fun m _ =>
      (summable_pow_mul_geometric_of_norm_lt_one m hθn).mul_right _).congr h
  · refine (tendsto_sum_nat_add fun N : ℕ => ((N : ℝ) + 1) ^ k * θ ^ N).congr fun n => ?_
    have hsupp : Function.support (fun N : ℕ => if n ≤ N then ((N : ℝ) + 1) ^ k * θ ^ N else 0)
        ⊆ Set.range (· + n) := by
      intro N hN
      have hnN : n ≤ N := by
        by_contra h
        exact hN (by simp [h])
      exact ⟨N - n, Nat.sub_add_cancel hnN⟩
    refine Eq.trans ?_ ((add_left_injective n).tsum_eq hsupp)
    refine tsum_congr fun N => ?_
    simp

/-- If the `N`-th set has measure at most `K (N + 1)^k θ^N` with `0 ≤ θ < 1`, then the measure of
the union of the sets with index at least `n` tends to zero as `n → ∞`. The sets need not be
measurable. -/
theorem tendsto_measureReal_iUnion_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (B : ℕ → Set Ω) {K θ : ℝ} (k : ℕ) (hK : 0 ≤ K) (hθ₀ : 0 ≤ θ)
    (hθ : θ < 1) (hB : ∀ N, μ.real (B N) ≤ K * ((N : ℝ) + 1) ^ k * θ ^ N) :
    Tendsto (fun n : ℕ => μ.real (⋃ N : ℕ, ⋃ (_ : n ≤ N), B N)) atTop (𝓝 0) := by
  obtain ⟨hs, htail⟩ := tendsto_tsum_ge_pow_mul_geometric k hθ₀ hθ
  set f : ℕ → ℝ := fun N => ((N : ℝ) + 1) ^ k * θ ^ N with hf
  have hf₀ : ∀ N, 0 ≤ f N := fun N => by positivity
  set g : ℕ → ℕ → ℝ := fun n N => if n ≤ N then f N else 0 with hg
  have hg₀ : ∀ n N, 0 ≤ g n N := fun n N => by
    simp only [hg]
    split_ifs
    exacts [hf₀ N, le_rfl]
  have hgs : ∀ n, Summable (g n) := fun n => hs.of_nonneg_of_le (hg₀ n) fun N => by
    simp only [hg]
    split_ifs
    exacts [le_rfl, hf₀ N]
  have hbound : ∀ n, μ.real (⋃ N : ℕ, ⋃ (_ : n ≤ N), B N) ≤ K * ∑' N, g n N := by
    intro n
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK (tsum_nonneg (hg₀ n))) ?_
    rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun N => mul_nonneg hK (hg₀ n N))
      ((hgs n).mul_left K)]
    refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun N => ?_)
    by_cases hnN : n ≤ N
    · refine (measure_mono (Set.iUnion_subset fun _ => subset_rfl)).trans ?_
      rw [← ofReal_measureReal (measure_ne_top μ (B N))]
      refine ENNReal.ofReal_le_ofReal ((hB N).trans_eq ?_)
      simp only [hg, hf, hnN, ↓reduceIte]
      ring
    · simp [hnN]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using htail.const_mul K) (fun n => measureReal_nonneg) hbound

end SandpileBall
