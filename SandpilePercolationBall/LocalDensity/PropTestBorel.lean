import SandpilePercolationBall.LocalDensity.PropTestInputs
import SandpilePercolationBall.Combinatorics.PatternsList
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Borel–Cantelli and numerics for Proposition `test`

Section 7 of the source (S4(d) of the blueprint): the Borel–Cantelli lemma for finite families of
events at each scale `n`, and elementary bounds on the list parameters `N = listLength R s₀` and
`D = listScale R s₀` at the radius `R = n^{1/d}`.

## Main statements

* `ae_eventually_forall_notMem`: if the probabilities of the events at scale `n` sum to at most
  `n^{-2}` for `n` large, then almost surely `ω` lies in none of them for `n` large.
* `exists_q₀_listBound`: the choice of `q₀` with `e^{C₃} (2q)^{c₁} ≤ e^{-5d}` for `q ≤ q₀`.
* `eventually_le_listScale_scale`: `D → ∞`.
* `listBound_le_of_card`: `(2q)^{|Z|} + J^{|Z|} ε ≤ (2q)^{c₁ N} + J^N ε` for `c₁ N ≤ |Z| ≤ N`.
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Borel–Cantelli -/

/-- **Borel–Cantelli for finite families.** If, for `n` large, the events `T n k`, `k ∈ S n`,
have probabilities summing to at most `n^{-2}`, then almost surely, for `n` large, `ω` lies in
none of them. -/
theorem ae_eventually_forall_notMem {p : unitInterval} {ι : Type*} (S : ℕ → Finset ι)
    (T : ℕ → ι → Set (Config d))
    (hT : ∀ᶠ n : ℕ in atTop, ∑ k ∈ S n, (percolation d p).real (T n k) ≤ ((n : ℝ) ^ 2)⁻¹) :
    ∀ᵐ ω ∂percolation d p, ∀ᶠ n : ℕ in atTop, ∀ k ∈ S n, ω ∉ T n k := by
  set μ := percolation d p
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hT
  set U : ℕ → Set (Config d) := fun n => ⋃ k ∈ S (n + N₀), T (n + N₀) k
  have hU : ∀ n, μ (U n) ≤ ENNReal.ofReal ((((n + N₀ : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro n
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc ∑ k ∈ S (n + N₀), μ (T (n + N₀) k)
        = ENNReal.ofReal (∑ k ∈ S (n + N₀), μ.real (T (n + N₀) k)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
          exact Finset.sum_congr rfl fun _ _ => (ofReal_measureReal).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hN₀ _ (Nat.le_add_left _ _))
  have hsum : Summable fun n : ℕ => (((n + N₀ : ℕ) : ℝ) ^ 2)⁻¹ :=
    (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) N₀).2
      (Real.summable_nat_pow_inv.2 (by norm_num))
  have htsum : ∑' n, μ (U n) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hU)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hω
  refine eventually_atTop.2 ⟨N₁ + N₀, fun n hn k hk hωk => ?_⟩
  have h := hN₁ (n - N₀) (by omega)
  have hn' : n - N₀ + N₀ = n := by omega
  simp only [U, hn', Set.mem_iUnion, not_exists] at h
  exact h k hk hωk

/-! ### Numerics -/

/-- The choice of `q₀`: for `0 < q ≤ q₀`, `2q ≤ 1` and `C₃ + c₁ log(2q) ≤ -5d`. -/
theorem exists_q₀_listBound (d : ℕ) {c₁ : ℝ} (hc₁ : 0 < c₁) (C₃ : ℝ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
      2 * q ≤ 1 ∧ C₃ + c₁ * Real.log (2 * q) ≤ -(5 * d) := by
  set e := Real.exp ((-(5 * d) - |C₃|) / c₁)
  have he : 0 < e := Real.exp_pos _
  refine ⟨min (1 / 4) (e / 2), lt_min (by norm_num) (by positivity), fun q hq hqq₀ => ⟨?_, ?_⟩⟩
  · linarith [min_le_left (1 / 4 : ℝ) (e / 2)]
  · have h₁ : 2 * q ≤ e := by linarith [min_le_right (1 / 4 : ℝ) (e / 2)]
    have h₂ : Real.log (2 * q) ≤ (-(5 * d) - |C₃|) / c₁ := by
      rw [← Real.log_exp ((-(5 * d) - |C₃|) / c₁)]
      exact Real.log_le_log (by positivity) h₁
    have h₃ : c₁ * Real.log (2 * q) ≤ -(5 * d) - |C₃| := by
      rw [le_div_iff₀ hc₁] at h₂
      linarith
    linarith [le_abs_self C₃]

/-- The scale `D = listScale R s₀` at the radius `R = n^{1/d}` tends to infinity. -/
theorem eventually_le_listScale_scale (hd : 1 ≤ d) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (D₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, D₀ ≤ listScale (scale d n) s₀ := by
  have hR : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun n : ℕ => Real.log (scale d n) ^ (0.612 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (Real.tendsto_log_atTop.comp hR)
  filter_upwards [hR.eventually (eventually_isLargeRadius s₀),
    hL.eventually_ge_atTop (Real.log (D₀ + 2) / 0.75)] with n hn hn'
  obtain ⟨-, -, -, h₁, -⟩ := listParams_bounds hs₀ hn
  have h₂ : Real.log (D₀ + 2) ≤ Real.log (listScale (scale d n) s₀) := by
    have := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.75)).1 hn'
    linarith
  have hpos : (0 : ℝ) < D₀ + 2 := by positivity
  have hD : (0 : ℝ) < listScale (scale d n) s₀ := by
    by_contra h
    have h0 : (listScale (scale d n) s₀ : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h0, Real.log_zero] at h₂
    have : 0 < Real.log (D₀ + 2) := Real.log_pos (by
      have : (0 : ℝ) ≤ D₀ := Nat.cast_nonneg _
      linarith)
    linarith
  have h₃ := (Real.log_le_log_iff hpos hD).1 h₂
  have : (D₀ : ℝ) ≤ listScale (scale d n) s₀ := by linarith
  exact_mod_cast this

/-- The bound of `list_event_prob_le` in terms of the length `N` of the list, for between `c₁ N`
and `N` centres, `2q ≤ 1` and `J ≥ 1`. -/
theorem listBound_le_of_card {q J c₁ : ℝ} {N n : ℕ} (hq : 0 < q) (hq1 : 2 * q ≤ 1) (hJ : 1 ≤ J)
    (hn₁ : c₁ * N ≤ n) (hn₂ : n ≤ N) (ε : ℝ) (hε : 0 ≤ ε) :
    (2 * q) ^ n + J ^ n * ε ≤ (2 * q) ^ (c₁ * N) + J ^ N * ε := by
  have h₁ : (2 * q) ^ n ≤ (2 * q) ^ (c₁ * N) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hq1 hn₁
  have h₂ : J ^ n ≤ J ^ N := pow_le_pow_right₀ hJ hn₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hε
  linarith

end SandpileBall
