import SandpilePercolationBall.LocalDensity.ProtectDef

/-!
# The probability that a site is marked

A site `x` is marked if it is a centre of an exceptional pattern of some size `2^j s₀` and some
translate. The pattern of size `2^j s₀` has at most `2^j s₀` positions `p`, and `x` is the centre
of position `p` only for the translate with left endpoint `x - p e`. A union bound therefore gives
`P(x marked) ≤ ∑_j 2^j s₀ B_j` as soon as every pattern of size `2^j s₀` is exceptional with
probability at most `B_j`.

With `B_0 = exp (C s₀ - c s₀^{1.404})` and `B_j = exp (-c (2^j s₀)^{1.3})` for `j ≥ 1`, the term
`s₀ B_0` tends to zero, and the remaining sum is bounded by the tail `∑_{n ≥ s₀} n exp (-c n^{1.3})`
of a convergent series, so `P(x marked) → 0` as `s₀ → ∞`.

## Main statements

* `SandpileBall.setOf_isMarkedSite_subset`: the event that `x` is marked is contained in the union
  of the events that the translates having `x` as a centre are exceptional.
* `SandpileBall.measure_isMarkedSite_le`: the union bound `P(x marked) ≤ ∑_j 2^j s₀ B_j`.
* `SandpileBall.tendsto_measure_isMarkedSite`: `P(x marked) → 0` as `s₀ → ∞`.
-/

namespace SandpileBall

open MeasureTheory Filter Topology Finset
open scoped ENNReal

variable {d : ℕ}

/-! ### The union bound -/

/-- A site `x` is marked only if one of the at most `2^j s₀` translates of the pattern of size
`2^j s₀` having `x` as a centre is exceptional. -/
theorem setOf_isMarkedSite_subset (P : ProtectSetup d) (β : Config d → (Site d → ℤ) → ℝ)
    (s₀ : ℕ) (x : Site d) :
    {ω | IsMarkedSite P β s₀ ω x} ⊆
      ⋃ j, ⋃ p ∈ patternPositions s₀ P.b₀ j,
        {ω | IsExceptionalPattern P β s₀ ω j (x - p • P.e)} := by
  rintro ω ⟨j, start, hex, p, hp, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨j, p, hp, ?_⟩
  rwa [patternCentre, add_sub_cancel_right]

/-- **Union bound.** If every pattern of size `2^j s₀` is exceptional with probability at most
`B j`, then `x` is marked with probability at most `∑_j 2^j s₀ B j`. -/
theorem measure_isMarkedSite_le (μ : Measure (Config d)) (P : ProtectSetup d)
    (β : Config d → (Site d → ℤ) → ℝ) (s₀ : ℕ) (x : Site d) (B : ℕ → ℝ≥0∞)
    (hB : ∀ j start, μ {ω | IsExceptionalPattern P β s₀ ω j start} ≤ B j) :
    μ {ω | IsMarkedSite P β s₀ ω x} ≤ ∑' j, ((2 ^ j * s₀ : ℕ) : ℝ≥0∞) * B j := by
  refine (measure_mono (setOf_isMarkedSite_subset P β s₀ x)).trans <|
    (measure_iUnion_le _).trans <| ENNReal.tsum_le_tsum fun j => ?_
  refine (measure_biUnion_finset_le _ _).trans <|
    (Finset.sum_le_sum fun p _ => hB j _).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact card_image_le.trans (card_range _).le

/-! ### Numerical estimates -/

/-- If `c x^{0.404} ≥ C + 1`, then `C x - c x^{1.404} ≤ -x`. -/
theorem mul_sub_mul_rpow_le_neg {C c x : ℝ} (hx : 0 ≤ x) (h : C + 1 ≤ c * x ^ (0.404 : ℝ)) :
    C * x - c * x ^ (1.404 : ℝ) ≤ -x := by
  have hsplit : x ^ (1.404 : ℝ) = x * x ^ (0.404 : ℝ) := by
    rw [show (1.404 : ℝ) = 1 + 0.404 by norm_num, Real.rpow_one_add' hx (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_left h hx
  rw [hsplit]
  linarith

/-- `s exp (C s - c s^{1.404}) → 0` as `s → ∞`, for `c > 0`. -/
theorem tendsto_natCast_mul_exp_sub_rpow {C c : ℝ} (hc : 0 < c) :
    Tendsto (fun s : ℕ => (s : ℝ) * Real.exp (C * s - c * (s : ℝ) ^ (1.404 : ℝ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun s : ℕ => (s : ℝ) * Real.exp (-(s : ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ s : ℕ in atTop, C + 1 ≤ c * (s : ℝ) ^ (0.404 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      (((tendsto_rpow_atTop (by norm_num)).const_mul_atTop hc).eventually_ge_atTop (C + 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun s => by positivity) ?_
  filter_upwards [hev] with s hs
  gcongr
  exact mul_sub_mul_rpow_le_neg (Nat.cast_nonneg _) hs

/-- `n ≤ n^y` for natural numbers `n` and real exponents `y ≥ 1`. -/
theorem natCast_le_natCast_rpow {y : ℝ} (hy : 1 ≤ y) (n : ℕ) : (n : ℝ) ≤ (n : ℝ) ^ y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  · exact Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hy

/-- The series `∑_n n exp (-c n^{1.3})` converges for `c > 0`. -/
theorem tsum_natCast_mul_exp_neg_rpow_ne_top {c : ℝ} (hc : 0 < c) :
    ∑' n : ℕ, (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(c * (n : ℝ) ^ (1.3 : ℝ)))) ≠ ∞ := by
  refine ne_top_of_le_ne_top
    (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, (n : ℝ) ^ 1 * Real.exp (-c * n))) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
    (Real.summable_pow_mul_exp_neg_nat_mul 1 hc)]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [pow_one, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  rw [neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (natCast_le_natCast_rpow (by norm_num) n) hc.le

/-- The sum of `G` over the sizes `2^{j+1} s₀`, `j ≥ 0`, is at most the tail `∑_{n ≥ s₀} G n`. -/
theorem tsum_two_pow_succ_mul_le (G : ℕ → ℝ≥0∞) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) :
    ∑' j : ℕ, G (2 ^ (j + 1) * s₀) ≤ ∑' k : ℕ, G (k + s₀) := by
  have hle : ∀ j : ℕ, s₀ ≤ 2 ^ (j + 1) * s₀ := fun j => Nat.le_mul_of_pos_left _ (by positivity)
  have hinj : Function.Injective fun j : ℕ => 2 ^ (j + 1) * s₀ - s₀ := by
    intro i j hij
    have h : 2 ^ (i + 1) * s₀ = 2 ^ (j + 1) * s₀ := by
      have := congrArg (· + s₀) hij
      simpa only [Nat.sub_add_cancel (hle _)] using this
    exact Nat.succ_injective (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hs₀ h))
  calc ∑' j : ℕ, G (2 ^ (j + 1) * s₀)
      = ∑' j : ℕ, (fun k => G (k + s₀)) (2 ^ (j + 1) * s₀ - s₀) := by
        simp only [Nat.sub_add_cancel (hle _)]
    _ ≤ ∑' k : ℕ, G (k + s₀) := ENNReal.tsum_comp_le_tsum_of_injective hinj fun k => G (k + s₀)

/-! ### The limit -/

/-- `P(x marked) → 0` as `s₀ → ∞`, given the per-pattern failure bounds
`exp (C s₀ - c s₀^{1.404})` at the initial size and `exp (-c s^{1.3})`, `s = 2^j s₀`, above. -/
theorem tendsto_measure_isMarkedSite (μ : Measure (Config d)) (P : ProtectSetup d)
    (β : Config d → (Site d → ℤ) → ℝ) (x : Site d) {C c : ℝ} (hc : 0 < c)
    (h0 : ∀ᶠ s₀ : ℕ in atTop, ∀ start, μ {ω | IsExceptionalPattern P β s₀ ω 0 start} ≤
      ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))))
    (hj : ∀ᶠ s₀ : ℕ in atTop, ∀ j start, 1 ≤ j →
      μ {ω | IsExceptionalPattern P β s₀ ω j start} ≤
        ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))) :
    Tendsto (fun s₀ : ℕ => μ {ω | IsMarkedSite P β s₀ ω x}) atTop (𝓝 0) := by
  set G : ℕ → ℝ≥0∞ := fun n =>
    (n : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(c * (n : ℝ) ^ (1.3 : ℝ))))
  have hlim0 : Tendsto (fun s₀ : ℕ => (s₀ : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ)))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (tendsto_natCast_mul_exp_sub_rpow (C := C) hc)
    rw [ENNReal.ofReal_zero] at h
    refine h.congr fun s => ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hlim : Tendsto (fun s₀ : ℕ => (s₀ : ℝ≥0∞) *
      ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))) + ∑' k, G (k + s₀))
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      hlim0.add (ENNReal.tendsto_sum_nat_add G (tsum_natCast_mul_exp_neg_rpow_ne_top hc))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [h0, hj, eventually_ge_atTop 1] with s₀ h0s hjs hs₀
  let B : ℕ → ℝ≥0∞ := fun j => if j = 0 then
    ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))) else
    ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))
  have hB : ∀ j start, μ {ω | IsExceptionalPattern P β s₀ ω j start} ≤ B j := by
    intro j start
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simpa only [B, ↓reduceIte] using h0s start
    · simpa only [B, hj1.ne', ↓reduceIte] using hjs j start hj1
  refine (measure_isMarkedSite_le μ P β s₀ x B hB).trans ?_
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [B, ↓reduceIte, Nat.add_one_ne_zero, pow_zero, one_mul]
  exact add_le_add le_rfl (tsum_two_pow_succ_mul_le G hs₀)

end SandpileBall
