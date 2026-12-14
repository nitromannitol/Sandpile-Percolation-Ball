import SandpilePercolationBall.Percolation.DensityThresholdRiemann
import SandpilePercolationBall.Percolation.Density
import SandpilePercolationBall.Green.Threshold

/-!
# Density at a center above a polylogarithmic threshold

This is input (ii) of Section 2 of the manuscript: almost surely, for every `K`, there are
thresholds `T(z) ≥ 1`, polylogarithmic in every polynomial box, such that
`HasDensityAt ω θ K C z s` holds for all centers `z` and all scales `s ≥ T(z)`.

One partition is used per range of scales `9^m ≤ s ≤ 9^{m+1}`: the triadic cubes of level `m`,
of side `3^m ≤ s^{1/2}`. The *bad event* at level `m` around `z` is that one of the
`O(3^{dm})` cubes `□_m(3^m k)` with `|3^m k - z|_∞ ≤ (K + 5) 9^{m+1}` has density further than
`(3^{m+1})^{-1/4} ≤ s^{-1/8}` from `θ` (`densityBadEvent`). Off this event the deterministic
estimate of `Percolation/DensityThresholdRiemann.lean` gives `HasDensityAt` for every `s` in the
range (`hasDensityAt_of_notMem_densityBadEvent`).

By the Markov inequality and the estimate of Dario and Gu with exponent
`σ = 2(d-1)/(3d² + 2d - 1) > 0`, one cube deviates with probability at most
`2 exp(-(3^{-(m+1)/4} / (C 3^{-dm/2}))^σ) ≤ 2 exp(-x_m / (3C)^σ)` with
`x_m = (3^{m+1})^{3σ/4}`, because `3^{-dm/2} ≤ 3^{-m}` for `d ≥ 2`. The number of cubes is
absorbed by the stretched exponential: the bad event has probability at most `A exp(-x_m / A)`
(`exists_measure_densityBadEvent_le`). If `R ≤ 9^{m+1}` then `R^{3σ/8} ≤ x_m`, and summing over
the levels gives `ℙ(∃ s ≥ R, ¬ HasDensityAt ω θ K C z s) ≤ A' exp(-R^{3σ/8} / A')`.

The threshold is `T(z) = 9^{J + 1}`, where `J` is the last level of a bad event around `z`
(`densityThreshold`). It has the same stretched exponential tail, so the thresholds are at most
`(log l)^{16/(3σ)}` in the boxes `|z|_∞ ≤ l^{C₀}` for `l` large, almost surely
(`ae_forall_eventually_le_log_rpow`). By the Borel–Cantelli lemma, almost surely there are
finitely many bad levels around every site.

## Main statements

* `hasDensityAt_of_notMem_densityBadEvent`: the deterministic step.
* `exists_measure_densityBadEvent_le`: the probability of a bad event.
* `measureReal_exists_not_hasDensityAt_le`: `ℙ(∃ s ≥ S, ¬ HasDensityAt ω θ K C z s)` has a
  stretched exponential tail in `S`, uniformly in `z`.
* `ae_forall_hasDensityAt_of_threshold`: almost surely, for every `K ∈ ℕ`, there are thresholds,
  polylogarithmic in polynomial boxes, above which `HasDensityAt` holds.
* `ae_hasDensityAt_of_threshold`: the same for one real `K`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The bad events -/

/-- The tolerance `(3^{m+1})^{-1/4} = (9^{m+1})^{-1/8}` for the densities at level `m`. -/
noncomputable def densityTolerance (m : ℕ) : ℝ := ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ))

/-- The bad event at level `m` around `z`: one of the triadic cubes `□_m(3^m k)`, with `k`
within `9 (K + 5) 3^m + 1` of the index of a cube containing `z`, has density further than
`densityTolerance m` from `θ`. These cubes include those with `|3^m k - z|_∞ ≤ (K + 5) 9^{m+1}`
(`sub_triadicIndex_mem_indexBox`). -/
def densityBadEvent (θ : ℝ) (K m : ℕ) (z : Site d) : Set (Config d) :=
  ⋃ k ∈ indexBox (d := d) ((9 * (K + 5) * 3 ^ m + 1 : ℕ) : ℤ),
    {ω | densityTolerance m <
      |clusterDensity ω m (fun i => 3 ^ m * (k i + triadicIndex m z i)) - θ|}

lemma nine_pow_eq_sq (n : ℕ) : (9 : ℝ) ^ n = ((3 : ℝ) ^ n) ^ 2 := by
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma densityTolerance_le_rpow {m : ℕ} {s : ℝ} (hs₀ : 0 < s) (hs : s ≤ 9 ^ (m + 1)) :
    densityTolerance m ≤ s ^ (-(1 / 8 : ℝ)) := by
  have h := Real.rpow_le_rpow_of_nonpos hs₀ hs (by norm_num : -(1 / 8 : ℝ) ≤ 0)
  rw [nine_pow_eq_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
  rw [densityTolerance]
  convert h using 2
  norm_num

/-- A triadic cube `□_m(3^m k)` with `|3^m k - z|_∞ ≤ (K + 5) 9^{m+1}` is one of the cubes of
the bad event at level `m` around `z`. -/
lemma sub_triadicIndex_mem_indexBox {K m : ℕ} {z k : Site d}
    (hk : ∀ i, |(3 : ℝ) ^ m * k i - z i| ≤ (K + 5) * 9 ^ (m + 1)) :
    k - triadicIndex m z ∈ indexBox (d := d) ((9 * (K + 5) * 3 ^ m + 1 : ℕ) : ℤ) := by
  rw [mem_indexBox]
  intro i
  have h₁ : |3 ^ m * k i - z i| ≤ ((K : ℤ) + 5) * 9 ^ (m + 1) := by exact_mod_cast hk i
  have h₂ := abs_sub_three_pow_mul_triadicIndex_le m z i
  have h₃ := two_mul_triadicHalf_add_one m
  have h₄ := triadicHalf_nonneg m
  have hpos : (0 : ℤ) < 3 ^ m := by positivity
  have e9 : (9 : ℤ) ^ (m + 1) = 9 * 3 ^ m * 3 ^ m := by
    rw [pow_succ, show (9 : ℤ) = 3 * 3 by norm_num, mul_pow]
    ring
  have h₅ : |3 ^ m * (k i - triadicIndex m z i)| ≤
      |3 ^ m * k i - z i| + |z i - 3 ^ m * triadicIndex m z i| := by
    rw [mul_sub]
    exact abs_sub_le _ _ _
  rw [abs_mul, abs_of_pos hpos] at h₅
  rw [e9] at h₁
  have h₆ : 3 ^ m * |k i - triadicIndex m z i| < 3 ^ m * (9 * ((K : ℤ) + 5) * 3 ^ m + 1) := by
    linarith
  have h₇ := lt_of_mul_lt_mul_left h₆ hpos.le
  simp only [Pi.sub_apply]
  push_cast
  linarith

/-- **The deterministic step.** Off the bad event at level `m` around `z`, the density of the
infinite cluster at `z` holds at every scale `9^m ≤ s ≤ 9^{m+1}`. -/
theorem hasDensityAt_of_notMem_densityBadEvent (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) {K m : ℕ} {z : Site d} {ω : Config d} (hω : ω ∉ densityBadEvent θ K m z)
    {s : ℝ} (hs₁ : (9 : ℝ) ^ m ≤ s) (hs₂ : s ≤ 9 ^ (m + 1)) :
    HasDensityAt ω θ K (densityConstant d K) z s := by
  have hspos : 0 < s := lt_of_lt_of_le (by positivity) hs₁
  refine hasDensityAt_of_forall_abs_clusterDensity_sub_le hd hθ₀ hθ₁ (Nat.cast_nonneg K) hs₁
    fun k hk => ?_
  have hk' := sub_triadicIndex_mem_indexBox (K := K) (m := m) (z := z) (k := k) fun i =>
    (hk i).trans (mul_le_mul_of_nonneg_left hs₂ (by positivity))
  simp only [densityBadEvent, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hω
  have h₁ := hω _ hk'
  have e : (fun i => 3 ^ m * ((k - triadicIndex m z) i + triadicIndex m z i)) =
      fun i => (3 : ℤ) ^ m * k i := by
    funext i
    simp
  rw [e] at h₁
  exact h₁.trans (densityTolerance_le_rpow hspos hs₂)

/-! ### Scalar estimates -/

/-- The rate `x_m = (3^{m+1})^{3σ/4}` of the stretched exponential bound at level `m`. -/
noncomputable def densityRate (σ : ℝ) (m : ℕ) : ℝ := ((3 : ℝ) ^ (m + 1)) ^ (3 * σ / 4)

lemma densityRate_nonneg (σ : ℝ) (m : ℕ) : 0 ≤ densityRate σ m := by
  unfold densityRate
  positivity

/-- A power is absorbed by a stretched exponential:
`x^n exp(-x/A) ≤ (2A)^n n! exp(-x/(2A))`. -/
lemma pow_mul_exp_neg_div_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (n : ℕ) :
    x ^ n * Real.exp (-(x / A)) ≤ (2 * A) ^ n * n.factorial * Real.exp (-(x / (2 * A))) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (x := x / (2 * A)) (by positivity) n
  rw [div_le_iff₀ hf] at h
  have h₂ : x ^ n = (2 * A) ^ n * (x / (2 * A)) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
  have h₃ : Real.exp (x / (2 * A)) * Real.exp (-(x / A)) = Real.exp (-(x / (2 * A))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc x ^ n * Real.exp (-(x / A)) = (2 * A) ^ n * (x / (2 * A)) ^ n * Real.exp (-(x / A)) := by
        rw [h₂]
    _ ≤ (2 * A) ^ n * (Real.exp (x / (2 * A)) * n.factorial) * Real.exp (-(x / A)) := by
        gcongr
    _ = (2 * A) ^ n * n.factorial * Real.exp (-(x / (2 * A))) := by
        rw [← h₃]
        ring

/-- If `R ≤ 9^{m+1}` then `R^{3σ/8} ≤ x_m`. -/
lemma rpow_le_densityRate {σ R : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R) {m : ℕ}
    (h : R ≤ 9 ^ (m + 1)) : R ^ (3 * σ / 8) ≤ densityRate σ m := by
  calc R ^ (3 * σ / 8) ≤ ((9 : ℝ) ^ (m + 1)) ^ (3 * σ / 8) :=
        Real.rpow_le_rpow hR h (by positivity)
    _ = densityRate σ m := by
        rw [nine_pow_eq_sq, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), densityRate]
        congr 1
        push_cast
        ring

/-- The bounds `exp(-x_m / A)` are summable over the levels. -/
lemma summable_exp_neg_densityRate {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A) :
    Summable fun m : ℕ => Real.exp (-(densityRate σ m / A)) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set γ := Real.log 3 * (3 * σ / 4) with hγ
  have hγ0 : 0 < γ := by positivity
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_)
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (div_pos hγ0 hA)))
  rw [Real.exp_le_exp]
  have h₁ : densityRate σ m = Real.exp (γ * (m + 1)) := by
    rw [densityRate, Real.rpow_def_of_pos (by positivity), Real.log_pow, hγ]
    push_cast
    ring_nf
  have h₂ := Real.add_one_le_exp (γ * (m + 1))
  have h₃ : (m : ℝ) * γ ≤ densityRate σ m := by
    rw [h₁]
    linarith
  have e : (m : ℝ) * -(γ / A) = -((m * γ) / A) := by ring
  rw [e]
  exact neg_le_neg (div_le_div_of_nonneg_right h₃ hA.le)

/-! ### Probability of the bad events -/

section Probability

variable {p : unitInterval} {C σ : ℝ}

/-- One triadic cube deviates by more than the tolerance with probability at most
`2 exp(-x_m / (3C)^σ)`. -/
lemma measure_densityTolerance_lt_le (hC : 0 < C) (hσ : 0 < σ) (hd : 2 ≤ d)
    (h : ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|clusterDensity ω m z - percolationProbability d p| /
            (C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)))) ^ σ)) ∂(percolation d p) ≤ 2)
    (m : ℕ) (z : Site d) (hz : ∀ i, (3 : ℤ) ^ m ∣ z i) :
    percolation d p {ω | densityTolerance m < |clusterDensity ω m z - percolationProbability d p|}
      ≤ ENNReal.ofReal (2 * Real.exp (-(densityRate σ m / (3 * C) ^ σ))) := by
  set W : ℝ := 3 ^ (m + 1) with hW
  have hW0 : 0 < W := by positivity
  set a := C * (3 : ℝ) ^ (-((d : ℝ) * m / 2))
  have ha0 : 0 < a := by positivity
  have htol : 0 ≤ densityTolerance m := by
    unfold densityTolerance
    positivity
  have hm := measure_mul_lt_abs_le ((measurable_clusterDensity m z).sub_const _) ha0 hσ.le
    (div_nonneg htol ha0.le) (h m z hz)
  rw [mul_div_cancel₀ _ ha0.ne'] at hm
  refine hm.trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by norm_num)
  -- The lower bound `W^{3/4} / (3C) ≤ t`.
  have h₁ : a ≤ 3 * C / W := by
    have hexp : -((d : ℝ) * m / 2) ≤ -(m : ℝ) := by
      have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
      have := mul_le_mul_of_nonneg_right h2 m.cast_nonneg
      linarith
    have h3 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hexp
    rw [Real.rpow_neg (x := 3) (y := (m : ℝ)) (by norm_num), Real.rpow_natCast] at h3
    have e : 3 * C / W = C * ((3 : ℝ) ^ m)⁻¹ := by
      rw [hW, pow_succ]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left h3 hC.le
  have h₂ : W ^ (3 / 4 : ℝ) / (3 * C) ≤ densityTolerance m / a := by
    have e : W ^ (3 / 4 : ℝ) / (3 * C) = densityTolerance m / (3 * C / W) := by
      rw [densityTolerance, ← hW, div_div_eq_mul_div, ← Real.rpow_add_one hW0.ne']
      norm_num
    rw [e]
    exact div_le_div_of_nonneg_left htol ha0 h₁
  calc densityRate σ m / (3 * C) ^ σ = (W ^ (3 / 4 : ℝ) / (3 * C)) ^ σ := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hW0.le, densityRate,
          ← hW]
        congr 2
        ring
    _ ≤ (densityTolerance m / a) ^ σ := Real.rpow_le_rpow (by positivity) h₂ hσ.le

/-- The bad event at level `m` has probability at most
`(6K + 31)^d (3^{m+1})^d · 2 exp(-x_m / (3C)^σ)`. -/
lemma measure_densityBadEvent_le (hC : 0 < C) (hσ : 0 < σ) (hd : 2 ≤ d)
    (h : ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|clusterDensity ω m z - percolationProbability d p| /
            (C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)))) ^ σ)) ∂(percolation d p) ≤ 2)
    (K m : ℕ) (z : Site d) :
    percolation d p (densityBadEvent (percolationProbability d p) K m z) ≤
      ENNReal.ofReal ((6 * K + 31) ^ d * ((3 : ℝ) ^ (m + 1)) ^ d *
        (2 * Real.exp (-(densityRate σ m / (3 * C) ^ σ)))) := by
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => measure_densityTolerance_lt_le hC hσ hd h m _
    fun i => Dvd.intro _ rfl).trans ?_
  rw [Finset.sum_const, card_indexBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← mul_pow]
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

/-- **The probability of a bad event.** For every `K` there is `A > 0` such that the bad event
at level `m` around any site has probability at most `A exp(-x_m / A)`. -/
theorem exists_measure_densityBadEvent_le (hC : 0 < C) (hσ : 0 < σ) (hd : 2 ≤ d)
    (h : ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|clusterDensity ω m z - percolationProbability d p| /
            (C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)))) ^ σ)) ∂(percolation d p) ≤ 2)
    (K : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (z : Site d),
      percolation d p (densityBadEvent (percolationProbability d p) K m z) ≤
        ENNReal.ofReal (A * Real.exp (-(densityRate σ m / A))) := by
  set A₁ := (3 * C) ^ σ
  have hA₁ : 0 < A₁ := by positivity
  set n := ⌈4 * d / (3 * σ)⌉₊ with hn
  set A₂ := 2 * (6 * (K : ℝ) + 31) ^ d * ((2 * A₁) ^ n * n.factorial) with hA₂
  have hA₂0 : 0 < A₂ := by positivity
  refine ⟨max A₂ (2 * A₁), lt_max_of_lt_left hA₂0, fun m z => ?_⟩
  refine (measure_densityBadEvent_le hC hσ hd h K m z).trans (ENNReal.ofReal_le_ofReal ?_)
  set x := densityRate σ m with hx
  have hx0 : 0 ≤ x := densityRate_nonneg σ m
  -- `(3^{m+1})^d ≤ x^n`.
  have hWx : ((3 : ℝ) ^ (m + 1)) ^ d ≤ x ^ n := by
    have hW1 : (1 : ℝ) ≤ 3 ^ (m + 1) := one_le_pow₀ (by norm_num)
    have hdn : (d : ℝ) ≤ 3 * σ / 4 * n := by
      have := Nat.le_ceil (4 * d / (3 * σ))
      rw [← hn, div_le_iff₀ (by positivity)] at this
      linarith
    rw [hx, densityRate, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW1 hdn
  have hab := pow_mul_exp_neg_div_le hx0 hA₁ n
  have hmono : Real.exp (-(x / (2 * A₁))) ≤ Real.exp (-(x / max A₂ (2 * A₁))) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx0 (by positivity) (le_max_right _ _)
  calc (6 * (K : ℝ) + 31) ^ d * ((3 : ℝ) ^ (m + 1)) ^ d * (2 * Real.exp (-(x / A₁)))
      ≤ (6 * (K : ℝ) + 31) ^ d * x ^ n * (2 * Real.exp (-(x / A₁))) := by gcongr
    _ = 2 * (6 * (K : ℝ) + 31) ^ d * (x ^ n * Real.exp (-(x / A₁))) := by ring
    _ ≤ 2 * (6 * (K : ℝ) + 31) ^ d *
          ((2 * A₁) ^ n * n.factorial * Real.exp (-(x / (2 * A₁)))) := by gcongr
    _ = A₂ * Real.exp (-(x / (2 * A₁))) := by rw [hA₂]; ring
    _ ≤ max A₂ (2 * A₁) * Real.exp (-(x / max A₂ (2 * A₁))) :=
        mul_le_mul (le_max_left _ _) hmono (Real.exp_pos _).le (by positivity)

end Probability

/-! ### Tails -/

/-- **Summing over the levels.** If the events `E m` have probabilities at most
`A exp(-x_m / A)`, then the union of those with `R ≤ 9^{m+1}` has probability at most
`A G exp(-R^{3σ/8} / (2A))`, where `G = ∑_m exp(-x_m / (2A))`. -/
lemma measure_iUnion_le_of_densityRate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A) {E : ℕ → Set Ω}
    (hE : ∀ m, μ (E m) ≤ ENNReal.ofReal (A * Real.exp (-(densityRate σ m / A)))) {R : ℝ}
    (hR : 0 ≤ R) :
    μ (⋃ m, ⋃ (_ : R ≤ (9 : ℝ) ^ (m + 1)), E m) ≤
      ENNReal.ofReal (A * (∑' m, Real.exp (-(densityRate σ m / (2 * A)))) *
        Real.exp (-(R ^ (3 * σ / 8) / (2 * A)))) := by
  have hg := summable_exp_neg_densityRate hσ (by positivity : 0 < 2 * A)
  have hc : 0 ≤ A * Real.exp (-(R ^ (3 * σ / 8) / (2 * A))) := by positivity
  have hterm : ∀ m, μ (⋃ (_ : R ≤ (9 : ℝ) ^ (m + 1)), E m) ≤
      ENNReal.ofReal (A * Real.exp (-(R ^ (3 * σ / 8) / (2 * A))) *
        Real.exp (-(densityRate σ m / (2 * A)))) := by
    intro m
    by_cases hm : R ≤ (9 : ℝ) ^ (m + 1)
    · refine (measure_mono (Set.iUnion_subset fun _ => subset_rfl)).trans
        ((hE m).trans (ENNReal.ofReal_le_ofReal ?_))
      have h₁ := rpow_le_densityRate hσ.le hR hm
      have e : Real.exp (-(densityRate σ m / A)) = Real.exp (-(densityRate σ m / (2 * A))) *
          Real.exp (-(densityRate σ m / (2 * A))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring
      have h₂ : Real.exp (-(densityRate σ m / (2 * A))) ≤
          Real.exp (-(R ^ (3 * σ / 8) / (2 * A))) := by
        rw [Real.exp_le_exp, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right h₁ (by positivity)
      rw [e, ← mul_assoc]
      gcongr
    · rw [Set.iUnion_eq_empty.2 fun h => absurd h hm, measure_empty]
      exact bot_le
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum hterm).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hg.mul_left _), tsum_mul_left]
  congr 1
  ring

/-- The constants of a stretched exponential tail can be enlarged so that the bound also holds,
trivially, for `R ≤ 9`. -/
lemma exists_tail_constant {B₁ B₂ c : ℝ} (hB₂ : 0 < B₂) (hc : 0 ≤ c) :
    ∃ A : ℝ, 0 < A ∧ (∀ R : ℝ, 0 ≤ R →
        B₁ * Real.exp (-(R ^ c / B₂)) ≤ A * Real.exp (-(R ^ c) / A)) ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ 9 → 1 ≤ A * Real.exp (-(R ^ c) / A) := by
  have h9 : 0 < (9 : ℝ) ^ c := by positivity
  set A := max (max B₁ B₂) (3 * 9 ^ c) with hA
  have hA₁ : B₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : B₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA₃ : 3 * 9 ^ c ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA0, fun R hR => ?_, fun R hR hR9 => ?_⟩
  · have hRc : 0 ≤ R ^ c := Real.rpow_nonneg hR c
    have h₁ : Real.exp (-(R ^ c / B₂)) ≤ Real.exp (-(R ^ c) / A) := by
      rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hRc hB₂ hA₂
    exact mul_le_mul hA₁ h₁ (Real.exp_pos _).le hA0.le
  · have h₁ : R ^ c ≤ 9 ^ c := Real.rpow_le_rpow hR hR9 hc
    have h₂ : R ^ c / A ≤ 1 / 3 := by
      rw [div_le_iff₀ hA0]
      linarith
    have h₃ := Real.add_one_le_exp (-(R ^ c) / A)
    rw [neg_div] at h₃ ⊢
    have h₄ : (2 / 3 : ℝ) ≤ Real.exp (-(R ^ c / A)) := by linarith
    have h₅ : (3 : ℝ) ≤ A := by
      have : (1 : ℝ) ≤ 9 ^ c := Real.one_le_rpow (by norm_num) hc
      linarith
    calc (1 : ℝ) ≤ 3 * (2 / 3) := by norm_num
      _ ≤ A * Real.exp (-(R ^ c / A)) := mul_le_mul h₅ h₄ (by norm_num) hA0.le

/-! ### Thresholds -/

/-- The last level of a bad event around `z` (`0` if there is none, or if there are infinitely
many). -/
noncomputable def densityLastBadLevel (θ : ℝ) (K : ℕ) (z : Site d) (ω : Config d) : ℕ :=
  sSup {m | ω ∈ densityBadEvent θ K m z}

/-- The threshold `9^{J+1}` above the last bad level `J` around `z`. -/
noncomputable def densityThreshold (θ : ℝ) (K : ℕ) (z : Site d) (ω : Config d) : ℝ :=
  9 ^ (densityLastBadLevel θ K z ω + 1)

lemma one_le_densityThreshold (θ : ℝ) (K : ℕ) (z : Site d) (ω : Config d) :
    1 ≤ densityThreshold θ K z ω :=
  one_le_pow₀ (by norm_num)

/-- **Density above the threshold.** If there are finitely many bad levels around `z`, then
`HasDensityAt ω θ K C z s` holds at every scale `s` above the threshold. -/
theorem hasDensityAt_of_densityThreshold_le (hd : 1 ≤ d) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {K : ℕ} {z : Site d} {ω : Config d} (hfin : ∀ᶠ m in atTop, ω ∉ densityBadEvent θ K m z)
    {s : ℝ} (hs : densityThreshold θ K z ω ≤ s) :
    HasDensityAt ω θ K (densityConstant d K) z s := by
  obtain ⟨m, hm, hs₁, hs₂⟩ := exists_nine_pow_le_lt hs
  have hbdd : BddAbove {m | ω ∈ densityBadEvent θ K m z} := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hfin
    exact ⟨m₀, fun m' hm' => by
      by_contra h
      exact hm₀ m' (not_le.1 h).le hm'⟩
  have hω : ω ∉ densityBadEvent θ K m z := fun hm' => by
    have := le_csSup hbdd hm'
    unfold densityLastBadLevel at hm
    omega
  exact hasDensityAt_of_notMem_densityBadEvent hd hθ₀ hθ₁ hω hs₁ hs₂.le

/-- A threshold larger than `9` comes from a bad level `m` with `R ≤ 9^{m+1}`. -/
lemma setOf_le_densityThreshold_subset {θ R : ℝ} (hR : 9 < R) (K : ℕ) (z : Site d) :
    {ω | R ≤ densityThreshold θ K z ω} ⊆
      ⋃ m, ⋃ (_ : R ≤ (9 : ℝ) ^ (m + 1)), densityBadEvent θ K m z := by
  intro ω hω
  simp only [Set.mem_ofPred_eq, densityThreshold] at hω
  set S := {m | ω ∈ densityBadEvent θ K m z} with hS
  have hJ : densityLastBadLevel θ K z ω ≠ 0 := by
    intro h0
    rw [h0, zero_add, pow_one] at hω
    linarith
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hJ (by rw [densityLastBadLevel, ← hS, h, csSup_empty]; rfl)
  have hbdd : BddAbove S := by
    by_contra h
    exact hJ (Nat.sSup_of_not_bddAbove h)
  exact Set.mem_iUnion₂.2 ⟨_, hω, Nat.sSup_mem hne hbdd⟩

section Probability

variable {p : unitInterval}

/-- **The tail of the threshold.** -/
theorem exists_measureReal_le_densityThreshold_le {θ σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A)
    {K : ℕ} (hbad : ∀ (m : ℕ) (z : Site d), percolation d p (densityBadEvent θ K m z) ≤
      ENNReal.ofReal (A * Real.exp (-(densityRate σ m / A)))) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ (z : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ densityThreshold θ K z ω} ≤
        A' * Real.exp (-(R ^ (3 * σ / 8)) / A') := by
  obtain ⟨A', hA', h₁, h₂⟩ := exists_tail_constant (B₁ := A * ∑' m,
    Real.exp (-(densityRate σ m / (2 * A)))) (by positivity : 0 < 2 * A)
    (by positivity : 0 ≤ 3 * σ / 8)
  refine ⟨A', hA', fun z R hR => ?_⟩
  rcases le_or_gt R 9 with hR9 | hR9
  · exact measureReal_le_one.trans (h₂ R hR hR9)
  · refine (measureReal_mono (setOf_le_densityThreshold_subset hR9 K z)
      (measure_ne_top _ _)).trans ?_
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
      (measure_iUnion_le_of_densityRate hσ hA (hbad · z) hR)).trans ?_
    exact h₁ R hR

/-- **The density at a center fails above `S` with a stretched exponential tail.** For every
`K` there are `A, c > 0` such that for every center `z` and every `S ≥ 1`,
`ℙ(∃ s ≥ S, ¬ HasDensityAt ω θ K C z s) ≤ A exp(-S^c / A)`. In particular this bounds the
probability of a failure at some scale `s ∈ [S, 2S]`. -/
theorem measureReal_exists_not_hasDensityAt_le (hd : 2 ≤ d)
    (hdens : ClusterDensityEstimate d p) (K : ℕ) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (z : Site d) (S : ℝ), 1 ≤ S →
      (percolation d p).real {ω | ∃ s ≥ S, ¬ HasDensityAt ω (percolationProbability d p) K
        (densityConstant d K) z s} ≤ A * Real.exp (-(S ^ c) / A) := by
  have hσ := clusterDensityExponent_pos (by omega) hdens
  obtain ⟨C, hC, h⟩ := hdens
  set σ := (2 * ((d : ℝ) - 1)) / (3 * (d : ℝ) ^ 2 + 2 * d - 1)
  obtain ⟨A, hA, hbad⟩ := exists_measure_densityBadEvent_le hC hσ hd h K
  obtain ⟨A', hA', h₁, -⟩ := exists_tail_constant (B₁ := A * ∑' m,
    Real.exp (-(densityRate σ m / (2 * A)))) (by positivity : 0 < 2 * A)
    (by positivity : 0 ≤ 3 * σ / 8)
  refine ⟨A', 3 * σ / 8, hA', by positivity, fun z S hS => ?_⟩
  have hθ₀ : 0 ≤ percolationProbability d p := measureReal_nonneg
  have hθ₁ : percolationProbability d p ≤ 1 := measureReal_le_one
  have hsub : {ω | ∃ s ≥ S, ¬ HasDensityAt ω (percolationProbability d p) K
      (densityConstant d K) z s} ⊆ ⋃ m, ⋃ (_ : S ≤ (9 : ℝ) ^ (m + 1)),
        densityBadEvent (percolationProbability d p) K m z := by
    rintro ω ⟨s, hs, hfail⟩
    obtain ⟨m, -, hs₁, hs₂⟩ := exists_nine_pow_le_lt (m₀ := 0) (s := s)
      (by rw [pow_zero]; linarith)
    refine Set.mem_iUnion₂.2 ⟨m, hs.trans hs₂.le, ?_⟩
    by_contra hω
    exact hfail (hasDensityAt_of_notMem_densityBadEvent (by omega) hθ₀ hθ₁ hω hs₁ hs₂.le)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (measure_iUnion_le_of_densityRate hσ hA (hbad · z) (by linarith))).trans ?_
  exact h₁ S (by linarith)

/-! ### Main statements -/

/-- **Density at every center above polylogarithmic thresholds.** Given the density estimate of
Dario and Gu in dimension `d ≥ 2`, there is `C₁ > 0` such that almost surely, for every `K ∈ ℕ`,
there are thresholds `T ≥ 1` with the following properties.
* For every `C₀` and all large `l`, `T(z) ≤ (log l)^{C₁}` for all sites `z` with
  `|z|_∞ ≤ l^{C₀}`.
* `HasDensityAt ω θ K C z s` holds for every center `z` and every scale `s ≥ T(z)`, with
  `C = densityConstant d K`.

Here `C₁ = 16 / (3σ)` for the exponent `σ` of Dario and Gu; it does not depend on `K`. -/
theorem ae_forall_hasDensityAt_of_threshold (hd : 2 ≤ d) (hdens : ClusterDensityEstimate d p) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ᵐ ω ∂(percolation d p), ∀ K : ℕ, ∃ T : Site d → ℝ,
      (∀ z, 1 ≤ T z) ∧
      (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
        (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) → T z ≤ Real.log l ^ C₁) ∧
      ∀ z, ∀ s ≥ T z,
        HasDensityAt ω (percolationProbability d p) K (densityConstant d K) z s := by
  have hσ := clusterDensityExponent_pos (by omega) hdens
  obtain ⟨C, hC, h⟩ := hdens
  set σ := (2 * ((d : ℝ) - 1)) / (3 * (d : ℝ) ^ 2 + 2 * d - 1)
  set θ := percolationProbability d p
  have hθ₀ : 0 ≤ θ := measureReal_nonneg
  have hθ₁ : θ ≤ 1 := measureReal_le_one
  have key : ∀ K : ℕ, ∀ᵐ ω ∂(percolation d p),
      (∀ z, ∀ᶠ m in atTop, ω ∉ densityBadEvent θ K m z) ∧
      ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
        (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) →
          densityThreshold θ K z ω ≤ Real.log l ^ (2 / (3 * σ / 8)) := by
    intro K
    obtain ⟨A, hA, hbad⟩ := exists_measure_densityBadEvent_le hC hσ hd h K
    have hsum := summable_exp_neg_densityRate hσ hA
    have hBC : ∀ z : Site d, ∀ᵐ ω ∂(percolation d p),
        ∀ᶠ m in atTop, ω ∉ densityBadEvent θ K m z := by
      intro z
      refine ae_eventually_notMem (ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
        (r := ∑' m, A * Real.exp (-(densityRate σ m / A)))) ?_)
      rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hsum.mul_left A)]
      exact ENNReal.tsum_le_tsum fun m => hbad m z
    obtain ⟨A', hA', htail⟩ := exists_measureReal_le_densityThreshold_le hσ hA hbad
    filter_upwards [ae_all_iff.2 hBC,
      ae_forall_eventually_le_log_rpow hA' (by positivity) htail] with ω h₁ h₂
    exact ⟨h₁, h₂⟩
  refine ⟨2 / (3 * σ / 8), by positivity, ?_⟩
  filter_upwards [ae_all_iff.2 key] with ω hω K
  obtain ⟨h₁, h₂⟩ := hω K
  exact ⟨fun z => densityThreshold θ K z ω, fun z => one_le_densityThreshold θ K z ω, h₂,
    fun z s hs => hasDensityAt_of_densityThreshold_le (by omega) hθ₀ hθ₁ (h₁ z) hs⟩

/-- **Density at a center above polylogarithmic thresholds**, for one radius `K`. Given the
density estimate of Dario and Gu in dimension `d ≥ 2`, there are `C, C₁ > 0` such that
almost surely there are thresholds `T ≥ 1`, at most `(log l)^{C₁}` in the boxes
`|z|_∞ ≤ l^{C₀}` for `l` large, such that `HasDensityAt ω θ K C z s` holds for every center `z`
and every scale `s ≥ T(z)`. -/
theorem ae_hasDensityAt_of_threshold (hd : 2 ≤ d) (hdens : ClusterDensityEstimate d p)
    (K : ℝ) :
    ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧ ∀ᵐ ω ∂(percolation d p), ∃ T : Site d → ℝ,
      (∀ z, 1 ≤ T z) ∧
      (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
        (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) → T z ≤ Real.log l ^ C₁) ∧
      ∀ z, ∀ s ≥ T z, HasDensityAt ω (percolationProbability d p) K C z s := by
  obtain ⟨C₁, hC₁, hae⟩ := ae_forall_hasDensityAt_of_threshold hd hdens
  refine ⟨densityConstant d ⌈K⌉₊, C₁, densityConstant_pos d (Nat.cast_nonneg _), hC₁, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨T, hT1, hTpoly, hT⟩ := hω ⌈K⌉₊
  exact ⟨T, hT1, hTpoly, fun z s hs => (hT z s hs).mono (Nat.le_ceil K) le_rfl
    (zero_le_one.trans ((hT1 z).trans hs))⟩

end Probability

end SandpileBall
