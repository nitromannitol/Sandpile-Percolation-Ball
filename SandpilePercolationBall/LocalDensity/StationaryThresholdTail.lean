import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Percolation.DensityThreshold

/-!
# Tails of the local failures at the origin

The stationary minimal scale of the local density argument is built from two local inputs at the
origin, tested at every scale `s` beyond a dyadic level `2^k`:

* the density estimate of Lemma 2.1(c) at scale `s` for tests supported in the scaled ball of
  radius `10` (`HasDensityAt`);
* the minimal scales `T(y) = max (M(y), 1)` of the estimate (2.4) are at most `s^μ` at the sites
  `y` within distance `10 (s + 1)` of the origin, for a fixed exponent `μ > 0`.

Both failures have stretched exponential tails in `2^k`, so their (outer) probabilities are at
most `A 2^{-m k}` for every fixed `m`. For the minimal scales this is a union bound over the
dyadic levels `j ≥ k` and over the `O(2^{d j})` sites of the ball of radius `10 (2^{j+1} + 1)`,
using the tail `ℙ(M(y) ≥ R) ≤ C exp(-R^c / C)` of Dario and Gu at each site. The scales `M(y)`
are not asserted to be measurable, and all bounds are for the outer measure.

* `exists_greenThreshold`: the Green function estimate of Dario and Gu, with the random scales
  `M(y)` and their tails made explicit: almost surely a Green function normalized at infinity
  exists, and every such Green function satisfies (2.4) beyond the scales `max (M(y), 1)`.
* `exists_pow_mul_exp_neg_rpow_le`: `x^m exp(-x^c / A)` is bounded on `[1, ∞)`.
* `exists_measure_densityFailure_le`, `exists_measure_greenFailure_le`: the outer probabilities
  of the two failures beyond the scale `2^k` are at most `A (2^{-(m+1)})^k`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The minimal scales of the Green function -/

/-- **Minimal scales of the Green function, with tails.** Given the Green function estimate of
Dario and Gu in dimension `d ≥ 2`, there are constants `Cg, c > 0` and random scales `M(y)` with
`ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)`, such that almost surely a Green function of the infinite
cluster normalized at infinity by `Γ` exists (for the conductivity `a = θ κ`), and every such
Green function satisfies (2.4) with constant `Cg` beyond the scales `max (M(y), 1)`. -/
theorem exists_greenThreshold (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (Cg c : ℝ) (M : Site d → Config d → ℝ), 0 < Cg ∧ 0 < c ∧
      (∀ (y : Site d) (R : ℝ), 0 ≤ R →
        (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) ∧
      ∀ᵐ ω ∂(percolation d p),
        (∃ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g) ∧
        ∀ g, IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
          HasGreenAsymptotics d (homogenizedConductivity d p κ) Cg ω g
            (fun y => max (M y ω) 1) := by
  obtain ⟨C, s, hC, hs, hy⟩ := hgreen (1 / 2) (by norm_num)
  choose M K _ hMtail _ hae using hy
  refine ⟨C, s, M, hC, hs, hMtail, ?_⟩
  filter_upwards [ae_all_iff.2 hae] with ω hω
  choose! gDG hgDG using hω
  set a := homogenizedConductivity d p κ
  set T : Site d → ℝ := fun y => max (M y ω) 1
  set g : Site d → Site d → ℝ := fun x y => gDG y x - (if d = 2 then K y ω else 0)
  have hasym : HasGreenAsymptotics d a C ω g T := by
    intro y hy x hx hxy hTxy
    have hr : 0 < dist (toEuclidean x) (toEuclidean y) :=
      lt_of_lt_of_le one_pos ((le_max_right _ _).trans hTxy)
    have hbound := (hgDG y hy).2.2 x hx hxy ((le_max_left _ _).trans hTxy)
    rw [div_rpow_mul_ite_eq hr, homogenizedGreen_eq_fundamentalSolution, ← dist_eq_norm,
      sub_right_comm] at hbound
    exact hbound
  have hlap : ∀ y ∈ infiniteCluster ω, ∀ x ∈ infiniteCluster ω,
      laplacian ω (fun z => g z y) x = if x = y then 1 else 0 := by
    intro y hy x hx
    rw [laplacian_sub_apply, laplacian_const, sub_zero]
    exact (hgDG y hy).1.1 x hx
  have hnorm : IsNormalizedGreenFunction d a ω g := hasym.isNormalizedGreenFunction hd hlap
  exact ⟨⟨g, hnorm⟩, fun g' hg' => hasym.of_isNormalizedGreenFunction hnorm hg'⟩

/-! ### Stretched exponentials beat powers -/

/-- `x^m exp(-x^c / A)` is bounded on `[1, ∞)` for `c, A > 0`: by `exp y ≥ y^n / n!` with
`y = x^c / A` and `c n ≥ m`, it is at most `A^n n!`. -/
theorem exists_pow_mul_exp_neg_rpow_le {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ, 1 ≤ x → x ^ m * Real.exp (-(x ^ c) / A) ≤ B := by
  set n := ⌈(m : ℝ) / c⌉₊ with hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  refine ⟨A ^ n * n.factorial, by positivity, fun x hx => ?_⟩
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  set y := x ^ c / A with hy
  have hy₀ : 0 ≤ y := by positivity
  have hexp := Real.pow_div_factorial_le_exp y hy₀ n
  rw [div_le_iff₀ hf] at hexp
  have hmn : (m : ℝ) ≤ c * n := by
    have h := Nat.le_ceil ((m : ℝ) / c)
    rw [← hn, div_le_iff₀ hc] at h
    linarith
  have hxm : x ^ m ≤ (x ^ c) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx₀]
    exact Real.rpow_le_rpow_of_exponent_le hx hmn
  have hxc : (x ^ c) ^ n = A ^ n * y ^ n := by
    rw [hy, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hneg : -(x ^ c) / A = -y := by rw [hy, neg_div]
  have he : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : 0 < Real.exp (-y) := Real.exp_pos _
  rw [hneg]
  calc x ^ m * Real.exp (-y) ≤ (x ^ c) ^ n * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hxm hE.le
    _ = A ^ n * (y ^ n * Real.exp (-y)) := by rw [hxc]; ring
    _ ≤ A ^ n * (Real.exp y * n.factorial * Real.exp (-y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp hE.le) (by positivity)
    _ = A ^ n * n.factorial := by
        rw [mul_right_comm, he, one_mul]

/-- `((1/2)^m)^k (2^k)^m = 1`. -/
lemma one_div_two_pow_pow_mul_two_pow_pow (m k : ℕ) :
    ((1 / 2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ k) ^ m = 1 := by
  rw [← pow_mul, ← pow_mul, mul_comm m k, ← mul_pow]
  norm_num

/-- A stretched exponential in `2^k` is at most a geometric sequence of any fixed ratio
`2^{-m}`. -/
theorem exists_exp_neg_le_geometric {c A : ℝ} (hc : 0 < c) (hA : 0 < A) (m : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      Real.exp (-(((2 : ℝ) ^ k) ^ c) / A) ≤ B * ((1 / 2 : ℝ) ^ m) ^ k := by
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_rpow_le hc hA m
  refine ⟨B, hB, fun k => ?_⟩
  have h₁ := hle ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num))
  have h₂ := one_div_two_pow_pow_mul_two_pow_pow m k
  have h₃ : 0 ≤ ((1 / 2 : ℝ) ^ m) ^ k := by positivity
  calc Real.exp (-(((2 : ℝ) ^ k) ^ c) / A)
      = ((1 / 2 : ℝ) ^ m) ^ k * (((2 : ℝ) ^ k) ^ m * Real.exp (-(((2 : ℝ) ^ k) ^ c) / A)) := by
        rw [← mul_assoc, h₂, one_mul]
    _ ≤ ((1 / 2 : ℝ) ^ m) ^ k * B := mul_le_mul_of_nonneg_left h₁ h₃
    _ = B * ((1 / 2 : ℝ) ^ m) ^ k := mul_comm _ _

/-! ### Outer probabilities of the failures -/

/-- In a probability space, the measure of a set is the `ENNReal` version of its real measure. -/
lemma measure_le_ofReal_of_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Set Ω} {b : ℝ} (h : μ.real S ≤ b) : μ S ≤ ENNReal.ofReal b := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
  exact ENNReal.ofReal_le_ofReal h

/-- **Tail of the density failures.** The outer probability that the density estimate fails at
the origin at some scale `s ≥ 2^k` (tests supported in the scaled ball of radius `10`) is at most
`A (2^{-(m+1)})^k`. -/
theorem exists_measure_densityFailure_le (hd : 2 ≤ d) {p : unitInterval}
    (hdens : DensityTail d p) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, percolation d p {ω | ∃ s ≥ (2 : ℝ) ^ k,
      ¬ HasDensityAt ω (percolationProbability d p) ((10 : ℕ) : ℝ)
        (densityConstant d ((10 : ℕ) : ℝ)) 0 s} ≤
        ENNReal.ofReal (A * ((1 / 2 : ℝ) ^ (m + 1)) ^ k) := by
  obtain ⟨A, c, hA, hc, htail⟩ := measureReal_exists_not_hasDensityAt_le (by omega) hdens 10
  obtain ⟨B, hB, hgeom⟩ := exists_exp_neg_le_geometric hc hA (m + 1)
  refine ⟨A * B, by positivity, fun k => measure_le_ofReal_of_measureReal_le ?_⟩
  refine (htail 0 ((2 : ℝ) ^ k) (one_le_pow₀ (by norm_num))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hgeom k) hA.le

/-- The sites within distance `R` of a site form a finite set. -/
lemma finite_setOf_dist_toEuclidean_le (z : Site d) (R : ℝ) :
    {y : Site d | dist (toEuclidean y) (toEuclidean z) ≤ R}.Finite := by
  simpa [dist_eq_norm] using finite_setOf_norm_toEuclidean_sub_le (toEuclidean z) R

/-- A level `j ≥ k` and a site `y` within distance `10 (2^{j+1} + 1)` of the origin with
`(2^j)^μ ≤ M(y)` exist as soon as `s^μ < max (M(y), 1)` for some `y` within distance `10 (s + 1)`
and some `s ≥ 2^k`. -/
private lemma exists_level_of_lt_max {M : ℝ} {μ s : ℝ} (hμ : 0 ≤ μ) {k : ℕ}
    (hs : (2 : ℝ) ^ k ≤ s) {r : ℝ} (hr : r ≤ 10 * (s + 1)) (hM : s ^ μ < max M 1) :
    ∃ i : ℕ, r ≤ 10 * ((2 : ℝ) ^ (k + i + 1) + 1) ∧ ((2 : ℝ) ^ (k + i)) ^ μ ≤ M := by
  have hs₁ : 1 ≤ s := (one_le_pow₀ (by norm_num)).trans hs
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near hs₁ (by norm_num : (1 : ℝ) < 2)
  have hkj : k ≤ j := by
    have h : (2 : ℝ) ^ k < 2 ^ (j + 1) := hs.trans_lt hj₂
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
  refine ⟨i, hr.trans (by linarith), ?_⟩
  have h₁ : ((2 : ℝ) ^ (k + i)) ^ μ ≤ s ^ μ := Real.rpow_le_rpow (by positivity) hj₁ hμ
  have h₂ : 1 ≤ ((2 : ℝ) ^ (k + i)) ^ μ := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hμ
  rcases le_total M 1 with hM1 | hM1
  · rw [max_eq_right hM1] at hM
    linarith
  · rw [max_eq_left hM1] at hM
    linarith

/-- Scalar identity: `Y E = R (Y X E)` when `R X = 1`. -/
private lemma mul_eq_mul_mul_of_mul_eq_one {R X Y E : ℝ} (h : R * X = 1) :
    Y * E = R * (Y * X * E) := by
  linear_combination (-(Y * E)) * h

/-- The number of sites within distance `10 (2^{j+1} + 1)` of the origin is at most
`63^d (2^j)^d`. -/
private lemma ncard_ball_level_le (j : ℕ) :
    (({y : Site d | dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤
        10 * ((2 : ℝ) ^ (j + 1) + 1)}.ncard : ℕ) : ℝ) ≤ 63 ^ d * ((2 : ℝ) ^ j) ^ d := by
  refine (ncard_setOf_dist_le_le 0 (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have h : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  rw [pow_succ]
  linarith

/-- **Tail of the failures of the minimal scales.** Let `M(y)` be random scales with
`ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)` and `μ > 0`. The outer probability that
`s^μ < max (M(y), 1)` for some scale `s ≥ 2^k` and some site `y` within distance `10 (s + 1)` of
the origin is at most `A (2^{-(m+1)})^k`. -/
theorem exists_measure_greenFailure_le {p : unitInterval} {Cg c : ℝ} (hCg : 0 < Cg)
    (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg))
    {μ : ℝ} (hμ : 0 < μ) (m : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ, percolation d p {ω | ∃ s : ℝ, (2 : ℝ) ^ k ≤ s ∧ ∃ y : Site d,
      dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 10 * (s + 1) ∧ s ^ μ < max (M y ω) 1} ≤
        ENNReal.ofReal (A * ((1 / 2 : ℝ) ^ (m + 1)) ^ k) := by
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_rpow_le (mul_pos hμ hc) hCg (d + (m + 1))
  set r : ℝ := (1 / 2 : ℝ) ^ (m + 1) with hr
  have hr₀ : 0 ≤ r := by positivity
  have hr₁ : r ≤ 1 / 2 := by
    rw [hr, pow_succ]
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  set A₀ : ℝ := 63 ^ d * Cg * B with hA₀
  have hA₀pos : 0 < A₀ := by positivity
  refine ⟨2 * A₀, by positivity, fun k => ?_⟩
  -- The balls and events at the levels `j = k + i`.
  set F : ℕ → Set (Site d) := fun j =>
    {y | dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 10 * ((2 : ℝ) ^ (j + 1) + 1)}
  have hF : ∀ j, (F j).Finite := fun j => finite_setOf_dist_toEuclidean_le 0 _
  set E : ℕ → Set (Config d) := fun i =>
    ⋃ y ∈ (hF (k + i)).toFinset, {ω | ((2 : ℝ) ^ (k + i)) ^ μ ≤ M y ω}
  have hsub : {ω | ∃ s : ℝ, (2 : ℝ) ^ k ≤ s ∧ ∃ y : Site d,
      dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 10 * (s + 1) ∧
        s ^ μ < max (M y ω) 1} ⊆ ⋃ i, E i := by
    rintro ω ⟨s, hs, y, hy, hyM⟩
    obtain ⟨i, hi₁, hi₂⟩ := exists_level_of_lt_max hμ.le hs hy hyM
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion₂.2 ⟨y, ?_, hi₂⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact hi₁
  -- The bound at one level.
  have hE : ∀ i, percolation d p (E i) ≤ ENNReal.ofReal (A₀ * r ^ (k + i)) := by
    intro i
    set x : ℝ := (2 : ℝ) ^ (k + i)
    have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
    have hone : ∀ y : Site d, percolation d p {ω | x ^ μ ≤ M y ω} ≤
        ENNReal.ofReal (Cg * Real.exp (-((x ^ μ) ^ c) / Cg)) := fun y =>
      measure_le_ofReal_of_measureReal_le (hM y (x ^ μ) (by positivity))
    have hpow : (x ^ μ) ^ c = x ^ (μ * c) := (Real.rpow_mul (by positivity) μ c).symm
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hone y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((hF (k + i)).toFinset.card : ℕ) : ℝ) ≤ 63 ^ d * x ^ d := by
      rw [← Set.ncard_eq_toFinset_card _ (hF (k + i))]
      exact ncard_ball_level_le (k + i)
    rw [hpow]
    have hexp₀ : 0 ≤ Real.exp (-(x ^ (μ * c)) / Cg) := (Real.exp_pos _).le
    -- `x^d exp(-x^{μ c} / Cg) ≤ B r^{k+i}`.
    have hkey : x ^ d * Real.exp (-(x ^ (μ * c)) / Cg) ≤ B * r ^ (k + i) := by
      have hrx : r ^ (k + i) * x ^ (m + 1) = 1 :=
        one_div_two_pow_pow_mul_two_pow_pow (m + 1) (k + i)
      have h₃ := hle x hx
      calc x ^ d * Real.exp (-(x ^ (μ * c)) / Cg)
          = r ^ (k + i) * (x ^ (d + (m + 1)) * Real.exp (-(x ^ (μ * c)) / Cg)) := by
            rw [pow_add x d (m + 1)]
            exact mul_eq_mul_mul_of_mul_eq_one hrx
        _ ≤ r ^ (k + i) * B := mul_le_mul_of_nonneg_left h₃ (by positivity)
        _ = B * r ^ (k + i) := mul_comm _ _
    calc (((hF (k + i)).toFinset.card : ℕ) : ℝ) * (Cg * Real.exp (-(x ^ (μ * c)) / Cg))
        ≤ 63 ^ d * x ^ d * (Cg * Real.exp (-(x ^ (μ * c)) / Cg)) :=
          mul_le_mul_of_nonneg_right hcard (mul_nonneg hCg.le hexp₀)
      _ = 63 ^ d * Cg * (x ^ d * Real.exp (-(x ^ (μ * c)) / Cg)) := by ring
      _ ≤ 63 ^ d * Cg * (B * r ^ (k + i)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = A₀ * r ^ (k + i) := by rw [hA₀]; ring
  -- Summing the levels.
  have hsum : Summable fun i : ℕ => A₀ * r ^ (k + i) := by
    simp_rw [pow_add]
    exact ((summable_geometric_of_lt_one hr₀ (by linarith)).mul_left (r ^ k)).mul_left A₀
  have htsum : ∑' i : ℕ, A₀ * r ^ (k + i) ≤ 2 * A₀ * r ^ k := by
    simp_rw [pow_add, ← mul_assoc]
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ (by linarith)]
    have h₁ : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    calc A₀ * r ^ k * (1 - r)⁻¹ ≤ A₀ * r ^ k * 2 :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 2 * A₀ * r ^ k := by ring
  calc percolation d p _ ≤ percolation d p (⋃ i, E i) := measure_mono hsub
    _ ≤ ∑' i, percolation d p (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal (A₀ * r ^ (k + i)) := ENNReal.tsum_le_tsum hE
    _ = ENNReal.ofReal (∑' i, A₀ * r ^ (k + i)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hsum).symm
    _ ≤ ENNReal.ofReal (2 * A₀ * r ^ k) := ENNReal.ofReal_le_ofReal htsum

end SandpileBall
