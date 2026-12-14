import SandpilePercolationBall.Lifts.ApproximationScale
import SandpilePercolationBall.Percolation.RegularTileTail

/-!
# Tails of the bad scales at a center

At a center `x`, a scale `s` is good when the density estimate holds at scale `s` (tests
supported in the scaled ball of radius `10`) and the Green thresholds `T(y) = max (M(y), 1)` are
at most `s / 10` at the sites of the infinite cluster within distance `10 s` of `x`
(`IsGoodScale`, `GreenScaleAt`). Both requirements fail at some scale `s ≥ S` with a stretched
exponential tail in `S`, uniformly in the center.

For the Green thresholds this is a union bound over the dyadic levels `x_j = 2^j S`, `j ≥ 0`,
and over the at most `(43 x_j)^d` sites within distance `20 x_j` of the center, using the tail
`ℙ(M(y) ≥ R) ≤ C exp(-R^c / C)` at each site. Since `2 x_j^c ≥ S^c + (2^j)^c`, the level `j`
contributes at most `B exp(-S^c / B) exp(-(2^j)^c / B)`, and these are summable in `j`. The
scales `M(y)` are not asserted to be measurable: all bounds are for the outer measure.

## Main results

* `exists_measure_not_greenScaleAt_le`: the outer probability that `GreenScaleAt` fails at some
  scale `s ≥ S` is at most `A exp(-S^c / A)`, with the exponent `c` of the tail of `M(y)`.
* `exists_measure_not_isGoodScale_le`: the same for `IsGoodScale`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Stretched exponentials along dyadic levels -/

/-- The constants of a stretched exponential tail can be enlarged so that the bound also holds,
trivially, for `R ≤ L`. -/
lemma exists_tail_constant_of_le {B₁ B₂ c L : ℝ} (hB₂ : 0 < B₂) (hc : 0 ≤ c) (hL : 0 ≤ L) :
    ∃ A : ℝ, 0 < A ∧ (∀ R : ℝ, 0 ≤ R →
        B₁ * Real.exp (-(R ^ c) / B₂) ≤ A * Real.exp (-(R ^ c) / A)) ∧
      ∀ R : ℝ, 0 ≤ R → R ≤ L → 1 ≤ A * Real.exp (-(R ^ c) / A) := by
  have hLc : 0 ≤ L ^ c := Real.rpow_nonneg hL c
  set A := max (max B₁ B₂) (3 * (L ^ c + 1)) with hA
  have hA₁ : B₁ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA₂ : B₂ ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hA₃ : 3 * (L ^ c + 1) ≤ A := le_max_right _ _
  have hA0 : 0 < A := by linarith
  refine ⟨A, hA0, fun R hR => ?_, fun R hR hRL => ?_⟩
  · have hRc : 0 ≤ R ^ c := Real.rpow_nonneg hR c
    have h₁ : Real.exp (-(R ^ c) / B₂) ≤ Real.exp (-(R ^ c) / A) := by
      rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hRc hB₂ hA₂
    exact mul_le_mul hA₁ h₁ (Real.exp_pos _).le hA0.le
  · have h₁ : R ^ c ≤ L ^ c := Real.rpow_le_rpow hR hRL hc
    have h₂ : R ^ c / A ≤ 1 / 3 := by
      rw [div_le_iff₀ hA0]
      linarith
    have h₃ := Real.add_one_le_exp (-(R ^ c) / A)
    rw [neg_div] at h₃ ⊢
    have h₄ : (2 / 3 : ℝ) ≤ Real.exp (-(R ^ c / A)) := by linarith
    calc (1 : ℝ) ≤ 3 * (2 / 3) := by norm_num
      _ ≤ A * Real.exp (-(R ^ c / A)) := mul_le_mul (by linarith) h₄ (by norm_num) hA0.le

/-- The stretched exponentials `exp(-(2^j)^c / E)` are summable over the levels `j`. -/
lemma summable_exp_neg_two_pow_rpow {c E : ℝ} (hc : 0 < c) (hE : 0 < E) :
    Summable fun j : ℕ => Real.exp (-(((2 : ℝ) ^ j) ^ c) / E) := by
  have hγ : 0 < Real.log 2 * c := mul_pos (Real.log_pos (by norm_num)) hc
  refine Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) (fun j => ?_)
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (div_pos hγ hE)))
  rw [Real.exp_le_exp]
  have h₁ : ((2 : ℝ) ^ j) ^ c = Real.exp (Real.log 2 * c * j) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    ring_nf
  have h₂ := Real.add_one_le_exp (Real.log 2 * c * j)
  have h₃ : (j : ℝ) * (Real.log 2 * c) ≤ ((2 : ℝ) ^ j) ^ c := by
    rw [h₁]
    linarith
  rw [show (j : ℝ) * -(Real.log 2 * c / E) = -((j * (Real.log 2 * c)) / E) by ring, neg_div]
  exact neg_le_neg (div_le_div_of_nonneg_right h₃ hE.le)

/-- Splitting a stretched exponential at the level `2^j S`, `S ≥ 1`:
`exp(-(2^j S)^c / E) ≤ exp(-S^c / (2E)) exp(-(2^j)^c / (2E))`, since `2 u v ≥ u + v` for
`u, v ≥ 1`. -/
lemma exp_neg_two_pow_mul_rpow_le {c E S : ℝ} (hc : 0 ≤ c) (hE : 0 < E) (hS : 1 ≤ S) (j : ℕ) :
    Real.exp (-(((2 : ℝ) ^ j * S) ^ c) / E) ≤
      Real.exp (-(S ^ c) / (2 * E)) * Real.exp (-(((2 : ℝ) ^ j) ^ c) / (2 * E)) := by
  rw [← Real.exp_add, Real.exp_le_exp, Real.mul_rpow (by positivity) (by linarith)]
  have hu : 1 ≤ S ^ c := Real.one_le_rpow hS hc
  have hv : 1 ≤ ((2 : ℝ) ^ j) ^ c := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hc
  set u := S ^ c
  set v := ((2 : ℝ) ^ j) ^ c
  have key : u + v ≤ 2 * (v * u) := by
    have h₁ : u ≤ v * u := le_mul_of_one_le_left (by linarith) hv
    have h₂ : v ≤ v * u := le_mul_of_one_le_right (by linarith) hu
    linarith
  have h : -(v * u) / E ≤ -(u + v) / (2 * E) := by
    rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) hE]
    calc (u + v) * E ≤ 2 * (v * u) * E := mul_le_mul_of_nonneg_right key hE.le
      _ = v * u * (2 * E) := by ring
  calc -(v * u) / E ≤ -(u + v) / (2 * E) := h
    _ = -u / (2 * E) + -v / (2 * E) := by ring

/-! ### The Green thresholds at all large scales -/

/-- A dyadic level `j` with `r ≤ 20 · 2^j S` and `2^j S / 10 ≤ M` exists as soon as
`s / 10 < max (M, 1)` for some `s ≥ S ≥ 10` and `r ≤ 10 s`. -/
private lemma exists_dyadic_level_of_lt_max {M S s r : ℝ} (hS : 10 ≤ S) (hs : S ≤ s)
    (hr : r ≤ 10 * s) (hM : s / 10 < max M 1) :
    ∃ j : ℕ, r ≤ 20 * ((2 : ℝ) ^ j * S) ∧ (2 : ℝ) ^ j * S / 10 ≤ M := by
  have hS0 : 0 < S := by linarith
  obtain ⟨j, hj₁, hj₂⟩ := exists_nat_pow_near ((one_le_div hS0).2 hs) (by norm_num : (1 : ℝ) < 2)
  rw [le_div_iff₀ hS0] at hj₁
  rw [div_lt_iff₀ hS0, pow_succ] at hj₂
  refine ⟨j, by linarith, ?_⟩
  rcases le_total M 1 with hM1 | hM1
  · rw [max_eq_right hM1] at hM
    linarith
  · rw [max_eq_left hM1] at hM
    linarith

/-- The number of sites within distance `20 X` of a site is at most `43^d X^d` for `X ≥ 1`. -/
private lemma ncard_setOf_dist_le_twenty_mul_le (x : Site d) {X : ℝ} (hX : 1 ≤ X) :
    (({y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ 20 * X}.ncard : ℕ) : ℝ) ≤
      43 ^ d * X ^ d := by
  refine (ncard_setOf_dist_le_le x (by linarith)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

/-- The bound of `exists_measure_not_greenScaleAt_le` for `S ≥ 10`. -/
private theorem exists_measure_not_greenScaleAt_le_of_ten_le {p : unitInterval} {Cg c : ℝ}
    (hCg : 0 < Cg) (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) :
    ∃ B₁ B₂ : ℝ, 0 < B₂ ∧ ∀ (x : Site d) (S : ℝ), 10 ≤ S →
      percolation d p {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} ≤
        ENNReal.ofReal (B₁ * Real.exp (-(S ^ c) / B₂)) := by
  have hD : 0 < 2 * ((10 : ℝ) ^ c * Cg) := by positivity
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_rpow_le hc hD d
  set D := 2 * ((10 : ℝ) ^ c * Cg) with hDdef
  set g : ℕ → ℝ := fun j => Real.exp (-(((2 : ℝ) ^ j) ^ c) / (2 * D)) with hgdef
  have hg : Summable g := summable_exp_neg_two_pow_rpow hc (by positivity)
  set K : ℝ := 43 ^ d * Cg * B with hK
  refine ⟨K * ∑' j, g j, 2 * D, by positivity, fun x S hS => ?_⟩
  have hS1 : 1 ≤ S := by linarith
  have hX : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ j * S := fun j =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hS1
  set eS := Real.exp (-(S ^ c) / (2 * D)) with heS
  -- The balls and events at the levels `j`.
  have hF : ∀ j : ℕ, {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤
      20 * ((2 : ℝ) ^ j * S)}.Finite := fun j => finite_setOf_dist_toEuclidean_le x _
  set E : ℕ → Set (Config d) := fun j =>
    ⋃ y ∈ (hF j).toFinset, {ω | (2 : ℝ) ^ j * S / 10 ≤ M y ω} with hEdef
  have hsub : {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} ⊆ ⋃ j, E j := by
    rintro ω ⟨s, hs, hfail⟩
    simp only [GreenScaleAt] at hfail
    push Not at hfail
    obtain ⟨y, -, hyd, hyM⟩ := hfail
    obtain ⟨j, hj₁, hj₂⟩ := exists_dyadic_level_of_lt_max hS hs hyd hyM
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨y, ?_, hj₂⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact hj₁
  -- The bound at one level.
  have hE : ∀ j, percolation d p (E j) ≤ ENNReal.ofReal (K * eS * g j) := by
    intro j
    have hXj := hX j
    have hone : ∀ y : Site d, percolation d p {ω | (2 : ℝ) ^ j * S / 10 ≤ M y ω} ≤
        ENNReal.ofReal (Cg * Real.exp (-(((2 : ℝ) ^ j * S / 10) ^ c) / Cg)) := fun y =>
      measure_le_ofReal_of_measureReal_le (hM y _ (by linarith))
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun y _ => hone y).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hcard : (((hF j).toFinset.card : ℕ) : ℝ) ≤ 43 ^ d * ((2 : ℝ) ^ j * S) ^ d := by
      rw [← Set.ncard_eq_toFinset_card _ (hF j)]
      exact ncard_setOf_dist_le_twenty_mul_le x hXj
    set X := (2 : ℝ) ^ j * S with hXdef
    set eX := Real.exp (-(X ^ c) / D) with heX
    have hdiv : (X / 10) ^ c = X ^ c / 10 ^ c := Real.div_rpow (by linarith) (by norm_num) c
    have hexp : Real.exp (-((X / 10) ^ c) / Cg) = eX * eX := by
      rw [heX, ← Real.exp_add, hdiv, hDdef]
      congr 1
      field_simp
      ring
    have hkey : X ^ d * eX ≤ B := hle X hXj
    have hdy : eX ≤ eS * g j := exp_neg_two_pow_mul_rpow_le hc.le (by positivity) hS1 j
    have heX₀ : 0 ≤ eX := (Real.exp_pos _).le
    calc (((hF j).toFinset.card : ℕ) : ℝ) * (Cg * Real.exp (-((X / 10) ^ c) / Cg))
        ≤ 43 ^ d * X ^ d * (Cg * Real.exp (-((X / 10) ^ c) / Cg)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 43 ^ d * Cg * (X ^ d * eX) * eX := by rw [hexp]; ring
      _ ≤ 43 ^ d * Cg * B * eX :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by positivity)) heX₀
      _ ≤ 43 ^ d * Cg * B * (eS * g j) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K * eS * g j := by rw [hK]; ring
  -- Summing the levels.
  calc percolation d p _ ≤ percolation d p (⋃ j, E j) := measure_mono hsub
    _ ≤ ∑' j, percolation d p (E j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (K * eS * g j) := ENNReal.tsum_le_tsum hE
    _ = ENNReal.ofReal (∑' j, K * eS * g j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hg.mul_left _)).symm
    _ = ENNReal.ofReal ((K * ∑' j, g j) * eS) := by
        rw [tsum_mul_left]
        ring_nf

/-- **Green scales at all large scales.** Let `M(y)` be random scales with
`ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)`. There is `A > 0` such that for every center `x` and every
`S ≥ 1`, the outer probability that the Green thresholds `max (M(y), 1)` fail to be at most
`s / 10` in `B_{10 s}(x)` at some scale `s ≥ S` is at most `A exp(-S^c / A)`. -/
theorem exists_measure_not_greenScaleAt_le {p : unitInterval} {Cg c : ℝ} (hCg : 0 < Cg)
    (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (x : Site d) (S : ℝ), 1 ≤ S →
      percolation d p {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} ≤
        ENNReal.ofReal (A * Real.exp (-(S ^ c) / A)) := by
  obtain ⟨B₁, B₂, hB₂, hB⟩ := exists_measure_not_greenScaleAt_le_of_ten_le hCg hc hM
  obtain ⟨A, hA, h₁, h₂⟩ := exists_tail_constant_of_le (B₁ := B₁) hB₂ hc.le
    (by norm_num : (0 : ℝ) ≤ 10)
  refine ⟨A, hA, fun x S hS => ?_⟩
  rcases le_or_gt 10 S with hS10 | hS10
  · exact (hB x S hS10).trans (ENNReal.ofReal_le_ofReal (h₁ S (by linarith)))
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (h₂ S (by linarith) hS10.le)

/-! ### Good scales at all large scales -/

/-- **Good scales at all large scales.** Given the density estimate of Dario and Gu in dimension
`d ≥ 2` and random scales `M(y)` with `ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)`, there are `A, b > 0`
such that for every center `x` and every `S ≥ 1`, the outer probability that some scale `s ≥ S`
is not good at `x` (for the density `θ(p)`, the constant `densityConstant d 10` and the Green
thresholds `max (M(y), 1)`) is at most `A exp(-S^b / A)`. -/
theorem exists_measure_not_isGoodScale_le (hd : 2 ≤ d) {p : unitInterval}
    (hdens : ClusterDensityEstimate d p) {Cg c : ℝ} (hCg : 0 < Cg)
    (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ (x : Site d) (S : ℝ), 1 ≤ S →
      percolation d p {ω | ∃ s ≥ S, ¬ IsGoodScale ω (percolationProbability d p)
          (densityConstant d 10) (fun y => max (M y ω) 1) x s} ≤
        ENNReal.ofReal (A * Real.exp (-(S ^ b) / A)) := by
  obtain ⟨A₁, c₁, hA₁, hc₁, h₁⟩ := measureReal_exists_not_hasDensityAt_le hd hdens 10
  obtain ⟨A₂, hA₂, h₂⟩ := exists_measure_not_greenScaleAt_le hCg hc hM
  obtain ⟨A, b, hA, hb, h⟩ :=
    (StretchedExpBound.exp_neg_rpow hA₁ hc₁).add (StretchedExpBound.exp_neg_rpow hA₂ hc)
  refine ⟨A, b, hA, hb, fun x S hS => ?_⟩
  have hsub : {ω | ∃ s ≥ S, ¬ IsGoodScale ω (percolationProbability d p)
      (densityConstant d 10) (fun y => max (M y ω) 1) x s} ⊆
      {ω | ∃ s ≥ S, ¬ HasDensityAt ω (percolationProbability d p) ((10 : ℕ) : ℝ)
        (densityConstant d ((10 : ℕ) : ℝ)) x s} ∪
      {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} := by
    rintro ω ⟨s, hs, hfail⟩
    rw [IsGoodScale, not_and_or] at hfail
    rcases hfail with hfail | hfail
    · exact Or.inl ⟨s, hs, by rwa [Nat.cast_ofNat]⟩
    · exact Or.inr ⟨s, hs, hfail⟩
  calc percolation d p _ ≤ percolation d p (_ ∪ _) := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (A₁ * Real.exp (-(S ^ c₁) / A₁)) +
          ENNReal.ofReal (A₂ * Real.exp (-(S ^ c) / A₂)) :=
        add_le_add (measure_le_ofReal_of_measureReal_le (h₁ x S hS)) (h₂ x S hS)
    _ = ENNReal.ofReal (A₁ * Real.exp (-(S ^ c₁) / A₁) + A₂ * Real.exp (-(S ^ c) / A₂)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (A * Real.exp (-(S ^ b) / A)) := ENNReal.ofReal_le_ofReal (h S hS)

end SandpileBall
