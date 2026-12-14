import SandpilePercolationBall.Lifts.ApproximationScale
import SandpilePercolationBall.LocalDensity.StationaryThresholdTail

/-!
# Tails of the Green scales at a center, and boxes against stretched exponentials

At a center `x`, the Green thresholds `T(y) = max (M(y), 1)` are at most `s / 10` at the sites of
the infinite cluster within distance `10 s` of `x` (`GreenScaleAt`) for all scales `s ≥ S`, except
on an event of outer probability at most `A exp(-S^c / A)`, uniformly in `x`, when
`ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)`.

The proof is a union bound over the dyadic levels `X_j = 2^j S` and over the at most `(43 X_j)^d`
sites within distance `20 X_j` of the center. Bernoulli's inequality gives
`X_j^c ≥ S^c + j (2^c - 1)` for `S ≥ 1`, so that the level `j` contributes a geometric factor
`exp(-(2^c - 1) / E)^j`. The scales `M(y)` are not asserted to be measurable: all bounds are for
the outer measure.

A second statement shows that a polynomial number of boxes of side `D^2` times a tail
`A exp(-((log D)^K)^b / A)` is eventually at most `exp(-(log D)^8)` when `K b ≥ 9`.

## Main results

* `exists_measure_exists_not_greenScaleAt_le`: the outer probability that `GreenScaleAt` fails at
  some scale `s ≥ S ≥ 10` is at most `A exp(-S^c / A)`.
* `eventually_box_mul_exp_neg_le`: `3 (9 D^2)^d A exp(-((log D)^K)^b / A) ≤ exp(-(log D)^8)`
  for all large `D`.
-/

open MeasureTheory Filter

namespace SandpileBall

section GreenTail

variable {d : ℕ}

/-- A dyadic level `j` with `r ≤ 20 · 2^j S` and `2^j S / 10 ≤ M` exists as soon as
`s / 10 < max (M, 1)` for some `s ≥ S ≥ 10` and `r ≤ 10 s`. -/
private lemma exists_dyadic_level_aux {M S s r : ℝ} (hS : 10 ≤ S) (hs : S ≤ s)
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
private lemma ncard_dist_le_twenty_aux (x : Site d) {X : ℝ} (hX : 1 ≤ X) :
    (({y : Site d | dist (toEuclidean y) (toEuclidean x) ≤ 20 * X}.ncard : ℕ) : ℝ) ≤
      43 ^ d * X ^ d := by
  refine (ncard_setOf_dist_le_le x (by linarith)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by linarith) (by linarith) d

/-- Bernoulli: for `S ≥ 1` and `a = 2^c - 1`, `S^c + j a ≤ (2^j S)^c`. -/
private lemma rpow_two_pow_mul_ge_aux {c S : ℝ} (hc : 0 < c) (hS : 1 ≤ S) (j : ℕ) :
    S ^ c + j * ((2 : ℝ) ^ c - 1) ≤ ((2 : ℝ) ^ j * S) ^ c := by
  have h2 : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
  have hS0 : 0 ≤ S := by linarith
  have hSc : 1 ≤ S ^ c := Real.one_le_rpow hS hc.le
  have hpow : ((2 : ℝ) ^ j) ^ c = ((2 : ℝ) ^ c) ^ j := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  have hb : 1 + (j : ℝ) * ((2 : ℝ) ^ c - 1) ≤ ((2 : ℝ) ^ c) ^ j := by
    have := one_add_mul_le_pow (a := (2 : ℝ) ^ c - 1) (by linarith) j
    rwa [add_sub_cancel] at this
  rw [Real.mul_rpow (by positivity) hS0, hpow]
  have hj : 0 ≤ (j : ℝ) * ((2 : ℝ) ^ c - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  calc S ^ c + j * ((2 : ℝ) ^ c - 1)
      ≤ S ^ c + j * ((2 : ℝ) ^ c - 1) * S ^ c := by
        have := mul_le_mul_of_nonneg_left hSc hj
        linarith
    _ = (1 + j * ((2 : ℝ) ^ c - 1)) * S ^ c := by ring
    _ ≤ ((2 : ℝ) ^ c) ^ j * S ^ c := mul_le_mul_of_nonneg_right hb (by linarith)

/-- The stretched exponential at level `2^j S` is at most `exp(-S^c / E) q^j` with
`q = exp(-(2^c - 1) / E)`. -/
private lemma exp_neg_rpow_two_pow_mul_le_aux {c E S : ℝ} (hc : 0 < c) (hE : 0 < E) (hS : 1 ≤ S)
    (j : ℕ) :
    Real.exp (-(((2 : ℝ) ^ j * S) ^ c) / E) ≤
      Real.exp (-(S ^ c) / E) * Real.exp (-((2 : ℝ) ^ c - 1) / E) ^ j := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  have h := rpow_two_pow_mul_ge_aux hc hS j
  rw [show (j : ℝ) * (-((2 : ℝ) ^ c - 1) / E) = -(j * ((2 : ℝ) ^ c - 1)) / E by ring,
    ← add_div, ← neg_add]
  exact div_le_div_of_nonneg_right (neg_le_neg h) hE.le

/-- **Green scales at all large scales.** Let `M(y)` be random scales with
`ℙ(M(y) ≥ R) ≤ Cg exp(-R^c / Cg)`. There is `A > 0` such that for every center `x` and every
`S ≥ 10`, the outer probability that the Green thresholds `max (M(y), 1)` fail to be at most
`s / 10` in `B_{10 s}(x)` at some scale `s ≥ S` is at most `A exp(-S^c / A)`. -/
theorem exists_measure_exists_not_greenScaleAt_le {p : unitInterval} {Cg c : ℝ} (hCg : 0 < Cg)
    (hc : 0 < c) {M : Site d → Config d → ℝ}
    (hM : ∀ (y : Site d) (R : ℝ), 0 ≤ R →
      (percolation d p).real {ω | R ≤ M y ω} ≤ Cg * Real.exp (-(R ^ c) / Cg)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (x : Site d) (S : ℝ), 10 ≤ S →
      percolation d p {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} ≤
        ENNReal.ofReal (A * Real.exp (-(S ^ c) / A)) := by
  have hD : 0 < 2 * ((10 : ℝ) ^ c * Cg) := by positivity
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_rpow_le hc hD d
  set D := 2 * ((10 : ℝ) ^ c * Cg) with hDdef
  have h2c : (1 : ℝ) < 2 ^ c := Real.one_lt_rpow (by norm_num) hc
  set q : ℝ := Real.exp (-((2 : ℝ) ^ c - 1) / D) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff, neg_div]
    exact neg_neg_of_pos (div_pos (by linarith) hD)
  set K : ℝ := 43 ^ d * Cg * B with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (K / (1 - q)) D, lt_max_of_lt_right hD, fun x S hS => ?_⟩
  have hS1 : 1 ≤ S := by linarith
  have hX : ∀ j : ℕ, 1 ≤ (2 : ℝ) ^ j * S := fun j =>
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hS1
  set eS := Real.exp (-(S ^ c) / D) with heS
  have hF : ∀ j : ℕ, {y : Site d | dist (toEuclidean y) (toEuclidean x) ≤
      20 * ((2 : ℝ) ^ j * S)}.Finite := fun j => finite_setOf_dist_toEuclidean_le x _
  set E : ℕ → Set (Config d) := fun j =>
    ⋃ y ∈ (hF j).toFinset, {ω | (2 : ℝ) ^ j * S / 10 ≤ M y ω} with hEdef
  have hsub : {ω | ∃ s ≥ S, ¬ GreenScaleAt ω (fun y => max (M y ω) 1) x s} ⊆ ⋃ j, E j := by
    rintro ω ⟨s, hs, hfail⟩
    simp only [GreenScaleAt] at hfail
    push Not at hfail
    obtain ⟨y, -, hyd, hyM⟩ := hfail
    obtain ⟨j, hj₁, hj₂⟩ := exists_dyadic_level_aux hS hs hyd hyM
    refine Set.mem_iUnion.2 ⟨j, Set.mem_iUnion₂.2 ⟨y, ?_, hj₂⟩⟩
    rw [Set.Finite.mem_toFinset]
    exact hj₁
  have hE : ∀ j : ℕ, percolation d p (E j) ≤ ENNReal.ofReal (K * eS * q ^ j) := by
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
      exact ncard_dist_le_twenty_aux x hXj
    have hdy : Real.exp (-(((2 : ℝ) ^ j * S) ^ c) / D) ≤ eS * q ^ j :=
      exp_neg_rpow_two_pow_mul_le_aux hc hD hS1 j
    set X := (2 : ℝ) ^ j * S with hXdef
    set eX := Real.exp (-(X ^ c) / D) with heX
    have hdiv : (X / 10) ^ c = X ^ c / 10 ^ c := Real.div_rpow (by linarith) (by norm_num) c
    have hexp : Real.exp (-((X / 10) ^ c) / Cg) = eX * eX := by
      rw [heX, ← Real.exp_add, hdiv, hDdef]
      congr 1
      field_simp
      ring
    have hkey : X ^ d * eX ≤ B := hle X hXj
    have heX₀ : 0 ≤ eX := (Real.exp_pos _).le
    calc (((hF j).toFinset.card : ℕ) : ℝ) * (Cg * Real.exp (-((X / 10) ^ c) / Cg))
        ≤ 43 ^ d * X ^ d * (Cg * Real.exp (-((X / 10) ^ c) / Cg)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 43 ^ d * Cg * (X ^ d * eX) * eX := by rw [hexp]; ring
      _ ≤ 43 ^ d * Cg * B * eX :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkey (by positivity)) heX₀
      _ ≤ 43 ^ d * Cg * B * (eS * q ^ j) := mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K * eS * q ^ j := by rw [hK]; ring
  have hgeo : Summable fun j : ℕ => q ^ j := summable_geometric_of_lt_one hq0 hq1
  have heS0 : 0 ≤ eS := (Real.exp_pos _).le
  calc percolation d p _ ≤ percolation d p (⋃ j, E j) := measure_mono hsub
    _ ≤ ∑' j, percolation d p (E j) := measure_iUnion_le _
    _ ≤ ∑' j, ENNReal.ofReal (K * eS * q ^ j) := ENNReal.tsum_le_tsum hE
    _ = ENNReal.ofReal (∑' j, K * eS * q ^ j) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (hgeo.mul_left _)).symm
    _ = ENNReal.ofReal (K / (1 - q) * eS) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
        congr 1
        field_simp
    _ ≤ ENNReal.ofReal (max (K / (1 - q)) D * Real.exp (-(S ^ c) / max (K / (1 - q)) D)) := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_left _ _) ?_ heS0
          (lt_max_of_lt_right hD).le)
        rw [heS, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) c) hD (le_max_right _ _)

end GreenTail

/-! ### Boxes against a stretched exponential -/

section BoxTail

/-- For large `D`, a polynomial number `3 (9 D^2)^d` of boxes times the tail
`A exp(-((log D)^K)^b / A)` is at most `exp(-(log D)^8)`, once `K b ≥ 9`. -/
theorem eventually_box_mul_exp_neg_le (d : ℕ) {A b : ℝ} (hA : 0 < A) {K : ℕ}
    (hK : 9 ≤ K * b) :
    ∀ᶠ D : ℕ in atTop,
      3 * (9 * (D : ℝ) ^ 2) ^ d * (A * Real.exp (-((Real.log D ^ K) ^ b) / A)) ≤
        Real.exp (-Real.log D ^ 8) := by
  set c₀ : ℝ := |Real.log 3 + d * Real.log 9 + Real.log A| with hc₀
  have hc₀0 : 0 ≤ c₀ := abs_nonneg _
  have hlog : Tendsto (fun D : ℕ => Real.log D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_ge_atTop (A * (1 + 2 * d + c₀)),
    hlog.eventually_ge_atTop 1, eventually_ge_atTop 1] with D hL hL1 hD1
  set L : ℝ := Real.log D with hLdef
  have hL0 : 0 ≤ L := by linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hT : L ^ 9 ≤ (L ^ K) ^ b := by
    rw [← Real.rpow_natCast L K, ← Real.rpow_mul hL0]
    have h9 : L ^ 9 = L ^ (9 : ℝ) := by
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h9]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hK
  have hdiv : 1 + 2 * d + c₀ ≤ L / A := by
    rw [le_div_iff₀ hA]
    linarith
  have h8 : L ≤ L ^ 8 := le_self_pow₀ hL1 (by norm_num)
  have hL8 : 0 ≤ L ^ 8 := by positivity
  have hmain : L ^ 8 + (2 * d + c₀) * L ≤ L ^ 9 / A := by
    calc L ^ 8 + (2 * d + c₀) * L ≤ L ^ 8 + (2 * d + c₀) * L ^ 8 := by
          have := mul_le_mul_of_nonneg_left h8 (by positivity : (0 : ℝ) ≤ 2 * d + c₀)
          linarith
      _ = L ^ 8 * (1 + 2 * d + c₀) := by ring
      _ ≤ L ^ 8 * (L / A) := mul_le_mul_of_nonneg_left hdiv hL8
      _ = L ^ 9 / A := by ring
  have hTA : L ^ 9 / A ≤ (L ^ K) ^ b / A := div_le_div_of_nonneg_right hT hA.le
  have hpos : 0 < 3 * (9 * (D : ℝ) ^ 2) ^ d * (A * Real.exp (-((L ^ K) ^ b) / A)) := by
    positivity
  rw [← Real.log_le_iff_le_exp hpos]
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have h9D : (9 * (D : ℝ) ^ 2) ^ d ≠ 0 := by positivity
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul h3 h9D,
    Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hab := le_abs_self (Real.log 3 + d * Real.log 9 + Real.log A)
  rw [← hc₀] at hab
  push_cast
  have hc₁ : c₀ ≤ c₀ * L := le_mul_of_one_le_right hc₀0 hL1
  rw [neg_div] at *
  rw [← hLdef]
  linarith

end BoxTail

end SandpileBall
