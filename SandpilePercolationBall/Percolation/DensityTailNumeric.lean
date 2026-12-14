import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Numerics for the density tail

The density tail of the infinite cluster in a triadic cube of size `3^m` is bounded by three
error terms, all controlled by the scale `u = 3^{⌊m/2⌋}`: the probability `N ε` that one of the
`N ≤ 3^d u^{2d}` sites of the cube is labelled at distance `ℓ = (u - 1)/2` without being in the
infinite cluster, where `ε = A exp(-ℓ / A)`; the Hoeffding bound `u^d · 2 exp(-2 (δ P / 2)² / P)`
over the `u^d` sparse classes of `P ≥ u²` sites, where `δ = X^{-1/4}` with `X = 3^{m+1} ≤ 9 u²`;
and the term `2 ε / δ`, which accounts for the scales where `ε > δ / 2`. This file proves that
their sum is at most `K exp(-u / K)` for a constant `K` (`exists_densityTail_numeric`).

## Main statements

* `pow_mul_exp_neg_div_le_two_mul`: `u^n exp(-u / B) ≤ (2B)^n n! exp(-u / (2B))`.
* `rpow_neg_quarter_bounds`: `1 / (9u²) ≤ X^{-1/4}` and `1 / (3u) ≤ (X^{-1/4})²` for
  `1 ≤ X ≤ 9u²`.
* `exists_densityTail_numeric`: the sum of the three error terms is at most `K exp(-u / K)`.
-/

open Real

namespace SandpileBall

/-- A polynomial factor costs half of the rate of an exponential: for `B > 0` and `u ≥ 0`,
`u^n exp(-u / B) ≤ (2B)^n n! exp(-u / (2B))`. -/
lemma pow_mul_exp_neg_div_le_two_mul {B u : ℝ} (hB : 0 < B) (hu : 0 ≤ u) (n : ℕ) :
    u ^ n * exp (-u / B) ≤ (2 * B) ^ n * n.factorial * exp (-u / (2 * B)) := by
  have h := pow_div_factorial_le_exp (x := u / (2 * B)) (by positivity) n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_pow, div_div, div_le_iff₀ (by positivity)] at h
  have hexp : exp (u / (2 * B)) * exp (-u / B) = exp (-u / (2 * B)) := by
    rw [← exp_add]
    ring_nf
  calc u ^ n * exp (-u / B)
      ≤ exp (u / (2 * B)) * ((2 * B) ^ n * n.factorial) * exp (-u / B) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = (2 * B) ^ n * n.factorial * exp (-u / (2 * B)) := by rw [← hexp]; ring

/-- For `1 ≤ X ≤ 9u²`, the number `δ = X^{-1/4}` satisfies `1 / (9u²) ≤ δ` and
`1 / (3u) ≤ δ²`. -/
lemma rpow_neg_quarter_bounds {X u : ℝ} (hu : 0 < u) (hX : 1 ≤ X) (hXu : X ≤ 9 * u ^ 2) :
    1 / (9 * u ^ 2) ≤ X ^ (-(1 / 4 : ℝ)) ∧ 1 / (3 * u) ≤ (X ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hδ0 : 0 < X ^ (-(1 / 4 : ℝ)) := rpow_pos_of_pos hX0 _
  have hinv : 1 / (9 * u ^ 2) ≤ X⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hX0 hXu
  have h1 : X⁻¹ ≤ X ^ (-(1 / 4 : ℝ)) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h4 : (X ^ (-(1 / 4 : ℝ))) ^ 4 = X⁻¹ := by
    rw [← rpow_mul_natCast hX0.le, ← rpow_neg_one]
    norm_num
  refine ⟨hinv.trans h1, ?_⟩
  have h9 : (1 / (3 * u)) ^ 2 ≤ ((X ^ (-(1 / 4 : ℝ))) ^ 2) ^ 2 := by
    rw [← pow_mul, h4]
    calc (1 / (3 * u)) ^ 2 = 1 / (9 * u ^ 2) := by ring
      _ ≤ X⁻¹ := hinv
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h9

/-- **Numerics of the density tail.** For `d ≥ 2` and `A > 0` there is `K > 0` such that for
`u ≥ 1`, `2ℓ + 1 = u`, `0 ≤ N ≤ 3^d u^{2d}`, `1 ≤ X ≤ 9u²` and `P ≥ u²`, with `ε = A exp(-ℓ/A)`
and `δ = X^{-1/4}`,
`N ε + u^d · 2 exp(-2 (δ P / 2)² / P) + 2 ε / δ ≤ K exp(-u / K)`. -/
theorem exists_densityTail_numeric {d : ℕ} (hd : 2 ≤ d) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ u ℓ N X P : ℝ, 1 ≤ u → 2 * ℓ + 1 = u → 0 ≤ N →
      N ≤ 3 ^ d * u ^ (2 * d) → 1 ≤ X → X ≤ 9 * u ^ 2 → u ^ 2 ≤ P →
      N * (A * exp (-ℓ / A)) +
          u ^ d * (2 * exp (-2 * (X ^ (-(1 / 4 : ℝ)) / 2 * P) ^ 2 / P)) +
          2 * (A * exp (-ℓ / A)) / X ^ (-(1 / 4 : ℝ)) ≤ K * exp (-u / K) := by
  set B := 2 * A + 6
  have hB0 : 0 < B := by positivity
  set A₁ := A * exp (1 / (2 * A))
  have hA₁ : 0 ≤ A₁ := by positivity
  set C := 3 ^ d * A₁ + 2 + 18 * A₁
  have hC : 0 ≤ C := by positivity
  set K₀ := (2 * B) ^ (2 * d) * ((2 * d).factorial : ℝ)
  have hK₀ : 0 ≤ K₀ := by positivity
  refine ⟨C * K₀ + 2 * B, by positivity, fun u ℓ N X P hu hℓ hN0 hN hX hXu hP => ?_⟩
  have hu0 : 0 < u := by linarith
  obtain ⟨hδ1, hδ2⟩ := rpow_neg_quarter_bounds hu0 hX hXu
  have hδ0 : 0 < X ^ (-(1 / 4 : ℝ)) := rpow_pos_of_pos (by linarith) _
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  set δ := X ^ (-(1 / 4 : ℝ))
  set e := exp (-u / B)
  have he0 : 0 ≤ e := (exp_pos _).le
  have hεnn : 0 ≤ A * exp (-ℓ / A) := by positivity
  -- the label term
  have hε : A * exp (-ℓ / A) ≤ A₁ * e := by
    have hsplit : -ℓ / A = 1 / (2 * A) + -u / (2 * A) := by
      rw [← hℓ]
      ring
    rw [hsplit, exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hA₁
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hu0.le (by positivity) (by linarith)
  -- the Hoeffding term
  have hH : exp (-2 * (δ / 2 * P) ^ 2 / P) ≤ e := by
    refine exp_le_exp.2 ?_
    have h1 : -2 * (δ / 2 * P) ^ 2 / P = -(δ ^ 2 * P / 2) := by
      field_simp
    have h2 : u / 3 ≤ δ ^ 2 * P := by
      calc u / 3 = 1 / (3 * u) * u ^ 2 := by field_simp
        _ ≤ δ ^ 2 * P := mul_le_mul hδ2 hP (by positivity) (by positivity)
    have h3 : u / B ≤ u / 6 :=
      div_le_div_of_nonneg_left hu0.le (by norm_num) (by linarith)
    rw [h1, neg_div]
    linarith
  have hinvδ : 1 / δ ≤ 9 * u ^ 2 := (one_div_le hδ0 (by positivity)).2 hδ1
  have hpow1 : u ^ d ≤ u ^ (2 * d) := pow_le_pow_right₀ hu (by omega)
  have hpow2 : u ^ 2 ≤ u ^ (2 * d) := pow_le_pow_right₀ hu (by omega)
  have hU : 0 ≤ u ^ (2 * d) := by positivity
  have hT1 : N * (A * exp (-ℓ / A)) ≤ 3 ^ d * u ^ (2 * d) * (A₁ * e) :=
    mul_le_mul hN hε hεnn (by positivity)
  have hT2 : u ^ d * (2 * exp (-2 * (δ / 2 * P) ^ 2 / P)) ≤ u ^ (2 * d) * (2 * e) :=
    mul_le_mul hpow1 (by linarith) (by positivity) hU
  have hT3 : 2 * (A * exp (-ℓ / A)) / δ ≤ 18 * u ^ (2 * d) * (A₁ * e) := by
    rw [div_eq_mul_one_div]
    calc 2 * (A * exp (-ℓ / A)) * (1 / δ) ≤ 2 * (A₁ * e) * (9 * u ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hε (by norm_num)) hinvδ (by positivity)
            (by positivity)
      _ ≤ 2 * (A₁ * e) * (9 * u ^ (2 * d)) := by gcongr
      _ = 18 * u ^ (2 * d) * (A₁ * e) := by ring
  have hpe : u ^ (2 * d) * e ≤ K₀ * exp (-u / (2 * B)) :=
    pow_mul_exp_neg_div_le_two_mul hB0 hu0.le _
  have hCK : 0 ≤ C * K₀ := mul_nonneg hC hK₀
  have hK : exp (-u / (2 * B)) ≤ exp (-u / (C * K₀ + 2 * B)) := by
    refine exp_le_exp.2 ?_
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hu0.le (by positivity) (by linarith)
  calc _ ≤ 3 ^ d * u ^ (2 * d) * (A₁ * e) + u ^ (2 * d) * (2 * e) +
        18 * u ^ (2 * d) * (A₁ * e) := by linarith
    _ = C * (u ^ (2 * d) * e) := by ring
    _ ≤ C * (K₀ * exp (-u / (2 * B))) := mul_le_mul_of_nonneg_left hpe hC
    _ ≤ (C * K₀ + 2 * B) * exp (-u / (C * K₀ + 2 * B)) := by
        rw [← mul_assoc]
        exact mul_le_mul (by linarith) hK (exp_pos _).le (by positivity)

end SandpileBall
