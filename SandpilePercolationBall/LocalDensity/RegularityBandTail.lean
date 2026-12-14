import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Boxes against stretched exponentials

A polynomial number of boxes of side `D^2` times a tail `A exp(-((log D)^K)^b / A)` is eventually
at most `exp(-(log D)^8)` when `K b ≥ 9`.

## Main results

* `eventually_box_mul_exp_neg_le`: `3 (9 D^2)^d A exp(-((log D)^K)^b / A) ≤ exp(-(log D)^8)`
  for all large `D`.
-/

open Filter

namespace SandpileBall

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

end SandpileBall
