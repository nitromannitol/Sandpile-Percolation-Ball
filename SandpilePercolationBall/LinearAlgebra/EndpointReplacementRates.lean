import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SandpilePercolationBall.LinearAlgebra.EndpointReplacement

/-!
# Rates for the replacement of endpoints

Let `R ≥ 1`. An absolute error at most `R^{-s}` at a value of magnitude at least `R^{-t}` is a
relative error at most `R^{t - s}`. For the killed factors the absolute errors are at most
`R^{-1/3}` and the magnitudes at least `R^{-1/50}`, which gives the relative error
`R^{-1/3 + 1/50} ≤ R^{-1/4 + 1/100}`; absolute errors at most `R^{-1/4}` give the relative error
`R^{-1/4 + 1/50}`.

If a walk term is a product of `N ≤ 4 R^{1/100}` factors, each perturbed with relative error
`ε ≤ R^{-1/4 + 1/50}`, then `N ε ≤ 4 R^{-22/100} ≤ R^{-1/5}` once `R^{1/50} ≥ 4`, and the relative
error of the product is `(1 + ε) ^ N - 1 ≤ 2 N ε ≤ 2 R^{-1/5}`; this holds for `R ≥ 2 ^ 100`. With
`k ≤ R^{1/100}` sites in a block the walk terms of the permutations have `N = 2 k` factors.

## Main statements

* `SandpileBall.abs_sub_le_rpow_mul_abs`: absolute error `R^{-s}` at magnitude `R^{-t}`.
* `SandpileBall.abs_sub_le_rpow_mul_abs_of_killed`: the relative error `R^{-1/4 + 1/100}` of the
  killed factors; `SandpileBall.abs_sub_le_rpow_mul_abs_of_quarter`: the relative error
  `R^{-1/4 + 1/50}` from absolute errors `R^{-1/4}`.
* `SandpileBall.one_add_pow_sub_one_le_two_rpow`: `(1 + ε) ^ N - 1 ≤ 2 R^{-1/5}`;
  `SandpileBall.one_add_pow_two_mul_sub_one_le_two_rpow` is the case `N = 2 k`, `k ≤ R^{1/100}`.
-/

namespace SandpileBall

/-- **Relative error from absolute error, powers of `R`.** If `|x' - x| ≤ R^{-s}` and
`R^{-t} ≤ |x|` with `R > 0`, then `|x' - x| ≤ R^{t - s} |x|`. -/
theorem abs_sub_le_rpow_mul_abs {x x' R s t : ℝ} (hR : 0 < R) (h : |x' - x| ≤ R ^ (-s))
    (hx : R ^ (-t) ≤ |x|) : |x' - x| ≤ R ^ (t - s) * |x| := by
  have := abs_sub_le_div_mul_abs (Real.rpow_pos_of_pos hR _) h hx
  rwa [← Real.rpow_sub hR, show -s - -t = t - s by ring] at this

/-- **Relative error of the killed factors.** If `|x' - x| ≤ R^{-1/3}` and `R^{-1/50} ≤ |x|`
with `R ≥ 1`, then `|x' - x| ≤ R^{-1/4 + 1/100} |x|`. -/
theorem abs_sub_le_rpow_mul_abs_of_killed {x x' R : ℝ} (hR : 1 ≤ R)
    (h : |x' - x| ≤ R ^ (-(1 : ℝ) / 3)) (hx : R ^ (-(1 : ℝ) / 50) ≤ |x|) :
    |x' - x| ≤ R ^ (-(1 : ℝ) / 4 + 1 / 100) * |x| := by
  have h' := abs_sub_le_rpow_mul_abs (s := 1 / 3) (t := 1 / 50) (zero_lt_one.trans_le hR)
    (by rwa [show -(1 / 3 : ℝ) = -(1 : ℝ) / 3 by ring])
    (by rwa [show -(1 / 50 : ℝ) = -(1 : ℝ) / 50 by ring])
  exact h'.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)) (abs_nonneg _))

/-- **Relative error of the killed factors, absolute error `R^{-1/4}`.** If
`|x' - x| ≤ R^{-1/4}` and `R^{-1/50} ≤ |x|` with `R > 0`, then
`|x' - x| ≤ R^{-1/4 + 1/50} |x|`. -/
theorem abs_sub_le_rpow_mul_abs_of_quarter {x x' R : ℝ} (hR : 0 < R)
    (h : |x' - x| ≤ R ^ (-(1 : ℝ) / 4)) (hx : R ^ (-(1 : ℝ) / 50) ≤ |x|) :
    |x' - x| ≤ R ^ (-(1 : ℝ) / 4 + 1 / 50) * |x| := by
  have h' := abs_sub_le_rpow_mul_abs (s := 1 / 4) (t := 1 / 50) hR
    (by rwa [show -(1 / 4 : ℝ) = -(1 : ℝ) / 4 by ring])
    (by rwa [show -(1 / 50 : ℝ) = -(1 : ℝ) / 50 by ring])
  rwa [show (1 / 50 : ℝ) - 1 / 4 = -(1 : ℝ) / 4 + 1 / 50 by ring] at h'

/-- **Products of `R^{o(1)}` factors.** If `R ≥ 2 ^ 100`, `N ≤ 4 R^{1/100}` and
`0 ≤ ε ≤ R^{-1/4 + 1/50}`, then `(1 + ε) ^ N - 1 ≤ 2 R^{-1/5}`. -/
theorem one_add_pow_sub_one_le_two_rpow {ε R : ℝ} {N : ℕ} (hR : 2 ^ 100 ≤ R)
    (hN : (N : ℝ) ≤ 4 * R ^ ((1 : ℝ) / 100)) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ R ^ (-(1 : ℝ) / 4 + 1 / 50)) :
    (1 + ε) ^ N - 1 ≤ 2 * R ^ (-(1 : ℝ) / 5) := by
  have hR1 : 1 ≤ R := (one_le_pow₀ one_le_two).trans hR
  have hR0 : 0 < R := by linarith
  have h4 : 4 ≤ R ^ ((1 : ℝ) / 50) := by
    have h := Real.rpow_le_rpow (by positivity) hR (by norm_num : (0 : ℝ) ≤ 1 / 50)
    have e : ((2 : ℝ) ^ 100) ^ ((1 : ℝ) / 50) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hv : R ^ (-(1 : ℝ) / 50) ≤ 1 / 4 := by
    rw [show -(1 : ℝ) / 50 = -(1 / 50) by ring, Real.rpow_neg hR0.le]
    calc (R ^ ((1 : ℝ) / 50))⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4
      _ = 1 / 4 := by norm_num
  have e : R ^ ((1 : ℝ) / 100) * R ^ (-(1 : ℝ) / 4 + 1 / 50) =
      R ^ (-(1 : ℝ) / 5) * R ^ (-(1 : ℝ) / 50) := by
    rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]
    norm_num
  have hu₀ : 0 ≤ R ^ (-(1 : ℝ) / 5) := (Real.rpow_pos_of_pos hR0 _).le
  have hprod : (N : ℝ) * ε ≤ R ^ (-(1 : ℝ) / 5) := by
    calc (N : ℝ) * ε ≤ 4 * R ^ ((1 : ℝ) / 100) * R ^ (-(1 : ℝ) / 4 + 1 / 50) :=
          mul_le_mul hN hε hε₀ (by positivity)
      _ = 4 * (R ^ (-(1 : ℝ) / 5) * R ^ (-(1 : ℝ) / 50)) := by rw [mul_assoc, e]
      _ ≤ 4 * (R ^ (-(1 : ℝ) / 5) * (1 / 4)) := by gcongr
      _ = R ^ (-(1 : ℝ) / 5) := by ring
  have hu : R ^ (-(1 : ℝ) / 5) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hR1 (by norm_num)
  have := one_add_pow_sub_one_le hε₀ (hprod.trans hu)
  linarith

/-- **Walk terms of a block of `k ≤ R^{1/100}` sites.** If `R ≥ 2 ^ 100`, `k ≤ R^{1/100}` and
`0 ≤ ε ≤ R^{-1/4 + 1/100}`, then `(1 + ε) ^ (2 k) - 1 ≤ 2 R^{-1/5}`. -/
theorem one_add_pow_two_mul_sub_one_le_two_rpow {ε R : ℝ} {k : ℕ} (hR : 2 ^ 100 ≤ R)
    (hk : (k : ℝ) ≤ R ^ ((1 : ℝ) / 100)) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ R ^ (-(1 : ℝ) / 4 + 1 / 100)) :
    (1 + ε) ^ (2 * k) - 1 ≤ 2 * R ^ (-(1 : ℝ) / 5) := by
  have hR1 : 1 ≤ R := (one_le_pow₀ one_le_two).trans hR
  have h₀ : 0 ≤ R ^ ((1 : ℝ) / 100) := (k.cast_nonneg).trans hk
  refine one_add_pow_sub_one_le_two_rpow hR ?_ hε₀
    (hε.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)))
  push_cast
  linarith

end SandpileBall
