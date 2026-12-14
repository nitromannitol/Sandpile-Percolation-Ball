import SandpilePercolationBall.Combinatorics.PatternsList
import SandpilePercolationBall.Main.Statement

/-!
# The expected number of list events

Let `R = n ^ (1 / d)`, `N = listLength R s₀`, `D = listScale R s₀` and `L = log R`. For `n` large,
`L ≤ N ≤ 2 L` and `0.75 L ^ 0.612 ≤ log D ≤ 1.5 L ^ 0.612 + 1` (`listParams_bounds`). If
`C₃ + c₁ log (2q) ≤ -5d`, then `e^{C₃ N} (2q)^{c₁ N} ≤ e^{-5dN} ≤ R^{-5d}` and
`D^{0.02} ≤ e^{0.03 L^{0.612} + 0.02}`, which is at most a small power of `R`; and
`D^{0.1} ≥ e^{0.075 L^{0.612}}` dominates every multiple of `L`. Hence, for every constant `C`,
`C R^{2d} e^{C₃ N} D^{0.02} ((2q)^{c₁ N} + J^N e^{-D^{0.1}}) ≤ n^{-2}` for `n` large: the
expected number of list events at scale `n` is summable in `n`, which is the input of the
Borel–Cantelli step of Proposition `test`.

## Main statements

* `SandpileBall.eventually_mul_le_exp_rpow`: `K L ≤ exp (0.075 L ^ 0.612)` for `L` large.
* `SandpileBall.listBound_exponent_first_le`, `SandpileBall.listBound_exponent_second_le`: the
  exponents of the two terms are at most `-2dL - 1 - a`.
* `SandpileBall.eventually_listBound_le`: the bound `n^{-2}` for `n` large.
-/

namespace SandpileBall

open Real Filter

/-- For every `K ≥ 0`, `K L ≤ exp (0.075 L ^ 0.612)` for `L` large. -/
theorem eventually_mul_le_exp_rpow {K : ℝ} (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, K * L ≤ exp (0.075 * L ^ (0.612 : ℝ)) := by
  have hy : Tendsto (fun L : ℝ => L ^ (0.612 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop 1, hy.eventually_ge_atTop (1000000 * K + 1)]
    with L hL hyK
  set y := L ^ (0.612 : ℝ)
  have hLy : L ≤ y ^ 2 := le_rpow_sq hL (by norm_num)
  have hy1 : 1 ≤ y := by linarith
  have hyy : y ≤ y ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by linarith) hy1
  have h4 := pow_div_factorial_le_exp (x := 0.075 * y) (mul_nonneg (by norm_num) (by linarith)) 4
  have hexp : (0.075 * y) ^ 4 / (Nat.factorial 4 : ℝ) =
      0.000031640625 / 24 * (y ^ 2 * y ^ 2) := by
    simp only [Nat.factorial]
    push_cast
    ring
  rw [hexp] at h4
  have hKy : K ≤ 0.000031640625 / 24 * y ^ 2 := by linarith
  have h5 : K * y ^ 2 ≤ 0.000031640625 / 24 * y ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right hKy (sq_nonneg y)
  have h6 : K * L ≤ K * y ^ 2 := mul_le_mul_of_nonneg_left hLy hK
  linarith

/-- For `L ≥ 1`, `L ^ 0.612 ≤ L`. -/
theorem rpow_612_le_self {L : ℝ} (hL : 1 ≤ L) : L ^ (0.612 : ℝ) ≤ L :=
  (rpow_le_rpow_of_exponent_le hL (by norm_num : (0.612 : ℝ) ≤ 1)).trans_eq (rpow_one L)

/-- **The first exponent.** If `1 ≤ d`, `1 ≤ L ≤ N`, `ℓ ≤ 1.5 L ^ 0.612 + 1`,
`C₃ + c₁ log (2q) ≤ -5d`, `0 ≤ a` and `2a + 4 ≤ L`, then
`2dL + C₃ N + 0.02 ℓ + c₁ N log (2q) + a ≤ -2dL - 1`. -/
theorem listBound_exponent_first_le {d L N ℓ a C₃ c₁ q : ℝ} (hd : 1 ≤ d) (hL : 1 ≤ L)
    (hLN : L ≤ N) (hℓ : ℓ ≤ 1.5 * L ^ (0.612 : ℝ) + 1)
    (hqC : C₃ + c₁ * log (2 * q) ≤ -(5 * d)) (ha : 0 ≤ a) (hLa : 2 * a + 4 ≤ L) :
    2 * d * L + C₃ * N + ℓ * 0.02 + log (2 * q) * (c₁ * N) + a ≤ -(2 * d * L) - 1 := by
  have hy := rpow_612_le_self hL
  have h1 : N * (C₃ + c₁ * log (2 * q)) ≤ N * (-(5 * d)) :=
    mul_le_mul_of_nonneg_left hqC (by linarith)
  have h2 : d * L ≤ d * N := mul_le_mul_of_nonneg_left hLN (by linarith)
  have h3 : L ≤ d * L := le_mul_of_one_le_left (by linarith) hd
  linarith

/-- **The second exponent.** If `1 ≤ L`, `0 ≤ N ≤ 2L`, `0.75 L ^ 0.612 ≤ ℓ ≤ 1.5 L ^ 0.612 + 1`,
`0 ≤ j`, `0 ≤ a` and `(4d + 2|C₃| + 2j + a + 2) L ≤ exp (0.075 L ^ 0.612)`, then
`2dL + C₃ N + 0.02 ℓ + N j - exp (0.1 ℓ) + a ≤ -2dL - 1`. -/
theorem listBound_exponent_second_le {d L N ℓ a C₃ j : ℝ} (hL : 1 ≤ L) (hN0 : 0 ≤ N)
    (hN2 : N ≤ 2 * L) (hℓ1 : 0.75 * L ^ (0.612 : ℝ) ≤ ℓ) (hℓ2 : ℓ ≤ 1.5 * L ^ (0.612 : ℝ) + 1)
    (hj : 0 ≤ j) (ha : 0 ≤ a)
    (hK : (4 * d + 2 * |C₃| + 2 * j + a + 2) * L ≤ exp (0.075 * L ^ (0.612 : ℝ))) :
    2 * d * L + C₃ * N + ℓ * 0.02 + (N * j + -exp (ℓ * 0.1)) + a ≤ -(2 * d * L) - 1 := by
  have hy := rpow_612_le_self hL
  have h1 : C₃ * N ≤ |C₃| * N := mul_le_mul_of_nonneg_right (le_abs_self C₃) hN0
  have h2 : |C₃| * N ≤ |C₃| * (2 * L) := mul_le_mul_of_nonneg_left hN2 (abs_nonneg C₃)
  have h3 : N * j ≤ 2 * L * j := mul_le_mul_of_nonneg_right hN2 hj
  have h4 : exp (0.075 * L ^ (0.612 : ℝ)) ≤ exp (ℓ * 0.1) := exp_le_exp.2 (by linarith)
  have h5 : a ≤ a * L := le_mul_of_one_le_right ha hL
  linarith

/-- **The expected number of list events.** Let `R = n ^ (1 / d)` with `d ≥ 1`, and let
`N = listLength R s₀`, `D = listScale R s₀`. If `0 < q`, `1 ≤ J` and
`C₃ + c₁ log (2q) ≤ -5d`, then for every constant `C` and all `n` large,
`C R^{2d} e^{C₃ N} D^{0.02} ((2q)^{c₁ N} + J^N e^{-D^{0.1}}) ≤ n^{-2}`. -/
theorem eventually_listBound_le (d s₀ : ℕ) (hd : 1 ≤ d) (hs₀ : 1 ≤ s₀) {Ccnt C₃ c₁ q J : ℝ}
    (hq : 0 < q) (hJ : 1 ≤ J)
    (hqC : C₃ + c₁ * Real.log (2 * q) ≤ -(5 * d)) :
    ∀ᶠ n : ℕ in atTop,
      Ccnt * scale d n ^ (2 * d) * Real.exp (C₃ * listLength (scale d n) s₀) *
          (listScale (scale d n) s₀ : ℝ) ^ (0.02 : ℝ) *
        ((2 * q) ^ (c₁ * listLength (scale d n) s₀) +
          J ^ listLength (scale d n) s₀ *
            Real.exp (-(listScale (scale d n) s₀ : ℝ) ^ (0.1 : ℝ))) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  set a := log (max Ccnt 1) with ha_def
  have hmax : 0 < max Ccnt 1 := lt_max_of_lt_right one_pos
  have ha0 : 0 ≤ a := log_nonneg (le_max_right _ _)
  have hJ0 : 0 ≤ log J := log_nonneg hJ
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hK0 : 0 ≤ 4 * (d : ℝ) + 2 * |C₃| + 2 * log J + a + 2 := by
    have := abs_nonneg C₃
    linarith
  have hR : Tendsto (scale d) atTop atTop :=
    (tendsto_rpow_atTop (one_div_pos.2 hd0)).comp tendsto_natCast_atTop_atTop
  have hlogR := tendsto_log_atTop.comp hR
  filter_upwards [hR.eventually (eventually_isLargeRadius s₀),
    hlogR.eventually (eventually_ge_atTop (2 * a + 4)),
    hlogR.eventually (eventually_mul_le_exp_rpow hK0), eventually_ge_atTop 1]
    with n hlarge hLa hKL hn
  have hLa' : 2 * a + 4 ≤ log (scale d n) := hLa
  have hKL' : (4 * (d : ℝ) + 2 * |C₃| + 2 * log J + a + 2) * log (scale d n) ≤
      exp (0.075 * log (scale d n) ^ (0.612 : ℝ)) := hKL
  have hL1 : 1 ≤ log (scale d n) := hlarge.1
  obtain ⟨hLN, hN2, -, hℓ1, hℓ2, -⟩ := listParams_bounds hs₀ hlarge
  have hR0 : 0 < scale d n := rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hpow : scale d n ^ d = n := by
    rw [scale, one_div]
    exact rpow_inv_natCast_pow (Nat.cast_nonneg n) (by omega)
  set R := scale d n with hR_def
  set L := log R with hL_def
  set N := listLength R s₀ with hN_def
  set D := listScale R s₀ with hD_def
  have hD0 : (0 : ℝ) < D := (exp_pos _).trans_le (Nat.le_ceil _)
  have h2q : (0 : ℝ) < 2 * q := by linarith
  have hexpL : ∀ m : ℕ, R ^ m = exp (m * L) := fun m => by
    rw [exp_nat_mul, hL_def, exp_log hR0]
  have hJN : J ^ N = exp (N * log J) := by rw [exp_nat_mul, exp_log (by linarith)]
  have e1 := listBound_exponent_first_le (d := (d : ℝ)) (L := L) (N := (N : ℝ))
    (by exact_mod_cast hd) hL1 hLN hℓ2 hqC ha0 hLa'
  have e2 := listBound_exponent_second_le (d := (d : ℝ)) (C₃ := C₃) hL1 (Nat.cast_nonneg N)
    hN2 hℓ1 hℓ2 hJ0 ha0 hKL'
  have h2 : exp (-(2 * d * L) - 1) * 2 ≤ exp (-(2 * d * L)) := by
    have h := add_one_le_exp (1 : ℝ)
    calc exp (-(2 * d * L) - 1) * 2 ≤ exp (-(2 * d * L) - 1) * exp 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
      _ = exp (-(2 * d * L)) := by rw [← exp_add, sub_add_cancel]
  calc _ = Ccnt * (exp (2 * d * L + C₃ * N + log D * 0.02 + log (2 * q) * (c₁ * N)) +
        exp (2 * d * L + C₃ * N + log D * 0.02 + (N * log J + -exp (log D * 0.1)))) := by
        rw [hexpL, rpow_def_of_pos hD0, rpow_def_of_pos hD0, rpow_def_of_pos h2q, hJN]
        simp only [exp_add]
        push_cast
        ring
    _ ≤ exp a * (exp (2 * d * L + C₃ * N + log D * 0.02 + log (2 * q) * (c₁ * N)) +
        exp (2 * d * L + C₃ * N + log D * 0.02 + (N * log J + -exp (log D * 0.1)))) := by
        rw [ha_def, exp_log hmax]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ exp (-(2 * d * L) - 1) + exp (-(2 * d * L) - 1) := by
        rw [mul_add, ← exp_add, ← exp_add]
        exact add_le_add (exp_le_exp.2 (by linarith)) (exp_le_exp.2 (by linarith))
    _ ≤ exp (-(2 * d * L)) := by linarith
    _ = ((n : ℝ) ^ 2)⁻¹ := by
        rw [← hpow, ← pow_mul, hexpL, ← exp_neg]
        congr 1
        push_cast
        ring

end SandpileBall
