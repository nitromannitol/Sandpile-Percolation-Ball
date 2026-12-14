import SandpilePercolationBall.LocalDensity.ProtectDef

/-!
# Numerical facts for the base case of (protect)

The base scale of the protection estimate is `D = ⌈exp (s₀^{0.78})⌉`, where `s₀` is the initial
size of the patterns. This file collects the elementary numerical inequalities about `D` that are
used in the base case.

## Main statements

* `SandpileBall.eventually_mul_le_protectBaseScale`: `D` grows faster than any linear function of
  `s₀`, since `exp y ≥ y^2 / 2` for `y = s₀^{0.78}` and `y^2 = s₀ · s₀^{0.56}`.
* `SandpileBall.eventually_mul_pow_le_protectP₀`: for every `d` and `C`, `C D^d ≤ P₀` for large
  `s₀`, where `P₀ = exp ((d + 2) s₀^{0.78})`. Indeed `D ≤ 2 exp y`, so `D^d ≤ 2^d exp (d y)`,
  and `C 2^d ≤ exp (2 y)` for large `s₀`.
* `SandpileBall.rpow_le_log_protectBaseScale_rpow`: `(log D)^{1.8} ≥ s₀^{1.404}`, since
  `log D ≥ s₀^{0.78}` and `0.78 · 1.8 = 1.404`.
* `SandpileBall.natCast_pow_eq_exp_mul_log`: `a^n = exp (n log a)` for a positive integer `a`.
-/

namespace SandpileBall

open Filter Topology

/-- The scale `D = ⌈exp (s₀^{0.78})⌉` of the base case of (protect). -/
noncomputable def protectBaseScale (s₀ : ℕ) : ℕ := ⌈Real.exp ((s₀ : ℝ) ^ (0.78 : ℝ))⌉₊

/-- `D ≥ exp (s₀^{0.78})`. -/
theorem exp_rpow_le_protectBaseScale (s₀ : ℕ) :
    Real.exp ((s₀ : ℝ) ^ (0.78 : ℝ)) ≤ protectBaseScale s₀ :=
  Nat.le_ceil _

/-- The square of `s^{0.78}` is `s · s^{0.56}`, for `s > 0`. -/
private theorem rpow_078_sq {s : ℝ} (hs : 0 < s) :
    (s ^ (0.78 : ℝ)) ^ 2 = s * s ^ (0.56 : ℝ) := by
  have h : (0.78 : ℝ) * ((2 : ℕ) : ℝ) = 1 + 0.56 := by norm_num
  rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, h, Real.rpow_add hs, Real.rpow_one]

/-- `D` grows faster than any linear function of `s₀`. -/
theorem eventually_mul_le_protectBaseScale (N : ℕ) :
    ∀ᶠ s₀ : ℕ in atTop, 4 * (N * (s₀ + 1)) ≤ protectBaseScale s₀ := by
  have h56 : ∀ᶠ s : ℕ in atTop, 16 * ((N : ℝ) + 1) ≤ (s : ℝ) ^ (0.56 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually
      ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop (16 * ((N : ℝ) + 1)))
  filter_upwards [h56, eventually_ge_atTop 1] with s hs hs1
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hspos : (0 : ℝ) < s := by linarith
  have hy : 0 ≤ (s : ℝ) ^ (0.78 : ℝ) := Real.rpow_nonneg hspos.le _
  have hq := Real.quadratic_le_exp_of_nonneg hy
  rw [rpow_078_sq hspos] at hq
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hlin : 4 * ((N : ℝ) * (s + 1)) ≤ 16 * ((N : ℝ) + 1) * s / 2 := by
    nlinarith [mul_nonneg hN (sub_nonneg.2 hs1')]
  have hsq : 16 * ((N : ℝ) + 1) * s ≤ s * (s : ℝ) ^ (0.56 : ℝ) := by
    rw [mul_comm (s : ℝ) _]
    exact mul_le_mul_of_nonneg_right hs hspos.le
  have hcore : 4 * ((N : ℝ) * (s + 1)) ≤ Real.exp ((s : ℝ) ^ (0.78 : ℝ)) :=
    calc 4 * ((N : ℝ) * (s + 1)) ≤ 16 * ((N : ℝ) + 1) * s / 2 := hlin
      _ ≤ s * (s : ℝ) ^ (0.56 : ℝ) / 2 := by linarith
      _ ≤ Real.exp ((s : ℝ) ^ (0.78 : ℝ)) := by linarith
  have hD := exp_rpow_le_protectBaseScale s
  have hcast : ((4 * (N * (s + 1)) : ℕ) : ℝ) ≤ (protectBaseScale s : ℝ) := by
    push_cast
    exact hcore.trans hD
  exact_mod_cast hcast

/-- `D ≤ 2 exp (s₀^{0.78})`. -/
private theorem protectBaseScale_le_two_mul_exp (s₀ : ℕ) :
    (protectBaseScale s₀ : ℝ) ≤ 2 * Real.exp ((s₀ : ℝ) ^ (0.78 : ℝ)) := by
  have h1 : (1 : ℝ) ≤ Real.exp ((s₀ : ℝ) ^ (0.78 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h2 := Nat.ceil_lt_add_one (Real.exp_pos ((s₀ : ℝ) ^ (0.78 : ℝ))).le
  unfold protectBaseScale
  linarith

/-- `C D^d ≤ P₀ = exp ((d + 2) s₀^{0.78})` for large `s₀`. -/
theorem eventually_mul_pow_le_protectP₀ (d : ℕ) (C : ℝ) :
    ∀ᶠ s₀ : ℕ in atTop, C * (protectBaseScale s₀ : ℝ) ^ d ≤ protectP₀ d s₀ := by
  have hev : ∀ᶠ s : ℕ in atTop,
      max C 0 * 2 ^ d ≤ Real.exp (2 * (s : ℝ) ^ (0.78 : ℝ)) :=
    tendsto_natCast_atTop_atTop.eventually
      ((Real.tendsto_exp_atTop.comp
        ((tendsto_rpow_atTop (by norm_num)).const_mul_atTop two_pos)).eventually_ge_atTop _)
  filter_upwards [hev] with s hs
  set y : ℝ := (s : ℝ) ^ (0.78 : ℝ) with hy
  have hD0 : (0 : ℝ) ≤ protectBaseScale s := Nat.cast_nonneg _
  have hDd : (protectBaseScale s : ℝ) ^ d ≤ 2 ^ d * Real.exp (d * y) := by
    calc (protectBaseScale s : ℝ) ^ d ≤ (2 * Real.exp y) ^ d :=
          pow_le_pow_left₀ hD0 (protectBaseScale_le_two_mul_exp s) d
      _ = 2 ^ d * Real.exp (d * y) := by rw [mul_pow, ← Real.exp_nat_mul]
  have hC : C * (protectBaseScale s : ℝ) ^ d ≤ max C 0 * (protectBaseScale s : ℝ) ^ d :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hD0 d)
  have hexp : (0 : ℝ) ≤ Real.exp (d * y) := (Real.exp_pos _).le
  calc C * (protectBaseScale s : ℝ) ^ d ≤ max C 0 * (protectBaseScale s : ℝ) ^ d := hC
    _ ≤ max C 0 * (2 ^ d * Real.exp (d * y)) :=
        mul_le_mul_of_nonneg_left hDd (le_max_right _ _)
    _ = (max C 0 * 2 ^ d) * Real.exp (d * y) := by ring
    _ ≤ Real.exp (2 * y) * Real.exp (d * y) := mul_le_mul_of_nonneg_right hs hexp
    _ = protectP₀ d s := by
        rw [← Real.exp_add, protectP₀]
        congr 1
        ring

/-- `(log D)^{1.8} ≥ s₀^{1.404}`. -/
theorem rpow_le_log_protectBaseScale_rpow (s₀ : ℕ) :
    (s₀ : ℝ) ^ (1.404 : ℝ) ≤ Real.log (protectBaseScale s₀) ^ (1.8 : ℝ) := by
  have hlog : (s₀ : ℝ) ^ (0.78 : ℝ) ≤ Real.log (protectBaseScale s₀) := by
    have h := Real.log_le_log (Real.exp_pos _) (exp_rpow_le_protectBaseScale s₀)
    rwa [Real.log_exp] at h
  have h1 : (s₀ : ℝ) ^ (1.404 : ℝ) = ((s₀ : ℝ) ^ (0.78 : ℝ)) ^ (1.8 : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlog (by norm_num)

/-- A power `a^n` of a positive integer is `exp (n log a)`. -/
theorem natCast_pow_eq_exp_mul_log {a : ℕ} (ha : 0 < a) (n : ℕ) :
    ((a ^ n : ℕ) : ℝ) = Real.exp (n * Real.log a) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast ha), Nat.cast_pow]

end SandpileBall
