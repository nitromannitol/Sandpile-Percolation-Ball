import SandpilePercolationBall.LocalDensity.ProtectDef
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Elementary estimates for the induction step of (protect)

In the induction step of the protection estimate the size doubles from `t` to `2 t`. This file
collects elementary inequalities in the real variable `t` used there.

## Main statements

* `SandpileBall.eventually_natCast_mul_rpow_le`: `b t^p ≤ c t^q` for large `t` when `c > 0` and
  `p < q`; `SandpileBall.eventually_natCast_le_mul_rpow` is the case `p = 0`.
* `SandpileBall.pow_le_exp_natCast_mul`: `x^n ≤ e^{n a}` when `0 ≤ x ≤ e^a`.
* `SandpileBall.natCast_mul_succ_pow_le_exp`: `(A t + 1)^{A t} ≤ exp (5 (A + 1)^{1.2} t^{1.2})`
  for `t ≥ 1`, since `log x ≤ 5 x^{0.2}`.
* `SandpileBall.four_mul_add_one_pow_le_exp`: `(4 D + 1)^d ≤ e^{d (5 + a)}` when `1 ≤ D ≤ e^a`.
* `SandpileBall.exp_two_mul_le_two_pow`: `e^{2P} ≤ 2^K` when `0 ≤ P` and `4 P ≤ K`.
* `SandpileBall.two_mul_add_mul_le_exp`: a sum `2 q + 2 N₁ N₂ k p r` of terms bounded by
  exponentials is at most `e^{-S/40}`.
* `SandpileBall.rpow_nine_tenths_two_mul_bounds`: `1.8 t^{0.9} ≤ (2 t)^{0.9} ≤ 1.9 t^{0.9}`.
* `SandpileBall.rpow_thirteen_tenths_two_mul_bounds`: `2 t^{1.3} ≤ (2 t)^{1.3} ≤ 4 t^{1.3}`.
* `SandpileBall.two_mul_rpow_le_protectP₀`: `2 t^{1.56} ≤ P₀ = exp ((d + 2) t^{0.78})`.
-/

namespace SandpileBall

open Filter Real

/-! ### Comparison of powers -/

/-- For `c > 0` and `p < q`, `b t^p ≤ c t^q` for all large `t`. -/
theorem eventually_natCast_mul_rpow_le (b : ℝ) {c p q : ℝ} (hc : 0 < c) (hpq : p < q) :
    ∀ᶠ t : ℕ in atTop, b * (t : ℝ) ^ p ≤ c * (t : ℝ) ^ q := by
  have h : ∀ᶠ y : ℝ in atTop, b * y ^ p ≤ c * y ^ q := by
    filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hpq)).eventually_ge_atTop (|b| / c),
      eventually_gt_atTop 0] with y hy hy0
    have h1 : y ^ q = y ^ (q - p) * y ^ p := by rw [← Real.rpow_add hy0, sub_add_cancel]
    have h2 : 0 ≤ y ^ p := Real.rpow_nonneg hy0.le _
    have h3 : |b| ≤ c * y ^ (q - p) := (div_le_iff₀' hc).1 hy
    rw [h1]
    calc b * y ^ p ≤ |b| * y ^ p := mul_le_mul_of_nonneg_right (le_abs_self b) h2
      _ ≤ c * y ^ (q - p) * y ^ p := mul_le_mul_of_nonneg_right h3 h2
      _ = c * (y ^ (q - p) * y ^ p) := by ring
  exact tendsto_natCast_atTop_atTop.eventually h

/-- For `c > 0` and `q > 0`, `b ≤ c t^q` for all large `t`. -/
theorem eventually_natCast_le_mul_rpow (b : ℝ) {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    ∀ᶠ t : ℕ in atTop, b ≤ c * (t : ℝ) ^ q := by
  filter_upwards [eventually_natCast_mul_rpow_le b hc hq] with t ht
  rwa [Real.rpow_zero, mul_one] at ht

/-! ### Powers bounded by exponentials -/

/-- If `0 ≤ x ≤ e^a`, then `x^n ≤ e^{n a}`. -/
theorem pow_le_exp_natCast_mul {x a : ℝ} (n : ℕ) (h0 : 0 ≤ x) (h : x ≤ exp a) :
    x ^ n ≤ exp (n * a) := by
  rw [Real.exp_nat_mul]
  exact pow_le_pow_left₀ h0 h n

/-- `(n + 1)^n ≤ exp (5 (n + 1)^{1.2})`, since `log x ≤ 5 x^{0.2}`. -/
theorem natCast_succ_pow_le_exp (n : ℕ) :
    (((n + 1) ^ n : ℕ) : ℝ) ≤ exp (5 * ((n : ℝ) + 1) ^ (1.2 : ℝ)) := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog : Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ (0.2 : ℝ) / 0.2 :=
    Real.log_le_rpow_div hx0.le (by norm_num)
  have h12 : ((n : ℝ) + 1) ^ (1.2 : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (0.2 : ℝ) := by
    rw [show (1.2 : ℝ) = 1 + 0.2 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h1 : (((n + 1) ^ n : ℕ) : ℝ) = exp (n * Real.log ((n : ℝ) + 1)) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
    push_cast
    ring
  rw [h1, h12]
  refine exp_le_exp.2 ?_
  calc (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hx)
    _ ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (0.2 : ℝ) / 0.2) :=
        mul_le_mul_of_nonneg_left hlog hx0.le
    _ = 5 * (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (0.2 : ℝ)) := by ring

/-- `(A t + 1)^{A t} ≤ exp (5 (A + 1)^{1.2} t^{1.2})` for `t ≥ 1`. -/
theorem natCast_mul_succ_pow_le_exp (A : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (((A * t + 1) ^ (A * t) : ℕ) : ℝ) ≤
      exp (5 * ((A : ℝ) + 1) ^ (1.2 : ℝ) * (t : ℝ) ^ (1.2 : ℝ)) := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hx : ((A * t : ℕ) : ℝ) + 1 ≤ ((A : ℝ) + 1) * t := by push_cast; linarith
  have hr : (((A * t : ℕ) : ℝ) + 1) ^ (1.2 : ℝ) ≤
      ((A : ℝ) + 1) ^ (1.2 : ℝ) * (t : ℝ) ^ (1.2 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  refine (natCast_succ_pow_le_exp (A * t)).trans (exp_le_exp.2 ?_)
  linarith

/-- `(4 D + 1)^d ≤ e^{d (5 + a)}` when `1 ≤ D ≤ e^a`. -/
theorem four_mul_add_one_pow_le_exp (d : ℕ) {D : ℕ} {a : ℝ} (hD1 : (1 : ℝ) ≤ D)
    (hD : (D : ℝ) ≤ exp a) : (((4 * D + 1) ^ d : ℕ) : ℝ) ≤ exp (d * (5 + a)) := by
  have h5 : (5 : ℝ) ≤ exp 5 := by linarith [add_one_le_exp 5]
  have h : ((4 * D + 1 : ℕ) : ℝ) ≤ exp (5 + a) := by
    rw [exp_add]
    push_cast
    calc 4 * (D : ℝ) + 1 ≤ 5 * D := by linarith
      _ ≤ exp 5 * exp a := mul_le_mul h5 hD (by positivity) (exp_pos _).le
  rw [Nat.cast_pow]
  exact pow_le_exp_natCast_mul d (Nat.cast_nonneg _) h

/-- If `0 ≤ P` and `4 P ≤ K`, then `e^{2P} ≤ 2^K`, since `log 2 ≥ 1 / 2`. -/
theorem exp_two_mul_le_two_pow {P : ℝ} {K : ℕ} (hP : 0 ≤ P) (hK : 4 * P ≤ K) :
    exp (2 * P) ≤ 2 ^ K := by
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    linarith
  have he : (2 : ℝ) ^ K = exp (K * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log two_pos]
  rw [he]
  refine exp_le_exp.2 ?_
  have h1 := mul_le_mul_of_nonneg_right hK (Real.log_nonneg one_le_two)
  have h2 := mul_le_mul_of_nonneg_left hlog2 (by linarith : (0 : ℝ) ≤ 4 * P)
  linarith

/-- Combination of exponential bounds: if `N₁ ≤ e^{a₁}`, `N₂ ≤ e^{a₂}`, `k ≤ e^{a₃}`, `p ≤ 8`,
`r ≤ 2 e^{a₄} e^{-S/10}`, `4 q ≤ e^{-S/40}` and `64 + a₁ + a₂ + a₃ + a₄ ≤ 3 S / 40`, then
`2 q + 2 N₁ N₂ k p r ≤ e^{-S/40}`. -/
theorem two_mul_add_mul_le_exp {N₁ N₂ k p q r a₁ a₂ a₃ a₄ S : ℝ}
    (hN₁ : N₁ ≤ exp a₁) (hN₂ : N₂ ≤ exp a₂) (hk : k ≤ exp a₃) (hp : p ≤ 8)
    (hr : r ≤ 2 * exp a₄ * exp (-(S / 10))) (h₂ : 0 ≤ N₂) (h₃ : 0 ≤ k)
    (h₄ : 0 ≤ p) (h₅ : 0 ≤ r) (hq : 4 * q ≤ exp (-(1 / 40 * S)))
    (ha : 64 + a₁ + a₂ + a₃ + a₄ ≤ 3 / 40 * S) :
    2 * q + 2 * N₁ * N₂ * k * (p * r) ≤ exp (-(1 / 40 * S)) := by
  have h1 : 2 * N₁ * N₂ * k * (p * r) ≤
      2 * exp a₁ * exp a₂ * exp a₃ * (8 * (2 * exp a₄ * exp (-(S / 10)))) := by
    gcongr
  have h2 : 2 * exp a₁ * exp a₂ * exp a₃ * (8 * (2 * exp a₄ * exp (-(S / 10)))) =
      32 * exp (a₁ + a₂ + a₃ + a₄ + -(S / 10)) := by
    simp only [Real.exp_add]
    ring
  have h3 : 64 * exp (a₁ + a₂ + a₃ + a₄ + -(S / 10)) ≤ exp (-(1 / 40 * S)) := by
    calc 64 * exp (a₁ + a₂ + a₃ + a₄ + -(S / 10))
        ≤ exp 64 * exp (a₁ + a₂ + a₃ + a₄ + -(S / 10)) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (64 : ℝ)]) (exp_pos _).le
      _ = exp (64 + (a₁ + a₂ + a₃ + a₄ + -(S / 10))) := (Real.exp_add _ _).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  linarith

/-! ### Doubling the size -/

/-- `1.8 t^{0.9} ≤ (2 t)^{0.9} ≤ 1.9 t^{0.9}`. -/
theorem rpow_nine_tenths_two_mul_bounds (t : ℕ) :
    1.8 * (t : ℝ) ^ (0.9 : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) ∧
      ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) ≤ 1.9 * (t : ℝ) ^ (0.9 : ℝ) := by
  obtain ⟨h1, h2⟩ := two_rpow_nine_tenths_bounds
  have h0 : (0 : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, two_mul_rpow_nine_tenths (Nat.cast_nonneg t)]
  exact ⟨mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right h2 h0⟩

/-- `2 t^{1.3} ≤ (2 t)^{1.3} ≤ 4 t^{1.3}`. -/
theorem rpow_thirteen_tenths_two_mul_bounds (t : ℕ) :
    2 * (t : ℝ) ^ (1.3 : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) ∧
      ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) ≤ 4 * (t : ℝ) ^ (1.3 : ℝ) := by
  have h0 : (0 : ℝ) ≤ (t : ℝ) ^ (1.3 : ℝ) := by positivity
  have h1 : (2 : ℝ) ≤ 2 ^ (1.3 : ℝ) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ (1.3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (1.3 : ℝ) ≤ 4 := by
    calc (2 : ℝ) ^ (1.3 : ℝ) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 4 := by rw [Real.rpow_two]; norm_num
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (Nat.cast_nonneg t)]
  exact ⟨mul_le_mul_of_nonneg_right h1 h0, mul_le_mul_of_nonneg_right h2 h0⟩

/-- `(t^{0.9})^2 = t^{1.8}`. -/
theorem rpow_nine_tenths_sq (t : ℕ) : ((t : ℝ) ^ (0.9 : ℝ)) ^ 2 = (t : ℝ) ^ (1.8 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
  norm_num

/-! ### The constant `P₀` -/

/-- `1 ≤ P₀`. -/
theorem one_le_protectP₀ (d t : ℕ) : 1 ≤ protectP₀ d t := one_le_exp (by positivity)

/-- `2 t^{1.56} ≤ P₀ = exp ((d + 2) t^{0.78})`, since `e^y ≥ y^2 / 2`. -/
theorem two_mul_rpow_le_protectP₀ (d t : ℕ) : 2 * (t : ℝ) ^ (1.56 : ℝ) ≤ protectP₀ d t := by
  have h0 : (0 : ℝ) ≤ (t : ℝ) ^ (0.78 : ℝ) := by positivity
  have hsq : ((t : ℝ) ^ (0.78 : ℝ)) ^ 2 = (t : ℝ) ^ (1.56 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg t)]
    norm_num
  have h1 := sq_div_two_le_exp (y := 2 * (t : ℝ) ^ (0.78 : ℝ)) (by positivity)
  have h2 : 2 * (t : ℝ) ^ (0.78 : ℝ) ≤ ((d : ℝ) + 2) * (t : ℝ) ^ (0.78 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) d]) h0
  rw [protectP₀]
  calc 2 * (t : ℝ) ^ (1.56 : ℝ) = (2 * (t : ℝ) ^ (0.78 : ℝ)) ^ 2 / 2 := by
        rw [mul_pow, hsq]
        ring
    _ ≤ exp (2 * (t : ℝ) ^ (0.78 : ℝ)) := h1
    _ ≤ exp (((d : ℝ) + 2) * (t : ℝ) ^ (0.78 : ℝ)) := exp_le_exp.2 h2

end SandpileBall
