import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Gaps of the recursive patterns

The recursive patterns place, at size `s`, two copies of the pattern of size `s / 2` with left
endpoints `b₀ ⌈exp (s ^ 0.9)⌉` apart. This file collects the elementary inequalities about the
gap factor `patternGap s = ⌈exp (s ^ 0.9)⌉` used for the geometry of the patterns.

## Main statements

* `SandpileBall.two_rpow_nine_tenths_bounds`: `1.8 ≤ 2 ^ 0.9 ≤ 1.9`.
* `SandpileBall.two_mul_patternGap_le`: `2 ⌈e^{s^{0.9}}⌉ ≤ ⌈e^{(2s)^{0.9}}⌉` for `s ≥ 2`.
* `SandpileBall.le_two_mul_patternGap`, `SandpileBall.le_patternGap_two_mul`: `s` is at most
  `2 ⌈e^{s^{0.9}}⌉` and at most `⌈e^{(2s)^{0.9}}⌉`.
* `SandpileBall.IsLargeBase`: the size condition `24 b₀ ≤ s₀`,
  `16 + 3 log (16 b₀) ≤ s₀ ^ 0.9` on the initial size, which holds for all large `s₀`
  (`SandpileBall.eventually_isLargeBase`).
-/

namespace SandpileBall

open Real Filter

/-! ### Numerical facts -/

/-- `1.8 ≤ 2 ^ 0.9 ≤ 1.9`, by comparing tenth powers with `2 ^ 9 = 512`. -/
theorem two_rpow_nine_tenths_bounds : (1.8 : ℝ) ≤ 2 ^ (0.9 : ℝ) ∧ (2 : ℝ) ^ (0.9 : ℝ) ≤ 1.9 := by
  have key : ((2 : ℝ) ^ (0.9 : ℝ)) ^ (10 : ℕ) = 512 := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h0 : (0 : ℝ) ≤ 2 ^ (0.9 : ℝ) := by positivity
  constructor
  · rw [← pow_le_pow_iff_left₀ (by norm_num) h0 (by norm_num : (10 : ℕ) ≠ 0), key]
    norm_num
  · rw [← pow_le_pow_iff_left₀ h0 (by norm_num) (by norm_num : (10 : ℕ) ≠ 0), key]
    norm_num

/-- `(2 s) ^ 0.9 = 2 ^ 0.9 s ^ 0.9`. -/
theorem two_mul_rpow_nine_tenths {s : ℝ} (hs : 0 ≤ s) :
    (2 * s) ^ (0.9 : ℝ) = 2 ^ (0.9 : ℝ) * s ^ (0.9 : ℝ) :=
  Real.mul_rpow (by norm_num) hs

/-- For `x ≥ 1.8`, `2 e^x + 2 ≤ e^{1.8 x}`. -/
theorem two_mul_exp_add_two_le {x : ℝ} (hx : 1.8 ≤ x) : 2 * exp x + 2 ≤ exp (1.8 * x) := by
  have h1 : exp (1.8 * x) = exp x * exp (0.8 * x) := by rw [← exp_add]; ring_nf
  have hq := quadratic_le_exp_of_nonneg (x := 0.8 * x) (by linarith)
  have hsq : (1.44 : ℝ) ^ 2 ≤ (0.8 * x) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h2 : 3.4 ≤ exp (0.8 * x) := by linarith
  have h3 : 2.8 ≤ exp x := by linarith [add_one_le_exp x]
  rw [h1]
  calc 2 * exp x + 2 ≤ exp x * 3.4 := by linarith
    _ ≤ exp x * exp (0.8 * x) := mul_le_mul_of_nonneg_left h2 (exp_pos x).le

/-- For `s ≥ 1` and `a ≥ 1/2`, `s ≤ (s ^ a) ^ 2`. -/
theorem le_rpow_sq {s a : ℝ} (hs : 1 ≤ s) (ha : 1 / 2 ≤ a) : s ≤ (s ^ a) ^ 2 := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
    _ ≤ s ^ (a * (2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hs (by push_cast; linarith)

/-- For `y ≥ 0`, `y ^ 2 / 2 ≤ e^y`. -/
theorem sq_div_two_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 2 / 2 ≤ exp y := by
  have := quadratic_le_exp_of_nonneg hy
  linarith

/-- For `s ≥ 1`, `s ^ 0.9 ≤ s`. -/
theorem rpow_nine_tenths_le_self {s : ℝ} (hs : 1 ≤ s) : s ^ (0.9 : ℝ) ≤ s := by
  calc s ^ (0.9 : ℝ) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    _ = s := Real.rpow_one s

/-! ### The gap factor -/

/-- The gap factor `⌈exp (s ^ 0.9)⌉` of the patterns: at size `s` the two halves have left
endpoints `b₀ ⌈exp (s ^ 0.9)⌉` apart. -/
noncomputable def patternGap (s : ℕ) : ℕ := ⌈exp ((s : ℝ) ^ (0.9 : ℝ))⌉₊

theorem exp_le_patternGap (s : ℕ) : exp ((s : ℝ) ^ (0.9 : ℝ)) ≤ patternGap s :=
  Nat.le_ceil _

theorem patternGap_lt (s : ℕ) : (patternGap s : ℝ) < exp ((s : ℝ) ^ (0.9 : ℝ)) + 1 :=
  Nat.ceil_lt_add_one (exp_pos _).le

theorem one_le_patternGap (s : ℕ) : 1 ≤ patternGap s := by
  have h1 : (1 : ℝ) ≤ patternGap s :=
    (one_le_exp (by positivity)).trans (exp_le_patternGap s)
  exact_mod_cast h1

/-- Doubling the size more than doubles the gap: `2 ⌈e^{s^{0.9}}⌉ ≤ ⌈e^{(2s)^{0.9}}⌉` for
`s ≥ 2`. -/
theorem two_mul_patternGap_le {s : ℕ} (hs : 2 ≤ s) : 2 * patternGap s ≤ patternGap (2 * s) := by
  have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨h18, -⟩ := two_rpow_nine_tenths_bounds
  have hx : (1.8 : ℝ) ≤ (s : ℝ) ^ (0.9 : ℝ) :=
    h18.trans (Real.rpow_le_rpow (by norm_num) hs' (by norm_num))
  have hy : 1.8 * (s : ℝ) ^ (0.9 : ℝ) ≤ ((2 * s : ℕ) : ℝ) ^ (0.9 : ℝ) := by
    push_cast
    rw [two_mul_rpow_nine_tenths (by positivity)]
    exact mul_le_mul_of_nonneg_right h18 (by positivity)
  have h : (2 * patternGap s : ℝ) < patternGap (2 * s) := by
    calc (2 * patternGap s : ℝ) < 2 * (exp ((s : ℝ) ^ (0.9 : ℝ)) + 1) := by
          linarith [patternGap_lt s]
      _ ≤ exp (1.8 * (s : ℝ) ^ (0.9 : ℝ)) := by linarith [two_mul_exp_add_two_le hx]
      _ ≤ exp (((2 * s : ℕ) : ℝ) ^ (0.9 : ℝ)) := exp_le_exp.2 hy
      _ ≤ patternGap (2 * s) := exp_le_patternGap _
  exact_mod_cast h.le

/-- `s ≤ 2 ⌈e^{s^{0.9}}⌉`. -/
theorem le_two_mul_patternGap (s : ℕ) : s ≤ 2 * patternGap s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 := le_rpow_sq hs' (a := 0.9) (by norm_num)
  have h2 := sq_div_two_le_exp (y := (s : ℝ) ^ (0.9 : ℝ)) (by positivity)
  have h : (s : ℝ) ≤ 2 * patternGap s := by linarith [exp_le_patternGap s]
  exact_mod_cast h

/-- `s ≤ ⌈e^{(2s)^{0.9}}⌉`. -/
theorem le_patternGap_two_mul (s : ℕ) : s ≤ patternGap (2 * s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact Nat.zero_le _
  have hs' : (1 : ℝ) ≤ ((2 * s : ℕ) : ℝ) := by push_cast; exact_mod_cast (by omega : 1 ≤ 2 * s)
  have h1 := le_rpow_sq hs' (a := 0.9) (by norm_num)
  have h2 := sq_div_two_le_exp (y := ((2 * s : ℕ) : ℝ) ^ (0.9 : ℝ)) (by positivity)
  have h3 := exp_le_patternGap (2 * s)
  have h : (s : ℝ) ≤ patternGap (2 * s) := by push_cast at h1 h2 h3 ⊢; linarith
  exact_mod_cast h

/-! ### Large initial sizes -/

/-- The initial size `s₀` is large compared with the spacing `b₀`: `24 b₀ ≤ s₀` and
`16 + 3 log (16 b₀) ≤ s₀ ^ 0.9`. -/
def IsLargeBase (s₀ b₀ : ℕ) : Prop :=
  24 * b₀ ≤ s₀ ∧ 16 + 3 * Real.log (16 * b₀) ≤ (s₀ : ℝ) ^ (0.9 : ℝ)

/-- Every sufficiently large initial size is large compared with a given spacing. -/
theorem eventually_isLargeBase (b₀ : ℕ) : ∀ᶠ s₀ : ℕ in atTop, IsLargeBase s₀ b₀ := by
  have h : Tendsto (fun s₀ : ℕ => (s₀ : ℝ) ^ (0.9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact (eventually_ge_atTop (24 * b₀)).and (h.eventually_ge_atTop _)

/-- Under `16 + 3 log (16 b) ≤ x` with `b ≥ 1`, the factor `16 b` is at most `e^{c x}` for every
`c ≥ 1/3`. -/
theorem sixteen_mul_le_exp {b x c : ℝ} (hb : 1 ≤ b) (hx : 16 + 3 * Real.log (16 * b) ≤ x)
    (hc : 1 / 3 ≤ c) : 16 * b ≤ exp (c * x) := by
  have hlog : 0 ≤ Real.log (16 * b) := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ x := by linarith
  calc 16 * b = exp (Real.log (16 * b)) := (exp_log (by linarith)).symm
    _ ≤ exp (c * x) := by
        refine exp_le_exp.2 ?_
        have : x / 3 ≤ c * x := by
          have := mul_le_mul_of_nonneg_right hc hx0
          linarith
        linarith

/-- For `t ≥ 5`, `16 ≤ e^t`. -/
theorem sixteen_le_exp {t : ℝ} (ht : 5 ≤ t) : 16 ≤ exp t := by
  have hq := quadratic_le_exp_of_nonneg (x := t) (by linarith)
  have hsq : (5 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht 2
  linarith

end SandpileBall
