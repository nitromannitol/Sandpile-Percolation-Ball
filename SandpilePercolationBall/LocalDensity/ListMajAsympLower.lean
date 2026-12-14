import SandpilePercolationBall.LocalDensity.ListMajAsymp

/-!
# Asymptotics for the levels of the majorants of the lists

The inequalities of `ListMajNumeric` involving the radius `R = exp L` and the lower and upper
levels of the poles, as statements about large `L = log R` and `D` with `LogScale L D`.
-/

open Filter Topology

namespace SandpileBall

/-- The gap `G d D² ≤ c_* R / 2` for large `L`. -/
theorem eventually_slope_gap {G cstar : ℝ} (d : ℕ) (hc : 0 < cstar) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (R : ℝ), LogScale L D → Real.exp L = R →
      G * (d * (D : ℝ) ^ 2) ≤ cstar / 2 * R := by
  set c : ℝ := |G| * d with hc0
  filter_upwards [eventually_mul_rpow_add_le (3 : ℝ) (c + 2 - Real.log (cstar / 2))
    (a := 0.612) (b := 1) (κ := 1) (by norm_num) (by norm_num) one_pos] with L hL D R s hR
  rw [Real.rpow_one] at hL
  have hD2 : (D : ℝ) ^ 2 = Real.exp (2 * Real.log D) := by
    have := s.pow_eq 2
    push_cast at this
    exact this
  have h1 : G * (d * (D : ℝ) ^ 2) ≤ c * (D : ℝ) ^ 2 := by
    have e1 : |(d : ℝ)| = d := abs_of_nonneg (Nat.cast_nonneg d)
    have e2 : |(D : ℝ) ^ 2| = (D : ℝ) ^ 2 := abs_of_nonneg (by positivity)
    calc G * (d * (D : ℝ) ^ 2) ≤ |G * (d * (D : ℝ) ^ 2)| := le_abs_self _
      _ = c * (D : ℝ) ^ 2 := by rw [abs_mul, abs_mul, e1, e2, hc0]; ring
  have hcexp : c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have h2 : c * (D : ℝ) ^ 2 ≤ Real.exp (c + 2 * Real.log D) := by
    rw [Real.exp_add, hD2]
    exact mul_le_mul_of_nonneg_right hcexp (by positivity)
  have h3 : cstar / 2 * R = Real.exp (Real.log (cstar / 2) + L) := by
    rw [Real.exp_add, Real.exp_log (by positivity), hR]
  rw [h3]
  exact h1.trans (h2.trans (Real.exp_le_exp.2 (by linarith [s.hi])))

/-- The floor `R^{-2} M` is below the lower level, for large `L`. -/
theorem eventually_floor_lt (P M : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (R S : ℝ), LogScale L D → Real.exp L = R →
      S ≤ L ^ (0.884 : ℝ) →
        (R ^ 2)⁻¹ * M < Real.exp (-P - S) / (2 * (D : ℝ)) ^ (2 * d + 1) := by
  filter_upwards [eventually_mul_rpow_add_le (((2 * d + 1 : ℕ) : ℝ) * 1.5 + 1)
    (P + 2 * ((2 * d + 1 : ℕ) : ℝ) + M) (a := 0.884) (b := 1) (κ := 1) (by norm_num)
    (by norm_num) one_pos] with L hL D R S s hR hS
  rw [Real.rpow_one] at hL
  have h2 : R ^ 2 = Real.exp (2 * L) := by
    rw [← hR]
    have := Real.exp_nat_mul L 2
    push_cast at this
    exact this.symm
  have hlow := s.lower_le (P := P) (2 * d + 1) hS
  have hL1 := s.one_le
  rw [s.exp_eq, h2, ← Real.exp_neg]
  calc Real.exp (-(2 * L)) * M < Real.exp (-(2 * L)) * Real.exp M :=
        mul_lt_mul_of_pos_left (by linarith [Real.add_one_le_exp M]) (Real.exp_pos _)
    _ = Real.exp (-(2 * L) + M) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- `-log` of the lower level is at most `L^{0.9}`, for large `L`. -/
theorem eventually_log_lower (P : ℝ) (d : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (S : ℝ), LogScale L D → S ≤ L ^ (0.884 : ℝ) →
      -Real.log (Real.exp (-P - S) / (2 * (D : ℝ)) ^ (2 * d + 1)) ≤ L ^ (0.9 : ℝ) := by
  filter_upwards [eventually_mul_rpow_add_le (((2 * d + 1 : ℕ) : ℝ) * 1.5 + 1)
    (P + 2 * ((2 * d + 1 : ℕ) : ℝ)) (a := 0.884) (b := 0.9) (κ := 1) (by norm_num)
    (by norm_num) one_pos] with L hL D S s hS
  have hlow := s.lower_le (P := P) (2 * d + 1) hS
  rw [s.exp_eq, Real.log_exp, neg_neg]
  linarith

/-- The lower level times `c_* R / 2` dominates `D^{100 d}`, for large `L`. -/
theorem eventually_band_lower (P : ℝ) {cstar : ℝ} (d : ℕ) (hc : 0 < cstar) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (R S : ℝ), LogScale L D → Real.exp L = R →
      S ≤ L ^ (0.884 : ℝ) →
        (D : ℝ) ^ (100 * d) ≤
          cstar / 2 * R * (Real.exp (-P - S) / (2 * (D : ℝ)) ^ (2 * d + 1)) := by
  filter_upwards [eventually_mul_rpow_add_le (((2 * d + 1 : ℕ) : ℝ) * 1.5 + 1 + 150 * d)
    (P + 2 * ((2 * d + 1 : ℕ) : ℝ) + 100 * d - Real.log (cstar / 2)) (a := 0.884) (b := 1)
    (κ := 1) (by norm_num) (by norm_num) one_pos] with L hL D R S s hR hS
  rw [Real.rpow_one] at hL
  have hlow := s.lower_le (P := P) (2 * d + 1) hS
  have hx := mul_le_mul_of_nonneg_left s.hi_w (by positivity : (0 : ℝ) ≤ 100 * d)
  have h1 : cstar / 2 * R * (Real.exp (-P - S) / (2 * (D : ℝ)) ^ (2 * d + 1)) =
      Real.exp (Real.log (cstar / 2) + L +
        -(P + S + ((2 * d + 1 : ℕ) : ℝ) * (Real.log 2 + Real.log D))) := by
    rw [s.exp_eq, Real.exp_add, Real.exp_add, Real.exp_log (by positivity), hR]
  rw [h1, s.pow_eq]
  apply Real.exp_le_exp.2
  push_cast at hlow hL ⊢
  linarith

/-- `log` of the upper level is at most `L^{0.9}`, for large `L`. -/
theorem eventually_log_upper {A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ N : ℝ, 0 ≤ N → N ≤ 2 * L →
      Real.log ((1 + N * A) * M) ≤ L ^ (0.9 : ℝ) := by
  set c : ℝ := M + 2 * A * M + 1 with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [eventually_mul_rpow_add_le (10 : ℝ) c (a := 0.1) (b := 0.9) (κ := 1)
    (by norm_num) (by norm_num) one_pos, eventually_ge_atTop 1] with L hL hL1 N hN0 hN
  have hy0 : 0 ≤ (1 + N * A) * M := by positivity
  rcases hy0.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.rpow_nonneg (by linarith) _
  · have h1 : (1 + N * A) * M ≤ c * L := by
      have h2 := mul_le_mul_of_nonneg_right hN hA
      have h3 := mul_le_mul_of_nonneg_right (show 1 + N * A ≤ 1 + 2 * L * A by linarith) hM
      have h4 : M ≤ M * L := le_mul_of_one_le_right hM hL1
      have h5 : 0 ≤ A * M := mul_nonneg hA hM
      nlinarith
    have h6 := Real.log_le_log h h1
    rw [Real.log_mul hc0.ne' (by linarith)] at h6
    have h7 := Real.log_le_rpow_div (by linarith : 0 ≤ L) (by norm_num : (0 : ℝ) < 0.1)
    have h8 := Real.log_le_sub_one_of_pos hc0
    have h9 : L ^ (0.1 : ℝ) / 0.1 = 10 * L ^ (0.1 : ℝ) := by ring
    linarith

/-- The upper level bound `C R (1 + N A) M ≤ exp ((log D)^{1.9})`, for large `L`. -/
theorem eventually_band_upper {C A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (R N : ℝ), LogScale L D → Real.exp L = R → 0 ≤ N →
      N ≤ 2 * L → C * R * ((1 + N * A) * M) ≤ Real.exp (Real.log D ^ (1.9 : ℝ)) := by
  filter_upwards [eventually_mul_rpow_add_le (1 + 2 * A * M) (C + M) (a := 1) (b := 0.612 * 1.9)
    (κ := 0.75 ^ (1.9 : ℝ)) (by norm_num) (by norm_num) (by positivity)] with L hL D R N s hR hN0 hN
  rw [Real.rpow_one] at hL
  have hL1 := s.one_le
  have hy0 : 0 ≤ (1 + N * A) * M := by positivity
  have hy : (1 + N * A) * M ≤ M + 2 * A * M * L := by
    have h3 := mul_le_mul_of_nonneg_right (show 1 + N * A ≤ 1 + 2 * L * A by
      nlinarith [mul_le_mul_of_nonneg_right hN hA]) hM
    nlinarith
  have hyexp : (1 + N * A) * M ≤ Real.exp (M + 2 * A * M * L) := by
    linarith [Real.add_one_le_exp (M + 2 * A * M * L)]
  have hCexp : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have hR0 : 0 < R := hR ▸ Real.exp_pos L
  have h1 : C * R * ((1 + N * A) * M) ≤ Real.exp C * Real.exp L * Real.exp (M + 2 * A * M * L) := by
    rw [hR]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCexp hR0.le) hyexp hy0 (by positivity)
  rw [← Real.exp_add, ← Real.exp_add] at h1
  refine h1.trans (Real.exp_le_exp.2 ?_)
  linarith [s.lower_pow (a := 1.9) (by norm_num)]

end SandpileBall
