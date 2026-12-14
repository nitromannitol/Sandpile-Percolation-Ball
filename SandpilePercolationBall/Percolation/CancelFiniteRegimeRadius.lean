import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The radius regime of the finite-volume cancellation step

Section 5 of the proof, finite-volume version: the real-analysis comparisons that do not involve
the mesh.

The radius regime `exists_finite_radius_regime` concerns `R, W > 0` with
`log D ≤ (log R)^{0.7}` and `|log W| ≤ (log R)^{0.9}`. For `log D ≥ 1` this forces `log R > 0`,
since `ℓ^{0.7} ≤ 0` for `ℓ ≤ 0`. Writing `t = (log R)^{1/10}`, so that `log D ≤ t⁷`,
`|log W| ≤ t⁹` and `log R = t^{10}`, the comparisons between `D^K`, `a R`, `R^{-γ}` and `W` are
linear inequalities between `log D ≤ t⁷ ≤ t⁹`, `log a` and `t^{10} ≥ M t⁹`, valid once
`t ≥ M`, that is once `log D ≥ M⁷`.

The geometric factor `kap_mul_one_add_pow_sub_one_le` bounds
`κ ((1 + x)^{2n+2} - 1)` for `x = 1 / (16 (κ + 1) (n + 1))` through `(1 + x)^{2n+2} ≤ e^{(2n+2) x}`,
and `natCast_add_one_le_of_mul_log_le` turns `(n + 1) log (n + 1) ≤ ε₀ L` into a linear bound
on `n + 1`.

## Main statements

* `SandpileBall.kap_mul_one_add_pow_sub_one_le`:
  `κ ((1 + 1 / (16 (κ + 1) (n + 1)))^{2n+2} - 1) + 1/4 ≤ 1/2`.
* `SandpileBall.natCast_add_one_le_of_mul_log_le`: `(n + 1) log (n + 1) ≤ ε₀ L` implies
  `n + 1 ≤ ε₀ L / log 2` for `n ≥ 1`.
* `SandpileBall.exists_finite_radius_regime`: the comparisons of the radius regime.
-/

open Real

namespace SandpileBall

/-! ### Elementary bounds -/

/-- **The geometric factor.** For `κ ≥ 0` and `x = 1 / (16 (κ + 1) (n + 1))`,
`κ ((1 + x)^{2n+2} - 1) + 1/4 ≤ 1/2`. With `y = (2n + 2) x = 1 / (8 (κ + 1)) ≤ 1/8`,
`(1 + x)^{2n+2} ≤ e^y ≤ 1 / (1 - y) ≤ 1 + 2 y` and `2 κ y ≤ 1/4`. -/
theorem kap_mul_one_add_pow_sub_one_le {kap : ℝ} (hkap : 0 ≤ kap) (n : ℕ) :
    kap * ((1 + 1 / (16 * (kap + 1) * ((n : ℝ) + 1))) ^ (2 * n + 2) - 1) + (1 / 8 + 1 / 8) ≤
      1 / 2 := by
  have hk1 : 0 < kap + 1 := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (16 * (kap + 1) * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / (8 * (kap + 1)) := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hxy : ((2 * n + 2 : ℕ) : ℝ) * x = y := by
    rw [hx, hy]
    push_cast
    field_simp
    ring
  have hy8 : y ≤ 1 / 8 := by
    rw [hy]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hy1 : y * (8 * (kap + 1)) = 1 := by
    rw [hy]
    exact one_div_mul_cancel (by positivity)
  have h₁ : (1 + x) ^ (2 * n + 2) ≤ exp y := by
    calc (1 + x) ^ (2 * n + 2) ≤ exp x ^ (2 * n + 2) :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) _
      _ = exp y := by rw [← exp_nat_mul, hxy]
  have h₂ : exp y ≤ 1 + 2 * y := by
    refine (exp_bound_div_one_sub_of_interval hy0 (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : y * y ≤ y * (1 / 8) := mul_le_mul_of_nonneg_left hy8 hy0
    linarith
  have h₃ : kap * ((1 + x) ^ (2 * n + 2) - 1) ≤ kap * (2 * y) :=
    mul_le_mul_of_nonneg_left (by linarith) hkap
  linarith

/-- **Counting with a logarithm.** If `n ≥ 1` and `(n + 1) log (n + 1) ≤ ε₀ L`, then
`n + 1 ≤ ε₀ L / log 2`, since `log 2 ≤ log (n + 1)`. The sign condition on `ε₀` is not
needed. -/
theorem natCast_add_one_le_of_mul_log_le {n : ℕ} (hn : 1 ≤ n) {ε₀ L : ℝ} (_hε₀ : 0 ≤ ε₀)
    (h : ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ≤ ε₀ * L) :
    ((n : ℝ) + 1) ≤ ε₀ / Real.log 2 * L := by
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have h2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hlog : log 2 ≤ log ((n : ℝ) + 1) := log_le_log (by norm_num) h2
  have h' : ((n : ℝ) + 1) * log 2 ≤ ε₀ * L :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
  exact h'

/-! ### The radius regime -/

/-- `ℓ^{0.7} ≤ 0` for `ℓ ≤ 0`: for `ℓ < 0`, `ℓ^{0.7} = e^{0.7 log ℓ} cos (0.7 π)` with
`cos (0.7 π) ≤ 0`. -/
private lemma rpow_seven_tenths_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) : ℓ ^ (0.7 : ℝ) ≤ 0 := by
  rcases hℓ.lt_or_eq with h | h
  · rw [rpow_def_of_neg h]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith [pi_pos]))
  · rw [h, zero_rpow (by norm_num)]

/-- **The radius regime.** Let `K ≥ 0` and `γ, a > 0`. For all large `D` and all `R, W > 0` with
`log D ≤ (log R)^{0.7}` and `|log W| ≤ (log R)^{0.9}`: `R ≥ 1`, `D^K ≤ (a R)^{1/10}`,
`D^K ≤ a R`, `D^K (a R)^{-1/3} ≤ min 1 W`, `D^K R^{-γ} ≤ 1` and `D^K ≤ R W`. -/
theorem exists_finite_radius_regime {K γ a : ℝ} (hK : 0 ≤ K) (hγ : 0 < γ) (ha : 0 < a) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ R W : ℝ, 0 < R → 0 < W →
      Real.log D ≤ Real.log R ^ (0.7 : ℝ) → |Real.log W| ≤ Real.log R ^ (0.9 : ℝ) →
      1 ≤ R ∧ (D : ℝ) ^ K ≤ (a * R) ^ (1 / 10 : ℝ) ∧ (D : ℝ) ^ K ≤ a * R ∧
      (D : ℝ) ^ K * (a * R) ^ (-(1 : ℝ) / 3) ≤ 1 ∧
      (D : ℝ) ^ K * (a * R) ^ (-(1 : ℝ) / 3) ≤ W ∧
      (D : ℝ) ^ K * R ^ (-γ) ≤ 1 ∧ (D : ℝ) ^ K ≤ R * W := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 13 * K + K / γ + |log a| + 4 := ⟨_, rfl⟩
  have hKγ : 0 ≤ K / γ := div_nonneg hK hγ.le
  have hla0 : 0 ≤ |log a| := abs_nonneg _
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  refine ⟨⌈exp (M ^ 7)⌉₊, fun D hD R W hR hW hDR hWR => ?_⟩
  have hDx : exp (M ^ 7) ≤ (D : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hD)
  have hD0 : 0 < (D : ℝ) := (exp_pos _).trans_le hDx
  have hLD : M ^ 7 ≤ log D := by
    rw [← log_exp (M ^ 7)]
    exact log_le_log (exp_pos _) hDx
  have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ hM1
  have hℓ0 : 0 < log R := by
    by_contra h
    push Not at h
    linarith [rpow_seven_tenths_nonpos h]
  -- the variable `t = (log R)^{1/10}`
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = log R ^ (0.1 : ℝ) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact rpow_nonneg hℓ0.le _
  have hpow : ∀ (j : ℕ) (c : ℝ), c = 0.1 * j → log R ^ c = t ^ j := by
    intro j c hc
    rw [hc, ht, rpow_mul_natCast hℓ0.le]
  rw [hpow 7 0.7 (by norm_num)] at hDR
  rw [hpow 9 0.9 (by norm_num)] at hWR
  have h10 : log R = t ^ 10 := by rw [← hpow 10 1 (by norm_num), rpow_one]
  have htM : M ≤ t := le_of_pow_le_pow_left₀ (by norm_num) ht0 (hLD.trans hDR)
  have ht1 : 1 ≤ t := hM1.trans htM
  have hu1 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  have h79 : t ^ 7 ≤ t ^ 9 := pow_le_pow_right₀ ht1 (by norm_num)
  have hMt : M * t ^ 9 ≤ t ^ 10 := by
    calc M * t ^ 9 ≤ t * t ^ 9 := mul_le_mul_of_nonneg_right htM (by positivity)
      _ = t ^ 10 := by ring
  rw [hM] at hMt
  have hKL : K * log D ≤ K * t ^ 9 := mul_le_mul_of_nonneg_left (hDR.trans h79) hK
  have hKt : 0 ≤ K * t ^ 9 := by positivity
  have hKγt : 0 ≤ K / γ * t ^ 9 := by positivity
  have hlat : |log a| ≤ |log a| * t ^ 9 := le_mul_of_one_le_right hla0 hu1
  have hla : -|log a| ≤ log a := neg_abs_le _
  have hW' : -t ^ 9 ≤ log W := (abs_le.1 hWR).1
  have hγ' : K * t ^ 9 ≤ γ * t ^ 10 := by
    calc K * t ^ 9 = γ * (K / γ * t ^ 9) := by field_simp
      _ ≤ γ * t ^ 10 := mul_le_mul_of_nonneg_left (by linarith) hγ.le
  have haR0 : 0 < a * R := mul_pos ha hR
  have haR : log (a * R) = log a + t ^ 10 := by rw [log_mul ha.ne' hR.ne', h10]
  have hRW : log (R * W) = t ^ 10 + log W := by rw [log_mul hR.ne' hW.ne', h10]
  have hDK : (D : ℝ) ^ K = exp (log D * K) := rpow_def_of_pos hD0 K
  refine ⟨(log_nonneg_iff hR).1 hℓ0.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDK, rpow_def_of_pos haR0, haR, exp_le_exp]
    linarith
  · rw [hDK, ← exp_log haR0, haR, exp_le_exp]
    linarith
  · rw [hDK, rpow_def_of_pos haR0, haR, ← exp_add, exp_le_one_iff]
    linarith
  · rw [hDK, rpow_def_of_pos haR0, haR, ← exp_add, ← exp_log hW, exp_le_exp]
    linarith
  · rw [hDK, rpow_def_of_pos hR, h10, ← exp_add, exp_le_one_iff]
    linarith
  · rw [hDK, ← exp_log (mul_pos hR hW), hRW, exp_le_exp]
    linarith

end SandpileBall
