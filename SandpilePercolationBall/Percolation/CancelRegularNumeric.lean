import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import SandpilePercolationBall.Percolation.CancelReveal

/-!
# Numerical parameters of the regular cells

Let `d₀ = ⌈D^{0.04}⌉` be the mesh spacing. A cell of side `D^{0.16}` carries
`m = ⌊D^{0.16} / (2 d₀)⌋` mesh trials per coordinate, and the local tests are run at the radius
`n = ⌊D^{0.02}⌋`. This file records the elementary properties of these parameters.

* `d₀ > 0` for `D ≥ 1`, and `d₀ m ≤ D^{0.16} / 2`.
* For all large `D`: `T₁ ≤ (log D)^K`, `4 (log D)^K ≤ n`, `C (log D)^K n^{-1/8} ≤ ε`, `n₀ ≤ n`
  and `2 (n + 2) < d₀`.
* For all large `D`: `A (4 D² + 1)^d (1 - c)^m ≤ exp (-(log D)^8)`, since `m ≥ D^{0.12} / 4 - 1`
  and `(1 - c)^m ≤ exp (-c m)`.

All the exponents involved are integer multiples of `1/800`, and the estimates are expressed
through `u = D^{1/800}`.

## Main definitions and results

* `SandpileBall.meshCellCount`, `SandpileBall.localTestRadius`: `m` and `n`.
* `SandpileBall.meshSpacing_mul_meshCellCount_le`: `d₀ m ≤ D^{0.16} / 2`.
* `SandpileBall.eventually_localTestRadius`: the conditions on the radius `n`.
* `SandpileBall.eventually_cell_tail`: the tail bound over the cells.
-/

open Filter

namespace SandpileBall

/-- The number `⌊D^{0.16} / (2 d₀)⌋` of mesh trials per coordinate in a cell, `d₀ = ⌈D^{0.04}⌉`. -/
noncomputable def meshCellCount (D : ℕ) : ℕ := ⌊(D : ℝ) ^ (0.16 : ℝ) / (2 * meshSpacing D)⌋₊

/-- The radius `⌊D^{0.02}⌋` of the local tests. -/
noncomputable def localTestRadius (D : ℕ) : ℕ := ⌊(D : ℝ) ^ (0.02 : ℝ)⌋₊

/-- The mesh spacing `d₀ = ⌈D^{0.04}⌉` is positive for `D ≥ 1`. -/
theorem meshSpacing_pos {D : ℕ} (hD : 1 ≤ D) : 0 < meshSpacing D := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos hD0 _)

/-- `d₀ m ≤ D^{0.16} / 2`. -/
theorem meshSpacing_mul_meshCellCount_le (D : ℕ) :
    (meshSpacing D : ℝ) * meshCellCount D ≤ (D : ℝ) ^ (0.16 : ℝ) / 2 := by
  have hx : 0 ≤ (D : ℝ) ^ (0.16 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg D) _
  have hfl : (meshCellCount D : ℝ) ≤ (D : ℝ) ^ (0.16 : ℝ) / (2 * meshSpacing D) :=
    Nat.floor_le (by positivity)
  rcases Nat.eq_zero_or_pos (meshSpacing D) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_mul]
    linarith
  · have hd : (0 : ℝ) < meshSpacing D := Nat.cast_pos.2 hpos
    calc (meshSpacing D : ℝ) * meshCellCount D
        ≤ meshSpacing D * ((D : ℝ) ^ (0.16 : ℝ) / (2 * meshSpacing D)) :=
          mul_le_mul_of_nonneg_left hfl hd.le
      _ = (D : ℝ) ^ (0.16 : ℝ) / 2 := by field_simp

/-- `M (log D)^K ≤ ε D^s` for all large `D`, when `s > 0`, `M ≥ 0` and `ε > 0`. -/
private lemma eventually_mul_log_pow_le_rpow_meshAux (K : ℕ) {s M ε : ℝ} (hs : 0 < s)
    (hM : 0 ≤ M) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, M * Real.log D ^ K ≤ ε * (D : ℝ) ^ s := by
  have hM1 : 0 < M + 1 := by linarith
  have h := ((isLittleO_log_rpow_rpow_atTop (K : ℝ) hs).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (c := ε / (M + 1)) (by positivity)
  filter_upwards [h] with D hD
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.rpow_natCast] at hD
  have hlog : 0 ≤ Real.log D ^ K := pow_nonneg (Real.log_natCast_nonneg D) K
  rw [abs_of_nonneg hlog, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg D) s)] at hD
  calc M * Real.log D ^ K ≤ (M + 1) * Real.log D ^ K :=
        mul_le_mul_of_nonneg_right (by linarith) hlog
    _ ≤ (M + 1) * (ε / (M + 1) * (D : ℝ) ^ s) := mul_le_mul_of_nonneg_left hD hM1.le
    _ = ε * (D : ℝ) ^ s := by field_simp

/-- `x^{k/800} = (x^{1/800})^k` for `x ≥ 0`. -/
private lemma rpow_eq_pow_eightHundredth_meshAux {x : ℝ} (hx : 0 ≤ x) (k : ℕ) {r : ℝ}
    (hr : r = k / 800) : x ^ r = (x ^ (1 / 800 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, hr]
  congr 1
  ring

/-- For all large `D`, with `n = ⌊D^{0.02}⌋` and `d₀ = ⌈D^{0.04}⌉`: `D ≥ 1`, `T₁ ≤ (log D)^K`,
`4 (log D)^K ≤ n`, `C (log D)^K n^{-1/8} ≤ ε`, `n₀ ≤ n` and `2 (n + 2) < d₀`. -/
theorem eventually_localTestRadius (K : ℕ) (hK : 1 ≤ K) (C T₁ ε : ℝ) (hε : 0 < ε) (n₀ : ℕ) :
    ∀ᶠ D : ℕ in Filter.atTop, 1 ≤ D ∧ T₁ ≤ Real.log D ^ K ∧
      4 * Real.log D ^ K ≤ localTestRadius D ∧
      C * Real.log D ^ K * (localTestRadius D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ ε ∧
      n₀ ≤ localTestRadius D ∧
      2 * ((localTestRadius D : ℝ) + 2) < meshSpacing D := by
  have hu : Tendsto (fun D : ℕ => (D : ℝ) ^ (1 / 800 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun D : ℕ => Real.log D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop (max T₁ 1),
    hu.eventually_ge_atTop (max 2 ((n₀ : ℝ) + 1)),
    eventually_mul_log_pow_le_rpow_meshAux K (s := 1 / 800) (M := 4) (ε := 1) (by norm_num)
      (by norm_num) one_pos,
    eventually_mul_log_pow_le_rpow_meshAux K (s := 1 / 800) (by norm_num) (abs_nonneg C) hε]
    with D hD1 hL hu2 h4 hC
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  set u := (D : ℝ) ^ (1 / 800 : ℝ)
  have hu0 : 0 < u := Real.rpow_pos_of_pos hD0 _
  have hL1 : 1 ≤ Real.log D := (le_max_right T₁ 1).trans hL
  have hu2' : 2 ≤ u := (le_max_left _ _).trans hu2
  have hun : (n₀ : ℝ) + 1 ≤ u := (le_max_right _ _).trans hu2
  have hLK : Real.log D ≤ Real.log D ^ K := le_self_pow₀ hL1 (by omega)
  have hLK0 : 0 ≤ Real.log D ^ K := pow_nonneg (by linarith) K
  have h8 : u ≤ u ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
  have h16 : u ^ 16 = u ^ 8 * u ^ 8 := by ring
  have h32 : u ^ 32 = u ^ 16 * u ^ 16 := by ring
  have hu8 : 2 * u ^ 8 ≤ u ^ 8 * u ^ 8 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hu16 : 4 * u ^ 16 ≤ u ^ 16 * u ^ 16 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hr02 : (D : ℝ) ^ (0.02 : ℝ) = u ^ 16 :=
    rpow_eq_pow_eightHundredth_meshAux hD0.le 16 (by norm_num)
  have hr04 : (D : ℝ) ^ (0.04 : ℝ) = u ^ 32 :=
    rpow_eq_pow_eightHundredth_meshAux hD0.le 32 (by norm_num)
  have hn1 : (localTestRadius D : ℝ) ≤ u ^ 16 := by
    rw [← hr02]
    exact Nat.floor_le (Real.rpow_nonneg hD0.le _)
  have hn2 : u ^ 16 < (localTestRadius D : ℝ) + 1 := by
    rw [← hr02]
    exact Nat.lt_floor_add_one _
  have hd₀ : u ^ 32 ≤ (meshSpacing D : ℝ) := by
    rw [← hr04]
    exact Nat.le_ceil _
  have hnu : u ^ 8 ≤ (localTestRadius D : ℝ) := by linarith
  refine ⟨hD1, by linarith [le_max_left T₁ 1], by linarith, ?_, ?_, by linarith⟩
  · have hn0 : (0 : ℝ) < localTestRadius D := by linarith [pow_pos hu0 8]
    have hroot : u ≤ (localTestRadius D : ℝ) ^ (1 / 8 : ℝ) := by
      calc u = (u ^ 8) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            norm_num
        _ ≤ (localTestRadius D : ℝ) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hnu (by norm_num)
    have hinv : (localTestRadius D : ℝ) ^ (-(1 / 8 : ℝ)) ≤ u⁻¹ := by
      rw [Real.rpow_neg hn0.le]
      exact inv_anti₀ hu0 hroot
    have hpow0 : 0 ≤ (localTestRadius D : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hn0.le _
    calc C * Real.log D ^ K * (localTestRadius D : ℝ) ^ (-(1 / 8 : ℝ))
        ≤ |C| * Real.log D ^ K * (localTestRadius D : ℝ) ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) hLK0) hpow0
      _ ≤ |C| * Real.log D ^ K * u⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (mul_nonneg (abs_nonneg C) hLK0)
      _ ≤ ε * u * u⁻¹ := mul_le_mul_of_nonneg_right hC (inv_nonneg.2 hu0.le)
      _ = ε := mul_inv_cancel_right₀ hu0.ne' ε
  · have hlt : (n₀ : ℝ) < localTestRadius D := by linarith
    exact_mod_cast hlt.le

/-- For `0 < c ≤ 1` and `A > 0`, for all large `D`, with `m = ⌊D^{0.16} / (2 d₀)⌋`:
`A (4 D² + 1)^d (1 - c)^m ≤ exp (-(log D)^8)`. -/
theorem eventually_cell_tail (d : ℕ) {c A : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hA : 0 < A) :
    ∀ᶠ D : ℕ in Filter.atTop,
      A * (4 * (D : ℝ) ^ 2 + 1) ^ d * (1 - c) ^ meshCellCount D ≤
        Real.exp (-Real.log D ^ 8) := by
  have hlog : Tendsto (fun D : ℕ => Real.log D) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hB0 : 0 ≤ 8 * (|Real.log A + d * Real.log 5| + c) := by
    have := abs_nonneg (Real.log A + d * Real.log 5)
    linarith
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1,
    eventually_mul_log_pow_le_rpow_meshAux 8 (s := 96 / 800) (M := 8 * (2 * d + 1))
      (by norm_num) (by positivity) hc,
    eventually_mul_log_pow_le_rpow_meshAux 0 (s := 96 / 800) (by norm_num) hB0 hc]
    with D hD1 hL1 h8 h0
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  set u := (D : ℝ) ^ (1 / 800 : ℝ)
  have hu1 : 1 ≤ u := Real.one_le_rpow (by exact_mod_cast hD1) (by norm_num)
  have h96 : (D : ℝ) ^ ((96 : ℝ) / 800) = u ^ 96 :=
    rpow_eq_pow_eightHundredth_meshAux hD0.le 96 (by norm_num)
  rw [h96] at h8 h0
  simp only [pow_zero, mul_one] at h0
  -- the lower bound `u^96 < 4 (m + 1)` on the number of trials
  have hr16 : (D : ℝ) ^ (0.16 : ℝ) = u ^ 128 :=
    rpow_eq_pow_eightHundredth_meshAux hD0.le 128 (by norm_num)
  have hr04 : (D : ℝ) ^ (0.04 : ℝ) = u ^ 32 :=
    rpow_eq_pow_eightHundredth_meshAux hD0.le 32 (by norm_num)
  have hd₀pos : (0 : ℝ) < meshSpacing D := Nat.cast_pos.2 (meshSpacing_pos hD1)
  have hd₀ : (meshSpacing D : ℝ) < u ^ 32 + 1 := by
    rw [← hr04]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg hD0.le _)
  have hu32 : 1 ≤ u ^ 32 := one_le_pow₀ hu1
  have hm : u ^ 128 / (2 * meshSpacing D) < meshCellCount D + 1 := by
    rw [← hr16]
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ (mul_pos two_pos hd₀pos)] at hm
  have hm0 : (0 : ℝ) ≤ meshCellCount D + 1 := by positivity
  have hm1 := mul_le_mul_of_nonneg_left hd₀.le hm0
  have hm2 : ((meshCellCount D : ℝ) + 1) * (u ^ 32 + 1) ≤
      ((meshCellCount D : ℝ) + 1) * (2 * u ^ 32) :=
    mul_le_mul_of_nonneg_left (by linarith) hm0
  have h128 : u ^ 128 = u ^ 96 * u ^ 32 := by ring
  have hm3 : u ^ 96 * u ^ 32 < 4 * ((meshCellCount D : ℝ) + 1) * u ^ 32 := by linarith
  have hmu : u ^ 96 < 4 * ((meshCellCount D : ℝ) + 1) :=
    lt_of_mul_lt_mul_right hm3 (by positivity)
  -- the comparison with `exp (-c m)`
  have hX : (4 * (D : ℝ) ^ 2 + 1) ^ d ≤ (5 * (D : ℝ) ^ 2) ^ d := by
    have : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hD1)
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hY : (1 - c) ^ meshCellCount D ≤ Real.exp (-(c * meshCellCount D)) := by
    calc (1 - c) ^ meshCellCount D ≤ Real.exp (-c) ^ meshCellCount D :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-c)]) _
      _ = Real.exp (-(c * meshCellCount D)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have hD2 : 0 < 5 * (D : ℝ) ^ 2 := mul_pos (by norm_num) (pow_pos hD0 2)
  have hAD : 0 < A * (5 * (D : ℝ) ^ 2) ^ d := mul_pos hA (pow_pos hD2 d)
  calc A * (4 * (D : ℝ) ^ 2 + 1) ^ d * (1 - c) ^ meshCellCount D
      ≤ A * (5 * (D : ℝ) ^ 2) ^ d * Real.exp (-(c * meshCellCount D)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX hA.le) hY (pow_nonneg (by linarith) _)
          hAD.le
    _ ≤ Real.exp (-Real.log D ^ 8) := by
        rw [← Real.log_le_iff_le_exp (mul_pos hAD (Real.exp_pos _)),
          Real.log_mul hAD.ne' (Real.exp_pos _).ne', Real.log_mul hA.ne' (pow_pos hD2 d).ne',
          Real.log_exp, Real.log_pow, Real.log_mul (by norm_num) (pow_pos hD0 2).ne',
          Real.log_pow]
        push_cast
        have hdL : (d : ℝ) * Real.log D ≤ d * Real.log D ^ 8 :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by norm_num)) (Nat.cast_nonneg d)
        have hB := le_abs_self (Real.log A + d * Real.log 5)
        have hcm : c * u ^ 96 < c * (4 * ((meshCellCount D : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hmu hc
        linarith

end SandpileBall
