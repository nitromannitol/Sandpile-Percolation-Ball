import SandpilePercolationBall.LocalDensity.ProtectStepNumericAux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical facts for the induction step of (protect)

The induction step of the protection estimate passes from the size `t` to the size `s = 2 t`, at
the scale `D = ⌈exp (0.8 s^{0.9})⌉`. Then `exp (0.8 s^{0.9}) ≤ D ≤ exp (0.8 s^{0.9} + 1)` and
`1.8 t^{0.9} ≤ s^{0.9} ≤ 1.9 t^{0.9}`, so that `log D` is of order `t^{0.9}`: much smaller than
`s^{1.3}`, and much larger than `log P₀ = (d + 2) t^{0.78}`. This file collects the resulting
inequalities, valid for all large `t`.

## Main statements

* `SandpileBall.eventually_le_protectStepScale`: `D` exceeds any given integer.
* `SandpileBall.eventually_protectStep_gap`: `D` fits between the gaps of the patterns:
  `2 b₀ ⌈e^{t^{0.9}}⌉ + m + 1 ≤ ⌊D / 4⌋` and `2 D + m + 1 + 2 ⌈e^{t^{0.9}}⌉ < ⌈e^{s^{0.9}}⌉`.
* `SandpileBall.eventually_protectStep_threshold`:
  `4 D^{2d+1} exp (t^{1.3} + s^{1.3} / 10) ≤ exp (s^{1.3})` and `s^{1.3} / 10 ≤ (log D)^{1.9}`.
* `SandpileBall.eventually_protectStep_moves`: for `K = ⌈4 P₀⌉`, the factor `2^K` absorbs
  `C t^2 D^{2d+1} exp (P₀ + t^{1.3})`, the cost `(⌈D^{0.84}⌉ + B + 1)(K + 1)` is at most `⌊D / 8⌋`,
  and the total error is at most `exp (-s^{1.3} / 40)`.
-/

namespace SandpileBall

open Filter Real

/-! ### The scale -/

/-- The scale `D = ⌈exp (0.8 s^{0.9})⌉` of the induction step of (protect) at the size `s`. -/
noncomputable def protectStepScale (s : ℕ) : ℕ := ⌈Real.exp (0.8 * (s : ℝ) ^ (0.9 : ℝ))⌉₊

/-- `D ≥ exp (0.8 s^{0.9})`. -/
theorem exp_le_protectStepScale (s : ℕ) :
    exp (0.8 * (s : ℝ) ^ (0.9 : ℝ)) ≤ protectStepScale s :=
  Nat.le_ceil _

/-- `D ≥ 1`. -/
theorem one_le_protectStepScale (s : ℕ) : (1 : ℝ) ≤ protectStepScale s :=
  (one_le_exp (by positivity)).trans (exp_le_protectStepScale s)

/-- `D ≤ 2 exp (0.8 s^{0.9})`. -/
theorem protectStepScale_le_two_mul_exp (s : ℕ) :
    (protectStepScale s : ℝ) ≤ 2 * exp (0.8 * (s : ℝ) ^ (0.9 : ℝ)) := by
  have h1 : 1 ≤ exp (0.8 * (s : ℝ) ^ (0.9 : ℝ)) := one_le_exp (by positivity)
  have h2 := Nat.ceil_lt_add_one (exp_pos (0.8 * (s : ℝ) ^ (0.9 : ℝ))).le
  rw [protectStepScale]
  linarith

/-- `D ≤ exp (0.8 s^{0.9} + 1)`. -/
theorem protectStepScale_le_exp (s : ℕ) :
    (protectStepScale s : ℝ) ≤ exp (0.8 * (s : ℝ) ^ (0.9 : ℝ) + 1) := by
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  rw [Real.exp_add]
  calc (protectStepScale s : ℝ) ≤ 2 * exp (0.8 * (s : ℝ) ^ (0.9 : ℝ)) :=
        protectStepScale_le_two_mul_exp s
    _ ≤ exp (0.8 * (s : ℝ) ^ (0.9 : ℝ)) * exp 1 := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le

/-- `log D ≥ 0.8 s^{0.9}`. -/
theorem le_log_protectStepScale (s : ℕ) :
    0.8 * (s : ℝ) ^ (0.9 : ℝ) ≤ Real.log (protectStepScale s) := by
  have h := Real.log_le_log (exp_pos _) (exp_le_protectStepScale s)
  rwa [Real.log_exp] at h

/-- The scale `D` at the size `2 t` exceeds any given integer for large `t`. -/
theorem eventually_le_protectStepScale (D₁ : ℕ) :
    ∀ᶠ t : ℕ in atTop, D₁ ≤ protectStepScale (2 * t) := by
  filter_upwards [eventually_natCast_le_mul_rpow (D₁ : ℝ) one_pos
    (by norm_num : (0 : ℝ) < 0.9)] with t ht
  obtain ⟨hu, -⟩ := rpow_nine_tenths_two_mul_bounds t
  have hv : (0 : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := by positivity
  have h1 := add_one_le_exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ))
  have h2 := exp_le_protectStepScale (2 * t)
  have h : (D₁ : ℝ) ≤ protectStepScale (2 * t) := by linarith
  exact_mod_cast h

/-! ### The gaps -/

/-- For large `t`, the scale `D` at the size `2 t` fits between the gaps of the patterns:
`2 b₀ ⌈e^{t^{0.9}}⌉ + m + 1 ≤ ⌊D / 4⌋` and `2 D + m + 1 + 2 ⌈e^{t^{0.9}}⌉ < ⌈e^{(2t)^{0.9}}⌉`. -/
theorem eventually_protectStep_gap (b₀ m : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      2 * b₀ * patternGap t + m + 1 ≤ protectStepScale (2 * t) / 4 ∧
        2 * protectStepScale (2 * t) + m + 1 + 2 * patternGap t < patternGap (2 * t) := by
  filter_upwards [eventually_natCast_le_mul_rpow (16 * b₀ + 4 * m + 4 : ℝ)
      (by norm_num : (0 : ℝ) < 0.44) (by norm_num : (0 : ℝ) < 0.9),
    eventually_natCast_le_mul_rpow ((m : ℝ) + 9) (by norm_num : (0 : ℝ) < 0.36)
      (by norm_num : (0 : ℝ) < 0.9)] with t h1 h2
  obtain ⟨hu, -⟩ := rpow_nine_tenths_two_mul_bounds t
  have hv0 : (0 : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := by positivity
  have hv1 : 1 ≤ exp ((t : ℝ) ^ (0.9 : ℝ)) := one_le_exp hv0
  have hg := patternGap_lt t
  constructor
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hb : (b₀ : ℝ) * patternGap t ≤ b₀ * (2 * exp ((t : ℝ) ^ (0.9 : ℝ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have hm : ((m : ℝ) + 1) * 1 ≤ ((m : ℝ) + 1) * exp ((t : ℝ) ^ (0.9 : ℝ)) :=
      mul_le_mul_of_nonneg_left hv1 (by positivity)
    have h3 : (16 * b₀ + 4 * m + 4 : ℝ) * exp ((t : ℝ) ^ (0.9 : ℝ)) ≤
        exp (16 * b₀ + 4 * m + 4) * exp ((t : ℝ) ^ (0.9 : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (16 * b₀ + 4 * m + 4 : ℝ)])
        (exp_pos _).le
    have h4 : exp (16 * b₀ + 4 * m + 4 + (t : ℝ) ^ (0.9 : ℝ)) ≤
        exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) := exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h4
    have h5 := exp_le_protectStepScale (2 * t)
    have h : (((2 * b₀ * patternGap t + m + 1) * 4 : ℕ) : ℝ) ≤ protectStepScale (2 * t) := by
      push_cast
      linarith
    exact_mod_cast h
  · have hY1 : 1 ≤ exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) := one_le_exp (by positivity)
    have hvY : exp ((t : ℝ) ^ (0.9 : ℝ)) ≤ exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) :=
      exp_le_exp.2 (by linarith)
    have hm : ((m : ℝ) + 1) * 1 ≤ ((m : ℝ) + 1) * exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) :=
      mul_le_mul_of_nonneg_left hY1 (by positivity)
    have hc : ((m : ℝ) + 9) * exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) <
        exp ((m : ℝ) + 9) * exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith [add_one_le_exp ((m : ℝ) + 9)]) (exp_pos _)
    have h4 : exp ((m : ℝ) + 9 + 0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) ≤
        exp (((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) := exp_le_exp.2 (by linarith)
    rw [Real.exp_add] at h4
    have hD := protectStepScale_le_two_mul_exp (2 * t)
    have hG := exp_le_patternGap (2 * t)
    have h : ((2 * protectStepScale (2 * t) + m + 1 + 2 * patternGap t : ℕ) : ℝ) <
        patternGap (2 * t) := by
      push_cast
      linarith
    exact_mod_cast h

/-! ### The thresholds -/

/-- For large `t`, with `s = 2 t` and `D` the scale at the size `s`:
`4 D^{2d+1} exp (t^{1.3} + s^{1.3} / 10) ≤ exp (s^{1.3})` and `s^{1.3} / 10 ≤ (log D)^{1.9}`. -/
theorem eventually_protectStep_threshold (d : ℕ) :
    ∀ᶠ t : ℕ in atTop,
      4 * (protectStepScale (2 * t) : ℝ) ^ (2 * d + 1) *
          Real.exp ((t : ℝ) ^ (1.3 : ℝ) + ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10) ≤
        Real.exp (((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ)) ∧
      ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10 ≤ Real.log (protectStepScale (2 * t)) ^ (1.9 : ℝ) := by
  filter_upwards [eventually_natCast_le_mul_rpow (2 * d + 5 : ℝ)
      (by norm_num : (0 : ℝ) < 0.4) (by norm_num : (0 : ℝ) < 1.3),
    eventually_natCast_mul_rpow_le (1.52 * (2 * d + 1) : ℝ) (by norm_num : (0 : ℝ) < 0.4)
      (by norm_num : (0.9 : ℝ) < 1.3), eventually_ge_atTop 1] with t h1 h2 ht
  obtain ⟨-, hu⟩ := rpow_nine_tenths_two_mul_bounds t
  obtain ⟨hS, -⟩ := rpow_thirteen_tenths_two_mul_bounds t
  refine ⟨?_, ?_⟩
  · have hD := pow_le_exp_natCast_mul (2 * d + 1) (Nat.cast_nonneg _)
      (protectStepScale_le_exp (2 * t))
    have hc : ((2 * d + 1 : ℕ) : ℝ) = 2 * d + 1 := by norm_cast
    rw [hc] at hD
    have h4 : (4 : ℝ) ≤ exp 4 := by linarith [add_one_le_exp 4]
    have hdu : (2 * (d : ℝ) + 1) * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) ≤
        (2 * d + 1) * (1.9 * (t : ℝ) ^ (0.9 : ℝ)) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    calc 4 * (protectStepScale (2 * t) : ℝ) ^ (2 * d + 1) *
          exp ((t : ℝ) ^ (1.3 : ℝ) + ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)
        ≤ exp 4 * exp ((2 * d + 1) * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1)) *
          exp ((t : ℝ) ^ (1.3 : ℝ) + ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10) := by gcongr
      _ = exp (4 + (2 * d + 1) * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1) +
          ((t : ℝ) ^ (1.3 : ℝ) + ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) := by
        rw [← Real.exp_add, ← Real.exp_add]
      _ ≤ exp (((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ)) := exp_le_exp.2 (by linarith)
  · have ht' : (1 : ℝ) ≤ ((2 * t : ℕ) : ℝ) := by
      have : 1 ≤ 2 * t := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) ≤ ((2 * t : ℕ) : ℝ) := Nat.cast_nonneg _
    have hu0 : 0 ≤ 0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) := by positivity
    have h3 := Real.rpow_le_rpow hu0 (le_log_protectStepScale (2 * t))
      (by norm_num : (0 : ℝ) ≤ 1.9)
    have h4 : (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ)) ^ (1.9 : ℝ) =
        0.8 ^ (1.9 : ℝ) * ((2 * t : ℕ) : ℝ) ^ (1.71 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hs0]
      norm_num
    have h5 : (0.64 : ℝ) ≤ 0.8 ^ (1.9 : ℝ) := by
      calc (0.64 : ℝ) = 0.8 ^ (2 : ℝ) := by rw [Real.rpow_two]; norm_num
        _ ≤ 0.8 ^ (1.9 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    have h6 : ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (1.71 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht' (by norm_num)
    have h7 : 0.64 * ((2 * t : ℕ) : ℝ) ^ (1.71 : ℝ) ≤
        0.8 ^ (1.9 : ℝ) * ((2 * t : ℕ) : ℝ) ^ (1.71 : ℝ) :=
      mul_le_mul_of_nonneg_right h5 (by positivity)
    have h8 : (0 : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) := by positivity
    rw [h4] at h3
    linarith

/-! ### The moves -/

/-- The budget `2^K`, `K ≥ 4 P₀`, absorbs `C t^2 D^{2d+1} exp (P₀ + t^{1.3})` for large `t`. -/
private theorem protectStep_moves_first (d : ℕ) {Cm : ℝ} (hCm : 0 < Cm) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, 4 * protectP₀ d t ≤ K →
      Cm * (t : ℝ) ^ 2 * (protectStepScale (2 * t) : ℝ) ^ (2 * d + 1) ≤
        2 ^ K * exp (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ)) := by
  filter_upwards [eventually_natCast_le_mul_rpow (Real.log Cm + 2 * d + 1)
      (by norm_num : (0 : ℝ) < 0.5) (by norm_num : (0 : ℝ) < 1.56),
    eventually_natCast_mul_rpow_le 2 (by norm_num : (0 : ℝ) < 0.5)
      (by norm_num : (1 : ℝ) < 1.56),
    eventually_natCast_mul_rpow_le (1.52 * (2 * d + 1)) (by norm_num : (0 : ℝ) < 0.5)
      (by norm_num : (0.9 : ℝ) < 1.56),
    eventually_natCast_mul_rpow_le 1 (by norm_num : (0 : ℝ) < 0.5)
      (by norm_num : (1.3 : ℝ) < 1.56)] with t h1 h2 h3 h4 K hK
  rw [Real.rpow_one] at h2
  obtain ⟨-, hu⟩ := rpow_nine_tenths_two_mul_bounds t
  have hP := two_mul_rpow_le_protectP₀ d t
  have hy0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hCe : Cm ≤ exp (Real.log Cm) := (exp_log hCm).ge
  have hy : (t : ℝ) ^ 2 ≤ exp (2 * t) := by
    have h := pow_le_exp_natCast_mul 2 hy0 (a := t) (by linarith [add_one_le_exp (t : ℝ)])
    rwa [Nat.cast_ofNat] at h
  have hD := pow_le_exp_natCast_mul (2 * d + 1) (Nat.cast_nonneg _)
    (protectStepScale_le_exp (2 * t))
  have hc : ((2 * d + 1 : ℕ) : ℝ) = 2 * d + 1 := by norm_cast
  rw [hc] at hD
  have hdu : (2 * (d : ℝ) + 1) * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) ≤
      (2 * d + 1) * (1.9 * (t : ℝ) ^ (0.9 : ℝ)) :=
    mul_le_mul_of_nonneg_left hu (by positivity)
  have h2K := exp_two_mul_le_two_pow (zero_le_one.trans (one_le_protectP₀ d t)) hK
  calc Cm * (t : ℝ) ^ 2 * (protectStepScale (2 * t) : ℝ) ^ (2 * d + 1)
      ≤ exp (Real.log Cm) * exp (2 * t) *
          exp ((2 * d + 1) * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1)) := by gcongr
    _ = exp (Real.log Cm + 2 * t +
          (2 * d + 1) * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp (2 * protectP₀ d t + (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ))) :=
        exp_le_exp.2 (by linarith)
    _ = exp (2 * protectP₀ d t) * exp (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ)) :=
        Real.exp_add _ _
    _ ≤ 2 ^ K * exp (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ)) := by gcongr

/-- The cost `(⌈D^{0.84}⌉ + B + 1)(K + 1)`, `K + 1 ≤ 6 P₀`, is at most `⌊D / 8⌋` for large `t`. -/
private theorem protectStep_moves_second (d B : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, (K : ℝ) + 1 ≤ 6 * protectP₀ d t →
      (⌈(protectStepScale (2 * t) : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K + 1) ≤
        protectStepScale (2 * t) / 8 := by
  filter_upwards [eventually_natCast_le_mul_rpow (48 * ((B : ℝ) + 3))
      (by norm_num : (0 : ℝ) < 0.1) (by norm_num : (0 : ℝ) < 0.9),
    eventually_natCast_mul_rpow_le ((d : ℝ) + 2) (by norm_num : (0 : ℝ) < 0.1)
      (by norm_num : (0.78 : ℝ) < 0.9)] with t h1 h2 K hK
  obtain ⟨hu, -⟩ := rpow_nine_tenths_two_mul_bounds t
  have hv0 : (0 : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := by positivity
  have he := exp_le_protectStepScale (2 * t)
  set D := protectStepScale (2 * t)
  have hD1 : (1 : ℝ) ≤ D := one_le_protectStepScale (2 * t)
  have hD0 : (0 : ℝ) < D := by linarith
  have ha1 : (1 : ℝ) ≤ (D : ℝ) ^ (0.84 : ℝ) := Real.one_le_rpow hD1 (by norm_num)
  have hc := Nat.ceil_lt_add_one (Real.rpow_nonneg hD0.le (0.84 : ℝ))
  have hB : ((B : ℝ) + 2) * 1 ≤ ((B : ℝ) + 2) * (D : ℝ) ^ (0.84 : ℝ) :=
    mul_le_mul_of_nonneg_left ha1 (by positivity)
  have hfac : (⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ : ℝ) + B + 1 ≤ ((B : ℝ) + 3) * (D : ℝ) ^ (0.84 : ℝ) := by
    linarith
  have hP : 48 * ((B : ℝ) + 3) * protectP₀ d t ≤ (D : ℝ) ^ (0.16 : ℝ) := by
    have he' : exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) * 0.16) ≤ (D : ℝ) ^ (0.16 : ℝ) := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (exp_pos _).le he (by norm_num)
    have hc' : 48 * ((B : ℝ) + 3) ≤ exp (48 * ((B : ℝ) + 3)) := by
      linarith [add_one_le_exp (48 * ((B : ℝ) + 3))]
    calc 48 * ((B : ℝ) + 3) * protectP₀ d t ≤ exp (48 * ((B : ℝ) + 3)) * protectP₀ d t :=
          mul_le_mul_of_nonneg_right hc' (exp_pos _).le
      _ = exp (48 * ((B : ℝ) + 3) + ((d : ℝ) + 2) * (t : ℝ) ^ (0.78 : ℝ)) := by
          rw [Real.exp_add, protectP₀]
      _ ≤ exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) * 0.16) := exp_le_exp.2 (by linarith)
      _ ≤ _ := he'
  have hDD : (D : ℝ) ^ (0.16 : ℝ) * (D : ℝ) ^ (0.84 : ℝ) = D := by
    rw [← Real.rpow_add hD0]
    norm_num
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have key : ((⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ : ℝ) + B + 1) * ((K : ℝ) + 1) * 8 ≤ D := by
    calc ((⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ : ℝ) + B + 1) * ((K : ℝ) + 1) * 8
        ≤ (((B : ℝ) + 3) * (D : ℝ) ^ (0.84 : ℝ)) * (6 * protectP₀ d t) * 8 := by gcongr
      _ = 48 * ((B : ℝ) + 3) * protectP₀ d t * (D : ℝ) ^ (0.84 : ℝ) := by ring
      _ ≤ (D : ℝ) ^ (0.16 : ℝ) * (D : ℝ) ^ (0.84 : ℝ) := by gcongr
      _ = D := hDD
  exact_mod_cast key

/-- The total error of the induction step is at most `exp (-s^{1.3} / 40)` for large `t`, when
`K + 1 ≤ 6 P₀`. -/
private theorem protectStep_moves_third (d A : ℕ) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, (K : ℝ) + 1 ≤ 6 * protectP₀ d t →
      2 * exp (-Real.log (protectStepScale (2 * t)) ^ 8) +
            2 * ((A * t + 1) ^ (A * t) : ℕ) * ((4 * protectStepScale (2 * t) + 1) ^ d : ℕ) *
              (K + 1) * (π ^ 2 / 2 * ((protectStepScale (2 * t) : ℝ) ^ (100 * d) *
                exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) +
                exp (-(protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ)))) ≤
          exp (-(1 / 40 * ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ))) := by
  filter_upwards [eventually_natCast_le_mul_rpow (70 + 106 * d : ℝ)
      (by norm_num : (0 : ℝ) < 0.03) (by norm_num : (0 : ℝ) < 1.3),
    eventually_natCast_mul_rpow_le (5 * ((A : ℝ) + 1) ^ (1.2 : ℝ))
      (by norm_num : (0 : ℝ) < 0.03) (by norm_num : (1.2 : ℝ) < 1.3),
    eventually_natCast_mul_rpow_le (160 * d : ℝ) (by norm_num : (0 : ℝ) < 0.03)
      (by norm_num : (0.9 : ℝ) < 1.3),
    eventually_natCast_mul_rpow_le ((d : ℝ) + 2) (by norm_num : (0 : ℝ) < 0.03)
      (by norm_num : (0.78 : ℝ) < 1.3),
    eventually_natCast_le_mul_rpow 4 one_pos (by norm_num : (0 : ℝ) < 1.8),
    eventually_natCast_mul_rpow_le 0.1 one_pos (by norm_num : (1.3 : ℝ) < 1.8),
    eventually_natCast_le_mul_rpow 1 one_pos (by norm_num : (0 : ℝ) < 0.9),
    eventually_natCast_mul_rpow_le 0.4 (by norm_num : (0 : ℝ) < 0.01)
      (by norm_num : (1.3 : ℝ) < 1.8), eventually_ge_atTop 1]
    with t q1 q2 q3 q4 q5 q6 q7 q8 ht K hK
  obtain ⟨hu, hu'⟩ := rpow_nine_tenths_two_mul_bounds t
  obtain ⟨hS, hS'⟩ := rpow_thirteen_tenths_two_mul_bounds t
  have hv0 : (0 : ℝ) ≤ (t : ℝ) ^ (0.9 : ℝ) := by positivity
  have hS0 : (0 : ℝ) ≤ ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) := by positivity
  have hvsq := rpow_nine_tenths_sq t
  have hD1 := one_le_protectStepScale (2 * t)
  have hDexp := protectStepScale_le_exp (2 * t)
  -- the first error term
  have hlog := le_log_protectStepScale (2 * t)
  have hL1 : 1 ≤ Real.log (protectStepScale (2 * t)) := by linarith
  have hL8 : Real.log (protectStepScale (2 * t)) ^ 2 ≤ Real.log (protectStepScale (2 * t)) ^ 8 :=
    pow_le_pow_right₀ hL1 (by norm_num)
  have hL2 : (1.44 * (t : ℝ) ^ (0.9 : ℝ)) ^ 2 ≤ Real.log (protectStepScale (2 * t)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  rw [mul_pow, hvsq] at hL2
  have hT1 : 4 * exp (-Real.log (protectStepScale (2 * t)) ^ 8) ≤
      exp (-(1 / 40 * ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ))) := by
    calc 4 * exp (-Real.log (protectStepScale (2 * t)) ^ 8)
        ≤ exp 4 * exp (-Real.log (protectStepScale (2 * t)) ^ 8) :=
          mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (4 : ℝ)]) (exp_pos _).le
      _ = exp (4 + -Real.log (protectStepScale (2 * t)) ^ 8) := (Real.exp_add _ _).symm
      _ ≤ _ := exp_le_exp.2 (by linarith)
  -- the second error term
  have hK' : (K : ℝ) + 1 ≤ exp (6 + ((d : ℝ) + 2) * (t : ℝ) ^ (0.78 : ℝ)) := by
    rw [Real.exp_add]
    calc (K : ℝ) + 1 ≤ 6 * protectP₀ d t := hK
      _ ≤ exp 6 * protectP₀ d t :=
        mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (6 : ℝ)]) (exp_pos _).le
  have hD100 := pow_le_exp_natCast_mul (100 * d) (Nat.cast_nonneg _) hDexp
  have hc : ((100 * d : ℕ) : ℝ) = 100 * d := by norm_cast
  rw [hc] at hD100
  have hπ : π ^ 2 / 2 ≤ 8 := by
    have := pow_le_pow_left₀ pi_pos.le pi_le_four 2
    linarith
  have hS10 : ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10 ≤
      (protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ) := by
    have he : exp (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) * 0.1) ≤
        (protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ) := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (exp_pos _).le (exp_le_protectStepScale _) (by norm_num)
    have hq := sq_div_two_le_exp (y := 0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) * 0.1)
      (by positivity)
    have hsq : (0.144 * (t : ℝ) ^ (0.9 : ℝ)) ^ 2 ≤
        (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) * 0.1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow, hvsq] at hsq
    linarith
  have hinner : (protectStepScale (2 * t) : ℝ) ^ (100 * d) *
        exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) +
        exp (-(protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ)) ≤
      2 * exp (100 * d * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1)) *
        exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) := by
    have h1 := mul_le_mul_of_nonneg_right hD100
      (exp_pos (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10))).le
    have h2 : exp (-(protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ)) ≤
        exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) := exp_le_exp.2 (by linarith)
    have h3 : exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) ≤
        exp (100 * d * (0.8 * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) + 1)) *
          exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) :=
      le_mul_of_one_le_left (exp_pos _).le (one_le_exp (by positivity))
    linarith
  have hdu : (d : ℝ) * ((2 * t : ℕ) : ℝ) ^ (0.9 : ℝ) ≤ d * (1.9 * (t : ℝ) ^ (0.9 : ℝ)) :=
    mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg _)
  have hdv : (0 : ℝ) ≤ d * (t : ℝ) ^ (0.9 : ℝ) := by positivity
  exact two_mul_add_mul_le_exp (natCast_mul_succ_pow_le_exp A ht)
    (four_mul_add_one_pow_le_exp d hD1 hDexp) hK' hπ hinner (Nat.cast_nonneg _)
    (by positivity) (by positivity) (by positivity) hT1 (by linarith)

/-- For large `t`, with `s = 2 t`, `D` the scale at the size `s` and `K = ⌈4 P₀⌉`:
`C t^2 D^{2d+1} ≤ 2^K exp (-P₀ - t^{1.3})`, `(⌈D^{0.84}⌉ + B + 1)(K + 1) ≤ ⌊D / 8⌋`, and
`2 exp (-(log D)^8) + 2 (A t + 1)^{A t} (4 D + 1)^d (K + 1) (π^2 / 2)
(D^{100 d} exp (-s^{1.3} / 10) + exp (-D^{0.1})) ≤ exp (-s^{1.3} / 40)`. -/
theorem eventually_protectStep_moves (d B A : ℕ) {Cm : ℝ} (hCm : 0 < Cm) :
    ∀ᶠ t : ℕ in atTop, ∃ K : ℕ,
      Cm * (t : ℝ) ^ 2 * (protectStepScale (2 * t) : ℝ) ^ (2 * d + 1) ≤
          2 ^ K * Real.exp (-protectP₀ d t - (t : ℝ) ^ (1.3 : ℝ)) ∧
        (⌈(protectStepScale (2 * t) : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1) * (K + 1) ≤
          protectStepScale (2 * t) / 8 ∧
        2 * Real.exp (-Real.log (protectStepScale (2 * t)) ^ 8) +
            2 * ((A * t + 1) ^ (A * t) : ℕ) * ((4 * protectStepScale (2 * t) + 1) ^ d : ℕ) *
              (K + 1) * (Real.pi ^ 2 / 2 * ((protectStepScale (2 * t) : ℝ) ^ (100 * d) *
                Real.exp (-(((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ) / 10)) +
                Real.exp (-(protectStepScale (2 * t) : ℝ) ^ (0.1 : ℝ)))) ≤
          Real.exp (-(1 / 40 * ((2 * t : ℕ) : ℝ) ^ (1.3 : ℝ))) := by
  filter_upwards [protectStep_moves_first d hCm, protectStep_moves_second d B,
    protectStep_moves_third d A] with t h1 h2 h3
  have hP1 := one_le_protectP₀ d t
  have hK1 : 4 * protectP₀ d t ≤ ⌈4 * protectP₀ d t⌉₊ := Nat.le_ceil _
  have hK2 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 4 * protectP₀ d t)
  have hK3 : (⌈4 * protectP₀ d t⌉₊ : ℝ) + 1 ≤ 6 * protectP₀ d t := by linarith
  exact ⟨_, h1 _ hK1, h2 _ hK3, h3 _ hK3⟩

end SandpileBall
