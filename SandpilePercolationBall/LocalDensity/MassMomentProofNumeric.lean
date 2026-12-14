import SandpilePercolationBall.LocalDensity.PassLayer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerics of the estimate (massmoment)

The numerical conditions used in the proof of (massmoment) at scale `D`, all valid for `D`
large. With `P_D = (log D)^{C_P}`, `J = 100 (d + 1)` and `b = (log D)^{1.8}`:

* `P_D ≥ 4` and `P_D ≥ 4 B`, so that drops along bypasses of length `B` are at most `P_D W`;
* `⌈2 D^{0.84}⌉ + B + 1 ≤ ⌈4 D^{0.84}⌉`, so that bypasses of the candidates in
  `Q_{⌈2 D^{0.84}⌉}(x_*)` stay in `Q_{⌈4 D^{0.84}⌉}(x_*)`;
* `b ≤ (log D)^{1.9}`, the range of `(sinc)`;
* `2 e^b e^{-(C₂ + 1) D^d} ≤ e^{-C₂ D^d} / (2 · 5^d D^{d + J})` with `C₂ = 6 d 5^d`, so that the
  interval `|β| ≤ e^{-(C₂ + 1) D^d}` lies in `|β| ≤ W / (2 e^b)` for every level
  `W ≥ e^{-C₂ D^d} / (2 · 5^d D^{d + J})`;
* the final sum: `e^{-(log D)²/2} + e^{-(log D)²} + e^{-(log D)^8}
  + (4 D + 1)^d (π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}}) ≤ e^{-b / 2}`.

## Main statements

* `eventually_massMoment_numeric`: the numerical conditions for large `D`, in dimension
  `d ≥ 1`.
-/

open Filter Real

namespace SandpileBall

/-! ### Asymptotic comparisons -/

/-- For `a, b ≥ 0` and `s > 0`, eventually `a + b log x + (log x)^{1.8} ≤ x^s`. -/
private theorem eventually_add_mul_log_le_rpow {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < s) :
    ∀ᶠ x : ℝ in atTop, a + b * Real.log x + Real.log x ^ (1.8 : ℝ) ≤ x ^ s := by
  have hK : 0 < a + b + 1 := by linarith
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hs).bound (show (0 : ℝ) < 1 / (a + b + 1) by
    positivity)
  filter_upwards [ho, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_gt_atTop 0]
    with x hx hL hx0
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hsq := mul_le_mul_of_nonneg_left hx hK.le
  rw [← mul_assoc, mul_one_div_cancel hK.ne', one_mul] at hsq
  have h1 : Real.log x ≤ Real.log x ^ 2 := le_self_pow₀ hL (by norm_num)
  have h2 : 1 ≤ Real.log x ^ 2 := one_le_pow₀ hL
  have h3 : Real.log x ^ (1.8 : ℝ) ≤ Real.log x ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have h4 : a ≤ a * Real.log x ^ 2 := le_mul_of_one_le_right ha h2
  have h5 : b * Real.log x ≤ b * Real.log x ^ 2 := mul_le_mul_of_nonneg_left h1 hb
  linarith

/-- Eventually `L^{1.8} / 2 + 4 ≤ L² / 2`. -/
private theorem eventually_half_rpow_add_le_sq :
    ∀ᶠ L : ℝ in atTop, 1 / 2 * L ^ (1.8 : ℝ) + 4 ≤ 1 / 2 * L ^ 2 := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 0.2 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1.8 by norm_num)).eventually_ge_atTop 8,
    eventually_gt_atTop 0] with L h2 h8 hL
  have hsplit : L ^ 2 = L ^ (1.8 : ℝ) * L ^ (0.2 : ℝ) := by
    rw [← Real.rpow_add hL, ← Real.rpow_two]
    norm_num
  have := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ L ^ (1.8 : ℝ))
  linarith

/-- For `M ≥ 0`, eventually `M (L + 1) ≤ L^{1.8}`. -/
private theorem eventually_mul_add_one_le_rpow {M : ℝ} (hM : 0 ≤ M) :
    ∀ᶠ L : ℝ in atTop, M * (L + 1) ≤ L ^ (1.8 : ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 0.8 by norm_num)).eventually_ge_atTop
    (2 * M), eventually_ge_atTop 1] with L h hL
  have hsplit : L ^ (1.8 : ℝ) = L ^ (0.8 : ℝ) * L := by
    rw [← Real.rpow_add_one (by linarith : L ≠ 0)]
    norm_num
  have h1 := mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ L)
  have h2 := mul_le_mul_of_nonneg_left hL hM
  linarith

/-! ### The exponential comparison and the final sum -/

/-- If `x ≥ 1`, `d ≥ 1` and `3 + 4 d + (d + J) log x + b ≤ x`, then
`2 e^b e^{-(C + 1) x^d} ≤ e^{-C x^d} / (2 · 5^d x^{d + J})`. -/
private theorem massMoment_exp_gap {x b C : ℝ} {d J : ℕ} (hx : 1 ≤ x) (hd : 0 < d)
    (hkey : 3 + 4 * d + ((d + J : ℕ) : ℝ) * Real.log x + b ≤ x) :
    2 * Real.exp b * Real.exp (-((C + 1) * x ^ d)) ≤
      Real.exp (-(C * x ^ d)) / (2 * 5 ^ d * x ^ (d + J)) := by
  have hx0 : 0 < x := by linarith
  have hxd : x ≤ x ^ d := le_self_pow₀ hx hd.ne'
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have h5 : (5 : ℝ) ^ d ≤ Real.exp (d * 4) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) d
  have hxJ : x ^ (d + J) = Real.exp (((d + J : ℕ) : ℝ) * Real.log x) := by
    rw [Real.exp_nat_mul, Real.exp_log hx0]
  have hA : 2 * Real.exp b * (2 * 5 ^ d * x ^ (d + J)) ≤ Real.exp (x ^ d) := by
    calc 2 * Real.exp b * (2 * 5 ^ d * x ^ (d + J))
        = 4 * 5 ^ d * x ^ (d + J) * Real.exp b := by ring
      _ ≤ Real.exp 3 * Real.exp (d * 4) * Real.exp (((d + J : ℕ) : ℝ) * Real.log x) *
          Real.exp b := by
          rw [hxJ]
          gcongr
      _ = Real.exp (3 + d * 4 + ((d + J : ℕ) : ℝ) * Real.log x + b) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp (x ^ d) := Real.exp_le_exp.mpr (by linarith)
  have hK : 0 < 2 * (5 : ℝ) ^ d * x ^ (d + J) := by positivity
  have hsplit : Real.exp (-((C + 1) * x ^ d)) =
      Real.exp (-(C * x ^ d)) * Real.exp (-(x ^ d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [le_div_iff₀ hK]
  calc 2 * Real.exp b * Real.exp (-((C + 1) * x ^ d)) * (2 * 5 ^ d * x ^ (d + J))
      = 2 * Real.exp b * (2 * 5 ^ d * x ^ (d + J)) * Real.exp (-(x ^ d)) *
          Real.exp (-(C * x ^ d)) := by
        rw [hsplit]
        ring
    _ ≤ Real.exp (x ^ d) * Real.exp (-(x ^ d)) * Real.exp (-(C * x ^ d)) := by gcongr
    _ = Real.exp (-(C * x ^ d)) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- The final sum is at most `e^{-b/2}`, where `x = e^L`, `L ≥ 1` and `b = L^{1.8}`, as soon
as `b / 2 + 4 ≤ L² / 2`, `(202 d + 22)(L + 1) ≤ b` and `4 d + 11 + d L + b ≤ x^{0.1}`. -/
private theorem massMoment_sum_le {x L : ℝ} (d : ℕ) (hx : 1 ≤ x) (hxL : Real.exp L = x)
    (hL : 1 ≤ L) (h1 : 1 / 2 * L ^ (1.8 : ℝ) + 4 ≤ 1 / 2 * L ^ 2)
    (h2 : (202 * d + 22) * (L + 1) ≤ L ^ (1.8 : ℝ))
    (h3 : 4 * d + 11 + d * L + L ^ (1.8 : ℝ) ≤ x ^ (0.1 : ℝ)) :
    Real.exp (-(1 / 2) * L ^ 2) + Real.exp (-(L ^ 2)) + Real.exp (-L ^ 8) +
        (2 * (2 * x) + 1) ^ d * (π ^ 2 / 2 * (x ^ (100 * d) *
          Real.exp (-(L ^ (1.8 : ℝ))) + Real.exp (-x ^ (0.1 : ℝ)))) ≤
      Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) := by
  have hu0 : 0 ≤ L ^ (1.8 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hE : 5 * Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) ≤
      Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) := by
    have h54 : 5 * Real.exp (-4) ≤ 1 := by
      calc 5 * Real.exp (-4) ≤ Real.exp 4 * Real.exp (-4) := by
            gcongr
            linarith [Real.add_one_le_exp 4]
        _ = 1 := by
            rw [← Real.exp_add]
            norm_num
    rw [sub_eq_add_neg, Real.exp_add]
    calc 5 * (Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) * Real.exp (-4))
        = Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) * (5 * Real.exp (-4)) := by ring
      _ ≤ Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) * 1 := by gcongr
      _ = Real.exp (-(1 / 2 * L ^ (1.8 : ℝ))) := mul_one _
  have hP : (2 * (2 * x) + 1) ^ d ≤ Real.exp (d * (4 + L)) := by
    rw [Real.exp_nat_mul]
    refine pow_le_pow_left₀ (by linarith) ?_ d
    rw [Real.exp_add, hxL]
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hc : π ^ 2 / 2 ≤ Real.exp 7 := by
    have hπ : π ^ 2 ≤ 4 ^ 2 := pow_le_pow_left₀ Real.pi_pos.le Real.pi_le_four 2
    linarith [Real.add_one_le_exp 7]
  have hx100 : x ^ (100 * d) = Real.exp (((100 * d : ℕ) : ℝ) * L) := by
    rw [Real.exp_nat_mul, hxL]
  have t1 : Real.exp (-(1 / 2) * L ^ 2) ≤ Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) :=
    Real.exp_le_exp.mpr (by linarith)
  have t2 : Real.exp (-(L ^ 2)) ≤ Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) :=
    Real.exp_le_exp.mpr (by linarith [sq_nonneg L])
  have t3 : Real.exp (-L ^ 8) ≤ Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) :=
    Real.exp_le_exp.mpr (by linarith [pow_le_pow_right₀ hL (show 2 ≤ 8 by norm_num)])
  have t4 : (2 * (2 * x) + 1) ^ d * (π ^ 2 / 2 * (x ^ (100 * d) *
      Real.exp (-(L ^ (1.8 : ℝ))))) ≤ Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) := by
    rw [hx100]
    calc _ ≤ Real.exp (d * (4 + L)) * (Real.exp 7 * (Real.exp (((100 * d : ℕ) : ℝ) * L) *
          Real.exp (-(L ^ (1.8 : ℝ))))) := by gcongr
      _ = Real.exp (d * (4 + L) + (7 + (((100 * d : ℕ) : ℝ) * L + -(L ^ (1.8 : ℝ))))) := by
          simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by push_cast; linarith)
  have t5 : (2 * (2 * x) + 1) ^ d * (π ^ 2 / 2 * Real.exp (-x ^ (0.1 : ℝ))) ≤
      Real.exp (-(1 / 2 * L ^ (1.8 : ℝ)) - 4) := by
    calc _ ≤ Real.exp (d * (4 + L)) * (Real.exp 7 * Real.exp (-x ^ (0.1 : ℝ))) := by gcongr
      _ = Real.exp (d * (4 + L) + (7 + -x ^ (0.1 : ℝ))) := by simp only [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  linarith

/-! ### The numerical conditions -/

/-- **Numerics of (massmoment).** For natural numbers `d ≥ 1`, `B` and `C_P > 0`, for all
large `D`:
`D ≥ 2`; `(log D)^{C_P} ≥ 4` and `≥ 4 B`; `D^{0.84} ≥ 1`;
`⌈2 D^{0.84}⌉ + B + 1 ≤ ⌈4 D^{0.84}⌉`; `(log D)^{1.8} ≤ (log D)^{1.9}`;
`2 e^{(log D)^{1.8}} e^{-(6 d 5^d + 1) D^d} ≤ e^{-6 d 5^d D^d} / (2 · 5^d D^{d + J})` with
`J = 100 (d + 1)`; and
`e^{-(log D)²/2} + e^{-(log D)²} + e^{-(log D)^8}
  + (4 D + 1)^d (π² / 2) (D^{100 d} e^{-(log D)^{1.8}} + e^{-D^{0.1}}) ≤ e^{-(log D)^{1.8} / 2}`.
-/
theorem eventually_massMoment_numeric (d B : ℕ) (hd : 0 < d) {CP : ℝ} (hCP : 0 < CP) :
    ∀ᶠ D : ℕ in atTop, 2 ≤ D ∧ 4 ≤ Real.log D ^ CP ∧ 4 * (B : ℝ) ≤ Real.log D ^ CP ∧
      1 ≤ (D : ℝ) ^ (0.84 : ℝ) ∧
      ⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1 ≤ ⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ ∧
      Real.log D ^ (1.8 : ℝ) ≤ Real.log D ^ (1.9 : ℝ) ∧
      2 * Real.exp (Real.log D ^ (1.8 : ℝ)) * Real.exp (-((6 * d * 5 ^ d + 1) * (D : ℝ) ^ d)) ≤
        Real.exp (-(6 * d * 5 ^ d * (D : ℝ) ^ d)) /
          (2 * 5 ^ d * (D : ℝ) ^ (d + passExponent d)) ∧
      Real.exp (-(1 / 2) * Real.log D ^ 2) + Real.exp (-(Real.log D ^ 2)) +
          Real.exp (-Real.log D ^ 8) +
          (((2 * (2 * D) + 1) ^ d : ℕ) : ℝ) * (π ^ 2 / 2 * ((D : ℝ) ^ (100 * d) *
            Real.exp (-(Real.log D ^ (1.8 : ℝ))) + Real.exp (-(D : ℝ) ^ (0.1 : ℝ)))) ≤
        Real.exp (-(1 / 2 * Real.log D ^ (1.8 : ℝ))) := by
  have hP : ∀ᶠ x : ℝ in atTop, max 4 (4 * (B : ℝ)) ≤ Real.log x ^ CP :=
    Real.tendsto_log_atTop.eventually ((tendsto_rpow_atTop hCP).eventually_ge_atTop _)
  have hc : ∀ᶠ x : ℝ in atTop, (B : ℝ) + 2 ≤ x ^ (0.84 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have hL : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h1 : ∀ᶠ x : ℝ in atTop, 1 / 2 * Real.log x ^ (1.8 : ℝ) + 4 ≤ 1 / 2 * Real.log x ^ 2 :=
    Real.tendsto_log_atTop.eventually eventually_half_rpow_add_le_sq
  have h2 : ∀ᶠ x : ℝ in atTop,
      (202 * d + 22) * (Real.log x + 1) ≤ Real.log x ^ (1.8 : ℝ) :=
    Real.tendsto_log_atTop.eventually (eventually_mul_add_one_le_rpow (by positivity))
  have h3 := eventually_add_mul_log_le_rpow (a := 4 * d + 11) (b := d) (s := 0.1)
    (by positivity) (by positivity) (by norm_num)
  have h7 := eventually_add_mul_log_le_rpow (a := 3 + 4 * d)
    (b := ((d + passExponent d : ℕ) : ℝ)) (s := 1) (by positivity) (by positivity) one_pos
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
    (hP.and (hc.and (hL.and (h1.and (h2.and (h3.and (h7.and (eventually_ge_atTop 1))))))))]
    with D hD2 ⟨hPD, hcD, hLD, h1D, h2D, h3D, h7D, hD1⟩
  refine ⟨hD2, le_trans (le_max_left _ _) hPD, le_trans (le_max_right _ _) hPD,
    Real.one_le_rpow hD1 (by norm_num), ?_, Real.rpow_le_rpow_of_exponent_le hLD (by norm_num),
    ?_, ?_⟩
  · have hy0 : 0 ≤ (D : ℝ) ^ (0.84 : ℝ) := Real.rpow_nonneg (by linarith) _
    have hlt : ((⌈2 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ + B + 1 : ℕ) : ℝ) <
        (⌈4 * (D : ℝ) ^ (0.84 : ℝ)⌉₊ : ℝ) := by
      push_cast
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * (D : ℝ) ^ (0.84 : ℝ)),
        Nat.le_ceil (4 * (D : ℝ) ^ (0.84 : ℝ)), Nat.cast_nonneg (α := ℝ) B]
    exact (Nat.cast_lt.mp hlt).le
  · rw [Real.rpow_one] at h7D
    exact massMoment_exp_gap hD1 hd (by linarith)
  · rw [show (((2 * (2 * D) + 1) ^ d : ℕ) : ℝ) = (2 * (2 * (D : ℝ)) + 1) ^ d by push_cast; ring]
    exact massMoment_sum_le d hD1 (Real.exp_log (by linarith)) hLD h1D h2D h3D

end SandpileBall
