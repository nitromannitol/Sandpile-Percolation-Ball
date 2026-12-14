import SandpilePercolationBall.LocalDensity.ListCatchScale
import SandpilePercolationBall.LocalDensity.PropTestLower

/-!
# Asymptotics for the numerical conditions of the majorants of the lists

At the scale `L = log R`, the logarithm `x = log D` of the scale of a list satisfies
`0.75 L^{0.612} ≤ x ≤ 1.5 L^{0.612} + 1`. This file collects the elementary asymptotic
inequalities, in terms of `L` and `D`, behind `ListMajNumeric`.

## Main definitions

* `LogScale`: the bounds `0.75 L^{0.612} ≤ log D ≤ 1.5 L^{0.612} + 1` with `1 ≤ L`.
-/

open Filter Topology

namespace SandpileBall

/-- `c₁ L^a + c₂ ≤ κ L^b` for large `L`, if `0 ≤ a < b` and `0 < κ`. -/
theorem eventually_mul_rpow_add_le {a b : ℝ} (c₁ c₂ : ℝ) {κ : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hκ : 0 < κ) : ∀ᶠ L : ℝ in atTop, c₁ * L ^ a + c₂ ≤ κ * L ^ b := by
  have h : Tendsto (fun L : ℝ => L ^ (b - a)) atTop atTop := tendsto_rpow_atTop (by linarith)
  filter_upwards [h.eventually_ge_atTop ((|c₁| + |c₂|) / κ), eventually_ge_atTop 1] with L hL hL1
  have h1 : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha
  have hb : L ^ b = L ^ a * L ^ (b - a) := by
    rw [← Real.rpow_add (by linarith), add_sub_cancel]
  have h2 : |c₁| + |c₂| ≤ κ * L ^ (b - a) := by
    rwa [div_le_iff₀ hκ, mul_comm] at hL
  have h3 : c₁ * L ^ a ≤ |c₁| * L ^ a :=
    mul_le_mul_of_nonneg_right (le_abs_self c₁) (by linarith)
  have h4 : c₂ ≤ |c₂| * L ^ a := (le_abs_self c₂).trans (le_mul_of_one_le_right (abs_nonneg _) h1)
  calc c₁ * L ^ a + c₂ ≤ |c₁| * L ^ a + |c₂| * L ^ a := by linarith
    _ = (|c₁| + |c₂|) * L ^ a := by ring
    _ ≤ κ * L ^ (b - a) * L ^ a := mul_le_mul_of_nonneg_right h2 (by linarith)
    _ = κ * L ^ b := by rw [hb]; ring

/-- `c L ≤ exp (a L^{0.612})` for large `L`, if `0 < a`. -/
theorem eventually_mul_le_exp_rpow_of_pos (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, c * L ≤ Real.exp (a * L ^ (0.612 : ℝ)) := by
  have h : Tendsto (fun L : ℝ => L ^ (0.612 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  filter_upwards [h.eventually_ge_atTop (6 * |c| / a ^ 3), eventually_ge_atTop 1] with L hu hL1
  set u := L ^ (0.612 : ℝ) with hu_def
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hLu : L ≤ u ^ 2 := le_rpow_sq hL1 (by norm_num)
  have hexp := Real.pow_div_factorial_le_exp (x := a * u) (by positivity) 3
  have h4 : 6 * |c| ≤ a ^ 3 * u := by
    rw [div_le_iff₀ (pow_pos ha 3)] at hu
    linarith
  have h5 : c * L ≤ |c| * u ^ 2 :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)).trans
      (mul_le_mul_of_nonneg_left hLu (abs_nonneg c))
  have h6 : |c| * u ^ 2 ≤ (a * u) ^ 3 / (Nat.factorial 3 : ℝ) := by
    have : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [this, le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left h4 (sq_nonneg u)
    nlinarith
  exact h5.trans (h6.trans hexp)

/-- `c ≤ L^{0.612}` for large `L`. -/
theorem eventually_le_rpow_zero_six (c : ℝ) : ∀ᶠ L : ℝ in atTop, c ≤ L ^ (0.612 : ℝ) :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.612)).eventually_ge_atTop c

/-- The bounds `0.75 L^{0.612} ≤ log D ≤ 1.5 L^{0.612} + 1` at `L ≥ 1`. -/
structure LogScale (L : ℝ) (D : ℕ) : Prop where
  one_le : 1 ≤ L
  lo : 0.75 * L ^ (0.612 : ℝ) ≤ Real.log D
  hi : Real.log D ≤ 1.5 * L ^ (0.612 : ℝ) + 1

namespace LogScale

variable {L : ℝ} {D : ℕ}

theorem rpow_pos (s : LogScale L D) : 0 < L ^ (0.612 : ℝ) :=
  Real.rpow_pos_of_pos (by linarith [s.one_le]) _

theorem log_pos (s : LogScale L D) : 0 < Real.log D := by
  linarith [s.lo, s.rpow_pos]

theorem pos (s : LogScale L D) : (0 : ℝ) < D := by
  rcases Nat.eq_zero_or_pos D with h | h
  · have := s.log_pos
    simp [h] at this
  · exact_mod_cast h

theorem exp_log (s : LogScale L D) : Real.exp (Real.log D) = D := Real.exp_log s.pos

theorem one_le_D (s : LogScale L D) : (1 : ℝ) ≤ D := by
  rw [← s.exp_log]
  exact Real.one_le_exp s.log_pos.le

theorem pow_eq (s : LogScale L D) (n : ℕ) : (D : ℝ) ^ n = Real.exp (n * Real.log D) := by
  rw [Real.exp_nat_mul, s.exp_log]

theorem rpow_u_le (s : LogScale L D) : L ^ (0.612 : ℝ) ≤ L ^ (0.884 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_le s.one_le (by norm_num)

theorem hi_w (s : LogScale L D) : Real.log D ≤ 1.5 * L ^ (0.884 : ℝ) + 1 := by
  linarith [s.hi, s.rpow_u_le]

theorem rpow_log_ge (s : LogScale L D) {a : ℝ} (ha : 0 ≤ a) :
    0.75 ^ a * (L ^ (0.612 : ℝ)) ^ a ≤ Real.log D ^ a := by
  rw [← Real.mul_rpow (by norm_num) s.rpow_pos.le]
  exact Real.rpow_le_rpow (by linarith [s.rpow_pos]) s.lo ha

theorem lower_pow (s : LogScale L D) {a : ℝ} (ha : 0 ≤ a) :
    0.75 ^ a * L ^ (0.612 * a) ≤ Real.log D ^ a := by
  rw [Real.rpow_mul (by linarith [s.one_le])]
  exact s.rpow_log_ge ha

theorem pow_le_rpow (s : LogScale L D) {C : ℝ} (n : ℕ) (hC : (n : ℝ) ≤ C) :
    (D : ℝ) ^ n ≤ (D : ℝ) ^ C := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le s.one_le_D hC

theorem ge (s : LogScale L D) {M : ℝ} (hM : 0 < M) (h : Real.log M ≤ 0.75 * L ^ (0.612 : ℝ)) :
    M ≤ D :=
  (Real.log_le_log_iff hM s.pos).1 (h.trans s.lo)

theorem exp_eq (s : LogScale L D) {P S : ℝ} (k : ℕ) :
    Real.exp (-P - S) / (2 * (D : ℝ)) ^ k =
      Real.exp (-(P + S + k * (Real.log 2 + Real.log D))) := by
  have h2 : (2 * (D : ℝ)) ^ k = Real.exp (k * (Real.log 2 + Real.log D)) := by
    rw [← Real.log_mul (by norm_num) s.pos.ne', Real.exp_nat_mul,
      Real.exp_log (by have := s.pos; positivity)]
  rw [h2, ← Real.exp_sub]
  congr 1
  ring

theorem lower_le (s : LogScale L D) {P S : ℝ} (k : ℕ) (hS : S ≤ L ^ (0.884 : ℝ)) :
    P + S + k * (Real.log 2 + Real.log D) ≤
      (k * 1.5 + 1) * L ^ (0.884 : ℝ) + (P + 2 * k) := by
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := mul_le_mul_of_nonneg_left (add_le_add h2 s.hi_w) (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith

end LogScale

/-! ### Conditions on `D` alone -/

/-- `M ≤ D` for large `L`. -/
theorem eventually_ge_of_logScale (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → M ≤ D := by
  filter_upwards [eventually_le_rpow_zero_six (4 / 3 * Real.log (max M 1))] with L hL D s
  have h1 : (0 : ℝ) < max M 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  exact (le_max_left M 1).trans (s.ge h1 (by linarith))

/-- `c ≤ D^a` for large `L`, if `0 < a`. -/
theorem eventually_le_rpow_of_logScale (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → c ≤ (D : ℝ) ^ a := by
  filter_upwards [eventually_ge_of_logScale ((max c 1) ^ (1 / a))] with L hL D s
  have hc : (0 : ℝ) < max c 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h := Real.rpow_le_rpow (by positivity) (hL D s) ha.le
  rw [← Real.rpow_mul hc.le, one_div_mul_cancel ha.ne', Real.rpow_one] at h
  exact (le_max_left c 1).trans h

/-- The step of the annuli: `8 I L₀ ≤ D`. -/
theorem eventually_band_le :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D →
      8 * (⌊(D : ℝ) ^ (0.02 : ℝ)⌋₊ * ⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊) ≤ D := by
  filter_upwards [eventually_le_rpow_of_logScale 40 (by norm_num : (0 : ℝ) < 0.13)] with L hL D s
  have h40 := hL D s
  have hD0 := s.pos
  have hab : (D : ℝ) ^ (0.02 : ℝ) * (D : ℝ) ^ (0.85 : ℝ) * (D : ℝ) ^ (0.13 : ℝ) = D := by
    rw [← Real.rpow_add hD0, ← Real.rpow_add hD0]
    norm_num
  have ha0 : 0 ≤ (D : ℝ) ^ (0.02 : ℝ) := Real.rpow_nonneg hD0.le _
  have hb1 : 1 ≤ (D : ℝ) ^ (0.85 : ℝ) := Real.one_le_rpow s.one_le_D (by norm_num)
  have hfl : (⌊(D : ℝ) ^ (0.02 : ℝ)⌋₊ : ℝ) ≤ (D : ℝ) ^ (0.02 : ℝ) := Nat.floor_le ha0
  have hce : (⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊ : ℝ) ≤ 5 * (D : ℝ) ^ (0.85 : ℝ) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * (D : ℝ) ^ (0.85 : ℝ) by linarith)
    linarith
  have h1 := mul_le_mul hfl hce (Nat.cast_nonneg _) ha0
  have h2 := mul_le_mul_of_nonneg_right h40
    (mul_nonneg ha0 (by linarith : 0 ≤ (D : ℝ) ^ (0.85 : ℝ)))
  have h3 : ((8 * (⌊(D : ℝ) ^ (0.02 : ℝ)⌋₊ * ⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊) : ℕ) : ℝ) ≤ D := by
    push_cast
    linarith
  exact_mod_cast h3

/-- The signals fit in the step of the annuli. -/
theorem eventually_signal_le (B : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D →
      ⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + (B + 5) + 1 ≤ ⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊ := by
  filter_upwards [eventually_le_rpow_of_logScale ((B + 7) / 3) (by norm_num : (0 : ℝ) < 0.85)]
    with L hL D s
  have h1 := hL D s
  have hle : (D : ℝ) ^ (0.84 : ℝ) ≤ (D : ℝ) ^ (0.85 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le s.one_le_D (by norm_num)
  have hc0 : 0 ≤ (D : ℝ) ^ (0.84 : ℝ) := Real.rpow_nonneg s.pos.le _
  have hc := Nat.ceil_lt_add_one hc0
  have hb := Nat.le_ceil (4 * (D : ℝ) ^ (0.85 : ℝ))
  have h3 : ((⌈(D : ℝ) ^ (0.84 : ℝ)⌉₊ + (B + 5) + 1 : ℕ) : ℝ) ≤
      ⌈4 * (D : ℝ) ^ (0.85 : ℝ)⌉₊ := by
    push_cast
    linarith
  exact_mod_cast h3

/-- The inequality `1 ≤ (log D)^C` for large `L`. -/
theorem eventually_one_le_polylog {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → 1 ≤ Real.log D ^ C := by
  filter_upwards [eventually_le_rpow_zero_six (4 / 3)] with L hL D s
  exact Real.one_le_rpow (by linarith [s.lo]) hC

/-- `log D ≤ L^{0.7}` for large `L`. -/
theorem eventually_log_D_le :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → Real.log D ≤ L ^ (0.7 : ℝ) := by
  filter_upwards [eventually_mul_rpow_add_le (1.5 : ℝ) 1 (a := 0.612) (b := 0.7) (κ := 1)
    (by norm_num) (by norm_num) one_pos] with L hL D s
  linarith [s.hi]

/-- The bound `N A M ≤ D^C` for `N ≤ 2 L`, `C ≥ 3`. -/
theorem eventually_norm_le {A M C : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hC : 3 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (N : ℝ), LogScale L D → N ≤ 2 * L → N * A * M ≤ (D : ℝ) ^ C := by
  filter_upwards [eventually_mul_le_exp_rpow_of_pos (2 * (A * M)) (a := 2.25) (by norm_num)]
    with L hL D N s hN
  have h1 : N * A * M ≤ 2 * (A * M) * L := by
    have := mul_le_mul_of_nonneg_right hN (mul_nonneg hA hM)
    linarith
  have h2 : Real.exp (2.25 * L ^ (0.612 : ℝ)) ≤ (D : ℝ) ^ 3 := by
    rw [s.pow_eq]
    apply Real.exp_le_exp.2
    push_cast
    linarith [s.lo]
  exact h1.trans (hL.trans (h2.trans (s.pow_le_rpow 3 (by push_cast; linarith))))

/-- The bound `T (2 d D² + m) ≤ D^C` for `C ≥ 3`. -/
theorem eventually_slope_le {T C : ℝ} (m d : ℕ) (hT : 0 ≤ T) (hC : 3 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → T * (2 * d * (D : ℝ) ^ 2 + m) ≤ (D : ℝ) ^ C := by
  filter_upwards [eventually_ge_of_logScale (T * (2 * d + m))] with L hL D s
  have hD := hL D s
  have h1 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := one_le_pow₀ s.one_le_D
  have h2 : (m : ℝ) ≤ m * (D : ℝ) ^ 2 := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
  have h3 := mul_le_mul_of_nonneg_left
    (show 2 * d * (D : ℝ) ^ 2 + m ≤ (2 * d + m) * (D : ℝ) ^ 2 by linarith) hT
  have h4 : T * (2 * d + m) * (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 3 := by
    calc T * (2 * d + m) * (D : ℝ) ^ 2 ≤ D * (D : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = (D : ℝ) ^ 3 := by ring
  exact (h3.trans (by linarith)).trans (h4.trans (s.pow_le_rpow 3 (by push_cast; linarith)))

/-- The bound `(B + 1) (32 (N A + 1)) ≤ (log D)^C` for `N ≤ 2 L`, `C ≥ 3`. -/
theorem eventually_rank_le {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 3 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (N : ℝ), LogScale L D → 0 ≤ N → N ≤ 2 * L →
      (B + 1) * (32 * (N * A + 1)) ≤ Real.log D ^ C := by
  filter_upwards [eventually_mul_rpow_add_le (64 * A * (B + 1)) (32 * (B + 1)) (a := 1)
    (b := 0.612 * 3) (κ := 0.75 ^ (3 : ℝ)) (by norm_num) (by norm_num) (by positivity),
    eventually_le_rpow_zero_six (4 / 3)] with L hL hL1 D N s hN0 hN
  rw [Real.rpow_one] at hL
  have hx1 : 1 ≤ Real.log D := by linarith [s.lo]
  have h1 : (B + 1) * (32 * (N * A + 1)) ≤ 64 * A * (B + 1) * L + 32 * (B + 1) := by
    have := mul_le_mul_of_nonneg_right hN hA
    have h2 := mul_le_mul_of_nonneg_left (show N * A + 1 ≤ 2 * L * A + 1 by linarith)
      (by linarith : 0 ≤ B + 1)
    nlinarith
  have h3 := s.lower_pow (a := 3) (by norm_num)
  have h4 : Real.log D ^ (3 : ℝ) ≤ Real.log D ^ C :=
    Real.rpow_le_rpow_of_exponent_le hx1 hC
  linarith

/-- The tangent estimate `C_tan R^{1-γ} + G d D² B (C_reg (log D)^k) ≤ C R^{1-γ}`. -/
theorem eventually_tangent {Ctan C G Creg γ : ℝ} (B d k : ℕ) (hγ : γ < 1) (hC : Ctan + 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (D : ℕ) (R : ℝ), LogScale L D → Real.exp L = R →
      Ctan * R ^ (1 - γ) + G * (d * (D : ℝ) ^ 2) * (B * (Creg * Real.log D ^ k)) ≤
        C * R ^ (1 - γ) := by
  set c : ℝ := |G| * d * B * |Creg| with hc
  have hc0 : 0 ≤ c := by positivity
  filter_upwards [eventually_mul_rpow_add_le ((2 + k) * 1.5) (c + (2 + k)) (a := 0.612) (b := 1)
    (κ := 1 - γ) (by norm_num) (by norm_num) (by linarith)] with L hL D R s hR
  rw [Real.rpow_one] at hL
  have hRpos : 0 < R := hR ▸ Real.exp_pos L
  have hE : R ^ (1 - γ) = Real.exp ((1 - γ) * L) := by
    rw [Real.rpow_def_of_pos hRpos, ← hR, Real.log_exp, mul_comm]
  have hx0 := s.log_pos.le
  have hX : G * (d * (D : ℝ) ^ 2) * (B * (Creg * Real.log D ^ k)) ≤
      c * (D : ℝ) ^ 2 * Real.log D ^ k := by
    calc G * (d * (D : ℝ) ^ 2) * (B * (Creg * Real.log D ^ k))
        ≤ |G * (d * (D : ℝ) ^ 2) * (B * (Creg * Real.log D ^ k))| := le_abs_self _
      _ = c * (D : ℝ) ^ 2 * Real.log D ^ k := by
          have e1 : |(d : ℝ)| = d := abs_of_nonneg (Nat.cast_nonneg d)
          have e2 : |(D : ℝ) ^ 2| = (D : ℝ) ^ 2 := abs_of_nonneg (by positivity)
          have e3 : |(B : ℝ)| = B := abs_of_nonneg (Nat.cast_nonneg B)
          have e4 : |Real.log D ^ k| = Real.log D ^ k := abs_of_nonneg (pow_nonneg hx0 k)
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, e1, e2, e3, e4, hc]
          ring
  have hpow : Real.log D ^ k ≤ Real.exp (k * Real.log D) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hx0 (by linarith [Real.add_one_le_exp (Real.log D)]) k
  have hcexp : c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have hX2 : c * (D : ℝ) ^ 2 * Real.log D ^ k ≤ Real.exp (c + 2 * Real.log D + k * Real.log D) := by
    have hD2 : (D : ℝ) ^ 2 = Real.exp (2 * Real.log D) := by
      have := s.pow_eq 2
      push_cast at this
      exact this
    rw [Real.exp_add, Real.exp_add, hD2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcexp (by positivity)) hpow
      (pow_nonneg hx0 k) (by positivity)
  have hexp : c + 2 * Real.log D + k * Real.log D ≤ (1 - γ) * L := by
    have := mul_le_mul_of_nonneg_left s.hi (by positivity : (0 : ℝ) ≤ 2 + k)
    linarith
  have hXE : G * (d * (D : ℝ) ^ 2) * (B * (Creg * Real.log D ^ k)) ≤ R ^ (1 - γ) := by
    rw [hE]
    exact hX.trans (hX2.trans (Real.exp_le_exp.2 hexp))
  have hE0 : 0 ≤ R ^ (1 - γ) := Real.rpow_nonneg hRpos.le _
  have := mul_le_mul_of_nonneg_right hC hE0
  linarith

/-- `L ≤ (log D)^{1.8}` for large `L`. -/
theorem eventually_log_R_le :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, LogScale L D → L ≤ Real.log D ^ (1.8 : ℝ) := by
  filter_upwards [eventually_mul_rpow_add_le (1 : ℝ) 0 (a := 1) (b := 0.612 * 1.8)
    (κ := 0.75 ^ (1.8 : ℝ)) (by norm_num) (by norm_num) (by positivity)] with L hL D s
  rw [Real.rpow_one] at hL
  linarith [s.lower_pow (a := 1.8) (by norm_num)]

end SandpileBall
