import SandpilePercolationBall.Percolation.CancelReveal
import SandpilePercolationBall.Green.MultiFlipPacking
import SandpilePercolationBall.Green.SlotsRegime

/-!
# The scale regime of the cancellation step

Section 5 of the proof. For a large integer `D` let `d₀ = ⌈D^{0.04}⌉` be the mesh spacing,
`Diam = 2 √d D²` the diameter of the cube `Q_{D²}`, `P_D = (log D)^{C_P}` the polylogarithmic
threshold and `ρ = meshBound d d₀ Diam = 2^{d+1} 6^d (2 + 2 log (Diam / d₀)) d₀^{-d}` the bound on
the row sums of the mesh kernel. Since `d₀ ≥ D^{0.04}`, `d₀ ≤ Diam ≤ D⁴` and `d ≥ 2`,
`0 ≤ ρ ≤ 2^{d+1} 6^d 10 log D / D^{0.08}` (`meshBound_le_div`). Every polylogarithmic multiple
of `ρ` is therefore below any fixed power `D^{-ε}` with `ε < 0.08`, and `exists_mesh_regime`
collects the resulting comparisons used in the cancellation step, uniformly over
`0 ≤ P ≤ C_k P_D²`. All the exponents involved are multiples of `1/200`; the proof writes the
powers of `D` as natural powers of `v = D^{1/200}`, so that `ρ ≤ 2^{d+1} 6^d 10 log D / v^{16}`,
`d₀^{-d} ≤ v^{-16}`, `Diam^{1/128} ≤ v^7` and `D^{-3/40} = v^{-15}`.

The second statement, `exists_band_regime`, transfers the band
`D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})` to `T G` when `W / (C₅ P_D²) ≤ G ≤ C₅ P_D^d W`. Taking
logarithms, `log (T G) = log (T W) + log (G / W)` with
`-log C₅ - 2 C_P log log D ≤ log (G / W) ≤ log C₅ + d C_P log log D`, and `|log C₅| ≤ log log D`
for large `D`. For `d ≥ 1` also `T G ≥ D^{100 d} / (C₅ P_D²) ≥ 1` for large `D`; this fails for
`d = 0`.

## Main statements

* `SandpileBall.meshBound_le_div`: `0 ≤ meshBound n d₀ Diam ≤ 2^{n+1} 6^n 10 log x / V` when
  `1 ≤ d₀ ≤ Diam ≤ x⁴` and `V ≤ d₀^n`.
* `SandpileBall.exists_mesh_regime`: the comparisons of the mesh regime.
* `SandpileBall.exists_band_regime`: the band for `T G`.
-/

open Real Filter

namespace SandpileBall

/-- `x^{j / 200} = (x^{1/200})^j`. -/
private lemma rpow_eq_twoHundredth_pow {x : ℝ} (hx : 0 ≤ x) (j : ℕ) {a : ℝ}
    (ha : a = 0.005 * j) : x ^ a = (x ^ (0.005 : ℝ)) ^ j := by
  rw [ha, rpow_mul_natCast hx]

/-- `L^{C k + 1} = L (L^C)^k` for `L > 0`. -/
private lemma rpow_mul_natCast_add_one {L : ℝ} (hL : 0 < L) (C : ℝ) (k : ℕ) :
    L ^ (C * k + 1) = L * (L ^ C) ^ k := by
  rw [rpow_add hL, rpow_one, rpow_mul hL.le, rpow_natCast, mul_comm]

/-- If `X ≤ C W / V` and `(a C / b) W ≤ V` with `a ≥ 0` and `b, V > 0`, then `a X ≤ b`. -/
private lemma mul_le_of_le_mul_div {X C W V a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hV : 0 < V)
    (hX : X ≤ C * W / V) (h : a * C / b * W ≤ V) : a * X ≤ b := by
  calc a * X ≤ a * (C * W / V) := mul_le_mul_of_nonneg_left hX ha
    _ = b * (a * C / b * W) / V := by field_simp
    _ ≤ b * V / V := by gcongr
    _ = b := by field_simp

/-- **The mesh bound.** If `1 ≤ d₀ ≤ Diam ≤ x⁴`, `1 ≤ log x` and `0 < V ≤ d₀^n`, then
`0 ≤ meshBound n d₀ Diam ≤ 2^{n+1} 6^n 10 log x / V`. -/
theorem meshBound_le_div {n : ℕ} {d₀ Diam x V : ℝ} (hd₀ : 1 ≤ d₀) (hdD : d₀ ≤ Diam)
    (hDx : Diam ≤ x ^ 4) (hL : 1 ≤ log x) (hV : 0 < V) (hVd : V ≤ d₀ ^ n) :
    0 ≤ meshBound n d₀ Diam ∧ meshBound n d₀ Diam ≤ 2 ^ (n + 1) * 6 ^ n * 10 * log x / V := by
  have hD0 : 0 < Diam := by linarith
  have hl0 : 0 ≤ log (Diam / d₀) := log_nonneg ((one_le_div (by linarith)).2 hdD)
  have hl1 : log (Diam / d₀) ≤ 4 * log x := by
    calc log (Diam / d₀) ≤ log (x ^ 4) :=
          log_le_log (div_pos hD0 (by linarith)) ((div_le_self hD0.le hd₀).trans hDx)
      _ = 4 * log x := by rw [log_pow]; norm_num
  have hn : 0 ≤ 6 ^ n * (2 + 2 * log (Diam / d₀)) := mul_nonneg (by positivity) (by linarith)
  unfold meshBound
  refine ⟨mul_nonneg (by positivity) (div_nonneg hn (by positivity)), ?_⟩
  calc 2 ^ (n + 1) * (6 ^ n * (2 + 2 * log (Diam / d₀)) / d₀ ^ n)
      ≤ 2 ^ (n + 1) * (6 ^ n * (10 * log x) / V) := by
        refine mul_le_mul_of_nonneg_left (div_le_div₀ ?_ ?_ hV hVd) (by positivity)
        · exact mul_nonneg (by positivity) (by linarith)
        · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 ^ (n + 1) * 6 ^ n * 10 * log x / V := by ring

/-- **The mesh regime.** Let `d ≥ 2`, `B ∈ ℕ`, `C_P > 0`, `C_k, C_l, C₅ ≥ 0`, `c > 0` and `T₁`
real. With `d₀ = ⌈D^{0.04}⌉`, `Diam = 2 √d D²`, `P_D = (log D)^{C_P}` and
`ρ = meshBound d d₀ Diam`, for all large `D`: `1 ≤ D`, `0 < d₀ ≤ Diam`, `B + 1 < d₀`,
`P_D² ≤ d₀`, `T₁ ≤ P_D`, `1 ≤ P_D`, `C₅ P_D^{d + 2} ≤ D^{3/40}`, and for `0 ≤ P ≤ C_k P_D²`:
`2 P ρ ≤ 1 / (1 + B)`, `2 P² ρ (1 + B)² d₀^{-d} ≤ 1 / (2 (1 + B))`,
`2 P² ρ (1 + B)² Diam^{1/128} ≤ 1`, `2 P ρ (1 + B)² P_D ≤ P_D^{d + 1} D^{-3/40}`,
`2 P ρ (1 + B)² C_l P_D ≤ c / 2` and `2 (1 + B) (P + 1) ≤ (log D)^{2 C_P + 1}`. -/
theorem exists_mesh_regime {d : ℕ} (hd : 2 ≤ d) (B : ℕ) {CP Ck Cl C5 c T₁ : ℝ} (hCP : 0 < CP)
    (hCk : 0 ≤ Ck) (hCl : 0 ≤ Cl) (hC5 : 0 ≤ C5) (hc : 0 < c) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      1 ≤ (D : ℝ) ∧ 0 < (meshSpacing D : ℝ) ∧
      (meshSpacing D : ℝ) ≤ 2 * √(d : ℝ) * (D : ℝ) ^ 2 ∧ B + 1 < meshSpacing D ∧
      (Real.log D ^ CP) ^ 2 ≤ (meshSpacing D : ℝ) ∧ T₁ ≤ Real.log D ^ CP ∧
      1 ≤ Real.log D ^ CP ∧ C5 * (Real.log D ^ CP) ^ (d + 2) ≤ (D : ℝ) ^ (3 / 40 : ℝ) ∧
      ∀ P : ℝ, 0 ≤ P → P ≤ Ck * (Real.log D ^ CP) ^ 2 →
        2 * P * meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) ≤ 1 / (1 + (B : ℝ)) ∧
        2 * P ^ 2 * meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) *
            (1 + (B : ℝ)) ^ 2 * ((meshSpacing D : ℝ) ^ d)⁻¹ ≤ 1 / (2 * (1 + (B : ℝ))) ∧
        2 * P ^ 2 * meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) *
            (1 + (B : ℝ)) ^ 2 * (2 * √(d : ℝ) * (D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1 ∧
        2 * P * meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) *
            (1 + (B : ℝ)) ^ 2 * Real.log D ^ CP ≤
          (Real.log D ^ CP) ^ (d + 1) * (D : ℝ) ^ (-(3 / 40 : ℝ)) ∧
        2 * P * meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) *
            (1 + (B : ℝ)) ^ 2 * (Cl * Real.log D ^ CP) ≤ c / 2 ∧
        2 * (1 + (B : ℝ)) * (P + 1) ≤ Real.log D ^ (2 * CP + 1) := by
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (0 : ℝ) < 1 + B := by linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (d + 1) * 6 ^ d * 10 := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hev := (eventually_ge_atTop (2 * √(d : ℝ))).and <| (eventually_ge_atTop (1 : ℝ)).and <|
    (tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and <|
    (tendsto_log_atTop.eventually_ge_atTop (2 * (1 + (B : ℝ)) * (Ck + 1))).and <|
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.04)).eventually_gt_atTop ((B : ℝ) + 1)).and <|
    (((tendsto_rpow_atTop hCP).comp tendsto_log_atTop).eventually_ge_atTop T₁).and <|
    (eventually_mul_log_rpow_le zero_le_one (CP * (2 : ℕ)) (by norm_num : (0 : ℝ) < 0.04)).and <|
    (eventually_mul_log_rpow_le hC5 (CP * (d + 2 : ℕ)) (by norm_num : (0 : ℝ) < 3 / 40)).and <|
    (eventually_mul_log_rpow_le (A := 2 * (Ck * K) / (1 / (1 + B))) (by positivity)
      (CP * (2 : ℕ) + 1) (by norm_num : (0 : ℝ) < 0.005 * (16 : ℕ))).and <|
    (eventually_mul_log_rpow_le (A := 2 * (1 + B) ^ 2 * (Ck ^ 2 * K) / (1 / (2 * (1 + B))))
      (by positivity) (CP * (4 : ℕ) + 1) (by norm_num : (0 : ℝ) < 0.005 * (32 : ℕ))).and <|
    (eventually_mul_log_rpow_le (A := 2 * (1 + B) ^ 2 * (Ck ^ 2 * K) / 1) (by positivity)
      (CP * (4 : ℕ) + 1) (by norm_num : (0 : ℝ) < 0.005 * (9 : ℕ))).and <|
    (eventually_mul_log_rpow_le (A := 2 * (1 + B) ^ 2 * (Ck * K)) (by positivity) 1
      (by norm_num : (0 : ℝ) < 0.005 * (1 : ℕ))).and <|
    eventually_mul_log_rpow_le (A := 2 * (1 + B) ^ 2 * Cl * (Ck * K) / (c / 2)) (by positivity)
      (CP * (3 : ℕ) + 1) (by norm_num : (0 : ℝ) < 0.005 * (16 : ℕ))
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨hDd, hD1, hL1, hLB, hBv, hT₁, E5, E8, Ea, Eb, Ec, Ed, Ee⟩ := hD₀ D hD
  have hceil : (D : ℝ) ^ (0.04 : ℝ) ≤ (meshSpacing D : ℝ) := Nat.le_ceil _
  have hceil' : (meshSpacing D : ℝ) < (D : ℝ) ^ (0.04 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg D) _)
  clear hD₀ hev hD
  generalize (D : ℝ) = x at *
  generalize meshSpacing D = m at *
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  have hPD1 : 1 ≤ log x ^ CP := one_le_rpow hL1 hCP.le
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = x ^ (0.005 : ℝ) := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by rw [hv]; exact one_le_rpow hD1 (by norm_num)
  have hv0 : 0 < v := by linarith
  have hx8 : x ^ (0.04 : ℝ) = v ^ 8 := by
    rw [hv]; exact rpow_eq_twoHundredth_pow hx0.le 8 (by norm_num)
  have hx15 : x ^ (3 / 40 : ℝ) = v ^ 15 := by
    rw [hv]; exact rpow_eq_twoHundredth_pow hx0.le 15 (by norm_num)
  rw [one_mul, rpow_mul hL0.le, rpow_natCast, hx8] at E5
  rw [rpow_mul hL0.le, rpow_natCast] at E8
  rw [rpow_mul_natCast_add_one hL0, rpow_mul_natCast hx0.le, ← hv] at Ea Eb Ec Ee
  rw [rpow_one, rpow_mul_natCast hx0.le, ← hv, pow_one] at Ed
  -- the mesh spacing and the diameter
  have hd₀1 : 1 ≤ (m : ℝ) := (one_le_rpow hD1 (by norm_num)).trans hceil
  have hx1 : x ^ (0.04 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hD1 (by norm_num : (0.04 : ℝ) ≤ 1)
    rwa [rpow_one] at this
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hD1 two_ne_zero
  have hsd : 1 ≤ √(d : ℝ) := one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hDiam : (m : ℝ) ≤ 2 * √(d : ℝ) * x ^ 2 := by
    have : 2 * x ^ 2 ≤ 2 * √(d : ℝ) * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    linarith
  have hDiamx : 2 * √(d : ℝ) * x ^ 2 ≤ x ^ 4 := by
    calc 2 * √(d : ℝ) * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hDd (sq_nonneg x)
      _ = x ^ 3 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hD1 (by norm_num)
  have hDiam0 : 0 ≤ 2 * √(d : ℝ) * x ^ 2 := by positivity
  have hv16 : v ^ 16 ≤ (m : ℝ) ^ d := by
    calc v ^ 16 = (v ^ 8) ^ 2 := by ring
      _ ≤ (v ^ 8) ^ d := pow_le_pow_right₀ (one_le_pow₀ hv1) hd
      _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by rw [← hx8]; exact hceil) d
  have hDiam128 : (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ) ≤ v ^ 7 := by
    calc (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ) ≤ (x ^ 4) ^ (1 / 128 : ℝ) :=
          rpow_le_rpow hDiam0 hDiamx (by norm_num)
      _ = x ^ ((4 : ℕ) * (1 / 128 : ℝ)) := by rw [← rpow_natCast, ← rpow_mul hx0.le]
      _ ≤ x ^ ((0.005 : ℝ) * (7 : ℕ)) := rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ = v ^ 7 := by rw [rpow_mul_natCast hx0.le, hv]
  obtain ⟨hρ0, hρ⟩ := meshBound_le_div (n := d) hd₀1 hDiam hDiamx hL1 (by positivity) hv16
  rw [← hK] at hρ
  refine ⟨hD1, by linarith, hDiam, by exact_mod_cast (show (B : ℝ) + 1 < m by linarith),
    by linarith, hT₁, hPD1, E8, ?_⟩
  rw [show 2 * CP + 1 = CP * (2 : ℕ) + 1 by push_cast; ring, rpow_mul_natCast_add_one hL0,
    rpow_neg hx0.le, hx15]
  generalize meshBound d (m : ℝ) (2 * √(d : ℝ) * x ^ 2) = ρ at hρ0 hρ ⊢
  generalize log x ^ CP = PD at *
  generalize log x = L at *
  intro P hP0 hP
  -- the bounds on `P ρ` and `P² ρ`
  have hPD0 : 0 ≤ PD := by linarith
  have hv0' : 0 < v ^ 16 := by positivity
  have hX1 : P * ρ ≤ Ck * K * (L * PD ^ 2) / v ^ 16 :=
    (mul_le_mul hP hρ hρ0 (hP0.trans hP)).trans_eq (by ring)
  have hX2 : P ^ 2 * ρ ≤ Ck ^ 2 * K * (L * PD ^ 4) / v ^ 16 :=
    (mul_le_mul (pow_le_pow_left₀ hP0 hP 2) hρ hρ0 (sq_nonneg _)).trans_eq (by ring)
  have hC2 : 0 ≤ Ck ^ 2 * K * (L * PD ^ 4) / v ^ 16 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_assoc 2 P ρ).trans_le
      (mul_le_of_le_mul_div (by norm_num) (by positivity) hv0' hX1 Ea)
  · have hX : P ^ 2 * ρ * ((m : ℝ) ^ d)⁻¹ ≤ Ck ^ 2 * K * (L * PD ^ 4) / v ^ 32 := by
      calc P ^ 2 * ρ * ((m : ℝ) ^ d)⁻¹ ≤ Ck ^ 2 * K * (L * PD ^ 4) / v ^ 16 * (v ^ 16)⁻¹ :=
            mul_le_mul hX2 (inv_anti₀ hv0' hv16) (by positivity) hC2
        _ = Ck ^ 2 * K * (L * PD ^ 4) / v ^ 32 := by ring
    calc _ = 2 * (1 + (B : ℝ)) ^ 2 * (P ^ 2 * ρ * ((m : ℝ) ^ d)⁻¹) := by ring
      _ ≤ _ := mul_le_of_le_mul_div (by positivity) (by positivity) (by positivity) hX Eb
  · have hX : P ^ 2 * ρ * (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ) ≤
        Ck ^ 2 * K * (L * PD ^ 4) / v ^ 9 := by
      calc _ ≤ Ck ^ 2 * K * (L * PD ^ 4) / v ^ 16 * v ^ 7 :=
            mul_le_mul hX2 hDiam128 (rpow_nonneg hDiam0 _) hC2
        _ = Ck ^ 2 * K * (L * PD ^ 4) / v ^ 9 := by
            rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
            ring
    calc _ = 2 * (1 + (B : ℝ)) ^ 2 * (P ^ 2 * ρ * (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ)) := by
          ring
      _ ≤ 1 := mul_le_of_le_mul_div (by positivity) one_pos (by positivity) hX Ec
  · have hPD3 : PD ^ 3 ≤ PD ^ (d + 1) := pow_le_pow_right₀ hPD1 (by omega)
    calc 2 * P * ρ * (1 + (B : ℝ)) ^ 2 * PD = 2 * (1 + (B : ℝ)) ^ 2 * PD * (P * ρ) := by ring
      _ ≤ 2 * (1 + (B : ℝ)) ^ 2 * PD * (Ck * K * (L * PD ^ 2) / v ^ 16) :=
          mul_le_mul_of_nonneg_left hX1 (by positivity)
      _ = 2 * (1 + (B : ℝ)) ^ 2 * (Ck * K) * L * PD ^ 3 / v ^ 16 := by ring
      _ ≤ v * PD ^ (d + 1) / v ^ 16 :=
          div_le_div_of_nonneg_right (mul_le_mul Ed hPD3 (by positivity) hv0.le) hv0'.le
      _ = PD ^ (d + 1) * (v ^ 15)⁻¹ := by
          rw [eq_comm, ← div_eq_mul_inv, div_eq_div_iff (by positivity) (by positivity)]
          ring
  · have hX : P * ρ * PD ≤ Ck * K * (L * PD ^ 3) / v ^ 16 :=
      (mul_le_mul_of_nonneg_right hX1 hPD0).trans_eq (by ring)
    calc _ = 2 * (1 + (B : ℝ)) ^ 2 * Cl * (P * ρ * PD) := by ring
      _ ≤ c / 2 := mul_le_of_le_mul_div (by positivity) (by positivity) hv0' hX Ee
  · have h₁ : 1 ≤ PD ^ 2 := one_le_pow₀ hPD1
    have h₂ : P + 1 ≤ (Ck + 1) * PD ^ 2 := by linarith
    calc 2 * (1 + (B : ℝ)) * (P + 1) ≤ 2 * (1 + (B : ℝ)) * ((Ck + 1) * PD ^ 2) :=
          mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = 2 * (1 + (B : ℝ)) * (Ck + 1) * PD ^ 2 := by ring
      _ ≤ L * PD ^ 2 := mul_le_mul_of_nonneg_right hLB (by positivity)

/-- **The band for `T G`.** Let `d ≥ 1`, `C_P > 0` and `C₅ > 0`. For all large `D`, all
`T, W > 0` with `D^{100 d} ≤ T W ≤ exp ((log D)^{1.9})` and every `G` with
`W / (C₅ P_D²) ≤ G ≤ C₅ P_D^d W`, where `P_D = (log D)^{C_P}`: `1 ≤ T G` and
`100 d log D - C log log D ≤ log (T G) ≤ (log D)^{1.9} + C log log D` with
`C = C_P d + 2 C_P + 2`. -/
theorem exists_band_regime (d : ℕ) (hd : 1 ≤ d) {CP C5 : ℝ} (hCP : 0 < CP) (hC5 : 0 < C5) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ T W G : ℝ, 0 < T → 0 < W →
      (D : ℝ) ^ (100 * d) ≤ T * W → T * W ≤ Real.exp (Real.log D ^ (1.9 : ℝ)) →
      W / (C5 * (Real.log D ^ CP) ^ 2) ≤ G → G ≤ C5 * (Real.log D ^ CP) ^ d * W →
      1 ≤ T * G ∧
      100 * d * Real.log D - (CP * d + 2 * CP + 2) * Real.log (Real.log D) ≤ Real.log (T * G) ∧
      Real.log (T * G) ≤
        Real.log D ^ (1.9 : ℝ) + (CP * d + 2 * CP + 2) * Real.log (Real.log D) := by
  have hev := (eventually_ge_atTop (1 : ℝ)).and <|
    (tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and <|
    ((tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop |log C5|).and <|
    eventually_mul_log_rpow_le hC5.le (CP * 2) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨D₀, fun D hD T W G hT hW hlo hhi hGlo hGhi => ?_⟩
  obtain ⟨hD1, hL1, hℓ, hE⟩ := hD₀ D hD
  clear hD₀ hev hD
  generalize (D : ℝ) = x at *
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < log x := by linarith
  have hℓ0 : 0 ≤ log (log x) := (abs_nonneg _).trans hℓ
  have hC5ℓ : log C5 ≤ log (log x) := (le_abs_self _).trans hℓ
  have hPD0 : 0 < log x ^ CP := rpow_pos_of_pos hL0 CP
  have hlogPD : log (log x ^ CP) = CP * log (log x) := log_rpow hL0 CP
  have hP2 : 0 < C5 * (log x ^ CP) ^ 2 := mul_pos hC5 (pow_pos hPD0 2)
  have hG0 : 0 < G := lt_of_lt_of_le (div_pos hW hP2) hGlo
  have h₁ : log W - (log C5 + 2 * (CP * log (log x))) ≤ log G := by
    have := log_le_log (div_pos hW hP2) hGlo
    rw [log_div hW.ne' hP2.ne', log_mul hC5.ne' (pow_pos hPD0 2).ne', log_pow, hlogPD] at this
    push_cast at this
    linarith
  have h₂ : log G ≤ log C5 + d * (CP * log (log x)) + log W := by
    have := log_le_log hG0 hGhi
    rwa [log_mul (mul_pos hC5 (pow_pos hPD0 d)).ne' hW.ne', log_mul hC5.ne' (pow_pos hPD0 d).ne',
      log_pow, hlogPD] at this
  have h₃ : 100 * d * log x ≤ log T + log W := by
    have := log_le_log (pow_pos hx0 _) hlo
    rw [log_pow, log_mul hT.ne' hW.ne'] at this
    push_cast at this
    linarith
  have h₄ : log T + log W ≤ log x ^ (1.9 : ℝ) := by
    have := log_le_log (mul_pos hT hW) hhi
    rwa [log_exp, log_mul hT.ne' hW.ne'] at this
  have h₅ : log C5 + CP * 2 * log (log x) ≤ log x := by
    have := log_le_log (mul_pos hC5 (rpow_pos_of_pos hL0 _)) hE
    rwa [log_mul hC5.ne' (rpow_pos_of_pos hL0 _).ne', log_rpow hL0, rpow_one] at this
  have hTG : log (T * G) = log T + log G := log_mul hT.ne' hG0.ne'
  have hdL : log x ≤ d * log x := le_mul_of_one_le_left hL0.le (by exact_mod_cast hd)
  have hdℓ : 0 ≤ CP * d * log (log x) :=
    mul_nonneg (mul_nonneg hCP.le (Nat.cast_nonneg d)) hℓ0
  have hCPℓ : 0 ≤ CP * log (log x) := mul_nonneg hCP.le hℓ0
  exact ⟨(log_nonneg_iff (mul_pos hT hG0)).1 (by linarith), by linarith, by linarith⟩

end SandpileBall
