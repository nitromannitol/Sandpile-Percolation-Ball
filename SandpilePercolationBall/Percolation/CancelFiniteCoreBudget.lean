import SandpilePercolationBall.Percolation.CancelFiniteCoreNumeric

/-!
# The error budget of the cancellation step in a ball

The comparisons of the error budget of the replacement of endpoints for the cancellation estimate
for sums of charges, stated for real numbers. Write `X = 2 P_K ρ (1 + B)²`,
`Y = 2 P ρ (1 + B)²` for the perturbation factors of the kernel of the Green function of the ball
and of the mixed kernel, `ε_r = 1 / (16 (κ + 1) (n + 1))` for the admissible relative error,
`T ≥ c_F R` for the size of the slope and `|g₁| ≥ W / (C₅ P_D²)` for the local gradient. Then:

* the drops: `X (M_U + e_U) + e_U + Y M_U ≤ ε_r c |g₁| / 2` (`cancelFinite_relU`), using
  `8 C₅ P_D² e_U ≤ ε_r c W` (`cancelFinite_errU_le`);
* the drops of `H`: `X (E + M_h) + E + Y M_h ≤ T c / 16` (`cancelFinite_eta_one`), using
  `64 C R^{1 - γ} ≤ c_F c R` (`cancelFinite_tangent_err_le`);
* the slope: `T c / 8 + C R C_ξ ≤ κ T c / 2` (`cancelFinite_kapH`);
* the charges: `4 B D^C · D^C C_u P_D ≤ T |g₁| c² / 32` (`cancelFinite_eta_two`);
* the kernel: `λ e_K C ≤ ε_r c₀` between selected bonds at distance at least `3 l / 4`
  (`cancelFinite_relK`).
-/

open Real

namespace SandpileBall

/-- **The error of the drops.** Let `0 ≤ X ≤ 1`, `Y ≥ 0`, `e_U ≥ 0`, `M_U ≤ P_D W`,
`W / (C₅ P_D²) ≤ G`, `4 C₅ / c ≤ A`, `(X + Y) P_D³ A ≤ ε_r` and `8 C₅ P_D² e_U ≤ ε_r c W`. Then
`X (M_U + e_U) + e_U + Y M_U ≤ ε_r c G / 2`. -/
theorem cancelFinite_relU {X Y MU0 eU W PD C5 c G εr A : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY : 0 ≤ Y) (heU : 0 ≤ eU) (hPD : 0 < PD) (hC5 : 0 < C5) (hc : 0 < c) (hW : 0 < W)
    (hMU0 : MU0 ≤ PD * W) (hG : W / (C5 * PD ^ 2) ≤ G) (hA : 4 * C5 / c ≤ A)
    (hXY : (X + Y) * PD ^ 3 * A ≤ εr) (heUW : 8 * C5 * PD ^ 2 * eU ≤ εr * c * W) :
    X * (MU0 + eU) + eU + Y * MU0 ≤ εr * (c * G / 2) := by
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hεr : 0 ≤ εr := le_trans (by positivity) hXY
  have h4 : 4 * C5 ≤ A * c := by rwa [div_le_iff₀ hc] at hA
  have hK : 0 < 2 * C5 * PD ^ 2 := by positivity
  have hXe : X * eU ≤ eU := mul_le_of_le_one_left heU hX1
  have h1 : (X + Y) * MU0 ≤ (X + Y) * (PD * W) := mul_le_mul_of_nonneg_left hMU0 (by linarith)
  have hZ : 0 ≤ (X + Y) * PD ^ 3 * W := by positivity
  have h2 : (X + Y) * (PD * W) * (2 * C5 * PD ^ 2) ≤ εr * c * W / 2 := by
    have h₁ := mul_le_mul_of_nonneg_right h4 hZ
    have h₂ := mul_le_mul_of_nonneg_right hXY (by positivity : 0 ≤ c * W)
    calc (X + Y) * (PD * W) * (2 * C5 * PD ^ 2) = 4 * C5 * ((X + Y) * PD ^ 3 * W) / 2 := by
          ring
      _ ≤ A * c * ((X + Y) * PD ^ 3 * W) / 2 := by linarith
      _ = (X + Y) * PD ^ 3 * A * (c * W) / 2 := by ring
      _ ≤ εr * (c * W) / 2 := by linarith
      _ = εr * c * W / 2 := by ring
  have h3 : ((X + Y) * (PD * W) + 2 * eU) * (2 * C5 * PD ^ 2) ≤ εr * c * W := by
    have e : ((X + Y) * (PD * W) + 2 * eU) * (2 * C5 * PD ^ 2) =
        (X + Y) * (PD * W) * (2 * C5 * PD ^ 2) + 8 * C5 * PD ^ 2 * eU / 2 := by ring
    rw [e]
    linarith
  have h5 : (X + Y) * (PD * W) + 2 * eU ≤ εr * c * W / (2 * C5 * PD ^ 2) := by
    rw [le_div_iff₀ hK]
    exact h3
  have hC5' : C5 ≠ 0 := hC5.ne'
  have hPD' : PD ≠ 0 := hPD.ne'
  have h6 : εr * c * W / (2 * C5 * PD ^ 2) ≤ εr * (c * G / 2) := by
    have e : εr * c * W / (2 * C5 * PD ^ 2) = εr * c / 2 * (W / (C5 * PD ^ 2)) := by
      field_simp
    rw [e]
    calc εr * c / 2 * (W / (C5 * PD ^ 2)) ≤ εr * c / 2 * G :=
          mul_le_mul_of_nonneg_left hG (by positivity)
      _ = εr * (c * G / 2) := by ring
  have e : X * (MU0 + eU) + eU + Y * MU0 = (X + Y) * MU0 + X * eU + eU := by ring
  rw [e]
  linarith

/-- If `e_U ≤ x`, `D_K x ≤ W`, `0 < n₁ ≤ L` and `128 (κ + 1) C₅ P_D² L ≤ c D_K`, then
`8 C₅ P_D² e_U ≤ c W / (16 (κ + 1) n₁)`. -/
theorem cancelFinite_errU_le {C5 PD eU x DK W c kap n1 L : ℝ} (hC5 : 0 ≤ C5) (hc : 0 < c)
    (hkap : 0 ≤ kap) (hn1 : 0 < n1) (hn1L : n1 ≤ L) (heU0 : 0 ≤ eU) (heU : eU ≤ x)
    (hDKx : DK * x ≤ W) (hK : 128 * (kap + 1) * C5 * PD ^ 2 * L ≤ c * DK) :
    8 * C5 * PD ^ 2 * eU ≤ 1 / (16 * (kap + 1) * n1) * c * W := by
  have hL0 : 0 ≤ L := by linarith
  have hcDK : 0 ≤ c * DK := le_trans (by positivity) hK
  rw [show 1 / (16 * (kap + 1) * n1) * c * W = c * W / (16 * (kap + 1) * n1) by ring,
    le_div_iff₀ (by positivity)]
  calc 8 * C5 * PD ^ 2 * eU * (16 * (kap + 1) * n1) = 128 * (kap + 1) * C5 * PD ^ 2 * n1 * eU := by
        ring
    _ ≤ 128 * (kap + 1) * C5 * PD ^ 2 * L * eU := by gcongr
    _ ≤ c * DK * eU := mul_le_mul_of_nonneg_right hK heU0
    _ ≤ c * DK * x := mul_le_mul_of_nonneg_left heU hcDK
    _ = c * (DK * x) := by ring
    _ ≤ c * W := mul_le_mul_of_nonneg_left hDKx hc.le

/-- If `D_K R^{-γ} ≤ 1` and `64 |C| ≤ c_F c D_K`, then `64 C R^{1 - γ} ≤ c_F c R`. -/
theorem cancelFinite_tangent_err_le {C R γ DK c cF : ℝ} (hR : 0 < R) (hc : 0 < c)
    (hcF : 0 < cF) (hDKγ : DK * R ^ (-γ) ≤ 1) (hDK : 64 * |C| ≤ cF * c * DK) :
    64 * (C * R ^ (1 - γ)) ≤ cF * c * R := by
  have e : R ^ (1 - γ) = R * R ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  have hRγ : 0 ≤ R ^ (-γ) := Real.rpow_nonneg hR.le _
  have hRR : 0 ≤ R ^ (-γ) * R := mul_nonneg hRγ hR.le
  rw [e]
  calc 64 * (C * (R * R ^ (-γ))) = 64 * C * (R ^ (-γ) * R) := by ring
    _ ≤ 64 * |C| * (R ^ (-γ) * R) :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) hRR
    _ ≤ cF * c * DK * (R ^ (-γ) * R) := mul_le_mul_of_nonneg_right hDK hRR
    _ = cF * c * R * (DK * R ^ (-γ)) := by ring
    _ ≤ cF * c * R * 1 := mul_le_mul_of_nonneg_left hDKγ (by positivity)
    _ = cF * c * R := mul_one _

/-- **The error of the drops of `H`.** Let `0 ≤ X ≤ 1`, `Y, E ≥ 0`, `P_D ≥ 1`, `C, C_u ≥ 0`,
`M_h = C R C_u P_D`, `64 E ≤ c_F c R`, `(X + Y) P_D³ A ≤ ε_r ≤ 1`,
`32 |C| C_u / (c_F c) ≤ A` and `c_F R ≤ T`. Then `X (E + M_h) + E + Y M_h ≤ T c / 16`. -/
theorem cancelFinite_eta_one {X Y Etan Mhξ T c cF R C Cu PD A εr : ℝ} (hX0 : 0 ≤ X)
    (hX1 : X ≤ 1) (hY : 0 ≤ Y) (hEtan : 0 ≤ Etan) (hPD : 1 ≤ PD) (hC : 0 ≤ C) (hCu : 0 ≤ Cu)
    (hR : 0 < R) (hc : 0 < c) (hcF : 0 < cF) (hMhξ : Mhξ = C * R * Cu * PD)
    (hEt : 64 * Etan ≤ cF * c * R) (hXY : (X + Y) * PD ^ 3 * A ≤ εr) (hεr : εr ≤ 1)
    (hA : 32 * |C| * Cu / (cF * c) ≤ A) (hT : cF * R ≤ T) :
    X * (Etan + Mhξ) + Etan + Y * Mhξ ≤ 1 / 8 * T * (c / 2) := by
  have hXY0 : 0 ≤ X + Y := by linarith
  have hPD0 : 0 ≤ PD := by linarith
  rw [abs_of_nonneg hC] at hA
  have hA' : 32 * C * Cu ≤ A * (cF * c) := by rwa [div_le_iff₀ (by positivity)] at hA
  have hA0 : 0 ≤ A := le_trans (by positivity) hA
  have hPD3 : PD ≤ PD ^ 3 := le_self_pow₀ hPD (by norm_num)
  have h1 : (X + Y) * PD * (32 * C * Cu) ≤ cF * c := by
    calc (X + Y) * PD * (32 * C * Cu) ≤ (X + Y) * PD ^ 3 * (A * (cF * c)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPD3 hXY0) hA' (by positivity) (by positivity)
      _ = ((X + Y) * PD ^ 3 * A) * (cF * c) := by ring
      _ ≤ 1 * (cF * c) := mul_le_mul_of_nonneg_right (hXY.trans hεr) (by positivity)
      _ = cF * c := one_mul _
  have h2 : (X + Y) * Mhξ ≤ cF * c * R / 32 := by
    rw [hMhξ]
    have := mul_le_mul_of_nonneg_right h1 hR.le
    calc (X + Y) * (C * R * Cu * PD) = (X + Y) * PD * (32 * C * Cu) * R / 32 := by ring
      _ ≤ cF * c * R / 32 := by linarith
  have hXE : X * Etan ≤ Etan := mul_le_of_le_one_left hEtan hX1
  have hT' := mul_le_mul_of_nonneg_right hT hc.le
  have e : X * (Etan + Mhξ) + Etan + Y * Mhξ = X * Etan + Etan + (X + Y) * Mhξ := by ring
  rw [e]
  linarith

/-- **The slope.** If `c_F R ≤ T` and `κ = 1 + 2 |C| C_ξ / (c_F c)`, then
`2 (T c / 16) + C R C_ξ ≤ κ T c / 2`. -/
theorem cancelFinite_kapH {T c C R Cξ cF kap : ℝ} (hc : 0 < c) (hcF : 0 < cF) (hR : 0 < R)
    (hCξ : 0 ≤ Cξ) (hT : cF * R ≤ T) (hkap : kap = 1 + 2 * |C| * Cξ / (cF * c)) :
    2 * (1 / 8 * T * (c / 2)) + C * R * Cξ ≤ kap * T * (c / 2) := by
  have hcF' : cF ≠ 0 := hcF.ne'
  have hc' : c ≠ 0 := hc.ne'
  have hT0 : 0 < T := lt_of_lt_of_le (mul_pos hcF hR) hT
  have e : kap * T * (c / 2) = T * c / 2 + |C| * Cξ * (T / cF) := by
    rw [hkap]
    field_simp
  have hTc : R ≤ T / cF := by rw [le_div_iff₀ hcF]; linarith
  have h1 : C * R * Cξ ≤ |C| * Cξ * (T / cF) :=
    calc C * R * Cξ = C * (R * Cξ) := by ring
      _ ≤ |C| * (R * Cξ) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ = |C| * Cξ * R := by ring
      _ ≤ |C| * Cξ * (T / cF) := mul_le_mul_of_nonneg_left hTc (by positivity)
  have hTc0 : 0 < T * c := mul_pos hT0 hc
  rw [e]
  linarith

/-- **The error of the charges.** If `c_F R ≤ T`, `W / (C₅ P_D²) ≤ G`, `D_K ≤ R W` and
`128 B C_u C₅ D_C² P_D³ ≤ c_F c² D_K`, then `4 B D_C · D_C C_u P_D ≤ T G c² / 32`. -/
theorem cancelFinite_eta_two {B DC Cu PD T G c cF R W C5 DK : ℝ} (hPD : 0 < PD)
    (hC5 : 0 < C5) (hc : 0 < c) (hcF : 0 < cF) (hR : 0 < R) (hW : 0 < W) (hT : cF * R ≤ T)
    (hG : W / (C5 * PD ^ 2) ≤ G) (hRW : DK ≤ R * W)
    (hDK : 128 * B * Cu * C5 * (DC * DC * PD ^ 3) ≤ cF * c ^ 2 * DK) :
    4 * (B * DC) * (DC * Cu * PD) ≤ 1 / 8 * T * (c * G / 2) * (c / 2) := by
  have hK : 0 < C5 * PD ^ 2 := by positivity
  have hG' : W ≤ G * (C5 * PD ^ 2) := by rwa [div_le_iff₀ hK] at hG
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have h1 : cF * DK ≤ T * G * (C5 * PD ^ 2) :=
    calc cF * DK ≤ cF * (R * W) := mul_le_mul_of_nonneg_left hRW hcF.le
      _ ≤ cF * (R * (G * (C5 * PD ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG' hR.le) hcF.le
      _ = (cF * R) * G * (C5 * PD ^ 2) := by ring
      _ ≤ T * G * (C5 * PD ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hG0) hK.le
  have h2 : 128 * B * Cu * C5 * (DC * DC * PD ^ 3) ≤ c ^ 2 * (T * G * (C5 * PD ^ 2)) :=
    calc 128 * B * Cu * C5 * (DC * DC * PD ^ 3) ≤ cF * c ^ 2 * DK := hDK
      _ = c ^ 2 * (cF * DK) := by ring
      _ ≤ c ^ 2 * (T * G * (C5 * PD ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hK2 : 0 < 32 * C5 * PD ^ 2 := by positivity
  refine le_of_mul_le_mul_right ?_ hK2
  calc 4 * (B * DC) * (DC * Cu * PD) * (32 * C5 * PD ^ 2) =
        128 * B * Cu * C5 * (DC * DC * PD ^ 3) := by ring
    _ ≤ c ^ 2 * (T * G * (C5 * PD ^ 2)) := h2
    _ = 1 / 8 * T * (c * G / 2) * (c / 2) * (32 * C5 * PD ^ 2) := by ring

/-- **The relative error of the kernel.** If `λ e_K (4 n₁ / 3)^d ≤ ε_r c_K` and
`m ≤ (3 l / 4)^{-d}`, then `λ e_K m ≤ ε_r c_K / (n₁ l)^d`. -/
theorem cancelFinite_relK {lam eK εr cK l n1 m : ℝ} {d : ℕ} (hlam : 0 ≤ lam) (heK : 0 ≤ eK)
    (hl : 0 < l) (hn1 : 0 < n1) (hreg : lam * eK * (4 * n1 / 3) ^ d ≤ εr * cK)
    (hm : m ≤ ((3 * l / 4) ^ d)⁻¹) :
    lam * eK * m ≤ εr * (cK / (n1 * l) ^ d) := by
  have hl' : l ≠ 0 := hl.ne'
  have e : ((3 * l / 4) ^ d)⁻¹ * (n1 * l) ^ d = (4 * n1 / 3) ^ d := by
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp
  have h1 : m * (n1 * l) ^ d ≤ (4 * n1 / 3) ^ d := by
    rw [← e]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc lam * eK * m * (n1 * l) ^ d = lam * eK * (m * (n1 * l) ^ d) := by ring
    _ ≤ lam * eK * (4 * n1 / 3) ^ d := mul_le_mul_of_nonneg_left h1 (mul_nonneg hlam heK)
    _ ≤ εr * cK := hreg

end SandpileBall
