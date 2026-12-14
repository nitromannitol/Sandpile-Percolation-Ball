import SandpilePercolationBall.Percolation.CancelRegime
import SandpilePercolationBall.Percolation.CancelFiniteRegimeRadius

/-!
# The scale regime of the finite-volume cancellation step

Section 5 of the proof, finite-volume version. As in `CancelRegime`, let `d₀ = ⌈D^{0.04}⌉` be the
mesh spacing, `Diam = 2 √d D²`, `P_D = (log D)^{C_P}` and `ρ = meshBound d d₀ Diam`, so that
`0 ≤ ρ ≤ K₀ log D / v^{16}` with `v = D^{1/200}` and `K₀ = 2^{d+1} 6^d 10`
(`meshBound_le_div`). With `P = C_u P_D²`, `P_K = C_u P_D² + 1` and
`e_K = 2 P_K² ρ (1 + B)² + ρ + 2 P² ρ (1 + B)²`, every quantity compared in the cancellation
step is a polylogarithm of `D` times `ρ`, also when it carries factors `n + 1 ≤ K₁ log D`:
`2 (1 + B) e_K (4 (n + 1) / 3)^d · 16 (κ + 1) (n + 1) ≤ C P_D⁴ (log D)^{d+1} ρ`. All of them are
therefore bounded by `C_s P_D⁵ (log D)^{d+1} ρ Diam^{1/128} ≤ C_s K₀ P_D⁵ (log D)^{d+2} / v⁹`
for one constant `C_s`, which is at most `1` for large `D` (`exists_finite_mesh_regime`). The
lower bound `ρ ≥ Diam^{-d}` holds since `2 + 2 log (Diam / d₀) ≥ 2` and `1 ≤ d₀ ≤ Diam`.

The comparisons that do not involve the mesh (the radius regime and two elementary bounds) are
in `CancelFiniteRegimeRadius`.

## Main statements

* `SandpileBall.exists_finite_mesh_regime`: the comparisons of the finite mesh regime.
-/

open Real Filter

namespace SandpileBall

/-- The comparisons of the finite mesh regime as consequences of one bound
`C_s P_D⁵ L^{d+1} ρ w ≤ 1`, for a constant `C_s` depending on `C_u, K₁, c_K, κ, A, b, d`, where
`L ≥ 1` plays the role of `log D`, `w ≥ 1` dominates `ω = Diam^{1/128}`, `0 ≤ μ ≤ 1` is
`d₀^{-d}` and `b = 1 + B`. -/
private lemma finiteMesh_items {d : ℕ} {Cu K₁ cK kap A b : ℝ} (hCu : 0 ≤ Cu) (hK₁ : 0 ≤ K₁)
    (hcK : 0 < cK) (hkap : 0 ≤ kap) (hA : 0 ≤ A) (hb : 1 ≤ b) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (PD L ρ w ω μ P PK eK : ℝ) (n : ℕ), 1 ≤ PD → 1 ≤ L → 0 ≤ ρ →
      1 ≤ w → 0 ≤ ω → ω ≤ w → 0 ≤ μ → μ ≤ 1 → P = Cu * PD ^ 2 → PK = Cu * PD ^ 2 + 1 →
      eK = 2 * PK ^ 2 * ρ * b ^ 2 + ρ + 2 * P ^ 2 * ρ * b ^ 2 → (n : ℝ) + 1 ≤ K₁ * L →
      Cs * (PD ^ 5 * L ^ (d + 1) * ρ * w) ≤ 1 →
      ρ ≤ 1 ∧ 2 * PK * ρ ≤ 1 / b ∧ 2 * PK ^ 2 * ρ * b ^ 2 * μ ≤ 1 / (2 * b) ∧
      (2 * P ^ 2 * ρ * b ^ 2 + eK) * ω ≤ 1 ∧ 2 * P * ρ * b ^ 2 ≤ 1 ∧
      2 * PK * ρ * b ^ 2 ≤ 1 ∧
      2 * b * eK * (4 * ((n : ℝ) + 1) / 3) ^ d ≤ 1 / (16 * (kap + 1) * ((n : ℝ) + 1)) * cK ∧
      2 * b * eK * μ ≤ 1 / (16 * (kap + 1) * ((n : ℝ) + 1)) ∧
      (2 * PK * ρ * b ^ 2 + 2 * P * ρ * b ^ 2) * PD ^ 3 * A ≤
        1 / (16 * (kap + 1) * ((n : ℝ) + 1)) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ, c = Cu + 1 := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by linarith
  obtain ⟨Ce, hCe⟩ : ∃ c : ℝ, c = 4 * c₁ ^ 2 * b ^ 2 + 1 := ⟨_, rfl⟩
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  -- the constants of the individual comparisons
  have k₁ : 0 ≤ 2 * c₁ * b := by positivity
  have k₂ : 0 ≤ 4 * c₁ ^ 2 * b ^ 3 := by positivity
  have k₃ : 0 ≤ 2 * c₁ ^ 2 * b ^ 2 + Ce := by positivity
  have k₄ : 0 ≤ 2 * c₁ * b ^ 2 := by positivity
  have k₅ : 0 ≤ 32 * b * Ce * (4 * K₁ / 3) ^ d * (kap + 1) * K₁ / cK := by positivity
  have k₆ : 0 ≤ 32 * b * Ce * (kap + 1) * K₁ := by positivity
  have k₇ : 0 ≤ 64 * c₁ * b ^ 2 * A * (kap + 1) * K₁ := by positivity
  obtain ⟨Cs, hCsd⟩ : ∃ C : ℝ, C = 1 + 2 * c₁ * b + 4 * c₁ ^ 2 * b ^ 3 +
      (2 * c₁ ^ 2 * b ^ 2 + Ce) + 2 * c₁ * b ^ 2 +
      32 * b * Ce * (4 * K₁ / 3) ^ d * (kap + 1) * K₁ / cK + 32 * b * Ce * (kap + 1) * K₁ +
      64 * c₁ * b ^ 2 * A * (kap + 1) * K₁ := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by linarith
  refine ⟨Cs, hCs0, ?_⟩
  intro PD L ρ w ω μ P PK eK n hPD hL hρ hw hω0 hωw hμ0 hμ1 hP hPK heK hn hCs
  have hPD0 : 0 ≤ PD := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨σ, hσ⟩ : ∃ s : ℝ, s = PD ^ 5 * L ^ (d + 1) * ρ := ⟨_, rfl⟩
  rw [← hσ] at hCs
  have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
  have hfinw : ∀ c : ℝ, c ≤ Cs → c * (σ * w) ≤ 1 := fun c hc =>
    (mul_le_mul_of_nonneg_right hc (by positivity)).trans hCs
  have hfin : ∀ c : ℝ, 0 ≤ c → c ≤ Cs → c * σ ≤ 1 := fun c hc0 hc =>
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hσ0 hw) hc0).trans (hfinw c hc)
  have key : ∀ k j : ℕ, k ≤ 5 → j ≤ d + 1 → PD ^ k * L ^ j * ρ ≤ σ := fun k j hk hj => by
    rw [hσ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hPD hk)
      (pow_le_pow_right₀ hL hj) (by positivity) (by positivity)) hρ
  -- the bounds on `P`, `P_K` and `e_K`
  have hPD2 : 1 ≤ PD ^ 2 := one_le_pow₀ hPD
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hPK0 : 0 ≤ PK := by rw [hPK]; positivity
  have hPle : P ≤ c₁ * PD ^ 2 := by rw [hP, hc₁]; linarith
  have hPKle : PK ≤ c₁ * PD ^ 2 := by rw [hPK, hc₁]; linarith
  have hP2 : P ^ 2 ≤ c₁ ^ 2 * PD ^ 4 := by
    calc P ^ 2 ≤ (c₁ * PD ^ 2) ^ 2 := pow_le_pow_left₀ hP0 hPle 2
      _ = c₁ ^ 2 * PD ^ 4 := by ring
  have hPK2 : PK ^ 2 ≤ c₁ ^ 2 * PD ^ 4 := by
    calc PK ^ 2 ≤ (c₁ * PD ^ 2) ^ 2 := pow_le_pow_left₀ hPK0 hPKle 2
      _ = c₁ ^ 2 * PD ^ 4 := by ring
  have heKle : eK ≤ Ce * PD ^ 4 * ρ := by
    have h₁ : PK ^ 2 * ρ * b ^ 2 ≤ c₁ ^ 2 * PD ^ 4 * ρ * b ^ 2 := by gcongr
    have h₂ : P ^ 2 * ρ * b ^ 2 ≤ c₁ ^ 2 * PD ^ 4 * ρ * b ^ 2 := by gcongr
    have h₃ : ρ ≤ PD ^ 4 * ρ := le_mul_of_one_le_left hρ (one_le_pow₀ hPD)
    rw [heK, hCe]
    linarith
  have hN : 0 < 16 * (kap + 1) * ((n : ℝ) + 1) := by positivity
  have hn4 : (4 * ((n : ℝ) + 1) / 3) ^ d ≤ (4 * K₁ / 3) ^ d * L ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := key 0 0 (by norm_num) (by omega)
    rw [pow_zero, pow_zero, one_mul, one_mul] at h
    have := hfin 1 zero_le_one (by linarith)
    linarith
  · rw [le_div_iff₀ hb0]
    calc 2 * PK * ρ * b ≤ 2 * (c₁ * PD ^ 2) * ρ * b := by gcongr
      _ = 2 * c₁ * b * (PD ^ 2 * L ^ 0 * ρ) := by ring
      _ ≤ 2 * c₁ * b * σ := mul_le_mul_of_nonneg_left (key 2 0 (by norm_num) (by omega)) k₁
      _ ≤ 1 := hfin _ k₁ (by linarith)
  · rw [le_div_iff₀ (by positivity)]
    calc 2 * PK ^ 2 * ρ * b ^ 2 * μ * (2 * b)
        ≤ 2 * (c₁ ^ 2 * PD ^ 4) * ρ * b ^ 2 * 1 * (2 * b) := by gcongr
      _ = 4 * c₁ ^ 2 * b ^ 3 * (PD ^ 4 * L ^ 0 * ρ) := by ring
      _ ≤ 4 * c₁ ^ 2 * b ^ 3 * σ :=
          mul_le_mul_of_nonneg_left (key 4 0 (by norm_num) (by omega)) k₂
      _ ≤ 1 := hfin _ k₂ (by linarith)
  · calc (2 * P ^ 2 * ρ * b ^ 2 + eK) * ω
        ≤ (2 * (c₁ ^ 2 * PD ^ 4) * ρ * b ^ 2 + Ce * PD ^ 4 * ρ) * w := by gcongr
      _ = (2 * c₁ ^ 2 * b ^ 2 + Ce) * (PD ^ 4 * L ^ 0 * ρ * w) := by ring
      _ ≤ (2 * c₁ ^ 2 * b ^ 2 + Ce) * (σ * w) := by
          gcongr
          exact key 4 0 (by norm_num) (by omega)
      _ ≤ 1 := hfinw _ (by linarith)
  · calc 2 * P * ρ * b ^ 2 ≤ 2 * (c₁ * PD ^ 2) * ρ * b ^ 2 := by gcongr
      _ = 2 * c₁ * b ^ 2 * (PD ^ 2 * L ^ 0 * ρ) := by ring
      _ ≤ 2 * c₁ * b ^ 2 * σ := mul_le_mul_of_nonneg_left (key 2 0 (by norm_num) (by omega)) k₄
      _ ≤ 1 := hfin _ k₄ (by linarith)
  · calc 2 * PK * ρ * b ^ 2 ≤ 2 * (c₁ * PD ^ 2) * ρ * b ^ 2 := by gcongr
      _ = 2 * c₁ * b ^ 2 * (PD ^ 2 * L ^ 0 * ρ) := by ring
      _ ≤ 2 * c₁ * b ^ 2 * σ := mul_le_mul_of_nonneg_left (key 2 0 (by norm_num) (by omega)) k₄
      _ ≤ 1 := hfin _ k₄ (by linarith)
  · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hN]
    have h := hfin _ k₅ (by linarith)
    rw [div_mul_eq_mul_div, div_le_one hcK] at h
    calc 2 * b * eK * (4 * ((n : ℝ) + 1) / 3) ^ d * (16 * (kap + 1) * ((n : ℝ) + 1))
        ≤ 2 * b * (Ce * PD ^ 4 * ρ) * ((4 * K₁ / 3) ^ d * L ^ d) *
            (16 * (kap + 1) * (K₁ * L)) := by gcongr
      _ = 32 * b * Ce * (4 * K₁ / 3) ^ d * (kap + 1) * K₁ * (PD ^ 4 * L ^ (d + 1) * ρ) := by
          ring
      _ ≤ 32 * b * Ce * (4 * K₁ / 3) ^ d * (kap + 1) * K₁ * σ :=
          mul_le_mul_of_nonneg_left (key 4 (d + 1) (by norm_num) le_rfl) (by positivity)
      _ ≤ cK := h
  · rw [le_div_iff₀ hN]
    calc 2 * b * eK * μ * (16 * (kap + 1) * ((n : ℝ) + 1))
        ≤ 2 * b * (Ce * PD ^ 4 * ρ) * 1 * (16 * (kap + 1) * (K₁ * L)) := by gcongr
      _ = 32 * b * Ce * (kap + 1) * K₁ * (PD ^ 4 * L ^ 1 * ρ) := by ring
      _ ≤ 32 * b * Ce * (kap + 1) * K₁ * σ :=
          mul_le_mul_of_nonneg_left (key 4 1 (by norm_num) (by omega)) k₆
      _ ≤ 1 := hfin _ k₆ (by linarith)
  · rw [le_div_iff₀ hN]
    calc (2 * PK * ρ * b ^ 2 + 2 * P * ρ * b ^ 2) * PD ^ 3 * A *
          (16 * (kap + 1) * ((n : ℝ) + 1))
        ≤ (2 * (c₁ * PD ^ 2) * ρ * b ^ 2 + 2 * (c₁ * PD ^ 2) * ρ * b ^ 2) * PD ^ 3 * A *
          (16 * (kap + 1) * (K₁ * L)) := by gcongr
      _ = 64 * c₁ * b ^ 2 * A * (kap + 1) * K₁ * (PD ^ 5 * L ^ 1 * ρ) := by ring
      _ ≤ 64 * c₁ * b ^ 2 * A * (kap + 1) * K₁ * σ :=
          mul_le_mul_of_nonneg_left (key 5 1 (by norm_num) (by omega)) k₇
      _ ≤ 1 := hfin _ k₇ (by linarith)

/-- **The finite mesh regime.** Let `d ≥ 2`, `B ∈ ℕ`, `C_P, c_K > 0`, `C_u, K₁, κ, A, K_c ≥ 0`
and `K_p ≥ K_c + 1`. With `d₀ = ⌈D^{0.04}⌉`, `Diam = 2 √d D²`, `P_D = (log D)^{C_P}`,
`ρ = meshBound d d₀ Diam`, `P = C_u P_D²`, `P_K = C_u P_D² + 1` and
`e_K = 2 P_K² ρ (1 + B)² + ρ + 2 P² ρ (1 + B)²`, for all large `D` and every `n` with
`n + 1 ≤ K₁ log D`: `D ≥ 3`, `log D ≥ 1`, `P_D ≥ 1`, `Diam^{-d} ≤ ρ ≤ 1`,
`2 P_K ρ ≤ 1 / (1 + B)`, `2 P_K² ρ (1 + B)² d₀^{-d} ≤ 1 / (2 (1 + B))`,
`(2 P² ρ (1 + B)² + e_K) Diam^{1/128} ≤ 1`, `2 P ρ (1 + B)² ≤ 1`, `2 P_K ρ (1 + B)² ≤ 1`,
`2 (1 + B) e_K (4 (n + 1) / 3)^d ≤ c_K ε`, `2 (1 + B) e_K d₀^{-d} ≤ ε`,
`(2 P_K ρ (1 + B)² + 2 P ρ (1 + B)²) P_D³ A ≤ ε`, where `ε = 1 / (16 (κ + 1) (n + 1))`, and
`A D^{K_c} P_D³ log D ≤ D^{K_p}`. -/
theorem exists_finite_mesh_regime {d : ℕ} (hd : 2 ≤ d) (B : ℕ) {CP Cu K₁ cK kap A Kc Kp : ℝ}
    (hCP : 0 < CP) (hCu : 0 ≤ Cu) (hK₁ : 0 ≤ K₁) (hcK : 0 < cK) (hkap : 0 ≤ kap) (hA : 0 ≤ A)
    (hKc : 0 ≤ Kc) (hKp : Kc + 1 ≤ Kp) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ (PD ρm P PK eK : ℝ) (n : ℕ),
      PD = Real.log D ^ CP → ρm = meshBound d (meshSpacing D) (2 * √(d : ℝ) * (D : ℝ) ^ 2) →
      P = Cu * PD ^ 2 → PK = Cu * PD ^ 2 + 1 →
      eK = 2 * PK ^ 2 * ρm * (1 + (B : ℝ)) ^ 2 + ρm + 2 * P ^ 2 * ρm * (1 + (B : ℝ)) ^ 2 →
      ((n : ℝ) + 1) ≤ K₁ * Real.log D →
      3 ≤ D ∧ 1 ≤ Real.log D ∧ 1 ≤ PD ∧ ρm ≤ 1 ∧
      ((2 * √(d : ℝ) * (D : ℝ) ^ 2) ^ d)⁻¹ ≤ ρm ∧
      2 * PK * ρm ≤ 1 / (1 + (B : ℝ)) ∧
      2 * PK ^ 2 * ρm * (1 + (B : ℝ)) ^ 2 * ((meshSpacing D : ℝ) ^ d)⁻¹ ≤
        1 / (2 * (1 + (B : ℝ))) ∧
      (2 * P ^ 2 * ρm * (1 + (B : ℝ)) ^ 2 + eK) *
        (2 * √(d : ℝ) * (D : ℝ) ^ 2) ^ (1 / 128 : ℝ) ≤ 1 ∧
      2 * P * ρm * (1 + (B : ℝ)) ^ 2 ≤ 1 ∧ 2 * PK * ρm * (1 + (B : ℝ)) ^ 2 ≤ 1 ∧
      2 * (1 + (B : ℝ)) * eK * (4 * ((n : ℝ) + 1) / 3) ^ d ≤
        1 / (16 * (kap + 1) * ((n : ℝ) + 1)) * cK ∧
      2 * (1 + (B : ℝ)) * eK * ((meshSpacing D : ℝ) ^ d)⁻¹ ≤
        1 / (16 * (kap + 1) * ((n : ℝ) + 1)) ∧
      (2 * PK * ρm * (1 + (B : ℝ)) ^ 2 + 2 * P * ρm * (1 + (B : ℝ)) ^ 2) * PD ^ 3 * A ≤
        1 / (16 * (kap + 1) * ((n : ℝ) + 1)) ∧
      A * (D : ℝ) ^ Kc * PD ^ 3 * Real.log D ≤ (D : ℝ) ^ Kp := by
  have hb1 : (1 : ℝ) ≤ 1 + B := by
    have := Nat.cast_nonneg (α := ℝ) B
    linarith
  obtain ⟨Cs, hCs0, hCs⟩ := finiteMesh_items (d := d) hCu hK₁ hcK hkap hA hb1
  obtain ⟨K₀, hK₀⟩ : ∃ K : ℝ, K = 2 ^ (d + 1) * 6 ^ d * 10 := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hev := (eventually_ge_atTop (2 * √(d : ℝ))).and <| (eventually_ge_atTop (3 : ℝ)).and <|
    (tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)).and <|
    (eventually_mul_log_rpow_le (mul_nonneg hCs0 hK₀0) (CP * (5 : ℕ) + (d + 2 : ℕ))
      (by norm_num : (0 : ℝ) < 0.005 * (9 : ℕ))).and <|
    eventually_mul_log_rpow_le hA (CP * (3 : ℕ) + 1) one_pos
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨D₀, fun D hD PD ρm P PK eK n hPD hρm hP hPK heK hn => ?_⟩
  obtain ⟨hDd, hD3, hL1, E1, E2⟩ := hD₀ D hD
  have hD3' : 3 ≤ D := by exact_mod_cast hD3
  have hceil : (D : ℝ) ^ (0.04 : ℝ) ≤ (meshSpacing D : ℝ) := Nat.le_ceil _
  have hceil' : (meshSpacing D : ℝ) < (D : ℝ) ^ (0.04 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (rpow_nonneg (Nat.cast_nonneg D) _)
  subst hPD hρm
  clear hD₀ hev hD
  refine ⟨hD3', ?_⟩
  generalize (D : ℝ) = x at *
  generalize meshSpacing D = m at *
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0 : 0 < log x := by linarith
  have hPD1 : 1 ≤ log x ^ CP := one_le_rpow hL1 hCP.le
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = x ^ (0.005 : ℝ) := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := by rw [hv]; exact one_le_rpow hx1 (by norm_num)
  have hv0 : 0 < v := by linarith
  have hx8 : x ^ (0.04 : ℝ) = v ^ 8 := by
    rw [hv, ← rpow_mul_natCast hx0.le, show (0.005 : ℝ) * (8 : ℕ) = 0.04 by norm_num]
  rw [rpow_add hL0, rpow_mul hL0.le, rpow_natCast, rpow_natCast, rpow_mul_natCast hx0.le,
    ← hv] at E1
  rw [rpow_add hL0, rpow_mul hL0.le, rpow_natCast, rpow_one, rpow_one] at E2
  -- the mesh spacing and the diameter
  have hm1 : 1 ≤ (m : ℝ) := (one_le_rpow hx1 (by norm_num)).trans hceil
  have hx004 : x ^ (0.04 : ℝ) ≤ x := by
    have := rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.04 : ℝ) ≤ 1)
    rwa [rpow_one] at this
  have hx2 : x ≤ x ^ 2 := le_self_pow₀ hx1 two_ne_zero
  have hsd : 1 ≤ √(d : ℝ) := one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ d))
  have hDiam : (m : ℝ) ≤ 2 * √(d : ℝ) * x ^ 2 := by
    have : 2 * x ^ 2 ≤ 2 * √(d : ℝ) * x ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg x)
    linarith
  have hDiamx : 2 * √(d : ℝ) * x ^ 2 ≤ x ^ 4 := by
    calc 2 * √(d : ℝ) * x ^ 2 ≤ x * x ^ 2 := mul_le_mul_of_nonneg_right hDd (sq_nonneg x)
      _ = x ^ 3 := by ring
      _ ≤ x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
  have hDiam0 : 0 ≤ 2 * √(d : ℝ) * x ^ 2 := by positivity
  have hv16 : v ^ 16 ≤ (m : ℝ) ^ d := by
    calc v ^ 16 = (v ^ 8) ^ 2 := by ring
      _ ≤ (v ^ 8) ^ d := pow_le_pow_right₀ (one_le_pow₀ hv1) hd
      _ ≤ (m : ℝ) ^ d := pow_le_pow_left₀ (by positivity) (by rw [← hx8]; exact hceil) d
  have hDiam128 : (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ) ≤ v ^ 7 := by
    calc (2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ) ≤ (x ^ 4) ^ (1 / 128 : ℝ) :=
          rpow_le_rpow hDiam0 hDiamx (by norm_num)
      _ = x ^ ((4 : ℕ) * (1 / 128 : ℝ)) := by rw [← rpow_natCast, ← rpow_mul hx0.le]
      _ ≤ x ^ ((0.005 : ℝ) * (7 : ℕ)) := rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = v ^ 7 := by rw [rpow_mul_natCast hx0.le, hv]
  obtain ⟨hρ0, hρ⟩ := meshBound_le_div (n := d) hm1 hDiam hDiamx hL1 (by positivity) hv16
  rw [← hK₀] at hρ
  -- the lower bound on `ρ`
  have hρlow : ((2 * √(d : ℝ) * x ^ 2) ^ d)⁻¹ ≤ meshBound d m (2 * √(d : ℝ) * x ^ 2) := by
    have hlog : 0 ≤ log ((2 * √(d : ℝ) * x ^ 2) / m) :=
      log_nonneg ((one_le_div (by linarith)).2 hDiam)
    have h₁ : 1 ≤ 6 ^ d * (2 + 2 * log ((2 * √(d : ℝ) * x ^ 2) / m)) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by linarith)
    calc ((2 * √(d : ℝ) * x ^ 2) ^ d)⁻¹ ≤ ((m : ℝ) ^ d)⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hDiam d)
      _ = 1 * (1 / (m : ℝ) ^ d) := by ring
      _ ≤ 2 ^ (d + 1) * (6 ^ d * (2 + 2 * log ((2 * √(d : ℝ) * x ^ 2) / m)) / (m : ℝ) ^ d) :=
          mul_le_mul (one_le_pow₀ (by norm_num))
            (div_le_div_of_nonneg_right h₁ (by positivity)) (by positivity) (by positivity)
      _ = meshBound d m (2 * √(d : ℝ) * x ^ 2) := rfl
  -- the last comparison
  have i14 : A * x ^ Kc * (log x ^ CP) ^ 3 * log x ≤ x ^ Kp := by
    calc A * x ^ Kc * (log x ^ CP) ^ 3 * log x
        = x ^ Kc * (A * ((log x ^ CP) ^ 3 * log x)) := by ring
      _ ≤ x ^ Kc * x := mul_le_mul_of_nonneg_left E2 (zero_le_one.trans (one_le_rpow hx1 hKc))
      _ = x ^ (Kc + 1) := by rw [rpow_add hx0, rpow_one]
      _ ≤ x ^ Kp := rpow_le_rpow_of_exponent_le hx1 hKp
  -- the master bound
  have hσ : Cs * ((log x ^ CP) ^ 5 * log x ^ (d + 1) * meshBound d m (2 * √(d : ℝ) * x ^ 2) *
      v ^ 7) ≤ 1 := by
    generalize meshBound d m (2 * √(d : ℝ) * x ^ 2) = ρ at hρ0 hρ ⊢
    generalize log x ^ CP = PD at hPD1 E1 ⊢
    have hPD0 : 0 ≤ PD := by linarith
    calc Cs * (PD ^ 5 * log x ^ (d + 1) * ρ * v ^ 7)
        ≤ Cs * (PD ^ 5 * log x ^ (d + 1) * (K₀ * log x / v ^ 16) * v ^ 7) := by gcongr
      _ = Cs * K₀ * (PD ^ 5 * log x ^ (d + 2)) / v ^ 9 := by
          field_simp
          ring
      _ ≤ v ^ 9 / v ^ 9 := by gcongr
      _ = 1 := div_self (by positivity)
  obtain ⟨i4, i6, i7, i8, i9, i10, i11, i12, i13⟩ := hCs (log x ^ CP) (log x)
    (meshBound d m (2 * √(d : ℝ) * x ^ 2)) (v ^ 7) ((2 * √(d : ℝ) * x ^ 2) ^ (1 / 128 : ℝ))
    (((m : ℝ) ^ d)⁻¹) P PK eK n hPD1 hL1 hρ0 (one_le_pow₀ hv1) (rpow_nonneg hDiam0 _)
    hDiam128 (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hm1)) hP hPK heK hn hσ
  exact ⟨hL1, hPD1, i4, hρlow, i6, i7, i8, i9, i10, i11, i12, i13, i14⟩

end SandpileBall
