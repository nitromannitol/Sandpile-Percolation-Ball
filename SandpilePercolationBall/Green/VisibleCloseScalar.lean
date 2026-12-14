import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The scalar error bound of the close regime

Let `d ≥ 2`, `l ≥ 1`, `0 < κ₁ ≤ 1`, `0 ≤ η ≤ 1/17`, `0 ≤ μ ≤ α/4`, and write `r = κ₁ l / 2`,
`ρ = κ₁ l^{1-η} / 8`. Suppose `1 ≤ T₀ ≤ s`, `l^α ≤ 2 s`, `64 s ≤ κ₁ l^{1-η}`, `T₀ ≤ K₁ l^μ`, and
that the nonnegative quantities `B, S₁, S₀` satisfy `B ≤ l N`, `s S₁ ≤ l² N` and
`S₀ ≤ l² N / (s l^{-α/4})`. With
`F = B / ρ + s S₁ / ρ² + T₀² (1 + s / ρ^{15/16}) S₀ / ρ²`,
the scaled error of the close regime
`l^{d-2} ((r^{3/2-d} + ρ³ / r^{d+1} + ρ^{7/8} / r^{d-1}) F + (s^{7/8} S₁ + T₀² S₀) / r^d
  + s² S₁ / r^{d+1})`
is at most `2^{d+9} (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8}) N` (`closeError_le`).

The proof bounds `F ≤ 4 (1 + K₁²) (l/ρ)² N = 256 (1 + K₁²) κ₁^{-2} l^{2η} N`, and then each of
the five terms by a multiple of `2^d (1 + K₁²) κ₁^{-(d+2)} N` times `l^{-η}` or `l^{-α/8}`, using
`l^{d-2} r^{3/2-d} ≤ 2^d κ₁^{-d} l^{-3η}`, `ρ^{7/8} ≤ l^{1-3η}`,
`s^{7/8} S₁ + T₀² S₀ ≤ 2 (1 + K₁²) l^{2-α/8} N` and `s² S₁ ≤ κ₁ l^{3-η} N / 64`.

## Main statements

* `closeError_le`: the scaled error of the close regime is at most
  `2^{d+9} (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8}) N`.
-/

namespace SandpileBall

/-- The exponent comparisons: `l^{2μ} l^{α/4} ≤ 2 s^{15/16}`, `l^{2μ} l^{α/4} l^{α/8} ≤ 2 s` and
`l^{α/8} s^{7/8} ≤ 2 s`, when `l ≥ 1`, `s ≥ 1`, `0 ≤ μ ≤ α/4` and `l^α ≤ 2 s`. -/
private lemma visCloseScalar_rpow_facts {l s μ α : ℝ} (hl : 1 ≤ l) (hs : 1 ≤ s) (hμ : 0 ≤ μ)
    (hμα : μ ≤ α / 4) (hsα : l ^ α ≤ 2 * s) :
    (l ^ μ) ^ 2 * l ^ (α / 4) ≤ 2 * s ^ ((15 : ℝ) / 16) ∧
      (l ^ μ) ^ 2 * l ^ (α / 4) * l ^ (α / 8) ≤ 2 * s ∧
      l ^ (α / 8) * s ^ ((7 : ℝ) / 8) ≤ 2 * s := by
  have hl0 : 0 < l := by linarith
  have hs0 : 0 < s := by linarith
  have hα : 0 ≤ α := by linarith
  have hla : 0 ≤ l ^ α := Real.rpow_nonneg hl0.le α
  have hsq : (l ^ μ) ^ 2 = l ^ (μ * 2) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hl0.le]
  refine ⟨?_, ?_, ?_⟩
  · calc (l ^ μ) ^ 2 * l ^ (α / 4) = l ^ (μ * 2 + α / 4) := by
          rw [Real.rpow_add hl0, hsq]
      _ ≤ l ^ (α * ((15 : ℝ) / 16)) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
      _ = (l ^ α) ^ ((15 : ℝ) / 16) := Real.rpow_mul hl0.le _ _
      _ ≤ (2 * s) ^ ((15 : ℝ) / 16) := Real.rpow_le_rpow hla hsα (by norm_num)
      _ = 2 ^ ((15 : ℝ) / 16) * s ^ ((15 : ℝ) / 16) := Real.mul_rpow (by norm_num) hs0.le
      _ ≤ 2 * s ^ ((15 : ℝ) / 16) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
            (Real.rpow_nonneg hs0.le _)
  · calc (l ^ μ) ^ 2 * l ^ (α / 4) * l ^ (α / 8) = l ^ (μ * 2 + α / 4 + α / 8) := by
          rw [Real.rpow_add hl0, Real.rpow_add hl0, hsq]
      _ ≤ l ^ α := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
      _ ≤ 2 * s := hsα
  · calc l ^ (α / 8) * s ^ ((7 : ℝ) / 8) = (l ^ α) ^ ((1 : ℝ) / 8) * s ^ ((7 : ℝ) / 8) := by
          rw [div_eq_mul_one_div α 8, Real.rpow_mul hl0.le]
      _ ≤ (2 * s) ^ ((1 : ℝ) / 8) * s ^ ((7 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hla hsα (by norm_num))
            (Real.rpow_nonneg hs0.le _)
      _ = 2 ^ ((1 : ℝ) / 8) * (s ^ ((1 : ℝ) / 8) * s ^ ((7 : ℝ) / 8)) := by
          rw [Real.mul_rpow (by norm_num) hs0.le]; ring
      _ = 2 ^ ((1 : ℝ) / 8) * s := by
          rw [← Real.rpow_add hs0, show (1 : ℝ) / 8 + 7 / 8 = 1 by norm_num, Real.rpow_one]
      _ ≤ 2 * s :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) hs0.le

/-- The factor of the first term: `l^e r^{3/2-(e+2)} ≤ 2^{e+2} κ₁^{-(e+2)} (l^η)^{-3}` for
`r = κ₁ l / 2`, `l ≥ 1`, `0 < κ₁ ≤ 1` and `0 ≤ η ≤ 1/17`. -/
private lemma visCloseScalar_T1_factor {e : ℕ} {κ₁ l η : ℝ} (hl : 1 ≤ l) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1) (hη' : η ≤ 1 / 17) :
    l ^ e * (κ₁ * l / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) ≤
      2 ^ (e + 2) / κ₁ ^ (e + 2) / (l ^ η) ^ 3 := by
  have hl0 : 0 < l := by linarith
  have hk : 0 < κ₁ / 2 := by positivity
  have hk1 : κ₁ / 2 ≤ 1 := by linarith
  have hsplit : (κ₁ * l / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) =
      (κ₁ / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) *
        l ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) := by
    rw [show κ₁ * l / 2 = κ₁ / 2 * l by ring, Real.mul_rpow hk.le hl0.le]
  have hk_le : (κ₁ / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) ≤ 2 ^ (e + 2) / κ₁ ^ (e + 2) := by
    calc (κ₁ / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ))
        ≤ (κ₁ / 2) ^ (-((e + 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge hk hk1 (by linarith)
      _ = 2 ^ (e + 2) / κ₁ ^ (e + 2) := by
          rw [Real.rpow_neg hk.le, Real.rpow_natCast, div_pow, inv_div]
  have hl_eq : l ^ e * l ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) = l ^ (-((1 : ℝ) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hl0]
    congr 1
    push_cast
    ring
  have hl_le : l ^ (-((1 : ℝ) / 2)) ≤ 1 / (l ^ η) ^ 3 := by
    have h3 : (l ^ η) ^ 3 = l ^ (η * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
      norm_num
    rw [h3, Real.rpow_neg hl0.le, one_div (l ^ (η * 3))]
    exact inv_anti₀ (Real.rpow_pos_of_pos hl0 _)
      (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
  have hpos : 0 ≤ (κ₁ / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) := Real.rpow_nonneg hk.le _
  calc l ^ e * (κ₁ * l / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ))
      = (κ₁ / 2) ^ ((3 : ℝ) / 2 - ((e + 2 : ℕ) : ℝ)) * l ^ (-((1 : ℝ) / 2)) := by
        rw [hsplit, ← hl_eq]; ring
    _ ≤ 2 ^ (e + 2) / κ₁ ^ (e + 2) * (1 / (l ^ η) ^ 3) :=
        mul_le_mul hk_le hl_le (Real.rpow_nonneg hl0.le _) (by positivity)
    _ = 2 ^ (e + 2) / κ₁ ^ (e + 2) / (l ^ η) ^ 3 := by ring

/-- The factor of the third term: `ρ^{7/8} ≤ l (l^η)^{-3}` for `ρ = κ₁ l^{1-η} / 8`, `l ≥ 1`,
`0 < κ₁ ≤ 1` and `0 ≤ η ≤ 1/17`. -/
private lemma visCloseScalar_rho_rpow_le {κ₁ l η : ℝ} (hl : 1 ≤ l) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1) (hη' : η ≤ 1 / 17) :
    (κ₁ * l ^ (1 - η) / 8) ^ ((7 : ℝ) / 8) ≤ l / (l ^ η) ^ 3 := by
  have hl0 : 0 < l := by linarith
  have hu0 : 0 ≤ l ^ (1 - η) := Real.rpow_nonneg hl0.le _
  have hu : κ₁ * l ^ (1 - η) / 8 ≤ l ^ (1 - η) := by
    have : κ₁ * l ^ (1 - η) ≤ 1 * l ^ (1 - η) := mul_le_mul_of_nonneg_right hκ₁1 hu0
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc (κ₁ * l ^ (1 - η) / 8) ^ ((7 : ℝ) / 8) * (l ^ η) ^ 3
      ≤ (l ^ (1 - η)) ^ ((7 : ℝ) / 8) * (l ^ η) ^ 3 := by gcongr
    _ = l ^ ((1 - η) * ((7 : ℝ) / 8)) * l ^ (η * 3) := by
        rw [← Real.rpow_mul hl0.le]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
        norm_num
    _ = l ^ ((1 - η) * ((7 : ℝ) / 8) + η * 3) := (Real.rpow_add hl0 _ _).symm
    _ ≤ l ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
    _ = l := Real.rpow_one l

/-- The bound on `F = B / ρ + s S₁ / ρ² + T₀² (1 + s / ρ^{15/16}) S₀ / ρ²`:
`F ≤ 4 (1 + K₁²) (l / ρ)² N`, when `1 ≤ s ≤ ρ ≤ l`, `1 ≤ T₀ ≤ K₁ A`, `A² M ≤ 2 s^{15/16}`,
`B ≤ l N`, `s S₁ ≤ l² N` and `S₀ ≤ l² N / (s M⁻¹)`. -/
private lemma visCloseScalar_F_le {l ρ s T₀ K₁ A M B S₁ S₀ N : ℝ} (hρ : 0 < ρ) (hρl : ρ ≤ l)
    (hs : 1 ≤ s) (hsρ : s ≤ ρ) (hT₀ : 1 ≤ T₀) (hTA : T₀ ≤ K₁ * A) (hM : 0 < M)
    (hAM : A ^ 2 * M ≤ 2 * s ^ ((15 : ℝ) / 16)) (hS₀ : 0 ≤ S₀) (hN : 0 ≤ N)
    (hBN : B ≤ l * N) (hSN : s * S₁ ≤ l ^ 2 * N) (hS₀N : S₀ ≤ l ^ 2 * N / (s * M⁻¹)) :
    B / ρ + s * S₁ / ρ ^ 2 + T₀ ^ 2 * (1 + s / ρ ^ ((15 : ℝ) / 16)) * S₀ / ρ ^ 2 ≤
      4 * (1 + K₁ ^ 2) * (l / ρ) ^ 2 * N := by
  have hs0 : 0 < s := by linarith
  have hq : 1 ≤ l / ρ := (one_le_div hρ).mpr hρl
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : B / ρ ≤ (l / ρ) ^ 2 * N := by
    calc B / ρ ≤ l * N / ρ := div_le_div_of_nonneg_right hBN hρ.le
      _ = l / ρ * N := by ring
      _ ≤ (l / ρ) ^ 2 * N := by
          refine mul_le_mul_of_nonneg_right ?_ hN
          rw [sq]
          exact le_mul_of_one_le_left (by linarith) hq
  have h2 : s * S₁ / ρ ^ 2 ≤ (l / ρ) ^ 2 * N := by
    calc s * S₁ / ρ ^ 2 ≤ l ^ 2 * N / ρ ^ 2 := div_le_div_of_nonneg_right hSN hρ2.le
      _ = (l / ρ) ^ 2 * N := by rw [div_pow]; ring
  have h3 : T₀ ^ 2 * (1 + s / ρ ^ ((15 : ℝ) / 16)) * S₀ / ρ ^ 2 ≤
      4 * (K₁ ^ 2 * ((l / ρ) ^ 2 * N)) := by
    have hσ1 : 1 ≤ s ^ ((15 : ℝ) / 16) := Real.one_le_rpow hs (by norm_num)
    have hσs : s ^ ((15 : ℝ) / 16) ≤ s := Real.rpow_le_self_of_one_le hs (by norm_num)
    have hστ : s ^ ((15 : ℝ) / 16) ≤ ρ ^ ((15 : ℝ) / 16) :=
      Real.rpow_le_rpow hs0.le hsρ (by norm_num)
    generalize s ^ ((15 : ℝ) / 16) = σ at hσ1 hσs hστ hAM
    generalize ρ ^ ((15 : ℝ) / 16) = τ at hστ ⊢
    have hσ0 : 0 < σ := by linarith
    have hY : 1 + s / τ ≤ 2 * s / σ := by
      have h₁ : s / τ ≤ s / σ := div_le_div_of_nonneg_left hs0.le hσ0 hστ
      have h₂ : 1 ≤ s / σ := (one_le_div hσ0).mpr hσs
      have h₃ : 2 * s / σ = s / σ + s / σ := by ring
      linarith
    have hX : T₀ ^ 2 ≤ K₁ ^ 2 * A ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hTA 2
    have hZ : S₀ ≤ l ^ 2 * N * M / s := by
      calc S₀ ≤ l ^ 2 * N / (s * M⁻¹) := hS₀N
        _ = l ^ 2 * N * M / s := by field_simp
    have hY0 : 0 ≤ 1 + s / τ := by
      have : 0 < τ := by linarith
      positivity
    have hnum : T₀ ^ 2 * (1 + s / τ) * S₀ ≤ 4 * (K₁ ^ 2 * (l ^ 2 * N)) := by
      calc T₀ ^ 2 * (1 + s / τ) * S₀
          ≤ K₁ ^ 2 * A ^ 2 * (2 * s / σ) * (l ^ 2 * N * M / s) :=
            mul_le_mul (mul_le_mul hX hY hY0 (by positivity)) hZ hS₀ (by positivity)
        _ = 2 * (K₁ ^ 2 * (l ^ 2 * N)) * (A ^ 2 * M) / σ := by field_simp
        _ ≤ 2 * (K₁ ^ 2 * (l ^ 2 * N)) * (2 * σ) / σ := by gcongr
        _ = 4 * (K₁ ^ 2 * (l ^ 2 * N)) := by field_simp; ring
    calc T₀ ^ 2 * (1 + s / τ) * S₀ / ρ ^ 2 ≤ 4 * (K₁ ^ 2 * (l ^ 2 * N)) / ρ ^ 2 :=
          div_le_div_of_nonneg_right hnum hρ2.le
      _ = 4 * (K₁ ^ 2 * ((l / ρ) ^ 2 * N)) := by rw [div_pow]; ring
  have h4 : 4 * (1 + K₁ ^ 2) * (l / ρ) ^ 2 * N =
      4 * ((l / ρ) ^ 2 * N) + 4 * (K₁ ^ 2 * ((l / ρ) ^ 2 * N)) := by ring
  have h5 : 0 ≤ (l / ρ) ^ 2 * N := by positivity
  linarith

/-- The fourth numerator: `s^{7/8} S₁ + T₀² S₀ ≤ 2 (1 + K₁²) l² N / Q`, when `1 ≤ T₀ ≤ K₁ A`,
`A² M Q ≤ 2 s`, `Q s^{7/8} ≤ 2 s`, `s S₁ ≤ l² N` and `S₀ ≤ l² N / (s M⁻¹)`. -/
private lemma visCloseScalar_X4_le {l s T₀ K₁ A M Q S₁ S₀ N : ℝ} (hs : 1 ≤ s) (hT₀ : 1 ≤ T₀)
    (hTA : T₀ ≤ K₁ * A) (hM : 0 < M) (hQ : 0 < Q) (hAMQ : A ^ 2 * M * Q ≤ 2 * s)
    (hQs : Q * s ^ ((7 : ℝ) / 8) ≤ 2 * s) (hS₁ : 0 ≤ S₁) (hS₀ : 0 ≤ S₀) (hN : 0 ≤ N)
    (hSN : s * S₁ ≤ l ^ 2 * N) (hS₀N : S₀ ≤ l ^ 2 * N / (s * M⁻¹)) :
    s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀ ≤ 2 * (1 + K₁ ^ 2) * l ^ 2 * N / Q := by
  have hs0 : 0 < s := by linarith
  have h1 : s ^ ((7 : ℝ) / 8) * S₁ ≤ 2 * l ^ 2 * N / Q := by
    rw [le_div_iff₀ hQ]
    calc s ^ ((7 : ℝ) / 8) * S₁ * Q = Q * s ^ ((7 : ℝ) / 8) * S₁ := by ring
      _ ≤ 2 * s * S₁ := mul_le_mul_of_nonneg_right hQs hS₁
      _ = 2 * (s * S₁) := by ring
      _ ≤ 2 * l ^ 2 * N := by linarith
  have h2 : T₀ ^ 2 * S₀ ≤ 2 * K₁ ^ 2 * l ^ 2 * N / Q := by
    have hX : T₀ ^ 2 ≤ K₁ ^ 2 * A ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) hTA 2
    have hZ : S₀ ≤ l ^ 2 * N * M / s := by
      calc S₀ ≤ l ^ 2 * N / (s * M⁻¹) := hS₀N
        _ = l ^ 2 * N * M / s := by field_simp
    rw [le_div_iff₀ hQ]
    calc T₀ ^ 2 * S₀ * Q ≤ K₁ ^ 2 * A ^ 2 * (l ^ 2 * N * M / s) * Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul hX hZ hS₀ (by positivity)) hQ.le
      _ = K₁ ^ 2 * (l ^ 2 * N) * (A ^ 2 * M * Q) / s := by field_simp
      _ ≤ K₁ ^ 2 * (l ^ 2 * N) * (2 * s) / s := by gcongr
      _ = 2 * K₁ ^ 2 * l ^ 2 * N := by field_simp
  have h3 : 2 * (1 + K₁ ^ 2) * l ^ 2 * N / Q = 2 * l ^ 2 * N / Q + 2 * K₁ ^ 2 * l ^ 2 * N / Q := by
    ring
  linarith

/-- The fifth numerator: `s² S₁ ≤ (1 + K₁²) κ₁ l³ N / (64 P)`, when `64 s ≤ κ₁ l / P` and
`s S₁ ≤ l² N`. -/
private lemma visCloseScalar_X5_le {l s κ₁ K₁ P S₁ N : ℝ} (hl : 0 < l) (hκ₁ : 0 < κ₁)
    (hP : 0 < P) (hs : 0 ≤ s) (hN : 0 ≤ N) (hsl : 64 * s ≤ κ₁ * (l / P))
    (hSN : s * S₁ ≤ l ^ 2 * N) :
    s ^ 2 * S₁ ≤ (1 + K₁ ^ 2) * κ₁ * l ^ 3 * N / (64 * P) := by
  rw [le_div_iff₀ (by positivity)]
  have hK : 1 ≤ 1 + K₁ ^ 2 := le_add_of_nonneg_right (sq_nonneg K₁)
  calc s ^ 2 * S₁ * (64 * P) = s * S₁ * (64 * s) * P := by ring
    _ ≤ l ^ 2 * N * (κ₁ * (l / P)) * P :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hSN hsl (by linarith) (by positivity)) hP.le
    _ = 1 * (κ₁ * l ^ 3 * N) := by field_simp
    _ ≤ (1 + K₁ ^ 2) * (κ₁ * l ^ 3 * N) :=
        mul_le_mul_of_nonneg_right hK (by positivity)
    _ = (1 + K₁ ^ 2) * κ₁ * l ^ 3 * N := by ring

/-- The assembly of the five terms, in terms of the factors already bounded. -/
private lemma visCloseScalar_assemble {e : ℕ} {l κ₁ K₁ P Q r ρ A₁ R₇ X₄ X₅ F N : ℝ}
    (hl : 0 < l) (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hP : 0 < P) (hQ : 0 < Q) (hN : 0 ≤ N)
    (hr : r = κ₁ * l / 2) (hρ : ρ = κ₁ * (l / P) / 8) (hF0 : 0 ≤ F)
    (hF : F ≤ 4 * (1 + K₁ ^ 2) * (l / ρ) ^ 2 * N)
    (hA₁ : l ^ e * A₁ ≤ 2 ^ (e + 2) / κ₁ ^ (e + 2) / P ^ 3)
    (hR₇ : R₇ ≤ l / P ^ 3) (hX₄ : X₄ ≤ 2 * (1 + K₁ ^ 2) * l ^ 2 * N / Q)
    (hX₅ : X₅ ≤ (1 + K₁ ^ 2) * κ₁ * l ^ 3 * N / (64 * P)) :
    l ^ e * ((A₁ + ρ ^ 3 / r ^ (e + 2 + 1) + R₇ / r ^ (e + 1)) * F + X₄ / r ^ (e + 2) +
        X₅ / r ^ (e + 2 + 1)) ≤
      2 ^ (e + 2 + 9) * (1 + K₁ ^ 2) / κ₁ ^ (e + 2 + 2) * (P⁻¹ + Q⁻¹) * N := by
  have hr0 : 0 < r := by rw [hr]; positivity
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hle : 0 ≤ l ^ e := by positivity
  have hK : 0 ≤ 1 + K₁ ^ 2 := by positivity
  have hκ2 : κ₁ ^ 2 ≤ 1 := pow_le_one₀ hκ₁.le hκ₁1
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ (e + 2) * (1 + K₁ ^ 2) / κ₁ ^ (e + 4) * N := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hGP : 0 ≤ G * P⁻¹ := by positivity
  have hGQ : 0 ≤ G * Q⁻¹ := by positivity
  have hFb : F ≤ 256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2 := by
    calc F ≤ 4 * (1 + K₁ ^ 2) * (l / ρ) ^ 2 * N := hF
      _ = 256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2 := by rw [hρ]; field_simp; ring
  have hFb0 : 0 ≤ 256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2 := by positivity
  have h1 : l ^ e * A₁ * F ≤ 256 * (G * P⁻¹) := by
    calc l ^ e * A₁ * F
        ≤ 2 ^ (e + 2) / κ₁ ^ (e + 2) / P ^ 3 * (256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2) :=
          mul_le_mul hA₁ hFb hF0 (by positivity)
      _ = 256 * (G * P⁻¹) := by rw [hG]; field_simp; ring
  have h2 : l ^ e * (ρ ^ 3 / r ^ (e + 2 + 1)) * F ≤ G * P⁻¹ := by
    calc l ^ e * (ρ ^ 3 / r ^ (e + 2 + 1)) * F
        ≤ l ^ e * (ρ ^ 3 / r ^ (e + 2 + 1)) * (256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2) :=
          mul_le_mul_of_nonneg_left hFb (by positivity)
      _ = κ₁ ^ 2 * (G * P⁻¹) := by
          rw [hG, hρ, hr]; simp only [div_pow, mul_pow]; field_simp; ring
      _ ≤ 1 * (G * P⁻¹) := mul_le_mul_of_nonneg_right hκ2 hGP
      _ = G * P⁻¹ := one_mul _
  have h3 : l ^ e * (R₇ / r ^ (e + 1)) * F ≤ 128 * (G * P⁻¹) := by
    calc l ^ e * (R₇ / r ^ (e + 1)) * F
        ≤ l ^ e * (l / P ^ 3 / r ^ (e + 1)) * (256 * (1 + K₁ ^ 2) * P ^ 2 * N / κ₁ ^ 2) := by
          gcongr
      _ = κ₁ * (128 * (G * P⁻¹)) := by
          rw [hG, hr]; simp only [div_pow, mul_pow]; field_simp; ring
      _ ≤ 1 * (128 * (G * P⁻¹)) := mul_le_mul_of_nonneg_right hκ₁1 (by positivity)
      _ = 128 * (G * P⁻¹) := one_mul _
  have h4 : l ^ e * (X₄ / r ^ (e + 2)) ≤ 2 * (G * Q⁻¹) := by
    calc l ^ e * (X₄ / r ^ (e + 2))
        ≤ l ^ e * (2 * (1 + K₁ ^ 2) * l ^ 2 * N / Q / r ^ (e + 2)) := by gcongr
      _ = κ₁ ^ 2 * (2 * (G * Q⁻¹)) := by
          rw [hG, hr]; simp only [div_pow, mul_pow]; field_simp; ring
      _ ≤ 1 * (2 * (G * Q⁻¹)) := mul_le_mul_of_nonneg_right hκ2 (by positivity)
      _ = 2 * (G * Q⁻¹) := one_mul _
  have h5 : l ^ e * (X₅ / r ^ (e + 2 + 1)) ≤ G * P⁻¹ := by
    calc l ^ e * (X₅ / r ^ (e + 2 + 1))
        ≤ l ^ e * ((1 + K₁ ^ 2) * κ₁ * l ^ 3 * N / (64 * P) / r ^ (e + 2 + 1)) := by gcongr
      _ = κ₁ ^ 2 / 32 * (G * P⁻¹) := by
          rw [hG, hr]; simp only [div_pow, mul_pow]; field_simp; ring
      _ ≤ 1 * (G * P⁻¹) := mul_le_mul_of_nonneg_right (by linarith) hGP
      _ = G * P⁻¹ := one_mul _
  have hsplit : l ^ e * ((A₁ + ρ ^ 3 / r ^ (e + 2 + 1) + R₇ / r ^ (e + 1)) * F +
      X₄ / r ^ (e + 2) + X₅ / r ^ (e + 2 + 1)) =
      l ^ e * A₁ * F + l ^ e * (ρ ^ 3 / r ^ (e + 2 + 1)) * F + l ^ e * (R₇ / r ^ (e + 1)) * F +
        l ^ e * (X₄ / r ^ (e + 2)) + l ^ e * (X₅ / r ^ (e + 2 + 1)) := by ring
  have hrhs : 2 ^ (e + 2 + 9) * (1 + K₁ ^ 2) / κ₁ ^ (e + 2 + 2) * (P⁻¹ + Q⁻¹) * N =
      512 * (G * P⁻¹) + 512 * (G * Q⁻¹) := by rw [hG]; ring
  rw [hsplit, hrhs]
  linarith

/-- **The error of the close regime.** Let `d ≥ 2`, `l ≥ 1`, `0 < κ₁ ≤ 1`, `0 ≤ η ≤ 1/17`,
`0 ≤ μ ≤ α/4`, and write `r = κ₁ l / 2`, `ρ = κ₁ l^{1-η} / 8`. Suppose `1 ≤ T₀ ≤ s`,
`l^α ≤ 2 s`, `64 s ≤ κ₁ l^{1-η}`, `T₀ ≤ K₁ l^μ`, `0 ≤ B ≤ l N`, `0 ≤ S₁` with `s S₁ ≤ l² N`,
and `0 ≤ S₀ ≤ l² N / (s l^{-α/4})`. Then, with
`F = B / ρ + s S₁ / ρ² + T₀² (1 + s / ρ^{15/16}) S₀ / ρ²`, the scaled error
`l^{d-2} ((r^{3/2-d} + ρ³ / r^{d+1} + ρ^{7/8} / r^{d-1}) F + (s^{7/8} S₁ + T₀² S₀) / r^d
  + s² S₁ / r^{d+1})` is at most `2^{d+9} (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8}) N`. -/
theorem closeError_le {d : ℕ} {l κ₁ η μ α K₁ s T₀ B S₁ S₀ N : ℝ} (hd : 2 ≤ d) (hl : 1 ≤ l)
    (hκ₁ : 0 < κ₁) (hκ₁1 : κ₁ ≤ 1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 17) (hμ : 0 ≤ μ)
    (hμα : μ ≤ α / 4) (hT₀ : 1 ≤ T₀) (hTs : T₀ ≤ s) (hsα : l ^ α ≤ 2 * s)
    (hsl : 64 * s ≤ κ₁ * l ^ (1 - η)) (hTK : T₀ ≤ K₁ * l ^ μ) (hB : 0 ≤ B) (hS₁ : 0 ≤ S₁)
    (hS₀ : 0 ≤ S₀) (hBN : B ≤ l * N) (hSN : s * S₁ ≤ l ^ 2 * N)
    (hS₀N : S₀ ≤ l ^ 2 * N / (s * l ^ (-(α / 4)))) :
    l ^ ((d : ℝ) - 2) *
        (((κ₁ * l / 2) ^ ((3 : ℝ) / 2 - d) +
              (κ₁ * l ^ (1 - η) / 8) ^ 3 / (κ₁ * l / 2) ^ (d + 1) +
              (κ₁ * l ^ (1 - η) / 8) ^ ((7 : ℝ) / 8) / (κ₁ * l / 2) ^ (d - 1)) *
            (B / (κ₁ * l ^ (1 - η) / 8) + s * S₁ / (κ₁ * l ^ (1 - η) / 8) ^ 2 +
              T₀ ^ 2 * (1 + s / (κ₁ * l ^ (1 - η) / 8) ^ ((15 : ℝ) / 16)) * S₀ /
                (κ₁ * l ^ (1 - η) / 8) ^ 2) +
          (s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / (κ₁ * l / 2) ^ d +
          s ^ 2 * S₁ / (κ₁ * l / 2) ^ (d + 1)) ≤
      2 ^ (d + 9) * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) * (l ^ (-η) + l ^ (-(α / 8))) * N := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hl0 : 0 < l := by linarith
  have hN : 0 ≤ N := by
    by_contra hN
    push Not at hN
    have : l * N < 0 := mul_neg_of_pos_of_neg hl0 hN
    linarith
  have hs : 1 ≤ s := le_trans hT₀ hTs
  have hP : 0 < l ^ η := Real.rpow_pos_of_pos hl0 η
  have hQ : 0 < l ^ (α / 8) := Real.rpow_pos_of_pos hl0 _
  have hM : 0 < l ^ (α / 4) := Real.rpow_pos_of_pos hl0 _
  have hlη : l ^ (1 - η) = l / l ^ η := by rw [Real.rpow_sub hl0, Real.rpow_one]
  obtain ⟨hAM, hAMQ, hQs⟩ := visCloseScalar_rpow_facts hl hs hμ hμα hsα
  have hρl : κ₁ * l ^ (1 - η) / 8 ≤ l := by
    have h1 : l ^ (1 - η) ≤ l := by
      simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1 - η ≤ 1 by linarith)
    have h2 : κ₁ * l ^ (1 - η) ≤ 1 * l := mul_le_mul hκ₁1 h1 (by positivity) zero_le_one
    linarith
  have hsρ : s ≤ κ₁ * l ^ (1 - η) / 8 := by linarith
  rw [Real.rpow_neg hl0.le] at hS₀N
  have hF := visCloseScalar_F_le (K₁ := K₁) (by positivity) hρl hs hsρ hT₀ hTK hM hAM hS₀ hN
    hBN hSN hS₀N
  have hX₄ := visCloseScalar_X4_le hs hT₀ hTK hM hQ hAMQ hQs hS₁ hS₀ hN hSN hS₀N
  have hX₅ := visCloseScalar_X5_le (K₁ := K₁) hl0 hκ₁ hP (by linarith) hN
    (by rw [← hlη]; exact hsl) hSN
  have hA₁ := visCloseScalar_T1_factor (e := e) hl hκ₁ hκ₁1 hη'
  have hR₇ := visCloseScalar_rho_rpow_le hl hκ₁ hκ₁1 hη'
  have hF0 : 0 ≤ B / (κ₁ * l ^ (1 - η) / 8) + s * S₁ / (κ₁ * l ^ (1 - η) / 8) ^ 2 +
      T₀ ^ 2 * (1 + s / (κ₁ * l ^ (1 - η) / 8) ^ ((15 : ℝ) / 16)) * S₀ /
        (κ₁ * l ^ (1 - η) / 8) ^ 2 := by
    have : 0 < κ₁ * l ^ (1 - η) / 8 := by positivity
    have : 0 ≤ s := by linarith
    positivity
  have hde : ((e + 2 : ℕ) : ℝ) - 2 = (e : ℝ) := by push_cast; ring
  rw [hde, Real.rpow_natCast, show e + 2 - 1 = e + 1 by omega, Real.rpow_neg hl0.le η,
    Real.rpow_neg hl0.le (α / 8)]
  exact visCloseScalar_assemble hl0 hκ₁ hκ₁1 hP hQ hN rfl (by rw [hlη]) hF0 hF hA₁ hR₇ hX₄ hX₅

end SandpileBall
