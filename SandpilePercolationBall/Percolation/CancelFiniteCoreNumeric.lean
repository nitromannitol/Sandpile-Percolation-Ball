import SandpilePercolationBall.Percolation.CancelNumeric

/-!
# Numerical lemmas for the finite-volume cancellation step

Section 5 of the proof, the estimate `(cancel)` for the phase of `(finiteF)`. The comparisons
used at one reveal, stated for real numbers.

* *The numerical conditions.* With `C_U = K_b 2π (C_ξ + c/2)`, `C_V = λ (C_ξ + c/2)`,
  `c_U = π c / 2`, `c_V = λ c / 2` and `K_b = 4π + 2κ + (1 + κ + 1/4)`, the conclusions of
  `cancel_numeric` give the numerical hypotheses of the block bound with the endpoint
  replacement: `M_U = 2π (C_ξ + c/2) M`, `M_V = C_V`, `M_F ≤ 2 κ M_U M_V`,
  `M_G = (1 + κ + 1/4) M_U M_V`, so that `M_F + M_G ≤ C_U M C_V`, and its final bound
  dominates the output of the block bound (`cancelFinite_numeric_transfer`). The base
  `1 - (2 p (1 - p))^n (1 - b)` of that output is nonnegative since `b ∈ [1/2, 1]`.
* *Powers of `D`.* One bound `A D^{K_c} P_D³ log D ≤ D^{K_p}` dominates every product of a
  component of `A` with `D^e P_D^j (log D)^i`, `e ≤ K_c`, `j ≤ 3`, `i ≤ 1`
  (`cancelFinite_pow_facts`).
* *The radius.* For `a = min ρ (δ/2)` and `D^{K_p} ≤ a R`, the cluster ball `B_{R ρ}(R X₀)`
  contains the box of the reveal with margin `R δ / 2` (`cancelFinite_radius_facts`), and
  `(R ρ)^{-1/3} ≤ Diam^{-2d}` once `Diam^{2d} ≤ D^{K_p}` (`cancelFinite_inv_mul_inv`).

The error budget of the endpoint replacement is in `CancelFiniteCoreBudget`.
-/

open Real

namespace SandpileBall

/-- For `0 ≤ p ≤ 1`: `0 ≤ 1 - (2 p (1 - p))^n (1 - bernoulliCharBound p δ)`. -/
theorem one_sub_pow_mul_one_sub_bernoulliCharBound_nonneg {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (n : ℕ) (δ : ℝ) : 0 ≤ 1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p δ) := by
  have h0 : 0 ≤ 2 * p * (1 - p) := mul_nonneg (mul_nonneg zero_le_two hp₀) (sub_nonneg.2 hp₁)
  have h1 : 2 * p * (1 - p) ≤ 1 := by linarith [sq_nonneg (p - 1 / 2)]
  have hpow : (2 * p * (1 - p)) ^ n ≤ 1 := pow_le_one₀ h0 h1
  have hb₁ : 1 / 2 ≤ bernoulliCharBound p δ := by
    unfold bernoulliCharBound
    exact le_max_left _ _
  have hb₂ : bernoulliCharBound p δ ≤ 1 := by
    have : 0 ≤ 2 * p * (1 - p) * δ ^ 2 / π ^ 2 :=
      div_nonneg (mul_nonneg h0 (sq_nonneg δ)) (sq_nonneg π)
    unfold bernoulliCharBound
    exact max_le (by norm_num) (by linarith)
  have hprod : (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p δ) ≤ 1 * (1 / 2) :=
    mul_le_mul hpow (by linarith) (by linarith) zero_le_one
  linarith

/-- `(x^J e^a)^e ≤ (x^J e^b)^e` for `x ≥ 0`, `a ≤ b` and `e ≥ 0`. -/
theorem cancelFinite_rpow_mono {x a b e : ℝ} (hx : 0 ≤ x) (hab : a ≤ b) (he : 0 ≤ e) (J : ℕ) :
    (x ^ J * Real.exp a) ^ e ≤ (x ^ J * Real.exp b) ^ e :=
  Real.rpow_le_rpow (mul_nonneg (pow_nonneg hx J) (Real.exp_pos a).le)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab) (pow_nonneg hx J)) he

/-- **The numerical conditions with the endpoint replacement.** With
`C_U = K_b 2π (C_ξ + c/2)`, `K_b = 4π + 2κ + (1 + κ + 1/4)`, `C_V = λ (C_ξ + c/2)`,
`c_U = π c / 2` and `c_V = λ c / 2`, the conclusions `q ≤ 1/4`, `k! C_U M C_V C₁^n ≤ π`,
`k C_U M C_V q^k / (1 - q) ≤ δ / 2` and the final bound of `cancel_numeric` give
`k! M_U M_V C₁^n ≤ 1/4`, `k (M_F + M_G) q^k / (1 - q) ≤ δ' / 4` and the final bound for the
output of the block bound, where `M_U = 2π (C_ξ + c/2) M`, `M_V = λ (C_ξ + c/2)`,
`m_U = π c M`, `m_V = λ c / 2`, `M_F = 2π λ (2 (C_ξ + c/2)) (κ c/2) M`,
`M_G = (1 + κ + 1/4) M_U M_V` and `δ' = k! m_U m_V τ₀^k c₀^n = 2 δ`. -/
theorem cancelFinite_numeric_transfer
    {p c Cξ lam kap M C₁ ε τ₀ c₀ Kb CU CV cU cV MU MV MF MG mU mV E : ℝ} {n J : ℕ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (hc : 0 < c) (hCξ : 0 ≤ Cξ) (hlam : 0 < lam) (hkap : 0 ≤ kap)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁) (hε : 0 ≤ ε)
    (hKb : Kb = 4 * π + 2 * kap + (1 + kap + 1 / 4))
    (hCU : CU = Kb * (2 * π * (Cξ + c / 2))) (hCV : CV = lam * (Cξ + c / 2))
    (hcU : cU = π * c / 2) (hcV : cV = lam * c / 2)
    (hMU : MU = 2 * π * (Cξ + c / 2) * M) (hMV : MV = lam * (Cξ + c / 2))
    (hmU : mU = π * c * M) (hmV : mV = lam * c / 2)
    (hMF : MF = 2 * π * lam * (2 * (Cξ + c / 2)) * (kap * (c / 2)) * M)
    (hMG : MG = (1 + kap + (1 / 8 + 1 / 8)) * (MU * MV))
    (hq : ((n : ℝ) + 1 - 1) * C₁ + ε ≤ 1 / 4)
    (hπ : ((n + 1).factorial : ℝ) * (CU * M * CV) * C₁ ^ n ≤ π)
    (htail : ((n : ℝ) + 1) * (CU * M * CV) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n / 2)
    (hfinal : ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p
        (((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n / 2))) ^ J *
      Real.exp (8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε * CV *
        (J * ((n : ℝ) + 1) * (CU * M)))) ^ ((1 : ℝ) / 2 ^ n) ≤ E) :
    ((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n ≤ 1 / 4 ∧
    ((n : ℝ) + 1) * (MF + MG) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4 ∧
    ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p
        (((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4))) ^ J *
      Real.exp (8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
        (J * ((n : ℝ) + 1) * (MF + MG)))) ^ ((1 : ℝ) / 2 ^ n) ≤ E := by
  have hpi := Real.pi_pos
  have hKb4 : 4 * π ≤ Kb := by rw [hKb]; linarith
  have hMUV : 0 ≤ MU * MV := by rw [hMU, hMV]; positivity
  have hCUMV : CU * M * CV = Kb * (MU * MV) := by rw [hCU, hCV, hMU, hMV]; ring
  have hFG : MF + MG ≤ CU * M * CV := by
    have h₁ : 2 * kap * (MU * MV) - MF = 2 * π * lam * (2 * kap) * (Cξ + c / 2) * M * Cξ := by
      rw [hMF, hMU, hMV]; ring
    have h₂ : 0 ≤ 2 * π * lam * (2 * kap) * (Cξ + c / 2) * M * Cξ := by positivity
    have h₃ : 0 ≤ 4 * π * (MU * MV) := by positivity
    rw [hCUMV, hMG, hKb]
    linarith
  -- the bound on the product of the full mixed differences
  have hX : 0 ≤ ((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n := by positivity
  have hH : ((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n ≤ 1 / 4 := by
    have h' : π * (4 * (((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n)) ≤ π * 1 := by
      calc π * (4 * (((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n))
          = 4 * π * (((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n) := by ring
        _ ≤ Kb * (((n + 1).factorial : ℝ) * (MU * MV) * C₁ ^ n) :=
            mul_le_mul_of_nonneg_right hKb4 hX
        _ = ((n + 1).factorial : ℝ) * (CU * M * CV) * C₁ ^ n := by rw [hCUMV]; ring
        _ ≤ π * 1 := by rw [mul_one]; exact hπ
    have := le_of_mul_le_mul_left h' hpi
    linarith
  -- the tail
  have hn : ((n : ℝ) + 1 - 1) = n := by ring
  have hq0 : 0 ≤ ((n : ℝ) + 1 - 1) * C₁ + ε := by rw [hn]; positivity
  have hq1 : 0 < 1 - (((n : ℝ) + 1 - 1) * C₁ + ε) := by linarith
  have hfac : 0 ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
      (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 _)) hq1.le
  have e2 : ((n + 1).factorial : ℝ) * (cU * M * cV) * τ₀ ^ (n + 1) * c₀ ^ n / 2 =
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4 := by
    rw [hcU, hcV, hmU, hmV]; ring
  have htail' : ((n : ℝ) + 1) * (MF + MG) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
        (1 - (((n : ℝ) + 1 - 1) * C₁ + ε)) ≤
      ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n / 4 := by
    rw [← e2]
    refine le_trans ?_ htail
    calc ((n : ℝ) + 1) * (MF + MG) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
          (1 - (((n : ℝ) + 1 - 1) * C₁ + ε))
        = (MF + MG) * (((n : ℝ) + 1) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
          (1 - (((n : ℝ) + 1 - 1) * C₁ + ε))) := by ring
      _ ≤ (CU * M * CV) * (((n : ℝ) + 1) * (((n : ℝ) + 1 - 1) * C₁ + ε) ^ (n + 1) /
          (1 - (((n : ℝ) + 1 - 1) * C₁ + ε))) := mul_le_mul_of_nonneg_right hFG hfac
      _ = _ := by ring
  refine ⟨hH, htail', ?_⟩
  -- the final bound
  rw [← e2]
  refine le_trans (cancelFinite_rpow_mono
    (one_sub_pow_mul_one_sub_bernoulliCharBound_nonneg hp₀ hp₁ n _) ?_ (by positivity) J) hfinal
  have hco : 0 ≤ 8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
      (J * ((n : ℝ) + 1)) := by
    have := pow_nonneg (mul_nonneg zero_le_two hq0) (n - 1)
    positivity
  calc 8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
        (J * ((n : ℝ) + 1) * (MF + MG))
      = 8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
        (J * ((n : ℝ) + 1)) * (MF + MG) := by ring
    _ ≤ 8 * ((n : ℝ) + 1) * (2 * (((n : ℝ) + 1 - 1) * C₁ + ε)) ^ (n - 1) * ε *
        (J * ((n : ℝ) + 1)) * (CU * M * CV) := mul_le_mul_of_nonneg_left hFG hco
    _ = _ := by ring

/-- One power bound dominates a product of a component `x ≤ A` with `D^e P_D^j L^i`. -/
private lemma mul_le_of_component {A x Dr Kc PD L e DK : ℝ} {j i : ℕ} (hD : 1 ≤ Dr)
    (hPD : 1 ≤ PD) (hL : 1 ≤ L) (hx : 0 ≤ x) (hxA : x ≤ A) (he : e ≤ Kc) (hj : j ≤ 3)
    (hi : i ≤ 1) (hApow : A * Dr ^ Kc * PD ^ 3 * L ≤ DK) :
    x * (Dr ^ e * PD ^ j * L ^ i) ≤ DK := by
  have h1 : Dr ^ e ≤ Dr ^ Kc := Real.rpow_le_rpow_of_exponent_le hD he
  have h2 : PD ^ j ≤ PD ^ 3 := pow_le_pow_right₀ hPD hj
  have h3 : L ^ i ≤ L := (pow_le_pow_right₀ hL hi).trans_eq (pow_one L)
  have h0e : 0 ≤ Dr ^ e := Real.rpow_nonneg (by linarith) e
  have h0K : 0 ≤ Dr ^ Kc := Real.rpow_nonneg (by linarith) Kc
  have h0j : 0 ≤ PD ^ j := pow_nonneg (by linarith) j
  have h0i : 0 ≤ L ^ i := pow_nonneg (by linarith) i
  have h03 : 0 ≤ PD ^ 3 := pow_nonneg (by linarith) 3
  have hEle : Dr ^ e * PD ^ j * L ^ i ≤ Dr ^ Kc * PD ^ 3 * L :=
    mul_le_mul (mul_le_mul h1 h2 h0j h0K) h3 h0i (mul_nonneg h0K h03)
  calc x * (Dr ^ e * PD ^ j * L ^ i) ≤ A * (Dr ^ Kc * PD ^ 3 * L) :=
        mul_le_mul hxA hEle (mul_nonneg (mul_nonneg h0e h0j) h0i) (hx.trans hxA)
    _ = A * Dr ^ Kc * PD ^ 3 * L := by ring
    _ ≤ DK := hApow

/-- **Powers of `D`.** Let `D, P_D, L ≥ 1`, `K_c = 2 |C| + 4 d + 2` and
`A = (2√d)^{2d} + 4√d + B + 2 + R_k + 4ρ/δ + 128 (κ + 1) C₅ / c + 64 |C| / (c_F c) +
128 B C_u C₅ / (c_F c²) + 4 C₅ / c + 32 |C| C_u / (c_F c)`. If `A D^{K_c} P_D³ L ≤ D_K`, then
`D_K` dominates `P_D`, `√d (D² + 3 D) + B + 1`, `R_k`, `4ρ/δ`, `D^C`, `(2√d D²)^{2d}`,
`128 (κ + 1) C₅ P_D² L / c`, `64 |C| / (c_F c)` and `128 B C_u C₅ D^{2C} P_D³ / (c_F c²)`. -/
theorem cancelFinite_pow_facts {d : ℕ} {Dr PD L DK A Kc B Rk ρt δ kap C5 c C cF Cu : ℝ}
    (hD : 1 ≤ Dr) (hPD : 1 ≤ PD) (hL : 1 ≤ L) (hB : 0 ≤ B) (hRk : 0 ≤ Rk) (hρt : 0 < ρt)
    (hδ : 0 < δ) (hkap : 0 ≤ kap) (hC5 : 0 ≤ C5) (hc : 0 < c) (hcF : 0 < cF) (hCu : 0 ≤ Cu)
    (hA : A = (2 * √(d : ℝ)) ^ (2 * d) + 4 * √(d : ℝ) + B + 2 + Rk + 4 * ρt / δ +
      128 * (kap + 1) * C5 / c + 64 * |C| / (cF * c) + 128 * B * Cu * C5 / (cF * c ^ 2) +
      4 * C5 / c + 32 * |C| * Cu / (cF * c))
    (hKc : Kc = 2 * |C| + 4 * d + 2) (hApow : A * Dr ^ Kc * PD ^ 3 * L ≤ DK) :
    PD ≤ DK ∧ √(d : ℝ) * (Dr ^ 2 + 3 * Dr) + B + 1 ≤ DK ∧ Rk ≤ DK ∧ 4 * ρt / δ ≤ DK ∧
    Dr ^ C ≤ DK ∧ (2 * √(d : ℝ) * Dr ^ 2) ^ d * (2 * √(d : ℝ) * Dr ^ 2) ^ d ≤ DK ∧
    128 * (kap + 1) * C5 * PD ^ 2 * L ≤ c * DK ∧ 64 * |C| ≤ cF * c * DK ∧
    128 * B * Cu * C5 * (Dr ^ C * Dr ^ C * PD ^ 3) ≤ cF * c ^ 2 * DK ∧
    4 * C5 / c ≤ A ∧ 32 * |C| * Cu / (cF * c) ≤ A := by
  have hC0 := abs_nonneg C
  have t1 : 0 ≤ (2 * √(d : ℝ)) ^ (2 * d) := by positivity
  have t2 : 0 ≤ 4 * √(d : ℝ) := by positivity
  have t3 : 0 ≤ 4 * ρt / δ := by positivity
  have t4 : 0 ≤ 128 * (kap + 1) * C5 / c := by positivity
  have t5 : 0 ≤ 64 * |C| / (cF * c) := by positivity
  have t6 : 0 ≤ 128 * B * Cu * C5 / (cF * c ^ 2) := by positivity
  have t7 : 0 ≤ 4 * C5 / c := by positivity
  have t8 : 0 ≤ 32 * |C| * Cu / (cF * c) := by positivity
  have hD0 : 0 < Dr := by linarith
  have hK0 : (0 : ℝ) ≤ Kc := by rw [hKc]; positivity
  have key := fun (x e : ℝ) (j i : ℕ) (hx : 0 ≤ x) (hxA : x ≤ A) (he : e ≤ Kc) (hj : j ≤ 3)
      (hi : i ≤ 1) => mul_le_of_component hD hPD hL hx hxA he hj hi hApow
  have hcF' : cF ≠ 0 := hcF.ne'
  have hc' : c ≠ 0 := hc.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [hA]; linarith, by rw [hA]; linarith⟩
  · simpa only [Real.rpow_zero, pow_one, pow_zero, mul_one, one_mul] using
      key 1 0 1 0 zero_le_one (by rw [hA]; linarith) hK0 (by norm_num) (by norm_num)
  · have h := key (4 * √(d : ℝ) + B + 1) 2 0 0 (by positivity) (by rw [hA]; linarith)
      (by rw [hKc]; linarith) (by norm_num) (by norm_num)
    simp only [Real.rpow_two, pow_zero, mul_one] at h
    have hD2 : Dr ≤ Dr ^ 2 := le_self_pow₀ hD two_ne_zero
    have hD21 : 1 ≤ Dr ^ 2 := one_le_pow₀ hD
    have h1 : √(d : ℝ) * (Dr ^ 2 + 3 * Dr) ≤ √(d : ℝ) * (4 * Dr ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
    have h2 : B + 1 ≤ (B + 1) * Dr ^ 2 := le_mul_of_one_le_right (by linarith) hD21
    linarith
  · simpa only [Real.rpow_zero, pow_zero, mul_one] using
      key Rk 0 0 0 hRk (by rw [hA]; linarith) hK0 (by norm_num) (by norm_num)
  · simpa only [Real.rpow_zero, pow_zero, mul_one] using
      key (4 * ρt / δ) 0 0 0 t3 (by rw [hA]; linarith) hK0 (by norm_num) (by norm_num)
  · simpa only [pow_zero, mul_one, one_mul] using
      key 1 C 0 0 zero_le_one (by rw [hA]; linarith)
        (by rw [hKc]; linarith [le_abs_self C]) (by norm_num) (by norm_num)
  · have h := key ((2 * √(d : ℝ)) ^ (2 * d)) ((4 * d : ℕ) : ℝ) 0 0 t1 (by rw [hA]; linarith)
      (by rw [hKc]; push_cast; linarith) (by norm_num) (by norm_num)
    simp only [Real.rpow_natCast, pow_zero, mul_one] at h
    calc (2 * √(d : ℝ) * Dr ^ 2) ^ d * (2 * √(d : ℝ) * Dr ^ 2) ^ d =
          (2 * √(d : ℝ)) ^ (2 * d) * Dr ^ (4 * d) := by ring
      _ ≤ DK := h
  · have h := key (128 * (kap + 1) * C5 / c) 0 2 1 t4 (by rw [hA]; linarith) hK0
      (by norm_num) le_rfl
    simp only [Real.rpow_zero, pow_one, one_mul] at h
    calc 128 * (kap + 1) * C5 * PD ^ 2 * L = c * (128 * (kap + 1) * C5 / c * (PD ^ 2 * L)) := by
          field_simp
      _ ≤ c * DK := mul_le_mul_of_nonneg_left h hc.le
  · have h := key (64 * |C| / (cF * c)) 0 0 0 t5 (by rw [hA]; linarith) hK0
      (by norm_num) (by norm_num)
    simp only [Real.rpow_zero, pow_zero, mul_one] at h
    calc 64 * |C| = cF * c * (64 * |C| / (cF * c)) := by field_simp
      _ ≤ cF * c * DK := mul_le_mul_of_nonneg_left h (by positivity)
  · have h := key (128 * B * Cu * C5 / (cF * c ^ 2)) (C + C) 3 0 t6 (by rw [hA]; linarith)
      (by rw [hKc]; linarith [le_abs_self C]) le_rfl (by norm_num)
    simp only [pow_zero, mul_one, Real.rpow_add hD0] at h
    calc 128 * B * Cu * C5 * (Dr ^ C * Dr ^ C * PD ^ 3) =
          cF * c ^ 2 * (128 * B * Cu * C5 / (cF * c ^ 2) * (Dr ^ C * Dr ^ C * PD ^ 3)) := by
          field_simp
      _ ≤ cF * c ^ 2 * DK := mul_le_mul_of_nonneg_left h (by positivity)

/-- **The radius.** Let `R, δ, ρ > 0`, `a = min ρ (δ/2)`, `D_K ≤ a R`, `D_K ≤ (a R)^{1/10}`,
`4ρ/δ ≤ D_K`, `L + B₁ ≤ D_K` with `B₁ ≥ 0`, `R_k ≤ D_K` and `d_O ≤ R (ρ - δ)`. Then
`d_O + L + 2 (R δ / 4) ≤ R ρ`, `R_k ≤ R ρ`, `D_K ≤ (R ρ)^{1/10}`, `R ρ ≤ D_K (R δ / 4)`,
`L + B₁ + d_O < R ρ` and `(R ρ)^{-1/3} ≤ (a R)^{-1/3}`. -/
theorem cancelFinite_radius_facts {R δ ρt a DK L B₁ Rk dO : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hρt : 0 < ρt) (ha : a = min ρt (δ / 2)) (hDKa : DK ≤ a * R)
    (hDK10 : DK ≤ (a * R) ^ (1 / 10 : ℝ)) (hDKρ : 4 * ρt / δ ≤ DK) (hB₁ : 0 ≤ B₁)
    (hLB : L + B₁ ≤ DK) (hRk : Rk ≤ DK) (hdO : dO ≤ R * (ρt - δ)) :
    dO + L + 2 * (R * δ / 4) ≤ R * ρt ∧ Rk ≤ R * ρt ∧ DK ≤ (R * ρt) ^ (1 / 10 : ℝ) ∧
      R * ρt ≤ DK * (R * δ / 4) ∧ L + B₁ + dO < R * ρt ∧
      (R * ρt) ^ (-(1 : ℝ) / 3) ≤ (a * R) ^ (-(1 : ℝ) / 3) := by
  have ha0 : 0 < a := by rw [ha]; exact lt_min hρt (by linarith)
  have haρ : a ≤ ρt := by rw [ha]; exact min_le_left _ _
  have haδ : a ≤ δ / 2 := by rw [ha]; exact min_le_right _ _
  have h1 : a * R ≤ ρt * R := mul_le_mul_of_nonneg_right haρ hR.le
  have h2 : a * R ≤ δ / 2 * R := mul_le_mul_of_nonneg_right haδ hR.le
  have h3 : 0 < a * R := mul_pos ha0 hR
  have h4 : 0 < R * δ := mul_pos hR hδ
  refine ⟨by linarith, by linarith, ?_, ?_, by linarith, ?_⟩
  · exact hDK10.trans (Real.rpow_le_rpow h3.le (by linarith) (by norm_num))
  · have e : 4 * ρt / δ * (R * δ / 4) = R * ρt := by field_simp
    calc R * ρt = 4 * ρt / δ * (R * δ / 4) := e.symm
      _ ≤ DK * (R * δ / 4) := mul_le_mul_of_nonneg_right hDKρ (by positivity)
  · exact Real.rpow_le_rpow_of_nonpos h3 (by linarith) (by norm_num)

/-- If `Y > 0`, `Y² ≤ D_K`, `D_K y ≤ 1` and `e ≤ y`, then `e ≤ Y⁻¹ Y⁻¹`. -/
theorem cancelFinite_inv_mul_inv {e y Y DK : ℝ} (hY : 0 < Y) (hYY : Y * Y ≤ DK)
    (hDKy : DK * y ≤ 1) (hey : e ≤ y) : e ≤ Y⁻¹ * Y⁻¹ := by
  have hDK : 0 < DK := lt_of_lt_of_le (mul_pos hY hY) hYY
  have h1 : y ≤ 1 / DK := by rw [le_div_iff₀ hDK]; linarith
  have h2 : 1 / DK ≤ 1 / (Y * Y) := one_div_le_one_div_of_le (mul_pos hY hY) hYY
  calc e ≤ y := hey
    _ ≤ 1 / (Y * Y) := h1.trans h2
    _ = Y⁻¹ * Y⁻¹ := by rw [one_div, mul_inv]

end SandpileBall
