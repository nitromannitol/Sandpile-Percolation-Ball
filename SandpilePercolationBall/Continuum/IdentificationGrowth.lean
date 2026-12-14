import SandpilePercolationBall.Continuum.MeanValueBounds

/-!
# Quadratic growth of nonnegative weak solutions away from their zeros

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `n` with an
additive Haar measure `μ`, let `a > 0` and let `a Δ U = σ` in the sense of distributions on a set
`O` (`IsWeakLaplacianEqOn a U σ O μ`), with `0 ≤ σ ≤ M` almost everywhere on `O`.

**Quadratic growth** (`IsWeakLaplacianEqOn.le_mul_sq_of_eq_zero`): if `U` is continuous and
nonnegative on `O`, `U(X₀) = 0` and `closedBall X₀ (9 r) ⊆ O`, then
`U(Z) ≤ C_n (M / a) r²` for every `Z ∈ ball X₀ r`, with `C_n = quadraticGrowthConst n`.

## Proof

Let `ρ_δ` be the radial mollifier. Since `a Δ U = σ ≥ 0`, `U` is weakly subharmonic, so
`U(Z) ≤ ∫ U(t) ρ_r(Z - t) dt`. Since `σ ≤ M` and `Δ ‖X₀ - X‖² = 2 n`, the function
`M / (2 n a) ‖X₀ - X‖² - U` is weakly subharmonic, so, with `R = 3 r` and `U(X₀) = 0`,
`0 ≤ ∫ (M / (2 n a) ‖X₀ - t‖² - U(t)) ρ_R(X₀ - t) dt`, i.e.
`∫ U(t) ρ_R(X₀ - t) dt ≤ M R² / (2 n a)`. Finally `ρ_r(Z - t) ≤ 3ⁿ / smoothTransition (5/9) ·
ρ_R(X₀ - t)` for `|Z - t| < r` (then `|X₀ - t| < 2 r`), and `U ≥ 0`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function Module

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- `a Δ U = σ` in the sense of distributions on `O`: `∫ U · a Δφ dμ = ∫ σ φ dμ` for every smooth
`φ` with compact support in `O`. -/
def IsWeakLaplacianEqOn (a : ℝ) (U σ : E → ℝ) (O : Set E) (μ : Measure E := by volume_tac) :
    Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ X, U X * (a * Δ φ X) ∂μ = ∫ X, σ X * φ X ∂μ

/-- The constant `C_n = 9 · 3ⁿ / (2 n smoothTransition (5 / 9))` of the quadratic growth
estimate in dimension `n`. -/
noncomputable def quadraticGrowthConst (n : ℕ) : ℝ :=
  9 * 3 ^ n / (2 * n * Real.smoothTransition (5 / 9))

theorem quadraticGrowthConst_pos {n : ℕ} (hn : n ≠ 0) : 0 < quadraticGrowthConst n := by
  have h1 : 0 < Real.smoothTransition (5 / 9) := Real.smoothTransition.pos_of_pos (by norm_num)
  have h2 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  unfold quadraticGrowthConst
  positivity

variable {μ : Measure E} {a M : ℝ} {U σ : E → ℝ} {O : Set E}

theorem IsWeakLaplacianEqOn.mono (h : IsWeakLaplacianEqOn a U σ O μ) {O' : Set E}
    (hO : O' ⊆ O) : IsWeakLaplacianEqOn a U σ O' μ :=
  fun φ hφ hφc hφO => h φ hφ hφc (hφO.trans hO)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `f ≤ g` almost everywhere on `O` and `φ ≥ 0` is supported in `O`, then `f φ ≤ g φ`
almost everywhere. -/
theorem ae_mul_le_mul_of_tsupport_subset {f g φ : E → ℝ} (hfg : ∀ᵐ X ∂μ, X ∈ O → f X ≤ g X)
    (hφ0 : ∀ X, 0 ≤ φ X) (hφO : tsupport φ ⊆ O) : ∀ᵐ X ∂μ, f X * φ X ≤ g X * φ X := by
  filter_upwards [hfg] with X hX
  by_cases hφX : φ X = 0
  · simp [hφX]
  · exact mul_le_mul_of_nonneg_right (hX (hφO (subset_tsupport φ hφX))) (hφ0 X)

/-- A weak solution of `a Δ U = σ` with `a > 0` and `σ ≥ 0` is weakly subharmonic. -/
theorem IsWeakLaplacianEqOn.isWeakSubharmonicOn (h : IsWeakLaplacianEqOn a U σ O μ)
    (ha : 0 < a) (hσ0 : ∀ᵐ X ∂μ, X ∈ O → 0 ≤ σ X) : IsWeakSubharmonicOn U O μ := by
  intro φ hφ hφc hφO hφ0
  have h1 : 0 ≤ ∫ X, σ X * φ X ∂μ := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_mul_le_mul_of_tsupport_subset hσ0 hφ0 hφO] with X hX
    simpa using hX
  have h2 : a * ∫ X, U X * Δ φ X ∂μ = ∫ X, σ X * φ X ∂μ := by
    rw [← h φ hφ hφc hφO, ← integral_const_mul]
    congr 1
    funext X
    ring
  exact (mul_nonneg_iff_of_pos_left ha).1 (h2 ▸ h1)

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- Green's identity for the weight `‖X₀ - X‖²`: `∫ ‖X₀ - X‖² Δφ = 2 n ∫ φ`. -/
theorem integral_norm_sub_sq_mul_laplacian (X₀ : E) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ X, ‖X₀ - X‖ ^ 2 * Δ φ X ∂μ = 2 * finrank ℝ E * ∫ X, φ X ∂μ := by
  have hf : ContDiff ℝ 2 fun X : E => ‖X₀ - X‖ ^ 2 :=
    (contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id)
  rw [integral_mul_laplacian_eq hf hφ hφc, ← integral_const_mul]
  congr 1
  funext X
  have h := laplacian_comp_const_sub (contDiff_norm_sq ℝ (E := E)) X₀ X
  rw [h, laplacian_norm_sq]

/-- If `a Δ U = σ ≤ M` weakly with `a > 0` and `σ ≥ 0`, then `M / (2 n a) ‖X₀ - X‖² - U` is
weakly subharmonic. -/
theorem IsWeakLaplacianEqOn.isWeakSubharmonicOn_sq_sub [Nontrivial E]
    (h : IsWeakLaplacianEqOn a U σ O μ) (ha : 0 < a) (hUc : ContinuousOn U O)
    (hσ0 : ∀ᵐ X ∂μ, X ∈ O → 0 ≤ σ X) (hσM : ∀ᵐ X ∂μ, X ∈ O → σ X ≤ M) (X₀ : E) :
    IsWeakSubharmonicOn (fun X => M / (2 * finrank ℝ E * a) * ‖X₀ - X‖ ^ 2 - U X) O μ := by
  intro φ hφ hφc hφO hφ0
  have hn : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hint1 : Integrable (fun X => U X * Δ φ X) μ :=
    integrable_mul_of_continuousOn hUc hΔc hΔcs ((tsupport_laplacian_subset φ).trans hφO)
  have hint2 : Integrable (fun X => M / (2 * finrank ℝ E * a) * ‖X₀ - X‖ ^ 2 * Δ φ X) μ :=
    ((continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).mul
      hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hσφ : ∫ X, σ X * φ X ∂μ ≤ M * ∫ X, φ X ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hφi.const_mul M) ?_
    · filter_upwards [ae_mul_le_mul_of_tsupport_subset hσ0 hφ0 hφO] with X hX
      simpa using hX
    · exact ae_mul_le_mul_of_tsupport_subset (g := fun _ => M) hσM hφ0 hφO
  have hU : a * ∫ X, U X * Δ φ X ∂μ = ∫ X, σ X * φ X ∂μ := by
    rw [← h φ hφ hφc hφO, ← integral_const_mul]
    congr 1
    funext X
    ring
  have hG : ∫ X, M / (2 * finrank ℝ E * a) * ‖X₀ - X‖ ^ 2 * Δ φ X ∂μ =
      M / a * ∫ X, φ X ∂μ := by
    simp_rw [mul_assoc]
    rw [integral_const_mul, integral_norm_sub_sq_mul_laplacian X₀ hφ2 hφc]
    field_simp
  simp_rw [sub_mul]
  rw [integral_sub hint2 hint1, hG]
  have hkey : M / a * ∫ X, φ X ∂μ - ∫ X, U X * Δ φ X ∂μ =
      (M * ∫ X, φ X ∂μ - a * ∫ X, U X * Δ φ X ∂μ) / a := by
    field_simp
  rw [hkey]
  exact div_nonneg (by linarith) ha.le

/-- **Quadratic growth away from the zero set.** Let `a > 0` and `a Δ U = σ` weakly on `O`, with
`0 ≤ σ ≤ M` almost everywhere on `O`, and `U` continuous and nonnegative on `O`. If `U(X₀) = 0`
and `closedBall X₀ (9 r) ⊆ O`, then `U ≤ C_n (M / a) r²` on `ball X₀ r`. -/
theorem IsWeakLaplacianEqOn.le_mul_sq_of_eq_zero [Nontrivial E]
    (h : IsWeakLaplacianEqOn a U σ O μ) (ha : 0 < a) (hM : 0 ≤ M) (hUc : ContinuousOn U O)
    (hU0 : ∀ X ∈ O, 0 ≤ U X) (hσ0 : ∀ᵐ X ∂μ, X ∈ O → 0 ≤ σ X)
    (hσM : ∀ᵐ X ∂μ, X ∈ O → σ X ≤ M) {X₀ : E} {r : ℝ} (hr : 0 < r)
    (hO : closedBall X₀ (9 * r) ⊆ O) (hX₀ : U X₀ = 0) {Z : E} (hZ : Z ∈ ball X₀ r) :
    U Z ≤ quadraticGrowthConst (finrank ℝ E) * (M / a) * r ^ 2 := by
  set n := finrank ℝ E
  have hn : (0 : ℝ) < n := by exact_mod_cast finrank_pos
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 3 * r := ⟨_, rfl⟩
  have hR : 0 < R := by rw [hRdef]; positivity
  have hst : 0 < Real.smoothTransition (5 / 9) := Real.smoothTransition.pos_of_pos (by norm_num)
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = (R / r) ^ n / Real.smoothTransition (5 / 9) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCdef]; positivity
  have hZr : dist Z X₀ < r := hZ
  -- the balls involved
  have hK : closedBall X₀ (3 * R) ⊆ O := by
    rw [hRdef, show 3 * (3 * r) = 9 * r by ring]
    exact hO
  have hKR : closedBall X₀ R ⊆ O := (closedBall_subset_closedBall (by linarith)).trans hK
  have hKZ : closedBall Z (3 * r) ⊆ O :=
    (closedBall_subset_closedBall' (by linarith)).trans hO
  have hKZr : closedBall Z r ⊆ O := (closedBall_subset_closedBall (by linarith)).trans hKZ
  -- the mean value inequality for `W₂ = M / (2 n a) ‖X₀ - X‖² - U` at `X₀`
  set W₂ : E → ℝ := fun X => M / (2 * n * a) * ‖X₀ - X‖ ^ 2 - U X
  have hW₂c : ContinuousOn W₂ O :=
    (continuous_const.mul ((continuous_const.sub continuous_id).norm.pow 2)).continuousOn.sub
      hUc
  have hmv₂ : W₂ X₀ ≤ ∫ t, W₂ t * mollifier μ R (X₀ - t) ∂μ :=
    ((h.isWeakSubharmonicOn_sq_sub ha hUc hσ0 hσM X₀).mono hK).le_integral_mul_mollifier hR
      (hW₂c.mono hK)
  have hW₂X₀ : W₂ X₀ = 0 := by simp [W₂, hX₀]
  have hint_W₂ := integrable_mul_mollifier_sub (μ := μ) hR (hW₂c.mono hKR)
  have hint_U := integrable_mul_mollifier_sub (μ := μ) hR (hUc.mono hKR)
  have hint_ρ := integrable_mollifier_sub (μ := μ) hR X₀
  have hbound : ∫ t, W₂ t * mollifier μ R (X₀ - t) ∂μ ≤
      ∫ t, (M / (2 * n * a) * R ^ 2 * mollifier μ R (X₀ - t) -
        U t * mollifier μ R (X₀ - t)) ∂μ := by
    refine integral_mono hint_W₂ ((hint_ρ.const_mul _).sub hint_U) fun t => ?_
    rcases lt_or_ge ‖X₀ - t‖ R with ht | ht
    · have hsq : ‖X₀ - t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht.le 2
      have hcoef : 0 ≤ M / (2 * n * a) := by positivity
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcoef)
        (mollifier_nonneg (μ := μ) R (X₀ - t))
      simp only [W₂, sub_mul]
      linarith
    · simp [mollifier_eq_zero hR ht]
  have hmass : ∫ t, (M / (2 * n * a) * R ^ 2 * mollifier μ R (X₀ - t) -
      U t * mollifier μ R (X₀ - t)) ∂μ =
        M / (2 * n * a) * R ^ 2 - ∫ t, U t * mollifier μ R (X₀ - t) ∂μ := by
    rw [integral_sub (hint_ρ.const_mul _) hint_U, integral_const_mul,
      integral_mollifier_sub hR, mul_one]
  have hUX₀ : ∫ t, U t * mollifier μ R (X₀ - t) ∂μ ≤ M / (2 * n * a) * R ^ 2 := by
    linarith
  -- the sub-mean value inequality for `U` at `Z`
  have hmvZ : U Z ≤ ∫ t, U t * mollifier μ r (Z - t) ∂μ :=
    ((h.isWeakSubharmonicOn ha hσ0).mono hKZ).le_integral_mul_mollifier hr (hUc.mono hKZ)
  -- comparison of the two mollifiers
  have hcomp : ∫ t, U t * mollifier μ r (Z - t) ∂μ ≤
      ∫ t, C * (U t * mollifier μ R (X₀ - t)) ∂μ := by
    refine integral_mono (integrable_mul_mollifier_sub hr (hUc.mono hKZr))
      (hint_U.const_mul C) fun t => ?_
    rcases lt_or_ge ‖Z - t‖ r with ht | ht
    · have hdist : ‖X₀ - t‖ < 2 * r := by
        have h1 : ‖X₀ - Z‖ < r := by rw [← dist_eq_norm, dist_comm]; exact hZr
        calc ‖X₀ - t‖ ≤ ‖X₀ - Z‖ + ‖Z - t‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ < 2 * r := by linarith
      have htO : t ∈ O := hKR (by
        rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        linarith)
      have hs : (5 / 9 : ℝ) ≤ 1 - ‖X₀ - t‖ ^ 2 / R ^ 2 := by
        have h1 : ‖X₀ - t‖ ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist.le 2
        have h2 : ‖X₀ - t‖ ^ 2 / R ^ 2 ≤ 4 / 9 := by
          rw [div_le_iff₀ (by positivity), hRdef]
          linarith
        linarith
      have hcmp := mollifier_le_mul_mollifier (μ := μ) hr hR (Z - t) hs (by norm_num)
      rw [← hCdef] at hcmp
      calc U t * mollifier μ r (Z - t) ≤ U t * (C * mollifier μ R (X₀ - t)) :=
            mul_le_mul_of_nonneg_left hcmp (hU0 t htO)
        _ = C * (U t * mollifier μ R (X₀ - t)) := by ring
    · rw [mollifier_eq_zero hr ht, mul_zero]
      refine mul_nonneg hC0 ?_
      rcases lt_or_ge ‖X₀ - t‖ R with ht' | ht'
      · refine mul_nonneg (hU0 t (hKR ?_)) (mollifier_nonneg _ _)
        rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        exact ht'.le
      · rw [mollifier_eq_zero hR ht', mul_zero]
  rw [integral_const_mul] at hcomp
  have hfinal : U Z ≤ C * (M / (2 * n * a) * R ^ 2) :=
    hmvZ.trans (hcomp.trans (mul_le_mul_of_nonneg_left hUX₀ hC0))
  have hRr : R / r = 3 := by
    rw [hRdef]
    field_simp
  rw [hCdef, hRr] at hfinal
  calc U Z ≤ 3 ^ n / Real.smoothTransition (5 / 9) * (M / (2 * n * a) * R ^ 2) := hfinal
    _ = quadraticGrowthConst n * (M / a) * r ^ 2 := by
      rw [quadraticGrowthConst, hRdef]
      field_simp
      ring

end SandpileBall
