import SandpilePercolationBall.Continuum.NewtonSmall
import SandpilePercolationBall.Continuum.NewtonC1Weak
import SandpilePercolationBall.Continuum.HarmonicEstimates

/-!
# Local decomposition and interior gradient bounds for `a Δ U = σ`

Let `d ≥ 2`, `a > 0`, let `O ⊆ ℝ^d` be open and let `U` be continuous on `O` with `a Δ U = σ`
weakly on `O` (`IsWeakLaplacianEqOn a U σ O`), where `σ` is measurable.

* `IsWeakLaplacianEqOn.add_contDiff`: adding a `C²` function `f` to `U` adds `a Δ f` to `σ`.
* `IsWeakLaplacianEqOn.exists_harmonicOnNhd_add`: **local decomposition**. If `ball X₀ R ⊆ O`,
  `|σ| ≤ M` on that ball and `∫_{B_R(X₀)} |σ| ≤ ε M |B_R|` with `0 < ε ≤ 1`, then `U + ν` is
  harmonic on `B_R(X₀)` for a `C¹` function `ν` (a Newtonian potential, normalized by `ν(X₀) = 0`)
  with `|∇ν| ≤ (2 / a) M R ε^{1/d}` everywhere and `|ν| ≤ (4 / a) M R² ω_d(ε)` on `B_R(X₀)`.
* `IsWeakLaplacianEqOn.norm_fderiv_sub_le`: if moreover `P` is harmonic on `B_R(X₀)` and
  `|U - P| ≤ K` there, then on `B_{R/2}(X₀)`,
  `|∇(U - P)| ≤ 2 C(d, 1) (K + (4 / a) M R² ω_d(ε)) / R + (2 / a) M R ε^{1/d}`.
* `IsWeakLaplacianEqOn.norm_fderiv_le_of_abs_le`: **interior gradient bound**. If `|σ| ≤ M` on
  `O`, `B_{2ρ}(X₀) ⊆ O` and `|U| ≤ K` on `B_{2ρ}(X₀)`, then `|∇U| ≤ C(d, a) (K / ρ + M ρ)` on
  `B_ρ(X₀)`, with `C(d, a) = interiorGradientConst d a`.

## Proof

On `B_R(X₀)`, `σ` agrees almost everywhere with a bounded measurable density `τ` supported in
`B̄_R(X₀)` with `∫ |τ| = ∫_{B_R(X₀)} |σ|`. Then `U + N[τ]` is weakly harmonic on `B_R(X₀)`, hence
harmonic by Weyl's lemma, where `N[τ] = newtonPotential d a τ`; take `ν = N[τ] - N[τ](X₀)` and
apply the small-charge bounds for Newtonian potentials. The gradient bounds follow from the
interior gradient estimate for the harmonic function `U + ν - P` on balls of radius `R / 2`.
-/

open MeasureTheory Set Filter Topology Metric Module InnerProductSpace Laplacian

namespace SandpileBall

/-! ### Adding a smooth function -/

section AddSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {a M : ℝ}
  {U σ : E → ℝ} {O : Set E}

/-- If `a Δ U = σ` weakly on `O` and `f` is `C²`, then `a Δ (U + f) = σ + a Δ f` weakly on `O`. -/
theorem IsWeakLaplacianEqOn.add_contDiff (hW : IsWeakLaplacianEqOn a U σ O μ)
    (hc : ContinuousOn U O) (hσ : AEStronglyMeasurable σ μ) (hσM : ∀ᵐ X ∂μ, X ∈ O → |σ X| ≤ M)
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    IsWeakLaplacianEqOn a (fun X => U X + f X) (fun X => σ X + a * Δ f X) O μ := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔ : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔO : tsupport (Δ φ) ⊆ O := (tsupport_laplacian_subset φ).trans hφO
  have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
  have hiU : Integrable (fun X => U X * Δ φ X) μ := integrable_mul_of_continuousOn hc hΔ hΔc hΔO
  have hif : Integrable (fun X => f X * Δ φ X) μ :=
    (hf.continuous.mul hΔ).integrable_of_hasCompactSupport hΔc.mul_left
  have hiσ : Integrable (fun X => σ X * φ X) μ := by
    refine Integrable.mono' (hφi.abs.const_mul M) (hσ.mul hφ.continuous.aestronglyMeasurable) ?_
    filter_upwards [hσM] with X hX
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hφX : φ X = 0
    · simp [hφX]
    · exact mul_le_mul_of_nonneg_right (hX (hφO (subset_tsupport φ hφX))) (abs_nonneg _)
  have hiΔf : Integrable (fun X => a * Δ f X * φ X) μ :=
    ((continuous_const.mul (continuous_laplacian hf)).mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have h1 : ∫ X, U X * (a * Δ φ X) ∂μ = ∫ X, σ X * φ X ∂μ := hW φ hφ hφc hφO
  have h2 : ∫ X, f X * (a * Δ φ X) ∂μ = ∫ X, a * Δ f X * φ X ∂μ := by
    have h := integral_mul_laplacian_eq (μ := μ) hf hφ2 hφc
    calc ∫ X, f X * (a * Δ φ X) ∂μ = a * ∫ X, f X * Δ φ X ∂μ := by
          rw [← integral_const_mul]
          congr 1
          funext X
          ring
      _ = a * ∫ X, Δ f X * φ X ∂μ := by rw [h]
      _ = ∫ X, a * Δ f X * φ X ∂μ := by
          rw [← integral_const_mul]
          congr 1
          funext X
          ring
  calc ∫ X, (U X + f X) * (a * Δ φ X) ∂μ
      = ∫ X, (U X * (a * Δ φ X) + f X * (a * Δ φ X)) ∂μ := by
        congr 1
        funext X
        ring
    _ = ∫ X, U X * (a * Δ φ X) ∂μ + ∫ X, f X * (a * Δ φ X) ∂μ := by
        refine integral_add ?_ ?_
        · exact (hiU.const_mul a).congr (Eventually.of_forall fun X => by simp only; ring)
        · exact (hif.const_mul a).congr (Eventually.of_forall fun X => by simp only; ring)
    _ = ∫ X, σ X * φ X ∂μ + ∫ X, a * Δ f X * φ X ∂μ := by rw [h1, h2]
    _ = ∫ X, (σ X + a * Δ f X) * φ X ∂μ := by
        rw [← integral_add hiσ hiΔf]
        congr 1
        funext X
        ring

end AddSmooth

/-! ### Local decomposition -/

variable {d : ℕ} {a M : ℝ} {U σ : Space d → ℝ} {O : Set (Space d)}

/-- If `|σ| ≤ M` almost everywhere on a set of positive measure, then `M ≥ 0`. -/
theorem nonneg_of_ae_abs_le {s : Set (Space d)} (hs : volume s ≠ 0)
    (h : ∀ᵐ X, X ∈ s → |σ X| ≤ M) : 0 ≤ M := by
  by_contra hM
  push Not at hM
  refine hs (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [h] with X hX hXs
  exact absurd ((abs_nonneg _).trans (hX hXs)) (not_le.2 hM)

/-- If `|σ| ≤ M` almost everywhere on `B_R(X₀)`, then `∫_{B_R(X₀)} |σ| ≤ M |B_R|`. -/
theorem setIntegral_abs_le_of_ae_abs_le {X₀ : Space d} {R : ℝ}
    (h : ∀ᵐ X, X ∈ ball X₀ R → |σ X| ≤ M) :
    ∫ X in ball X₀ R, |σ X| ≤ M * volume.real (ball X₀ R) := by
  have h' : ∀ᵐ X ∂volume.restrict (ball X₀ R), ‖|σ X|‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [h] with X hX hXb
    rw [Real.norm_eq_abs, abs_abs]
    exact hX hXb
  exact (le_abs_self _).trans
    (norm_setIntegral_le_of_norm_le_const_ae measure_ball_lt_top h')

/-- **Truncation on a ball.** If `|σ| ≤ M` almost everywhere on `B_R(X₀)`, then some measurable
`τ` with `|τ| ≤ M` and support in `B̄_R(X₀)` agrees with `σ` almost everywhere on `B_R(X₀)`, and
`∫ |τ| = ∫_{B_R(X₀)} |σ|`. -/
theorem exists_truncation (hσ : AEStronglyMeasurable σ) {X₀ : Space d} {R : ℝ} (hM : 0 ≤ M)
    (hσM : ∀ᵐ X, X ∈ ball X₀ R → |σ X| ≤ M) :
    ∃ τ : Space d → ℝ, Measurable τ ∧ (∀ Y, |τ Y| ≤ M) ∧
      Function.support τ ⊆ closedBall X₀ R ∧ (∀ᵐ X, X ∈ ball X₀ R → τ X = σ X) ∧
      ∫ Y, |τ Y| = ∫ Y in ball X₀ R, |σ Y| := by
  set σ' := hσ.mk σ
  have hσ'm : Measurable σ' := hσ.stronglyMeasurable_mk.measurable
  set S := ball X₀ R ∩ {X | |σ' X| ≤ M}
  have hS : MeasurableSet S :=
    measurableSet_ball.inter
      (measurableSet_le (continuous_abs.measurable.comp hσ'm) measurable_const)
  have hτσ : ∀ᵐ X, X ∈ ball X₀ R → S.indicator σ' X = σ X := by
    filter_upwards [hσ.ae_eq_mk, hσM] with X h1 h2 hX
    replace h1 : σ X = σ' X := h1
    have hmem : X ∈ S := ⟨hX, show |σ' X| ≤ M by rw [← h1]; exact h2 hX⟩
    rw [indicator_of_mem hmem, ← h1]
  refine ⟨S.indicator σ', hσ'm.indicator hS, fun Y => ?_, ?_, hτσ, ?_⟩
  · by_cases hY : Y ∈ S
    · rw [indicator_of_mem hY]
      exact hY.2
    · rw [indicator_of_notMem hY, abs_zero]
      exact hM
  · exact Set.support_indicator_subset.trans
      (inter_subset_left.trans ball_subset_closedBall)
  · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball X₀ R) fun Y hY => ?_]
    · refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hτσ] with X hX hXb
      rw [hX hXb]
    · rw [indicator_of_notMem (fun h => hY h.1), abs_zero]

/-- **Local decomposition.** Let `a Δ U = σ` weakly on `O`, with `U` continuous on `O` and `σ`
measurable. If `B_R(X₀) ⊆ O`, `|σ| ≤ M` on `B_R(X₀)` and `∫_{B_R(X₀)} |σ| ≤ ε M |B_R|` with
`0 < ε ≤ 1`, then `U + ν` is harmonic on `B_R(X₀)` for a differentiable function `ν` with
`|∇ν| ≤ (2 / a) M R ε^{1/d}` everywhere and `|ν| ≤ (4 / a) M R² ω_d(ε)` on `B_R(X₀)`. -/
theorem IsWeakLaplacianEqOn.exists_harmonicOnNhd_add (hd : 2 ≤ d) (ha : 0 < a)
    (hW : IsWeakLaplacianEqOn a U σ O) (hc : ContinuousOn U O) (hσ : AEStronglyMeasurable σ)
    {X₀ : Space d} {R ε : ℝ} (hR : 0 < R) (hRO : ball X₀ R ⊆ O) (hM : 0 ≤ M)
    (hσM : ∀ᵐ X, X ∈ ball X₀ R → |σ X| ≤ M) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : ∫ X in ball X₀ R, |σ X| ≤ ε * M * volume.real (ball X₀ R)) :
    ∃ ν : Space d → ℝ, Differentiable ℝ ν ∧
      (∀ X, ‖fderiv ℝ ν X‖ ≤ 2 / a * M * R * ε ^ (1 / (d : ℝ))) ∧
      (∀ X ∈ ball X₀ R, |ν X| ≤ 4 / a * M * R ^ 2 * smallChargeModulus d ε) ∧
      HarmonicOnNhd (fun X => U X + ν X) (ball X₀ R) := by
  obtain ⟨τ, hτm, hτM, hτs, hτσ, hτi⟩ := exists_truncation hσ hM hσM
  have hτc : HasCompactSupport τ := HasCompactSupport.intro (isCompact_closedBall X₀ R)
    fun Y hY => Function.notMem_support.1 fun h => hY (hτs h)
  have hτmass : ∫ Y, |τ Y| ≤ ε * M * volume.real (ball X₀ R) := hτi ▸ hmass
  set N := newtonPotential d a τ
  have hND : Differentiable ℝ N :=
    (contDiff_one_newtonPotential hd ha hτm ⟨M, hτM⟩ hτc).differentiable one_ne_zero
  refine ⟨fun X => N X - N X₀, hND.sub_const _, fun X => ?_, fun X hX => ?_, ?_⟩
  · rw [fderiv_sub_const]
    exact norm_fderiv_newtonPotential_le hd ha hτm hτM hτs hR hε hτmass X
  · exact osc_newtonPotential_le hd ha hτm hτM hτs hR hε hε₁ hτmass hX (mem_ball_self hR)
  · have hharm := hW.isWeakHarmonicOn_add_newtonPotential hd ha hc hτm ⟨M, hτM⟩ hτc hRO hτσ
    have hcont : ContinuousOn (fun X => U X + N X) (ball X₀ R) :=
      (hc.mono hRO).add (continuous_newtonPotential hd ha hτm ⟨M, hτM⟩ hτc).continuousOn
    have h1 := (hharm.harmonicOnNhd isOpen_ball hcont).sub (harmonicOnNhd_const (N X₀))
    have e : (fun X => U X + (N X - N X₀)) = (fun X => U X + N X) - fun _ => N X₀ := by
      funext X
      simp only [Pi.sub_apply]
      ring
    rw [e]
    exact h1

/-! ### Gradient bounds -/

/-- **Gradient bound relative to a harmonic function.** Under the hypotheses of the local
decomposition, if `P` is harmonic on `B_R(X₀)` and `|U - P| ≤ K` there, then for
`X ∈ B_{R/2}(X₀)`,
`|∇(U - P)(X)| ≤ 2 C(d, 1) (K + (4 / a) M R² ω_d(ε)) / R + (2 / a) M R ε^{1/d}`. -/
theorem IsWeakLaplacianEqOn.norm_fderiv_sub_le (hd : 2 ≤ d) (ha : 0 < a)
    (hW : IsWeakLaplacianEqOn a U σ O) (hc : ContinuousOn U O) (hσ : AEStronglyMeasurable σ)
    {X₀ : Space d} {R ε K : ℝ} (hR : 0 < R) (hRO : ball X₀ R ⊆ O) (hM : 0 ≤ M)
    (hσM : ∀ᵐ X, X ∈ ball X₀ R → |σ X| ≤ M) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : ∫ X in ball X₀ R, |σ X| ≤ ε * M * volume.real (ball X₀ R)) {P : Space d → ℝ}
    (hP : HarmonicOnNhd P (ball X₀ R)) (hK : ∀ X ∈ ball X₀ R, |U X - P X| ≤ K) {X : Space d}
    (hX : X ∈ ball X₀ (R / 2)) :
    ‖fderiv ℝ (fun Y => U Y - P Y) X‖ ≤
      2 * harmonicDerivConst d 1 * (K + 4 / a * M * R ^ 2 * smallChargeModulus d ε) / R +
        2 / a * M * R * ε ^ (1 / (d : ℝ)) := by
  obtain ⟨ν, hνd, hν', hνb, hharm⟩ :=
    hW.exists_harmonicOnNhd_add hd ha hc hσ hR hRO hM hσM hε hε₁ hmass
  set ψ : Space d → ℝ := fun Y => U Y + ν Y - P Y
  have hψ : HarmonicOnNhd ψ (ball X₀ R) := hharm.sub hP
  have hsub : ball X (R / 2) ⊆ ball X₀ R :=
    ball_subset_ball' (by rw [mem_ball] at hX; linarith)
  have hψb : ∀ Y ∈ ball X (R / 2), |ψ Y| ≤ K + 4 / a * M * R ^ 2 * smallChargeModulus d ε :=
    fun Y hY => by
      have h1 := hK Y (hsub hY)
      have h2 := hνb Y (hsub hY)
      calc |ψ Y| = |(U Y - P Y) + ν Y| := by simp only [ψ]; ring_nf
        _ ≤ |U Y - P Y| + |ν Y| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
  have hgrad := HarmonicOnNhd.norm_fderiv_le (by positivity) (hψ.mono hsub) hψb
  rw [finrank_euclideanSpace_fin] at hgrad
  have hψd : DifferentiableAt ℝ ψ X :=
    (HarmonicAt.contDiffAt (n := 1) (hψ X (hsub (mem_ball_self (by positivity))))).differentiableAt
      one_ne_zero
  have e : (fun Y => U Y - P Y) = fun Y => ψ Y - ν Y := by
    funext Y
    simp only [ψ]
    ring
  rw [e, fderiv_fun_sub hψd (hνd X)]
  calc ‖fderiv ℝ ψ X - fderiv ℝ ν X‖ ≤ ‖fderiv ℝ ψ X‖ + ‖fderiv ℝ ν X‖ := norm_sub_le _ _
    _ ≤ harmonicDerivConst d 1 * (K + 4 / a * M * R ^ 2 * smallChargeModulus d ε) / (R / 2) +
        2 / a * M * R * ε ^ (1 / (d : ℝ)) := add_le_add hgrad (hν' X)
    _ = _ := by
        field_simp

/-- `ω_d(1) = 1`. -/
theorem smallChargeModulus_one : smallChargeModulus d 1 = 1 := by
  rcases eq_or_ne d 2 with rfl | hd
  · simp [smallChargeModulus_two]
  · simp [smallChargeModulus_of_ne_two hd]

/-- The constant `C(d, a) = C(d, 1) + (16 C(d, 1) + 4) / a` of the interior gradient bound, where
`C(d, 1) = harmonicDerivConst d 1` is the constant of the gradient estimate for harmonic
functions. -/
noncomputable def interiorGradientConst (d : ℕ) (a : ℝ) : ℝ :=
  harmonicDerivConst d 1 + (16 * harmonicDerivConst d 1 + 4) / a

/-- Algebraic core of `IsWeakLaplacianEqOn.norm_fderiv_le_of_abs_le`. -/
private lemma interiorGradient_aux {C a M K ρ : ℝ} (hC : 0 ≤ C) (ha : 0 < a) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hρ : 0 < ρ) :
    2 * C * (K + 4 / a * M * (2 * ρ) ^ 2 * 1) / (2 * ρ) + 2 / a * M * (2 * ρ) * 1 ≤
      (C + (16 * C + 4) / a) * (K / ρ + M * ρ) := by
  have e : 2 * C * (K + 4 / a * M * (2 * ρ) ^ 2 * 1) / (2 * ρ) + 2 / a * M * (2 * ρ) * 1 =
      C * (K / ρ) + (16 * C + 4) / a * (M * ρ) := by
    field_simp
    ring
  rw [e]
  have h1 : 0 ≤ C * (M * ρ) := by positivity
  have h2 : 0 ≤ (16 * C + 4) / a * (K / ρ) := by positivity
  calc C * (K / ρ) + (16 * C + 4) / a * (M * ρ)
      ≤ C * (K / ρ) + C * (M * ρ) + ((16 * C + 4) / a * (K / ρ) + (16 * C + 4) / a * (M * ρ)) := by
        linarith only [h1, h2]
    _ = (C + (16 * C + 4) / a) * (K / ρ + M * ρ) := by ring

/-- **Interior gradient bound.** Let `a Δ U = σ` weakly on `O`, with `U` continuous on `O`, `σ`
measurable and `|σ| ≤ M` almost everywhere on `O`. If `B_{2ρ}(X₀) ⊆ O` and `|U| ≤ K` on
`B_{2ρ}(X₀)`, then `|∇U| ≤ C(d, a) (K / ρ + M ρ)` on `B_ρ(X₀)`, where
`C(d, a) = interiorGradientConst d a` only depends on `d` and `a`. -/
theorem IsWeakLaplacianEqOn.norm_fderiv_le_of_abs_le (hd : 2 ≤ d) (ha : 0 < a)
    (hW : IsWeakLaplacianEqOn a U σ O) (hc : ContinuousOn U O) (hσ : AEStronglyMeasurable σ)
    (hσM : ∀ᵐ X, X ∈ O → |σ X| ≤ M) {X₀ : Space d} {ρ K : ℝ} (hρ : 0 < ρ)
    (hρO : ball X₀ (2 * ρ) ⊆ O) (hK : ∀ X ∈ ball X₀ (2 * ρ), |U X| ≤ K) {X : Space d}
    (hX : X ∈ ball X₀ ρ) :
    ‖fderiv ℝ U X‖ ≤ interiorGradientConst d a * (K / ρ + M * ρ) := by
  have hR : 0 < 2 * ρ := by positivity
  have hσM' : ∀ᵐ X, X ∈ ball X₀ (2 * ρ) → |σ X| ≤ M := by
    filter_upwards [hσM] with Y hY hYb
    exact hY (hρO hYb)
  have hM : 0 ≤ M := nonneg_of_ae_abs_le (measure_ball_pos volume X₀ hR).ne' hσM'
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK X₀ (mem_ball_self hR))
  have hmass : ∫ X in ball X₀ (2 * ρ), |σ X| ≤ 1 * M * volume.real (ball X₀ (2 * ρ)) := by
    rw [one_mul]
    exact setIntegral_abs_le_of_ae_abs_le hσM'
  have h := hW.norm_fderiv_sub_le hd ha hc hσ hR hρO hM hσM' one_pos le_rfl hmass
    (harmonicOnNhd_const 0) (K := K) (fun Y hY => by simpa using hK Y hY) (X := X)
    (by rwa [mul_div_cancel_left₀ _ two_ne_zero])
  simp only [sub_zero, smallChargeModulus_one, Real.one_rpow] at h
  exact h.trans (interiorGradient_aux (harmonicDerivConst_nonneg d 1) ha hM hK0 hρ)

end SandpileBall
