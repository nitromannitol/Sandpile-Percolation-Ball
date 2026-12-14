import SandpilePercolationBall.Continuum.NewtonC1
import SandpilePercolationBall.Continuum.IdentificationGrowth
import SandpilePercolationBall.Continuum.Weyl

/-!
# Weak solutions of `a Δ W = σ` with bounded `σ` are `C¹`

Let `O ⊆ ℝ^d` be open, `d ≥ 2` and `a > 0`, and let `W` be continuous on `O` with `a Δ W = σ` in
the sense of distributions on `O` (`IsWeakLaplacianEqOn a W σ O`), where `σ` is measurable and
essentially bounded on `O`.

* `IsWeakLaplacianEqOn.isWeakHarmonicOn_add_newtonPotential`: if `τ` is bounded, measurable,
  compactly supported and agrees with `σ` almost everywhere on `B ⊆ O`, then `W + N[τ]` is weakly
  harmonic on `B`, where `N[τ] = newtonPotential d a τ` solves `-a Δ N[τ] = τ`;
* `IsWeakLaplacianEqOn.contDiffOn_one`: `W` is `C¹` on `O`.

## Proof

On a ball `B ⊆ O`, `W + N[σ 1_B]` is continuous and weakly harmonic on `B`, hence smooth there by
Weyl's lemma (`IsWeakHarmonicOn.contDiffOn`), while `N[σ 1_B]` is `C¹` on the whole space
(`contDiff_one_newtonPotential`).
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ} {W σ : Space d → ℝ} {O : Set (Space d)}

/-- If `a Δ W = σ` weakly on `O` and `τ` agrees with `σ` almost everywhere on `B ⊆ O`, then
`W + N[τ]` is weakly harmonic on `B`, since `-a Δ N[τ] = τ`. -/
theorem IsWeakLaplacianEqOn.isWeakHarmonicOn_add_newtonPotential (hd : 2 ≤ d) (ha : 0 < a)
    (hW : IsWeakLaplacianEqOn a W σ O) (hc : ContinuousOn W O) {τ : Space d → ℝ}
    (hτ : Measurable τ) (hτb : ∃ C, ∀ Y, |τ Y| ≤ C) (hτc : HasCompactSupport τ)
    {B : Set (Space d)} (hBO : B ⊆ O) (hτσ : ∀ᵐ X, X ∈ B → τ X = σ X) :
    IsWeakHarmonicOn (fun X => W X + newtonPotential d a τ X) B := by
  intro φ hφ hφc hφB
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔ : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔB : tsupport (Δ φ) ⊆ B := (tsupport_laplacian_subset φ).trans hφB
  have hiW : Integrable fun X => W X * Δ φ X :=
    integrable_mul_of_continuousOn (hc.mono hBO) hΔ hΔc hΔB
  have hiN : Integrable fun X => newtonPotential d a τ X * Δ φ X :=
    integrable_mul_of_continuousOn (continuous_newtonPotential hd ha hτ hτb hτc).continuousOn hΔ
      hΔc (subset_univ _)
  have h1 := hW φ hφ hφc (hφB.trans hBO)
  have h2 := integral_newtonPotential_mul_laplacian hd ha hτ hτb hτc hφ hφc
  have h3 : ∫ X, σ X * φ X = ∫ X, τ X * φ X := by
    refine integral_congr_ae ?_
    filter_upwards [hτσ] with X hX
    by_cases hφX : φ X = 0
    · simp [hφX]
    · rw [hX (hφB (subset_tsupport φ hφX))]
  have e1 : ∫ X, a * (W X * Δ φ X) = ∫ X, σ X * φ X := by
    rw [← h1]
    congr 1
    funext X
    ring
  have e2 : ∫ X, a * (newtonPotential d a τ X * Δ φ X) = -∫ X, τ X * φ X := by
    rw [← h2]
    congr 1
    funext X
    ring
  have key : a * ∫ X, (W X + newtonPotential d a τ X) * Δ φ X = 0 := by
    simp only [add_mul]
    rw [integral_add hiW hiN, mul_add, ← integral_const_mul, ← integral_const_mul, e1, e2, h3,
      add_neg_cancel]
  exact (mul_eq_zero.1 key).resolve_left ha.ne'

/-- **Weak solutions are `C¹`.** If `W` is continuous on an open set `O ⊆ ℝ^d` and `a Δ W = σ`
weakly on `O`, with `σ` measurable and essentially bounded on `O`, then `W` is `C¹` on `O`. -/
theorem IsWeakLaplacianEqOn.contDiffOn_one (hd : 2 ≤ d) (ha : 0 < a) (hO : IsOpen O)
    (hW : IsWeakLaplacianEqOn a W σ O) (hc : ContinuousOn W O) (hσ : AEStronglyMeasurable σ)
    (hσb : ∀ᵐ X, X ∈ O → |σ X| ≤ M) : ContDiffOn ℝ 1 W O := by
  refine contDiffOn_of_locally_contDiffOn fun X₀ hX₀ => ?_
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  refine ⟨ball X₀ r, isOpen_ball, mem_ball_self hr, ContDiffOn.mono ?_ inter_subset_right⟩
  set σ' := hσ.mk σ
  have hσ'm : Measurable σ' := hσ.stronglyMeasurable_mk.measurable
  set S := ball X₀ r ∩ {X | |σ' X| ≤ M}
  have hS : MeasurableSet S :=
    measurableSet_ball.inter
      (measurableSet_le (continuous_abs.measurable.comp hσ'm) measurable_const)
  set τ := S.indicator σ'
  have hτ : Measurable τ := hσ'm.indicator hS
  have hτb : ∃ C, ∀ Y, |τ Y| ≤ C := ⟨max M 0, fun Y => by
    by_cases hY : Y ∈ S
    · rw [show τ Y = σ' Y from indicator_of_mem hY σ']
      exact hY.2.trans (le_max_left _ _)
    · rw [show τ Y = 0 from indicator_of_notMem hY σ', abs_zero]
      exact le_max_right _ _⟩
  have hτc : HasCompactSupport τ := HasCompactSupport.intro (isCompact_closedBall X₀ r)
    fun Y hY => indicator_of_notMem (fun h => hY (ball_subset_closedBall h.1)) _
  have hτσ : ∀ᵐ X, X ∈ ball X₀ r → τ X = σ X := by
    filter_upwards [hσ.ae_eq_mk, hσb] with X h1 h2 hX
    replace h1 : σ X = σ' X := h1
    have hmem : X ∈ S := ⟨hX, show |σ' X| ≤ M by rw [← h1]; exact h2 (hrO hX)⟩
    rw [show τ X = σ' X from indicator_of_mem hmem σ', ← h1]
  have hharm := hW.isWeakHarmonicOn_add_newtonPotential hd ha hc hτ hτb hτc hrO hτσ
  have hcont : ContinuousOn (fun X => W X + newtonPotential d a τ X) (ball X₀ r) :=
    (hc.mono hrO).add (continuous_newtonPotential hd ha hτ hτb hτc).continuousOn
  have hsmooth : ContDiffOn ℝ 1 (fun X => W X + newtonPotential d a τ X) (ball X₀ r) :=
    hharm.contDiffOn isOpen_ball hcont (n := 1)
  exact (hsmooth.sub (contDiff_one_newtonPotential hd ha hτ hτb hτc).contDiffOn).congr
    fun X _ => by simp

end SandpileBall
