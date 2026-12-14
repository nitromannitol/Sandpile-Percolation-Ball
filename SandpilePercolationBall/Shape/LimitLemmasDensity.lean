import SandpilePercolationBall.LocalDensity.Statement
import SandpilePercolationBall.Continuum.IdentificationNewton
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The limiting density from two weak equations

In the shape theorem the limiting profile `U` satisfies two weak equations on an open set `O`:
`a ΔU = σ` (from the limiting heights `σ`) and `κ ΔU = lam` (from the local density theorem),
with `a = θ κ`. Comparing them identifies the density: `σ = θ lam` almost everywhere on `O`.

* `IsOpen.ae_eq_const_of_forall_integral_mul_eq`: if `∫ σ φ = c ∫ φ` for every test function
  `φ` supported in `O`, then `σ = c` almost everywhere on `O`.
* `ae_eq_mul_of_integral_mul_laplacian_eq`: the identification from the two weak equations.
* `IsWeakPoissonSolution.ae_eq_mul`: the same, with the second equation in the form
  `IsWeakPoissonSolution κ lam (-U) O`.
* `IsWeakPoissonSolution.ae_eq_mul_of_candidateProfile`: the same for the candidate profile
  `U = Γ - Γ ⋆ σ`, whose weak equation `a ΔU = σ - δ₀` carries a Dirac mass at the origin; the
  conclusion holds on all of `O`, whether or not `O` contains the origin.
-/

open MeasureTheory Laplacian Set

namespace SandpileBall

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {O : Set E} {σ : E → ℝ}

/-- **Constant densities from test functions.** If `∫ σ φ = c ∫ φ` for every smooth `φ` with
compact support in the open set `O`, then `σ = c` almost everywhere on `O`. -/
theorem _root_.IsOpen.ae_eq_const_of_forall_integral_mul_eq (hO : IsOpen O)
    (hσ : LocallyIntegrableOn σ O μ) {c : ℝ}
    (h : ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O → ∫ X, σ X * φ X ∂μ = c * ∫ X, φ X ∂μ) :
    ∀ᵐ X ∂μ, X ∈ O → σ X = c := by
  have hf : LocallyIntegrableOn (fun X => σ X - c) O μ := hσ.sub (locallyIntegrableOn_const c)
  have key : ∀ᵐ X ∂μ, X ∈ O → σ X - c = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf fun φ hφ hφc hφO => ?_
    have hφi : Integrable φ μ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hσφ : Integrable (fun X => σ X * φ X) μ := by
      have hon := (hσ.integrableOn_compact_subset hφO hφc).continuousOn_mul
        hφ.continuous.continuousOn hφc
      rw [integrableOn_iff_integrable_of_support_subset
        ((Function.support_mul_subset_left _ _).trans (subset_tsupport φ))] at hon
      simpa only [mul_comm] using hon
    have heq : (fun X => φ X • (σ X - c)) = fun X => σ X * φ X - c * φ X := by
      ext X
      rw [smul_eq_mul]
      ring
    rw [heq, integral_sub hσφ (hφi.const_mul c), integral_const_mul, h φ hφ hφc hφO, sub_self]
  filter_upwards [key] with X hX hXO
  exact sub_eq_zero.mp (hX hXO)

end Normed

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
  {O : Set E} {σ : E → ℝ}

/-- **Density from two weak equations.** Let `a = θ κ`. If `a ΔU = σ` and `κ ΔU = lam` weakly on
the open set `O`, i.e. `∫ U a Δφ = ∫ σ φ` and `∫ U κ Δφ = lam ∫ φ` for every smooth `φ` with
compact support in `O`, then `σ = θ lam` almost everywhere on `O`. -/
theorem ae_eq_mul_of_integral_mul_laplacian_eq (hO : IsOpen O) (hσ : LocallyIntegrableOn σ O μ)
    {U : E → ℝ} {a κ θ lam : ℝ} (ha : a = θ * κ)
    (hU : ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O → ∫ X, U X * (a * Δ φ X) ∂μ = ∫ X, σ X * φ X ∂μ)
    (hκ : ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O → ∫ X, U X * (κ * Δ φ X) ∂μ = lam * ∫ X, φ X ∂μ) :
    ∀ᵐ X ∂μ, X ∈ O → σ X = θ * lam := by
  refine hO.ae_eq_const_of_forall_integral_mul_eq hσ fun φ hφ hφc hφO => ?_
  have hmul : ∀ X, U X * (a * Δ φ X) = θ * (U X * (κ * Δ φ X)) := fun X => by
    rw [ha]
    ring
  rw [← hU φ hφ hφc hφO, funext hmul, integral_const_mul, hκ φ hφ hφc hφO, mul_assoc]

end InnerProduct

section Space

variable {d : ℕ} {κ lam : ℝ} {O O' : Set (Space d)} {U W V : Space d → ℝ}

/-- A weak solution on `O` is a weak solution on every subset of `O`. -/
theorem IsWeakPoissonSolution.mono (hW : IsWeakPoissonSolution κ lam W O) (hO : O' ⊆ O) :
    IsWeakPoissonSolution κ lam W O' :=
  fun φ hφ hφc hφO => hW φ hφ hφc (hφO.trans hO)

/-- A weak solution on `O` may be modified on a null set and off `O`. -/
theorem IsWeakPoissonSolution.congr_ae (hW : IsWeakPoissonSolution κ lam W O)
    (hWV : ∀ᵐ X, X ∈ O → W X = V X) : IsWeakPoissonSolution κ lam V O := by
  intro φ hφ hφc hφO
  rw [← hW φ hφ hφc hφO]
  refine integral_congr_ae ?_
  filter_upwards [hWV] with X hX
  by_cases hXO : X ∈ O
  · rw [hX hXO]
  · simp [laplacian_eq_zero_of_notMem_tsupport fun h => hXO (hφO h)]

/-- `-κ Δ(-U) = lam` weakly if and only if `∫ U κ Δφ = lam ∫ φ` for every test function `φ`. -/
theorem isWeakPoissonSolution_neg_iff :
    IsWeakPoissonSolution κ lam (fun X => -U X) O ↔
      ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ O → ∫ X, U X * (κ * Δ φ X) = lam * ∫ X, φ X := by
  refine forall₄_congr fun φ _ _ _ => ?_
  simp only [neg_mul, integral_neg, neg_inj]

/-- **Density from two weak equations.** Let `a = θ κ`. If `a ΔU = σ` weakly on the open set
`O` and `-κ Δ(-U) = lam` weakly on `O`, then `σ = θ lam` almost everywhere on `O`. -/
theorem IsWeakPoissonSolution.ae_eq_mul (hW : IsWeakPoissonSolution κ lam (fun X => -U X) O)
    (hO : IsOpen O) {σ : Space d → ℝ} (hσ : LocallyIntegrableOn σ O) {a θ : ℝ}
    (ha : a = θ * κ)
    (hU : ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ O → ∫ X, U X * (a * Δ φ X) = ∫ X, σ X * φ X) :
    ∀ᵐ X, X ∈ O → σ X = θ * lam :=
  ae_eq_mul_of_integral_mul_laplacian_eq hO hσ ha hU (isWeakPoissonSolution_neg_iff.mp hW)

/-- **Density of a candidate profile.** Let `σ` be bounded, measurable and compactly supported,
`a = θ κ > 0`, and `U = Γ - Γ ⋆ σ` the candidate profile, which solves `a ΔU = σ - δ₀` weakly.
If `-κ Δ(-U) = lam` weakly on the open set `O`, then `σ = θ lam` almost everywhere on `O`. -/
theorem IsWeakPoissonSolution.ae_eq_mul_of_candidateProfile {a θ : ℝ} {σ : Space d → ℝ}
    (hW : IsWeakPoissonSolution κ lam (fun X => -candidateProfile d a σ X) O) (hO : IsOpen O)
    (hd : 2 ≤ d) (ha : 0 < a) (haθ : a = θ * κ) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    ∀ᵐ X, X ∈ O → σ X = θ * lam := by
  have : NeZero d := ⟨by omega⟩
  have hσi : Integrable σ := by
    obtain ⟨C, hC⟩ := hσb
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport σ)]
    have : IsFiniteMeasure (volume.restrict (tsupport σ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hσc.isCompact.measure_lt_top⟩
    exact Integrable.of_bound hσ.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hC Y))
  have hO' : IsOpen (O \ {0}) := hO.sdiff isClosed_singleton
  have key : ∀ᵐ X, X ∈ O \ {0} → σ X = θ * lam := by
    refine (hW.mono sdiff_subset).ae_eq_mul hO' (hσi.locallyIntegrable.locallyIntegrableOn _) haθ
      fun φ hφ hφc hφO => ?_
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hφO h).2 rfl
    rw [integral_candidateProfile_mul_laplacian hd ha hσ hσb hσc φ hφ hφc, hφ0, sub_zero]
  have hne : ∀ᵐ X : Space d, X ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [key, hne] with X hX hX0 hXO
  exact hX ⟨hXO, hX0⟩

end Space

end SandpileBall
