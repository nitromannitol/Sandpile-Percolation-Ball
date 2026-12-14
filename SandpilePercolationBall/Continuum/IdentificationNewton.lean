import SandpilePercolationBall.Continuum.Identification
import SandpilePercolationBall.Continuum.BallPotential

/-!
# Identification of a Newtonian candidate profile

Section 1 of the proof produces, along a subsequence, a bounded compactly supported density
`σ ≥ 0` (the weak limit of the rescaled heights) and the candidate profile `U = Γ - Γ ⋆ σ`.
This file specializes the identification theorem `eq_odometerProfile_of_weak_obstacle` to such
candidates: the weak equation `a ΔU = σ - δ₀`, the weak equation of the explicit profile and the
continuity of `U - P` across the origin are all supplied by the Newtonian potential theory, so
only positivity, the support condition, the value of `σ` on `{U > 0}` and nondegeneracy remain
as hypotheses.
-/

open MeasureTheory Laplacian Set Filter Topology Metric Function

namespace SandpileBall

variable {d : ℕ} {a ρ : ℝ}

/-- The candidate profile `U = Γ - Γ ⋆ σ` attached to a density `σ`. -/
noncomputable def candidateProfile (d : ℕ) (a : ℝ) (σ : Space d → ℝ) (X : Space d) : ℝ :=
  fundamentalSolution d a ‖X‖ - newtonPotential d a σ X

/-- The candidate profile solves `a ΔU = σ - δ₀` weakly. -/
theorem integral_candidateProfile_mul_laplacian (hd : 2 ≤ d) (ha : 0 < a)
    {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, candidateProfile d a σ X * (a * Δ φ X) = (∫ X, σ X * φ X) - φ 0 := by
  have hψ : Continuous fun X => a * Δ φ X :=
    continuous_const.mul (continuous_laplacian (hφ.of_le (by simp)))
  have hψc : HasCompactSupport fun X => a * Δ φ X :=
    (hasCompactSupport_laplacian hφc).mul_left
  have h1 : Integrable fun X => fundamentalSolution d a ‖X‖ * (a * Δ φ X) :=
    (locallyIntegrable_fundamentalSolution hd).integrable_smul_right_of_hasCompactSupport hψ hψc
  have h2 : Integrable fun X => newtonPotential d a σ X * (a * Δ φ X) :=
    ((continuous_newtonPotential hd ha hσ hσb hσc).mul hψ).integrable_of_hasCompactSupport
      hψc.mul_left
  simp only [candidateProfile, sub_mul]
  rw [integral_sub h1 h2, integral_fundamentalSolution_mul_laplacian hd ha hφ hφc,
    integral_newtonPotential_mul_laplacian hd ha hσ hσb hσc hφ hφc]
  ring

/-- **Identification of the limiting profile.** Let `σ` be measurable with `0 ≤ σ ≤ M` and
compact support, and `U = Γ - Γ ⋆ σ`. Suppose that `U ≥ 0` away from the origin, that `U`
vanishes outside a bounded set, that `σ = ρ` almost everywhere on `{U > 0}` away from the origin,
and that `U` grows quadratically near almost every point where `σ > 0`. Then `U` is the explicit
profile `odometerProfile d a ρ` away from the origin, and `σ = ρ 1_{B_b}` almost everywhere. -/
theorem candidateProfile_eq_odometerProfile {M c : ℝ} {σ : Space d → ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hρ : 0 < ρ) (hσ : Measurable σ) (hσ0 : ∀ X, 0 ≤ σ X)
    (hσM : ∀ X, σ X ≤ M) (hσc : HasCompactSupport σ)
    (hU0 : ∀ X ≠ 0, 0 ≤ candidateProfile d a σ X)
    (hUb : Bornology.IsBounded (support (candidateProfile d a σ)))
    (hσU : ∀ᵐ X, X ≠ 0 → 0 < candidateProfile d a σ X → σ X = ρ) (hc : 0 < c)
    (hnd : ∀ᵐ X, 0 < σ X →
      ∀ᶠ ε in 𝓝[>] 0, ∃ Y ∈ ball X ε, c * ε ^ 2 ≤ candidateProfile d a σ Y) :
    (∀ X ≠ 0, candidateProfile d a σ X = odometerProfile d a ρ X) ∧
      σ =ᵐ[volume] (ball 0 (ballRadius d ρ)).indicator fun _ => ρ := by
  have hσb : ∃ C, ∀ Y, |σ Y| ≤ C := ⟨M, fun Y => abs_le.2 ⟨by linarith [hσ0 Y, hσM Y], hσM Y⟩⟩
  set χ : Space d → ℝ := (closedBall (0 : Space d) (ballRadius d ρ)).indicator fun _ => ρ
  have hχ : Measurable χ := measurable_const.indicator measurableSet_closedBall
  have hχb : ∃ C, ∀ Y, |χ Y| ≤ C := ⟨ρ, fun Y => by
    by_cases hY : Y ∈ closedBall (0 : Space d) (ballRadius d ρ)
    · simp [χ, hY, abs_of_pos hρ]
    · simp [χ, hY, hρ.le]⟩
  have hχc : HasCompactSupport χ :=
    HasCompactSupport.intro (isCompact_closedBall 0 _) fun Y hY => indicator_of_notMem hY _
  refine eq_odometerProfile_of_weak_obstacle hd ha hρ (Eventually.of_forall fun X =>
    ⟨hσ0 X, hσM X⟩) (integral_candidateProfile_mul_laplacian hd ha hσ hσb hσc)
    (integral_odometerProfile_mul_laplacian hd ha hρ)
    ⟨fun X => newtonPotential d a χ X - newtonPotential d a σ X,
      (continuous_newtonPotential hd ha hχ hχb hχc).sub
        (continuous_newtonPotential hd ha hσ hσb hσc), fun X _ => ?_⟩
    hU0 hUb hσU hc hnd
  rw [odometerProfile_eq_fundamentalSolution_sub_newtonPotential hd ha hρ, candidateProfile]
  ring

end SandpileBall
