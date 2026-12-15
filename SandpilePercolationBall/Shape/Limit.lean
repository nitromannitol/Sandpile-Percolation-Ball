import SandpilePercolationBall.Shape.Environment
import SandpilePercolationBall.Continuum.IdentificationNewton
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Subsequential limits of the rescaled sandpile

Section 4.3 passes to subsequences along which the rescaled heights converge weakly to a density
`σ`. `IsHeightLimit d a ω o u N σ` records three statements along `n = N j`, where `R = n^{1/d}`,
`X_x = (x - o) / R`, and `η` is the stabilization:

1. the measures `n⁻¹ ∑_{x ∈ V} η(x) δ_{X_x}` converge weakly to `σ dX`;
2. uniformly on `V`, `R^{-2} u(x) - R^{d-2} g_R(x, o) + (Γ ⋆ σ)(X_x) → 0` for every Green function
   `g` normalized at infinity by `Γ`, as in (4.5);
3. `R^{-2} u(x) - Ū(X_x) → 0` uniformly on vertices whose scaled position lies in a fixed compact
   set avoiding the origin, where `Ū = Γ - Γ ⋆ σ`.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace SandpileBall

variable {d : ℕ}

/-- Along the values `N j` of `n`, the rescaled heights converge weakly to `σ dX`, and the rescaled
odometer function converges to `Ū = Γ - Γ ⋆ σ`, as in (4.5). -/
def IsHeightLimit (d : ℕ) (a : ℝ) (ω : Config d) (o : ℕ → Site d) (u : ℕ → Site d → ℕ)
    (N : ℕ → ℕ) (σ : Space d → ℝ) : Prop :=
  (∀ φ : Space d →ᵇ ℝ,
    Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω (o (N j)) (N j) (u (N j)) x : ℝ) * φ (scaledPosition d (o (N j)) (N j) x))
      atTop (𝓝 (∫ X, φ X * σ X))) ∧
  (∀ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω g →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω,
      |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
          scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g x (o (N j)) +
        newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x)| < ε) ∧
  (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o (N j)) (N j) x ∈ K →
      |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
        candidateProfile d a σ (scaledPosition d (o (N j)) (N j) x)| < ε)

namespace IsHeightLimit

variable {a : ℝ} {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}
  {σ : Space d → ℝ}

/-- A subsequential limit remains a limit along any further subsequence. -/
theorem comp (h : IsHeightLimit d a ω o u N σ) {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    IsHeightLimit d a ω o u (N ∘ ψ) σ := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun φ => (h₁ φ).comp hψ.tendsto_atTop, fun g hg ε hε =>
    hψ.tendsto_atTop.eventually (h₂ g hg ε hε), fun K hK hK0 ε hε =>
    hψ.tendsto_atTop.eventually (h₃ K hK hK0 ε hε)⟩

/-- The limit only depends on the density up to null sets. -/
theorem congr_ae (h : IsHeightLimit d a ω o u N σ) {σ' : Space d → ℝ} (hσ : σ =ᵐ[volume] σ') :
    IsHeightLimit d a ω o u N σ' := by
  have hN : newtonPotential d a σ = newtonPotential d a σ' := by
    funext X
    refine integral_congr_ae ?_
    filter_upwards [hσ] with Y hY
    rw [hY]
  have hU : candidateProfile d a σ = candidateProfile d a σ' := by
    funext X
    simp only [candidateProfile, hN]
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨fun φ => ?_, fun g hg ε hε => ?_, fun K hK hK0 ε hε => ?_⟩
  · have : ∫ X, φ X * σ X = ∫ X, φ X * σ' X := by
      refine integral_congr_ae ?_
      filter_upwards [hσ] with Y hY
      rw [hY]
    rw [← this]
    exact h₁ φ
  · simpa only [hN] using h₂ g hg ε hε
  · simpa only [hU] using h₃ K hK hK0 ε hε

end IsHeightLimit

end SandpileBall
