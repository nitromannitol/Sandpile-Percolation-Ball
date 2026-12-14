import SandpilePercolationBall.Shape.Environment

/-!
# The shape theorem in a good environment

This is the deterministic part of the main theorem (Section 1 of the source). In a good
environment `ω` (`IsGoodEnvironment`), with local density constant `lam`, the conclusions of the
main theorem hold with `ρ = θ lam`, where `θ = θ(p)` is the density of the infinite cluster.

The proof follows Section 1: growth of positive odometers from the torsion estimate, confinement,
compactness of the rescaled heights, identification of the limit through the local density
theorem and the obstacle problem, and the Hausdorff and pole statements.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace SandpileBall

variable {d : ℕ}

/-- **The shape theorem in a good environment.** -/
theorem shape_of_isGoodEnvironment (hd : 2 ≤ d) {p : unitInterval} {κ lam ρ : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hθ : 0 < percolationProbability d p)
    (hρ : ρ = percolationProbability d p * lam) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) :
    ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      (∀ φ : Space d →ᵇ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
            (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
          atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
      Tendsto (fun n : ℕ => Metric.hausdorffEDist
          (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
          (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Metric.hausdorffEDist
          (scaledPosition d (o n) n ''
            {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
          (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
        ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
      (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
          |(u n x : ℝ) / scale d n ^ 2 -
            odometerProfile d (homogenizedConductivity d p κ) ρ
              (scaledPosition d (o n) n x)| < ε) ∧
      (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
        Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
        Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
      (∀ g : Site d → Site d → ℝ,
        IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
          |(u n x : ℝ) / scale d n ^ 2 -
              scale d n ^ ((d : ℝ) - 2) *
                shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
            poleProfile d (homogenizedConductivity d p κ) ρ
              (scaledPosition d (o n) n x)| < ε) := by
  sorry

end SandpileBall
