import SandpilePercolationBall.Shape.ConclusionsHausdorff
import SandpilePercolationBall.Shape.IdentifyLimit
import SandpilePercolationBall.Shape.HeightLimit

/-!
# The shape theorem in a good environment

This is the deterministic part of the main theorem (Section 1 of the source). In a good
environment `ω` (`IsGoodEnvironment`), with local density constant `lam`, the conclusions of the
main theorem hold with `ρ = θ lam`, where `θ = θ(p)` is the density of the infinite cluster.

The proof follows Section 1: growth of positive odometers from the torsion estimate
(`IsGoodEnvironment.growth`), confinement (`IsGoodEnvironment.confinement`), compactness of the
rescaled heights (`IsGoodEnvironment.exists_isHeightLimit`), identification of every
subsequential limit through the local density theorem and the obstacle problem
(`IsGoodEnvironment.identify_heightLimit`), and the conclusions along the full sequence
(`shape_of_isGoodEnvironment_of_heightLimits`).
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
  refine shape_of_isGoodEnvironment_of_heightLimits hd hκ hlam hθ hρ hω
    (fun C o u hseq => hω.confinement hd hκ hθ hseq) (fun C o u hseq K δ hδ => ?_)
    (fun C o u hseq ψ hψ => ?_)
  · filter_upwards [hω.eventually_exists_mem_ball hd hθ (hseq.mono fun n h => h.2.1)
      (max K 1) δ (lt_of_lt_of_le one_pos (le_max_right K 1)) hδ] with n hn Y hY
    exact hn Y (hY.trans (le_max_left K 1))
  · obtain ⟨ψ', hψ', σ, hσ, hσ0, hσM, hσc, -, hlim⟩ := hω.exists_isHeightLimit hd hκ hθ hseq hψ
    obtain ⟨K, hK⟩ := hω.confinement hd hκ hθ hseq
    have hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
        ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ := by
      intro K δ hδ
      filter_upwards [hω.eventually_exists_mem_ball hd hθ (hseq.mono fun n h => h.2.1)
        (max K 1) δ (lt_of_lt_of_le one_pos (le_max_right K 1)) hδ] with n hn Y hY
      exact hn Y (hY.trans (le_max_left K 1))
    obtain ⟨hσρ, -⟩ := hω.identify_heightLimit hd hκ hlam hθ hρ hseq hK hdense
      (hψ.comp hψ') hσ hσ0 hσM hσc hlim
    exact ⟨ψ', hψ', hlim.congr_ae hσρ⟩

end SandpileBall
