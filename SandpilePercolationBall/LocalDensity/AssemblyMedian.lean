import SandpilePercolationBall.LocalDensity.Assembly
import SandpilePercolationBall.LocalDensity.MedianClaim

/-!
# Theorem 3.3 from Propositions 3.4, 3.5 and 3.6

The limit of Proposition 5.4, with `λ ≥ 1/2`, follows from Propositions 3.4 and 3.5 alone
(`exists_median_limit`). Combined with `local_density_of_props`, this gives the conclusion of
Theorem 3.3 with a positive `λ` from Propositions 3.4, 3.5 and 3.6.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- **Theorem 3.3 from Propositions 3.4, 3.5 and 3.6.** If `RowProperty` holds with constants
`A, K₀` and events `E`, and `PropTest` holds with the same `A`, then there is `lam > 0` such that
almost surely every scaling limit `W` on `O` of integer functions `v_k`, for which `-Δ v_k` is a
stable sandpile with no forbidden subconfiguration, solves `-κ ΔW = lam` weakly in `O`. -/
theorem local_density_of_row_test (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    {A K₀ : ℕ} {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K₀ E)
    (htest : PropTest d p κ A) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
        ∀ (O : Set (Space d)), IsOpen O →
        ∀ (v : ℕ → Site d → ℤ) (W : Space d → ℝ), ContinuousOn W O →
          (∀ (c : Space d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ O →
            ∀ᶠ k in atTop,
              IsStableOn ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r} ∧
                IsBurnable ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r}) →
          (∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
              |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) →
          IsWeakPoissonSolution κ lam W O := by
  obtain ⟨lam, hlam, hmed⟩ := exists_median_limit hd hκ hgood hdensity hgreen hrow
  exact ⟨lam, by linarith, local_density_of_props hd hκ hgood hdensity hgreen hrow htest hmed⟩

end SandpileBall
