import SandpilePercolationBall.LocalDensity.Assembly
import SandpilePercolationBall.LocalDensity.MedianClaim

/-!
# The local density theorem from Propositions `row` and `test`

The median claim (`exists_median_limit`) follows from Proposition `row` alone, with a density
`lam ≥ 1/2`. Combined with `local_density_of_props`, the conclusion of the local density theorem
therefore follows from Propositions `row` and `test`, with a positive `lam`.

## Main statements

* `local_density_of_row_test`: Propositions `row` and `test` imply the conclusion of the local
  density theorem `local_density`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- **The local density theorem from Propositions `row` and `test`.** If Proposition `row` holds
with constants `A, K₀` and events `E`, and Proposition `test` holds with the same `A`, then there
is `lam > 0` such that almost surely every scaled limit `W` of integer functions `v_k` with stable
and burnable Laplacians on the scaled open set `O` solves `-κ Δ W = lam` weakly in `O`. -/
theorem local_density_of_row_test (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ)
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
