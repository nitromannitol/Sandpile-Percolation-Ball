import SandpilePercolationBall.LocalDensity.Statement
import SandpilePercolationBall.LocalDensity.ListGoodMeasFinal
import SandpilePercolationBall.Percolation.CancelFinite
import SandpilePercolationBall.Percolation.DensityTailProof
import SandpilePercolationBall.Percolation.GoodCube

/-!
# The local density theorem

Almost surely the following holds for every sequence of masses `n_k → ∞`, with `R_k = n_k^{1/d}`,
and every open set `O ⊆ ℝ^d`. Let `v_k` be integer valued with `L v_k` stable and burnable on the
cluster sites of every relatively compact ball of `O` at scale `R_k`, for all large `k`. If
`v_k / R_k²` converges to a continuous `W` locally uniformly on `O` in the coordinates `x / R_k`,
then `-κ ΔW = lam` on `O`, for one deterministic `lam > 0`.

The proof occupies Sections 3–7 of the source. Here it combines the median claim and
Propositions `row` and `test` (`local_density_of_cancelFinite`) with the estimate (cancel) for
the finite phases of Section 7 (`cancelFiniteInput_of_goodCube`). The good cube estimate of
Dario and Gu is proved from the supercriticality `p_c < p` (`goodCubeEstimate`), and the
concentration of the density of the infinite cluster in triadic cubes from it
(`densityTail_of_goodCube`).
-/

open MeasureTheory Filter Topology

namespace SandpileBall

/-- **Local density.** Scaled limits of integer potentials whose Laplacians are stable and
burnable on the infinite cluster solve `-κ ΔW = lam` for a single deterministic `lam > 0`. -/
theorem local_density (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1)
    (κ : ℝ) (hκ : IsHomogenizedDiffusivity d p κ)
    (hgreen : GreenFunctionEstimate d p κ) :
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
          IsWeakPoissonSolution κ lam W O :=
  have hgood := goodCubeEstimate hd hpc
  local_density_of_cancelFinite hd hp hκ hgood (densityTail_of_goodCube hd hgood)
    hgreen (cancelFiniteInput_of_goodCube hd hp hκ hgood)

end SandpileBall
