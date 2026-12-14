import SandpilePercolationBall.Green.HeatKernelHolds
import SandpilePercolationBall.Green.GreenFromHeatKernel
import SandpilePercolationBall.Walk.DiffusivityOfHeatKernel
import SandpilePercolationBall.Walk.DiffusivityUnique
import SandpilePercolationBall.Percolation.GoodCube

/-!
# The Green function estimate of Dario and Gu

Theorem 1 of Dario and Gu gives a variance `σ > 0` for the quantitative local limit theorem of the
walk on the infinite cluster (`exists_heatKernelBodyD`). The local limit theorem implies the central
limit theorem with diffusivity `σ/2` (`isHomogenizedDiffusivity_of_heatKernelBody`), and the
diffusivity is unique (`IsHomogenizedDiffusivity.unique`), so `σ/2` is the homogenized diffusivity
`κ`. Theorem 2 of Dario and Gu, the quantitative estimate of the Green function, holds with the
diffusivity `σ/2` (`greenFunctionEstimate_of_heatKernelBody`), hence with `κ`.

In particular the homogenized diffusivity exists (`exists_isHomogenizedDiffusivity`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- **Dario–Gu, Theorem 2**: the quantitative estimate of the Green function of the walk on the
infinite cluster, with the homogenized diffusivity `κ`. -/
theorem greenFunctionEstimate (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < p)
    (hp : (p : ℝ) < 1) {κ : ℝ} (hκ : IsHomogenizedDiffusivity d p κ) :
    GreenFunctionEstimate d p κ := by
  obtain ⟨σ, hσ, h⟩ := exists_heatKernelBodyD hd hpc hp
  have hθ := percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  rw [hκ.unique (isHomogenizedDiffusivity_of_heatKernelBody hd hpc hσ h) hθ]
  exact greenFunctionEstimate_of_heatKernelBody hd hpc hσ h

/-- The walk on the infinite cluster has a homogenized diffusivity: the central limit theorem holds
with some `κ > 0`, which is unique by `IsHomogenizedDiffusivity.unique`. -/
theorem exists_isHomogenizedDiffusivity (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ := by
  obtain ⟨σ, hσ, h⟩ := exists_heatKernelBodyD hd hpc hp
  exact ⟨σ / 2, isHomogenizedDiffusivity_of_heatKernelBody hd hpc hσ h⟩

end SandpileBall
