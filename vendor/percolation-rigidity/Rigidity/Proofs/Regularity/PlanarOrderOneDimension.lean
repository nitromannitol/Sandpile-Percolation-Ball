/- Vendored from https://github.com/nitromannitol/Percolation-Rigidity at commit bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b,
   file `Rigidity/Proofs/Regularity/PlanarOrderOneDimension.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import PercolationClusterHomogenization.Proofs.Regularity.OrderOneLift
import PercolationClusterHomogenization.Proofs.Regularity.PlanarAffineApproximationHolds
import PercolationClusterHomogenization.Proofs.Regularity.PlanarOrderOneDimension
import Rigidity.Proofs.Regularity.PlanarCorrectedPlaneExistence

/-!
# The dimension of `𝒜_1` on the planar cluster

Theorem 2 (i) of Armstrong and Dario (arXiv:1609.09431v2) at `k = 1` in dimension two,
`dim 𝒜_1 ≤ 3` (`PlanarOrderOneDimensionTwo`), by Step 4 of the proof of Proposition 3.1 of
Armstrong, Kuusi and Mourrat (arXiv:1602.00512v1): every element of `𝒜_1` is a combination of the
constants and of the corrected planes of slopes `e₁, e₂` (`eq_clusterLiftMap_of_orderOne`), so `𝒜_1`
lies in the range of a linear map from `ℝ × ℝ²`.

The inputs are (7.18) at `k = 2` in the plane (`MesoscopicDegreeTwoPlanarInput`, the statement of
`ArmstrongDarioMesoscopicDegreeTwo` for `d = 2`) and the existence of the corrected planes, which
holds from the minimal scales and the order-zero regularity
(`planarCorrectedPlaneExistenceTwo_of_minimalScales`). With them the planar qualitative corrector
input follows (`supercriticalBondCorrectorInputTwo_of_mesoscopic`).
-/

namespace Rigidity.Proofs.Regularity

open MeasureTheory LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External
  Rigidity.Proofs.S2

/-- **Theorem 2 (i) at `k = 1` in the plane**: `dim 𝒜_1 ≤ 3`. -/
theorem planarOrderOneDimensionTwo_of_mesoscopic (hmeso : MesoscopicDegreeTwoPlanarInput)
    (hex : PlanarCorrectedPlaneExistenceTwo) : PlanarOrderOneDimensionTwo := by
  intro p hpc hp1
  obtain ⟨s₁, C₁, δ, -, -, hδ, X, -, -, -, A₀, hae₁⟩ := hmeso p hpc hp1
  have hθp : 0 < theta 2 p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt 2 p hpc
  obtain ⟨s₂, C₂, -, -, hcube⟩ := exists_clusterCubeDensity_of_concentration (d := 2) le_rfl p
    (cluster_density_concentration 2 le_rfl p hpc hp1) (quadLocality 2 (capFraction 2 (theta 2 p / 2)))
  obtain ⟨M, -, -, -, hae₂⟩ := hcube 0
  filter_upwards [hae₁, hae₂, hex p hpc hp1] with ω h₁ h₂ h₃
  intro h
  choose g hg using fun i : Fin 2 => h₃ h (Pi.single i 1)
  have hle : harmonicGrowthSpace (uniqueInfiniteComponent h) 1 ≤
      LinearMap.range (clusterLiftLinear (uniqueInfiniteComponent h) g) := by
    intro u hu
    obtain ⟨ℓ, hℓ⟩ := eq_clusterLiftMap_of_orderOne (uniqueInfiniteComponent h)
      (by positivity : (0 : ℝ) < theta 2 p / 2) hδ (h₂ h) (h₁ h) hg hu
    exact ⟨ℓ, hℓ.symm⟩
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans
    ((LinearMap.finrank_range_le _).trans (le_of_eq ?_))⟩
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]

/-- **`dim 𝒜_1 ≤ 3` in the plane** from (7.18) at `k = 2`, the minimal scales of Proposition 2.4
and the order-zero regularity. -/
theorem planarOrderOneDimensionTwo_of_minimalScales (hmeso : MesoscopicDegreeTwoPlanarInput)
    (hM5 : ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      PlanarMinimalScalesTwo p)
    (hR3 : ArmstrongDarioOrderZeroTwo) : PlanarOrderOneDimensionTwo :=
  planarOrderOneDimensionTwo_of_mesoscopic hmeso
    (planarCorrectedPlaneExistenceTwo_of_minimalScales hM5 hR3)

/-- **The planar qualitative corrector input** (Theorem 2 (i), (ii) at `k = 1` in the plane) from
(7.18) at `k = 2`, the minimal scales of Proposition 2.4 and the order-zero regularity. -/
theorem supercriticalBondCorrectorInputTwo_of_mesoscopic (hmeso : MesoscopicDegreeTwoPlanarInput)
    (hM5 : ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      PlanarMinimalScalesTwo p)
    (hR3 : ArmstrongDarioOrderZeroTwo) : SupercriticalBondCorrectorInputTwo :=
  supercriticalBondCorrectorInputTwo_of_orderOne hR3
    (planarCorrectedPlaneExistenceTwo_of_minimalScales hM5 hR3)
    (planarOrderOneDimensionTwo_of_minimalScales hmeso hM5 hR3)

end Rigidity.Proofs.Regularity
