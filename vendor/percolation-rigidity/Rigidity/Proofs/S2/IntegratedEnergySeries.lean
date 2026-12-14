/- Vendored from https://github.com/nitromannitol/Percolation-Rigidity at commit bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b,
   file `Rigidity/Proofs/S2/IntegratedEnergySeries.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import Rigidity.Proofs.S2.IntegratedEnergyTail
import PercolationClusterHomogenization.Proofs.Density.NonnegativeIntegralSeries
import PercolationClusterHomogenization.Proofs.Density.NormalizedInfluenceEnergy
import PercolationClusterHomogenization.Proofs.Density.IntegratedEnergySeries

/-!
# Summing conditional planar resampling influences

The average energy is the convergent sum of its single-bond averages almost surely.
-/

namespace Rigidity.Proofs.S2

open MeasureTheory LatticeProb.Percolation Rigidity.External
open scoped ENNReal

end Rigidity.Proofs.S2

namespace Rigidity.Proofs.S2

open MeasureTheory LatticeProb.Percolation Rigidity.External

/-- The sum of the individual conditional resampling influences has an inverse-volume tail. -/
theorem planar_conditional_influence_sum_osBound (p : unitInterval)
    (hp : criticalProbability 2 < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (k : Vertex 2),
      (∀ᵐ ω ∂(latticeBondLaw 2 p), Summable (fun e : Bond 2 =>
        ∫ η : Configuration 2,
          |(infiniteClusterCount (triadicCube 2 m k) ω : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ) -
              (infiniteClusterCount (triadicCube 2 m k) (resampleBond ω η e) : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ)| ^ 2 ∂(latticeBondLaw 2 p))) ∧
      LatticeProb.OsBound (latticeBondLaw 2 p) (1 / 14 : ℝ)
        (C / (((3 ^ m : ℕ) : ℝ) ^ 2))
        (fun ω => ∑' e : Bond 2, ∫ η : Configuration 2,
          |(infiniteClusterCount (triadicCube 2 m k) ω : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ) -
              (infiniteClusterCount (triadicCube 2 m k) (resampleBond ω η e) : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ)| ^ 2 ∂(latticeBondLaw 2 p)) := by
  obtain ⟨C, hC, htail⟩ := planar_integrated_density_energy_osBound p hp
  refine ⟨C, hC, fun m k => ?_⟩
  have hseries := planar_integrated_density_energy_series p hp m k
  refine ⟨hseries.mono (fun _ h => h.2.1), ?_⟩
  have htail' := (htail m k).of_exponent_le (show (1 / 14 : ℝ) ≤ 1 / 12 by norm_num)
  intro t ht
  have hEq : {ω : Configuration 2 | t * (C / (((3 ^ m : ℕ) : ℝ) ^ 2)) <
      max (∑' e : Bond 2, ∫ η : Configuration 2,
        |(infiniteClusterCount (triadicCube 2 m k) ω : ℝ) /
              ((triadicCube 2 m k).ncard : ℝ) -
            (infiniteClusterCount (triadicCube 2 m k) (resampleBond ω η e) : ℝ) /
              ((triadicCube 2 m k).ncard : ℝ)| ^ 2 ∂(latticeBondLaw 2 p)) 0} =ᵐ[latticeBondLaw 2 p]
      {ω : Configuration 2 | t * (C / (((3 ^ m : ℕ) : ℝ) ^ 2)) <
        max (∫ η, planarDensityResamplingEnergy m k (ω, η) ∂(latticeBondLaw 2 p)) 0} := by
    filter_upwards [hseries] with ω hω
    apply propext
    rw [hω.2.2]
  rw [measure_congr hEq]
  exact htail' t ht

end Rigidity.Proofs.S2
