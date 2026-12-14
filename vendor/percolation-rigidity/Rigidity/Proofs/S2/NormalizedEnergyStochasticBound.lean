/- Vendored from https://github.com/nitromannitol/Percolation-Rigidity at commit bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b,
   file `Rigidity/Proofs/S2/NormalizedEnergyStochasticBound.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import Rigidity.Proofs.S2.GeometricTailStochasticBound

/-!
# Stretched-exponential tails for planar density resampling energy

The normalized energy satisfies an `O₁/₁₂` tail estimate at the inverse-volume scale.
-/

namespace Rigidity.Proofs.S2

open MeasureTheory LatticeProb.Percolation Rigidity.External
open scoped ENNReal

/-- Planar density resampling energy has an inverse-volume stretched-exponential tail. -/
theorem planar_normalized_density_energy_osBound (p : unitInterval)
    (hp : criticalProbability 2 < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (k : Vertex 2),
      LatticeProb.OsBound ((latticeBondLaw 2 p).prod (latticeBondLaw 2 p)) (1 / 12 : ℝ)
        (C / (((3 ^ m : ℕ) : ℝ) ^ 2))
        (fun q : Configuration 2 × Configuration 2 => ∑' e : Bond 2,
          |(infiniteClusterCount (triadicCube 2 m k) q.1 : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ) -
              (infiniteClusterCount (triadicCube 2 m k) (resampleBond q.1 q.2 e) : ℝ) /
                ((triadicCube 2 m k).ncard : ℝ)| ^ 2) := by
  obtain ⟨C, hC, htail⟩ := planar_normalized_density_energy_tail p hp
  refine ⟨C * 4 ^ (12 : ℕ), by positivity, fun m k => ?_⟩
  let μ := (latticeBondLaw 2 p).prod (latticeBondLaw 2 p)
  let X (q : Configuration 2 × Configuration 2) : ℝ := ∑' e : Bond 2,
    |(infiniteClusterCount (triadicCube 2 m k) q.1 : ℝ) /
          ((triadicCube 2 m k).ncard : ℝ) -
        (infiniteClusterCount (triadicCube 2 m k) (resampleBond q.1 q.2 e) : ℝ) /
          ((triadicCube 2 m k).ncard : ℝ)| ^ 2
  let v : ℝ := ((3 ^ m : ℕ) : ℝ)
  have hv : 0 < v := by dsimp [v]; positivity
  have hgrid (n : ℕ) (hn : 1 ≤ n) : μ {q | (C / v ^ 2) * (n : ℝ) ^ 12 ≤ X q} ≤
      (1 / 2 : ℝ≥0∞) ^ n := by
    have heq : (C / v ^ 2) * (n : ℝ) ^ 12 = C * (n : ℝ) ^ 12 / v ^ 2 := by ring
    simpa only [heq] using htail n hn m k
  have h := osBound_one_twelfth_of_geometric_tails μ X (C / v ^ 2) (by positivity)
    (fun q => tsum_nonneg fun e => sq_nonneg _) hgrid
  have hscale : C / v ^ 2 * 4 ^ (12 : ℕ) = (C * 4 ^ (12 : ℕ)) / v ^ 2 := by ring
  simpa only [hscale] using h

end Rigidity.Proofs.S2
