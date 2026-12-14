/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Proofs/Density/ConditionalInfluenceExponential.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import PercolationClusterHomogenization.Proofs.Density.IntegratedEnergySeries

/-!
# The averaged resampling energy of the planar density

`planarConditionalInfluenceEnergy`: the sum of the squared resampling influences of the planar
cluster density, averaged over an independent configuration.
-/

namespace Rigidity.Proofs.S2

open MeasureTheory LatticeProb.Percolation Rigidity.External

/-- The sum of squared resampling influences averaged over an independent configuration. -/
noncomputable def planarConditionalInfluenceEnergy (p : unitInterval) (m : ℕ) (k : Vertex 2)
    (ω : Configuration 2) : ℝ :=
  ∑' e : Bond 2, ∫ η : Configuration 2,
    |(infiniteClusterCount (triadicCube 2 m k) ω : ℝ) /
          ((triadicCube 2 m k).ncard : ℝ) -
        (infiniteClusterCount (triadicCube 2 m k) (resampleBond ω η e) : ℝ) /
          ((triadicCube 2 m k).ncard : ℝ)| ^ 2 ∂(latticeBondLaw 2 p)

end Rigidity.Proofs.S2
