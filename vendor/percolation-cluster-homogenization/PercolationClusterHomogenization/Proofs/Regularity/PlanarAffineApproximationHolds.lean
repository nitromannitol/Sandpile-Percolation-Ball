/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Proofs/Regularity/PlanarAffineApproximationHolds.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import PercolationClusterHomogenization.Proofs.Regularity.PlanarAffineApproximationNu
import PercolationClusterHomogenization.Proofs.Percolation.PlanarFlatnessAE
import PercolationClusterHomogenization.Proofs.Cluster.PlanarConvergenceRate
import PercolationClusterHomogenization.Proofs.Cluster.PlanarRHRestrictQuad

/-!
# The approximation of affine functions on the planar cluster from the minimal scales

Lemma 5.8, (5.33), of Armstrong and Dario (arXiv:1609.09431v2) in expectation
(`exists_planarNuFlatness_majorant_ae`, from Lemma 5.5, `planarRestrictQuadCoarsenNu_holds`) and
Lemma 5.10 (`exists_planarTau_le_geometric`) discharge the first two inputs of
`planarAffineApproximationAeTwo_of_nuFlatness`. What remains are the minimal scales of
Proposition 2.4 and, for the corrected planes, the order-zero regularity.
-/

namespace Rigidity.Proofs.Regularity

open LatticeProb LatticeProb.Percolation Rigidity.Percolation Rigidity.External Rigidity.Proofs.Cluster

theorem planarNuFlatnessMajorantTwo_holds {p : unitInterval}
    (hpc : criticalProbability 2 < (p : ℝ)) : PlanarNuFlatnessMajorantTwo p :=
  exists_planarNuFlatness_majorant_ae hpc (planarRestrictQuadCoarsenNu_holds hpc)

theorem planarTauGeometricTwo_holds {p : unitInterval}
    (hpc : criticalProbability 2 < (p : ℝ)) : PlanarTauGeometricTwo p :=
  exists_planarTau_le_geometric hpc

/-- **The approximation of affine functions with an almost surely finite scale** from the minimal
scales of Proposition 2.4. -/
theorem planarAffineApproximationAeTwo_of_minimalScales
    (hM5 : ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      PlanarMinimalScalesTwo p) :
    PlanarAffineApproximationAeTwo :=
  planarAffineApproximationAeTwo_of_nuFlatness (fun _ hpc _ => planarNuFlatnessMajorantTwo_holds hpc)
    (fun _ hpc _ => planarTauGeometricTwo_holds hpc) hM5

/-- **Every slope has a corrected plane on the planar cluster** from the minimal scales of
Proposition 2.4 and the order-zero regularity. -/
theorem planarCorrectedPlaneExistenceTwo_of_minimalScales
    (hM5 : ∀ p : unitInterval, criticalProbability 2 < (p : ℝ) → (p : ℝ) < 1 →
      PlanarMinimalScalesTwo p)
    (hR3 : ArmstrongDarioOrderZeroTwo) : PlanarCorrectedPlaneExistenceTwo :=
  planarCorrectedPlaneExistenceTwo_of_nuFlatness (fun _ hpc _ => planarNuFlatnessMajorantTwo_holds hpc)
    (fun _ hpc _ => planarTauGeometricTwo_holds hpc) hM5 hR3

end Rigidity.Proofs.Regularity
