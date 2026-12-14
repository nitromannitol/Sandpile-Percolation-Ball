/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Proofs/Dirichlet/PlanarBlockGeometry.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import PercolationClusterHomogenization.Proofs.Dirichlet.PlanarTileSums
import PercolationClusterHomogenization.Proofs.Dirichlet.BlockGeometry

/-!
# The block of tiles of Lemma 6.3 in dimension two

The block of tiles of the proof of Lemma 6.3 (`blockCorner`, `blockCount`, `blockGeometry`) is
defined in every dimension in `BlockGeometry.lean`; this module collects it with the sums over the
tiles of the planar proof.
-/
