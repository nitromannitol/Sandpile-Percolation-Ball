/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Vendor/FormalMathPercolation/Literature/HalfSpaceSlab.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
/-
Vendored from `anthropics/formal-math` (https://github.com/anthropics/formal-math), commit
795efb86f191735c5481675763537cfb4ff37e55, file `percolation/Percolation/Literature/HalfSpaceSlab.lean`.
Copyright 2026 Anthropic, PBC; licensed under the Apache License, Version 2.0 (see `LICENSE` and
`NOTICE` in this directory).  The only change to the original source is the module path of the
`import` lines.
-/
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.ConstrainedClusters
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.FiniteEnergy
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.HalfSpaceBGN
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.ZeroOneLaw
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Util.Linter

/-!
# A constrained open cluster stays inside a region closed under open steps (from the slab step (7.41) of Grimmett's Lemma (7.36))

One geometric lemma used in the block construction of the Barsky–Grimmett–Newman half-space theorem (Grimmett,
*Percolation*, 2nd ed. (1999), §7.3, proof of Lemma (7.36), pp. 165–166): `openClusterIn_subset_of_closed` — the open cluster
of `x` computed inside a step graph `K` is contained in any set that contains `x` and is closed under `K`-steps along open
edges. (In Grimmett's argument this confines the `ℍ*`-cluster of the seed to the slab `S_h` once the exits at level `h` are
closed.)
[cite: GrimmettPercolation1999, §7.3, proof of Lemma (7.36), pp. 165–166]
-/

noncomputable section

namespace Percolation.Literature

open MeasureTheory ProbabilityTheory Filter LatticeModels unitInterval
open scoped ENNReal Topology

namespace BGN

/-! ## The geometric heart: closing the exits of `U(h)` confines the `ℍ*`-cluster to the slab -/

/-- A constrained cluster stays inside any set containing its source and closed under open
steps of the step graph. [folklore] -/
theorem openClusterIn_subset_of_closed {V : Type*} {K : SimpleGraph V} {ω : BondConfig V} {x : V}
    {S : Set V} (hx : x ∈ S) (hS : ∀ u ∈ S, ∀ v, (openGraph ω ⊓ K).Adj u v → v ∈ S) :
    openClusterIn K ω x ⊆ S := by
  intro y hy
  rw [mem_openClusterIn_iff] at hy
  obtain ⟨w⟩ := hy
  induction w with
  | nil => exact hx
  | cons huv _ ih => exact ih (hS _ hx _ huv)

end BGN

end Percolation.Literature

end
