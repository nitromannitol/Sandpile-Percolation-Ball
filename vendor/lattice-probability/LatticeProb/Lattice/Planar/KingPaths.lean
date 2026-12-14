/- Vendored from https://github.com/nitromannitol/Lattice-Probability at commit 7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069,
   file `LatticeProb/Lattice/Planar/KingPaths.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
/- Adapted from nitromannitol/rotor-23, Apache-2.0; copyright 2026 Ahmed Bou-Rabee and Yuval Peres. -/
import LatticeProb.Lattice.Planar.BlockGeom

open Finset

namespace LatticeProb.Lattice.Planar

/-- A king step: a move to a different point with each coordinate changing by at most one. -/
def KingStep (a b : ℤ × ℤ) : Prop := a ≠ b ∧ linf (b - a) ≤ 1

end LatticeProb.Lattice.Planar
