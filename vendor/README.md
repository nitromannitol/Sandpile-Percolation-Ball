# Vendored modules

The proof of the main theorem uses results proved in three other Lean formalizations by Ahmed
Bou-Rabee. Those repositories are built against an older Lean and Mathlib than this one, so they
cannot be Lake dependencies of it. Instead, the modules needed here are copied, with their original
module names, and ported to the Lean and Mathlib versions of this repository.

| Directory | Source repository | Commit | Licence |
| --- | --- | --- | --- |
| `lattice-probability/` | [nitromannitol/Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` | Apache License 2.0 (`LICENSE`, `NOTICE`) |
| `percolation-cluster-homogenization/` | [nitromannitol/Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization) | `51e38b875e2fdebe3a4ec08b84595ff060be59ea` | Apache License 2.0 (`LICENSE`) |
| `percolation-rigidity/` | [nitromannitol/Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity) | `bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b` | Apache License 2.0 (`LICENSE`) |

The commits are those pinned by the Lake manifest of Percolation-Rigidity at the commit above, so
the three copies are mutually consistent.

Each copied file starts with a comment naming its source repository, commit and path. Only the
modules in the import closure of the results used here are copied. The changes are limited to
porting: renamed or deprecated Mathlib declarations, changed tactic behaviour, and similar. No
statement is changed in substance. One file is also trimmed, as its header says:
`Rigidity/Proofs/Green/SupercriticalGreenColumn.lean` keeps only its first theorem, so that the
paper assembly of Percolation-Rigidity is not copied. The unused deprecated alias
`Rigidity.Percolation.sum_sq_le_sq_sum_abs_general` of
`PercolationClusterHomogenization/Proofs/Cluster/GeneralNablaAffineExpect.lean` is omitted.

## Code from other authors inside Percolation-Cluster-Homogenization

Percolation-Cluster-Homogenization itself contains copies of code from other repositories, under
`PercolationClusterHomogenization/Vendor/`. Those copied here keep their headers and notices:

* `Vendor/FormalMathPercolation/`: from
  [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation),
  Apache License 2.0; its `LICENSE` and `NOTICE` are kept in that directory.
* `Vendor/CriticalPercolation/`: from
  [openai/math](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae),
  `lean/OAI/Probability/CriticalPercolation/`, Apache License 2.0; its `LICENSE` is kept in that
  directory.
* `Vendor/LHCH/`: from Lattice-High-Contrast-Homogenization at commit
  `f47a932a9f7a07e1692bfe4aae564d02e8ca0944`, `LatticeHC/`, Apache License 2.0; its `LICENSE` is
  kept in that directory.
* `Vendor/BonannoPerc/`: from Leonardo Bonanno's
  [lean-formalizations](https://github.com/leobon12/lean-formalizations/tree/31e748330ee154d5f41537c4b01f71b8a5510c2d),
  `LQGMetric/Perc/`. That repository does not state a licence, and none is claimed here for these
  modules.

Lattice-Probability likewise contains files adapted from other repositories; they are listed in
`lattice-probability/NOTICE`.
