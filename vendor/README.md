# Copied modules

The proof uses results from three other Lean formalizations by Ahmed Bou-Rabee. Those repositories
use older versions of Lean and Mathlib, so the modules needed here are copied, with their original
module names, and ported to the versions used in this repository. No statement is changed in
substance. Each copied file starts with a comment naming its source repository, commit and path.

| Directory | Source repository | Commit | Licence |
| --- | --- | --- | --- |
| `lattice-probability/` | [nitromannitol/Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) | `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` | Apache License 2.0 (`LICENSE`, `NOTICE`) |
| `percolation-cluster-homogenization/` | [nitromannitol/Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization) | `51e38b875e2fdebe3a4ec08b84595ff060be59ea` | Apache License 2.0 (`LICENSE`) |
| `percolation-rigidity/` | [nitromannitol/Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity) | `bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b` | Apache License 2.0 (`LICENSE`) |

Theorem 1.2 uses the theorem of Pegden and Smart on periodic digraphs, formalized in
Random-Abelian-Sandpile. That repository uses the same versions of Lean and Mathlib, so its modules
`RandomSandpile.Periodic.*` are copied without a port. The only changes are those of the module
system, which this repository does not use: the `module` header, `public` on imports and the public
section are removed. Each copied file starts with a comment naming its source commit and path.

| Directory | Source repository | Commit | Licence |
| --- | --- | --- | --- |
| `random-abelian-sandpile/` | [nitromannitol/Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile) | `0ebcccc085791f708fb2f575132d75fe68f1f28d` | Apache License 2.0 (`LICENSE`) |

## Code by other authors

Percolation-Cluster-Homogenization contains code copied from other repositories, under
`PercolationClusterHomogenization/Vendor/`. Its files keep their headers, and each directory keeps
its licence:

* `Vendor/FormalMathPercolation/`: from
  [anthropics/formal-math](https://github.com/anthropics/formal-math/tree/795efb86f191735c5481675763537cfb4ff37e55/percolation),
  Apache License 2.0.
* `Vendor/CriticalPercolation/`: from
  [openai/math](https://github.com/openai/math/tree/4eaee87548250b2682affda7d05d947c05554bae),
  `lean/OAI/Probability/CriticalPercolation/`, Apache License 2.0.
* `Vendor/LHCH/`: from Lattice-High-Contrast-Homogenization at commit
  `f47a932a9f7a07e1692bfe4aae564d02e8ca0944`, `LatticeHC/`, Apache License 2.0.
* `Vendor/BonannoPerc/`: from Leonardo Bonanno's
  [lean-formalizations](https://github.com/leobon12/lean-formalizations/tree/31e748330ee154d5f41537c4b01f71b8a5510c2d),
  `LQGMetric/Perc/`, Apache License 2.0.

Lattice-Probability contains files adapted from other repositories, listed in
`lattice-probability/NOTICE`.
