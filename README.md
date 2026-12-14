# The sandpile on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml)

A Lean 4 formalization of Theorem 1.1 of the paper

> Ahmed Bou-Rabee, [*The sandpile on the supercritical percolation cluster*](paper/main.pdf).

Place `n` grains of sand at one vertex of the infinite cluster of supercritical bond percolation on
`ℤ^d`, and let the sandpile topple until it is stable. Almost surely, as `n → ∞`, the set of vertices
that toppled, scaled down by `n^{1/d}`, converges to a Euclidean ball. Lean proves this theorem, and
the results of other papers that its proof uses, with no hypothesis beyond the setting of the paper.

## The theorem

Fix `d ≥ 2` and `p_c(d) < p < 1`. Each bond of `ℤ^d` is open independently with probability `p`,
and `V` is the infinite open cluster, which is unique almost surely. A vertex `x` of `V` holding at
least `deg(x)` grains, the number of open bonds at `x`, can *topple*: it moves one grain along each
open bond at `x`. Start with `n` grains at a vertex `o ∈ V` and topple until no vertex can. The
final sandpile `η_n` and the number `u_n(x)` of topplings at each vertex `x`, the *odometer
function*, do not depend on the order of the topplings. Let `R = n^{1/d}`.

**Theorem 1.1.** There is a deterministic `ρ = ρ(d, p) > 0` with the following property. Let `B` be
the closed ball of volume `1/ρ` centered at the origin of `ℝ^d`, and `b` its radius. Almost surely,
as `n → ∞`:

- placing a mass `1/n` at `(x − o)/R` for each grain at `x` gives measures that converge weakly
  to `ρ` times Lebesgue measure on `B`;
- the set of toppled vertices and the set of vertices with grains, both rescaled in the same way,
  converge to `B` in the Hausdorff distance;
- for every `ε > 0`, eventually every vertex within rescaled distance `b − ε` of `o` topples;
- `u_n(x)/R²` converges, locally uniformly away from the source, to an explicit radial function
  that vanishes outside `B`, and it tends to infinity as `(x − o)/R → 0`;
- `u_n(x)/R² − R^{d−2} g_R(x, o)` converges uniformly on `V`, at the source too, where `g_R` is the
  Green function of `V`, shifted by a multiple of `log R` when `d = 2`.

The limits hold simultaneously for all sources `o` within distance `CR` of the origin, for every
`C`. The limiting functions involve the diffusivity `κ` of the random walk on `V`, which exists by
the invariance principle of Berger and Biskup and of Mathieu and Piatnitski. The paper gives the
formulas.

## The theorem in Lean

Theorem 1.1 is `SandpileBall.sandpile_limit_ball` in
[`SandpilePercolationBall/Main/Theorem.lean`](SandpilePercolationBall/Main/Theorem.lean). Its only
hypotheses are `2 ≤ d` and `p_c(d) < p < 1`. It also states that the diffusivity `κ` exists and is
unique. The objects of the paper have these names:

| Paper | Lean | File |
| --- | --- | --- |
| sites and bonds of `ℤ^d`, `ℤ^d ⊂ ℝ^d` | `Site`, `Bond`, `toEuclidean` | [`Lattice/Basic.lean`](SandpilePercolationBall/Lattice/Basic.lean) |
| the law of the bonds, `p_c(d)`, `θ` | `percolation`, `criticalProbability`, `percolationProbability` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| open bonds, `deg`, the Laplacian, `V` | `openGraph`, `degree`, `laplacian`, `infiniteCluster` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| `κ` | `IsHomogenizedDiffusivity` | [`Walk/Diffusivity.lean`](SandpilePercolationBall/Walk/Diffusivity.lean) |
| toppling, `u_n`, `η_n` | `fire`, `IsLegalSequence`, `IsOdometer`, `heights` | [`Sandpile/Basic.lean`](SandpilePercolationBall/Sandpile/Basic.lean) |
| `b` and the limiting functions | `ballRadius`, `odometerProfile`, `poleProfile` | [`Continuum/Profile.lean`](SandpilePercolationBall/Continuum/Profile.lean) |
| `R`, the rescaled position, the Green function | `scale`, `scaledPosition`, `IsNormalizedGreenFunction`, `shiftedGreen` | [`Main/Statement.lean`](SandpilePercolationBall/Main/Statement.lean) |

The odometer function, `κ` and the Green function enter the statement through their defining
properties, and the library proves that each exists and is unique: `exists_isOdometer` and
`IsOdometer.unique`, `exists_isHomogenizedDiffusivity` and `IsHomogenizedDiffusivity.unique`,
`ae_exists_isNormalizedGreenFunction` and `IsNormalizedGreenFunction.eq`.
`IsHomogenizedDiffusivity d p κ` says that `κ > 0` and that the random walk on `V` satisfies the
central limit theorem with generator `κΔ`; on `ℤ^d` it gives `κ = 1` (`isHomogenizedDiffusivity_one`). The uniformity over sources is stated for every sequence of
sources `o n` with `|o n| ≤ C R`.

## The proof

The proof has three parts:

- the local density theorem, `local_density` in
  [`LocalDensity/Theorem.lean`](SandpilePercolationBall/LocalDensity/Theorem.lean), which gives the
  density of grains per vertex of `V`;
- the almost sure estimates on the cluster used by the rest of the proof, `ae_isGoodEnvironment` in
  [`Shape/Environment.lean`](SandpilePercolationBall/Shape/Environment.lean);
- the deduction of Theorem 1.1 from these, which is deterministic, `shape_of_isGoodEnvironment` in
  [`Shape/Theorem.lean`](SandpilePercolationBall/Shape/Theorem.lean).

It uses three results of P. Dario and C. Gu, *Quantitative homogenization of the parabolic and
elliptic Green's functions on percolation clusters*, Ann. Probab. 49 (2021),
[arXiv:1909.10439](https://arxiv.org/abs/1909.10439). Lean proves all three.

| Result | Dario and Gu | Lean |
| --- | --- | --- |
| the good cube estimate of Penrose and Pisztora | Definitions 2.1 and 2.2, Proposition 2.4 | `goodCubeEstimate` in [`Percolation/GoodCube.lean`](SandpilePercolationBall/Percolation/GoodCube.lean) |
| the concentration of the density of `V` in triadic cubes | Proposition A.1 | `densityTail_of_goodCube` in [`Percolation/DensityTailProof.lean`](SandpilePercolationBall/Percolation/DensityTailProof.lean) |
| the quantitative estimate of the Green function | Theorem 2 | `greenFunctionEstimate` in [`Green/GreenFunction.lean`](SandpilePercolationBall/Green/GreenFunction.lean) |

The first rests on Pisztora's crossing estimate for `d ≥ 3` and Kesten's for `d = 2`, and the
third on the quantitative local limit theorem for the walk on `V`. Both come from the copied
modules described [below](#copied-code).

## Checking the proofs

- **No `sorry`.** The library has none. The comparator challenge has one, in place of the proof of
  its theorem, and the matching solution supplies the proof.
- **Standard axioms only.** [`SandpileBallAudit/Axioms.lean`](SandpileBallAudit/Axioms.lean) prints
  the axioms of Theorem 1.1 and fails on any axiom other than `propext`, `Classical.choice` and
  `Quot.sound`.
- **Independent check of the statement.**
  [`SandpileBallAudit/Ball/Challenge.lean`](SandpileBallAudit/Ball/Challenge.lean) imports only
  Mathlib and restates Theorem 1.1 with every definition it uses, and
  [`Solution.lean`](SandpileBallAudit/Ball/Solution.lean) proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements
  agree and that only the standard axioms are used, and it checks the proof again with an
  independent implementation of the Lean kernel.

On every push to `main`, the CI workflow builds the library, fails on any warning and checks the
axioms. The comparator then runs on the commit that CI built.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches Mathlib.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library and the copied modules it uses
lake build SandpileBallAudit                # the comparator pair and the axiom report
lake env lean SandpileBallAudit/Axioms.lean # the axioms of Theorem 1.1
```

The copied modules have no prebuilt cache, so the first build compiles them too.
[`scripts/run_comparators.sh`](scripts/run_comparators.sh) runs the comparator locally, with the
tools at the commits pinned in [`comparator.yml`](.github/workflows/comparator.yml).

To rebuild the paper, run `pdflatex main.tex` three times in [`paper/`](paper/). The bibliography
is included as `main.bbl`.

## Repository layout

```text
SandpilePercolationBall/
  Main/                       the statement of Theorem 1.1 and its proof from the three parts
  Lattice/, Percolation/      the lattice, bond percolation, the infinite cluster, Dario and Gu
  Sandpile/                   sandpiles, toppling and odometer functions
  Walk/                       the random walk on the cluster and κ
  Green/                      Green functions on the cluster
  Continuum/                  the limiting functions
  Lifts/                      harmonic functions on the cluster close to harmonic polynomials
  LocalDensity/               the local density theorem
  Shape/                      the estimates on the cluster and the shape theorem
  Combinatorics/, LinearAlgebra/, Probability/
                              lemmas on counting, linear algebra and probability
SandpileBallAudit/            the axiom report and the comparator pair
vendor/                       modules copied from three other formalizations
paper/                        the paper and the code of its figure
```

## Copied code

Some modules are copied from three other formalizations by Ahmed Bou-Rabee:
[Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability),
[Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization)
and [Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity). They are copied
rather than imported because those repositories use older versions of Lean and Mathlib. The copies
are ported to the versions used here, and no statement is changed in substance. Each copied file
starts with a header naming its source repository, commit and path.
[`vendor/README.md`](vendor/README.md) lists the sources, including code by other authors that
these repositories contain, with their licences.

## Authors and citation

The paper is by **Ahmed Bou-Rabee**. To cite the formalization, use [`CITATION.cff`](CITATION.cff).
It is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).

## License

The Lean library, the software, the documentation and the paper are distributed under the
[Apache License 2.0](LICENSE). The copied modules keep the licences of their sources, which
[`vendor/README.md`](vendor/README.md) lists.
