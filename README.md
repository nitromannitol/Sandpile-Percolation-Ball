# The sandpile on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml)

<p align="center">
  <img src="docs/sandpile.gif" width="760"
       alt="The sandpile on Z² (left) and on a percolation cluster with p = 0.7 (right), as the number of grains grows">
</p>

Drop `n` grains of sand on one site of the lattice `ℤ^d`. Any site with at least as many grains as
neighbors topples, sending one grain to each neighbor, and this repeats until every site is stable.
What shape does the sand fill?

**On `ℤ^d` it is not a ball.** Pegden and Smart proved that the rescaled sandpile has a scaling
limit. The limit shape has flat pieces of boundary where it meets the coordinate axes, so it is not
a Euclidean ball in any dimension `d ≥ 2`. Kalinin proved this for `d = 2`, and Theorem 1.2 of the
paper proves it for every `d ≥ 2`. The left half of the animation shows `ℤ²`.

**On a percolation cluster it is a ball.** Delete each bond of `ℤ^d` independently with probability
`1 − p`, and run the same sandpile on the infinite cluster that remains, where a site topples once it
has at least as many grains as open bonds. Theorem 1.1 of the paper: for every `d ≥ 2` and every
`p` between the critical probability `p_c(d)` and `1`, the sand fills a Euclidean ball as `n → ∞`,
with a deterministic density. This is implicit in
[Sadhu and Dhar's simulations](https://doi.org/10.1088/1742-5468/2011/03/P03001) of the effect of
noise on growing sandpiles, and [Bou-Rabee, Cooperman and Dario](https://arxiv.org/abs/2303.04736)
stated it explicitly as a conjecture. The right half of the animation shows a cluster with
`p = 0.7`; the orange circles have the same area as the sandpiles.

**This repository proves Theorems 1.1 and 1.2 in Lean 4**, with no `sorry` and only the standard
axioms. The results of other papers that the proofs use are proved too. For Theorem 1.2, the
rescaled sandpile on `ℤ^d` converges, and its limit shape has flat pieces of boundary at the `2d`
points where it meets the coordinate axes, so it is not a ball. The paper takes the convergence
from Pegden and Smart. Here it comes from the formalization of their theorem in
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile), where it is stated for periodic digraphs and applied to `ℤ^d`.

> Ahmed Bou-Rabee, [*The sandpile on the supercritical percolation cluster*](paper/main.pdf).

## The theorem in detail

Fix `d ≥ 2` and `p_c(d) < p < 1`. Each bond of `ℤ^d` is open independently with probability `p`,
and `V` is the infinite open cluster, which is unique almost surely. Let `deg(x)` be the number of
open bonds at `x`. A vertex `x` of `V` with at least `deg(x)` grains can *topple*: it moves one
grain along each open bond at `x`. Start with `n` grains at a vertex `o ∈ V` and topple until no vertex can. The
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
  that vanishes outside `B`.

The limits hold simultaneously for all sources `o` within distance `CR` of the origin, for every
`C`. The limiting function involves the diffusivity `κ` of the random walk on `V`, which exists by
the invariance principle of Berger and Biskup and of Mathieu and Piatnitski. The paper gives the
formula.

## The theorem in Lean

Theorem 1.1 is `SandpileBall.sandpile_limit_ball` in
[`SandpilePercolationBall/Main/Theorem.lean`](SandpilePercolationBall/Main/Theorem.lean). Its only
hypotheses are `2 ≤ d` and `p_c(d) < p < 1`. It also states that the diffusivity `κ` exists and is
unique. The objects of the paper have these names:

| Paper | Lean | File |
| --- | --- | --- |
| sites and bonds of `ℤ^d`, `ℤ^d ⊂ ℝ^d` | `Site`, `Bond`, `toEuclidean` | [`Lattice/Basic.lean`](SandpilePercolationBall/Lattice/Basic.lean) |
| the law of the bonds, `p_c(d)`, `θ` | `percolation`, `criticalProbability`, `percolationProbability` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| open bonds, `deg`, `−Δ`, `V` | `openGraph`, `degree`, `laplacian`, `infiniteCluster` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| `κ` | `IsHomogenizedDiffusivity` | [`Walk/Diffusivity.lean`](SandpilePercolationBall/Walk/Diffusivity.lean) |
| toppling, `u_n`, `η_n` | `fire`, `IsLegalSequence`, `IsOdometer`, `heights` | [`Sandpile/Basic.lean`](SandpilePercolationBall/Sandpile/Basic.lean) |
| `b` and the limiting function | `ballRadius`, `odometerProfile` | [`Continuum/Profile.lean`](SandpilePercolationBall/Continuum/Profile.lean) |
| `R` and the rescaled position | `scale`, `scaledPosition` | [`Main/Statement.lean`](SandpilePercolationBall/Main/Statement.lean) |

The odometer function and `κ` enter the statement through their defining properties, and the
library proves that each exists and is unique. `IsHomogenizedDiffusivity d p κ`
says that `κ > 0` and that the random walk on `V` satisfies the central limit theorem with
generator `κΔ`.

Theorem 1.2 is `SandpileBall.sandpileZdWholeStatement` in
[`Zd/WholeSequence.lean`](SandpilePercolationBall/Zd/WholeSequence.lean), and its statement is
`SandpileZdWholeStatement` in [`Zd/WholeStatement.lean`](SandpilePercolationBall/Zd/WholeStatement.lean).
Its only hypothesis is `2 ≤ d`. Start with `n` grains at the origin of `ℤ^d` and rescale by
`n^{1/d}`. The rescaled odometer functions converge, uniformly on `{|X| ≥ ε}` for every `ε > 0`, to
a function `U` continuous off the origin. With `K` the closure of `{U > 0}`, the rescaled set of
toppled sites and the rescaled set of sites with grains converge to `K` in the Hausdorff distance,
and `U` equals `(2d − 1) t₊² / 2` near each of the `2d` points where `K` meets the coordinate axes,
where `t` is the depth below the supporting hyperplane. So `K` is not a Euclidean ball. The
convergence is the theorem of Pegden and Smart on `ℤ^d`,
`RandomSandpile.PeriodicGraph.lattice_periodicSandpileStatement` of Random-Abelian-Sandpile;
[`Zd/Periodic.lean`](SandpilePercolationBall/Zd/Periodic.lean) shows that the sandpile on `ℤ^d`
here is the sandpile on the lattice there.

Theorem 1.2 along subsequences, which does not use the theorem of Pegden and Smart, is
`SandpileBall.sandpileZdStatement` in
[`Zd/Theorem.lean`](SandpilePercolationBall/Zd/Theorem.lean), and its statement is
`SandpileZdStatement` in [`Zd/Statement.lean`](SandpilePercolationBall/Zd/Statement.lean). Its
only hypothesis is `2 ≤ d`. Start with `n` grains at the origin of `ℤ^d` and rescale by
`n^{1/d}`. Every subsequence of the rescaled odometer functions has a further subsequence that
converges locally uniformly off the origin. Along every such subsequence, with limit `U` and
`K` the closure of `{U > 0}`, the rescaled set of toppled sites and the rescaled set of sites with
grains converge to `K` in the Hausdorff distance, and `U` equals `(2d − 1) t₊² / 2` near each of
the `2d` points where `K` meets the coordinate axes, where `t` is the depth below the supporting
hyperplane. So `K` is not a Euclidean ball, and no subsequence of the rescaled toppled sets
converges to a closed Euclidean ball.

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

- **No `sorry`.** The library has none. Each comparator challenge has one, in place of the proof of
  its theorem, and the matching solution supplies the proof.
- **Standard axioms only.** [`SandpileBallAudit/Axioms.lean`](SandpileBallAudit/Axioms.lean) prints
  the axioms of Theorem 1.1, Theorem 1.2 and Theorem 1.2 along subsequences, and fails on any axiom other
  than `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statement.**
  [`SandpileBallAudit/Ball/Challenge.lean`](SandpileBallAudit/Ball/Challenge.lean) imports only
  Mathlib and restates Theorem 1.1 with every definition it uses, and
  [`Solution.lean`](SandpileBallAudit/Ball/Solution.lean) proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements
  agree and that only the standard axioms are used, and it checks the proof again with an
  independent implementation of the Lean kernel. [`SandpileBallAudit/Zd/`](SandpileBallAudit/Zd/)
  is the same pair for Theorem 1.2 and Theorem 1.2 along subsequences.

On every push to `main`, the CI workflow builds the library, fails on any warning and checks the
axioms. The comparator then runs on the commit that CI built.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches Mathlib.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library and the copied modules it uses
lake build SandpileBallAudit                # the comparator pairs and the axiom report
lake env lean SandpileBallAudit/Axioms.lean # the axioms of the two theorems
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
  Zd/                         Theorem 1.2: the sandpile on ℤ^d
  Combinatorics/, LinearAlgebra/, Probability/
                              lemmas on counting, linear algebra and probability
SandpileBallAudit/            the axiom report and the comparator pairs
vendor/                       modules copied from four other formalizations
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

The theorem of Pegden and Smart on periodic digraphs is copied from
[Random-Abelian-Sandpile](https://github.com/nitromannitol/Random-Abelian-Sandpile), which formalizes it following the note
[*The Pegden–Smart scaling limit of the sandpile on periodic digraphs*](https://github.com/nitromannitol/Random-Abelian-Sandpile/blob/main/paper/periodic-note/periodic.pdf).
That repository uses the same versions of Lean and Mathlib, so its modules are copied unchanged
apart from the module system, which this repository does not use.

## Authors and citation

The paper is by **Ahmed Bou-Rabee**. To cite the formalization, use [`CITATION.cff`](CITATION.cff).
It is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).

## License

The Lean library, the software, the documentation and the paper are distributed under the
[Apache License 2.0](LICENSE). The copied modules keep the licences of their sources, which
[`vendor/README.md`](vendor/README.md) lists.
