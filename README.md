# The sandpile on the supercritical percolation cluster

[![CI](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/Sandpile-Percolation-Ball/actions/workflows/comparator.yml)

A Lean 4 formalization of Theorem 1.1 of the paper

> Ahmed Bou-Rabee, [*The sandpile on the supercritical percolation cluster*](paper/main.pdf).

On the infinite cluster of supercritical bond percolation on `ℤ^d`, the sandpile started from `n`
grains at one vertex has, almost surely, a Euclidean ball as its limit shape: the set of toppled
vertices, rescaled by `n^{1/d}`, converges to a ball. Lean proves this theorem,
and the results of other papers that its proof uses, with no hypothesis beyond the setting of the
paper. The paper is in [`paper/`](paper/).

## The paper

Fix `d ≥ 2` and `p_c(d) < p < 1`. Each bond of `ℤ^d` is open independently with probability `p`,
and `V` is the infinite open cluster, which is unique almost surely. The Laplacian
`Lh(x) = Σ_{y∼x} (h(x) − h(y))` sums over the open bonds at `x`. Let `θ = ℙ(0 ∈ V)`. The random
walk on `V` that crosses each open bond at rate one converges, after diffusive rescaling, to a
Brownian motion with generator `κΔ` for a deterministic `κ > 0` (Berger and Biskup; Mathieu and
Piatnitski). Let `a = θκ` and
let `ω_d` be the volume of the unit ball of `ℝ^d`.

A *sandpile* `η` on `V` gives each vertex `x` a number `η(x)` of grains, its *height*. A vertex `x`
with `η(x) ≥ deg(x)` is *unstable* and can *topple*, moving one grain along each open bond at `x`.
If a finite sequence of legal topplings takes `η` to a stable sandpile, this stable sandpile is the
*stabilization* of `η`, and the number `u(x)` of topplings at each vertex `x` is its *odometer
function*; neither depends on the sequence. Place `n` grains at `o ∈ V`. The sandpile `nδ_o`
stabilizes on `V`, and its odometer function `u_n` and its stabilization `η_n` satisfy
`η_n = nδ_o − Lu_n`. Let `R = n^{1/d}` and `X_x = (x − o)/R`. Let `g` be the Green function of `L` on `V`,
normalized at infinity by the function `Γ` below, and `g_R = g + 1_{d=2} (log R)/(2πa)`.

**Theorem 1.1.** There is a deterministic `ρ = ρ(d, p) > 0`. Let `b = (ω_d ρ)^{−1/d}`. Almost
surely, as `n → ∞`:

1. `n⁻¹ Σ_{x∈V} η_n(x) δ_{X_x}` converges weakly to `ρ 1_{B_b} dX`;
2. the rescaled toppled vertices `{X_x : u_n(x) > 0}` and the rescaled vertices with grains
   `{X_x : η_n(x) > 0}` converge to the closed ball `B̄_b` in the Hausdorff distance;
3. for every `0 < ε < b`, eventually every `x ∈ V` with `|X_x| < b − ε` topples;
4. `R^{−2} u_n(x) → U(X_x)` locally uniformly off the origin on `V`, where, with `r = |X|`,
   `U(X) = Γ(r) − Γ(b) + ρ(r² − b²)/(2da)` for `0 < r < b` and `U(X) = 0` for `r ≥ b`, and
   `Γ(r) = −log r/(2πa)` if `d = 2` and `Γ(r) = r^{2−d}/(d(d−2)ω_d a)` if `d > 2`;
5. the rescaled odometer functions diverge along every sequence with `X_x → 0`;
6. uniformly on `V`, including at the source, `R^{−2} u_n(x) − R^{d−2} g_R(x, o) = (U − Γ)(X_x) + o(1)`,
   with the continuous extension of `U − Γ` at zero.

For every `C > 0` these assertions hold simultaneously for all `o ∈ V` with `|o| ≤ CR`.

## The main theorem in Lean

Theorem 1.1 is `SandpileBall.sandpile_limit_ball` in
[`SandpilePercolationBall/Main/Theorem.lean`](SandpilePercolationBall/Main/Theorem.lean). Its only
hypotheses are the setting of the paper, `2 ≤ d` and `p_c(d) < p < 1`. It also asserts that the
homogenized diffusivity `κ` exists and is unique.

```lean
theorem sandpile_limit_ball (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    -- the homogenized diffusivity `κ` exists and is unique
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ (∀ κ' : ℝ, IsHomogenizedDiffusivity d p κ' → κ' = κ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          -- the rescaled heights converge weakly to `ρ 1_{B_b} dX`
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          -- the fired set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- the occupied set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n ''
                {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- every cluster site at scaled distance less than `b - ε` eventually fires
          (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
            ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
          -- `R⁻² u_n → U` locally uniformly off the origin on cluster sites
          (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
              |(u n x : ℝ) / scale d n ^ 2 -
                odometerProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) ∧
          -- the scaled counts diverge along every sequence with `X_x → 0`
          (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
            Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
            Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
          -- `R⁻² u_n - R^{d-2} g_R(·, o) → U - Γ` uniformly on the cluster, pole included
          (∀ g : Site d → Site d → ℝ,
            IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
              |(u n x : ℝ) / scale d n ^ 2 -
                  scale d n ^ ((d : ℝ) - 2) *
                    shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
                poleProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε)
```

| Paper | Lean | File |
| --- | --- | --- |
| sites and bonds of `ℤ^d`, `ℤ^d ⊂ ℝ^d` | `Site`, `Bond`, `toEuclidean` | [`Lattice/Basic.lean`](SandpilePercolationBall/Lattice/Basic.lean) |
| the law of the bonds, `p_c(d)`, `θ` | `percolation`, `criticalProbability`, `percolationProbability` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| open bonds, `deg`, `L`, `V` | `openGraph`, `degree`, `laplacian`, `infiniteCluster` | [`Percolation/Basic.lean`](SandpilePercolationBall/Percolation/Basic.lean) |
| `κ` | `IsHomogenizedDiffusivity` | [`Walk/Diffusivity.lean`](SandpilePercolationBall/Walk/Diffusivity.lean) |
| toppling, the odometer function `u_n`, the stabilization `η_n` | `fire`, `IsLegalSequence`, `IsOdometer`, `heights` | [`Sandpile/Basic.lean`](SandpilePercolationBall/Sandpile/Basic.lean) |
| `ω_d`, `Γ`, `b`, `U`, `U − Γ` | `unitBallVolume`, `fundamentalSolution`, `ballRadius`, `odometerProfile`, `poleProfile` | [`Continuum/Profile.lean`](SandpilePercolationBall/Continuum/Profile.lean) |
| `a`, `R`, `X_x`, `g`, `g_R` | `homogenizedConductivity`, `scale`, `scaledPosition`, `IsNormalizedGreenFunction`, `shiftedGreen` | [`Main/Statement.lean`](SandpilePercolationBall/Main/Statement.lean) |

How to read the statement:

- `percolation d p` is the product of Bernoulli laws on the bonds, with `p : unitInterval`.
  `infiniteCluster ω` is the set of sites whose open cluster is infinite; almost surely there is
  exactly one infinite cluster. `criticalProbability d` is `sup {p : θ(p) = 0}`. Since `θ` is
  nondecreasing, it is also `inf {p : θ(p) > 0}`, and it is less than `1` for `d ≥ 2`
  (`monotone_percolationProbability` and `criticalProbability_lt_one` in
  [`Percolation/CriticalBound.lean`](SandpilePercolationBall/Percolation/CriticalBound.lean)).
- `IsHomogenizedDiffusivity d p κ` says that `κ > 0` and that for almost every bond configuration with
  `0 ∈ V` the walk from `0`, with rate one along each open bond, satisfies
  `E₀[exp(i⟨ξ, X_t⟩/√t)] → exp(−κ|ξ|²)` as `t → ∞`: the walk satisfies the central limit theorem
  with the generator `κΔ`. Its transition operator is `e^{−tL} = Σ_k e^{−2dt}(2dt)^k/k! P^k`, with
  `P = I − L/(2d)`. On the full lattice the definition gives `κ = 1`
  (`isHomogenizedDiffusivity_one`).
- The theorem holds for every `u` such that `u n` counts the topplings of a sequence of legal
  topplings that takes `n` grains at `o n` to a sandpile that is stable on `V`: `u n` is the
  odometer function of the stabilization. Such a `u n` exists and is unique (`exists_isOdometer`,
  `IsOdometer.unique`), and `heights` is the stabilization.
- The theorem holds for every `g` that satisfies the equation of the Green function on `V` and its
  normalization at infinity (`IsNormalizedGreenFunction`). Such a `g` is unique
  (`IsNormalizedGreenFunction.eq`) and exists almost surely
  (`ae_exists_isNormalizedGreenFunction`).
- The sources `o n` form a sequence with `|o n| ≤ C R` for all large `n`, which expresses the
  uniformity over sources. Weak convergence is tested against all bounded continuous functions,
  and the Hausdorff distance is the extended Hausdorff distance.

The proof has three parts: the local density theorem (`local_density` in
[`LocalDensity/Theorem.lean`](SandpilePercolationBall/LocalDensity/Theorem.lean)), which gives the
density `λ = ρ/θ` of grains per vertex of `V`; the almost sure estimates on the cluster that the rest
of the proof uses, collected in `IsGoodEnvironment` (`ae_isGoodEnvironment` in
[`Shape/Environment.lean`](SandpilePercolationBall/Shape/Environment.lean)); and the deduction of
Theorem 1.1 from them, which is deterministic (`shape_of_isGoodEnvironment` in
[`Shape/Theorem.lean`](SandpilePercolationBall/Shape/Theorem.lean)).

## Results of other papers

The proof uses three results of P. Dario and C. Gu, *Quantitative homogenization of the parabolic
and elliptic Green's functions on percolation clusters*, Ann. Probab. 49 (2021),
[arXiv:1909.10439](https://arxiv.org/abs/1909.10439). All three are proved in Lean.

| Result | Dario and Gu | Lean |
| --- | --- | --- |
| the good cube estimate, due to Penrose and Pisztora | Definitions 2.1 and 2.2, Proposition 2.4 | `goodCubeEstimate` in [`Percolation/GoodCube.lean`](SandpilePercolationBall/Percolation/GoodCube.lean) |
| the concentration of the density of `V` in triadic cubes, used through its stretched exponential tail | Proposition A.1 | `densityTail_of_goodCube` in [`Percolation/DensityTailProof.lean`](SandpilePercolationBall/Percolation/DensityTailProof.lean) |
| the quantitative estimate of the Green function | Theorem 2, estimates (1.10) and (1.11) | `greenFunctionEstimate` in [`Green/GreenFunction.lean`](SandpilePercolationBall/Green/GreenFunction.lean) |

The statements are in [`Percolation/DarioGu.lean`](SandpilePercolationBall/Percolation/DarioGu.lean)
and [`Percolation/DensityTail.lean`](SandpilePercolationBall/Percolation/DensityTail.lean).

- The good cube estimate uses, for `d ≥ 3`, Pisztora's crossing estimate from the slab percolation
  theorem of Grimmett and Marstrand, and for `d = 2` Kesten's crossing estimate for rectangles, both
  from the copied modules described below. The density tail follows from it by Hoeffding's
  inequality on independent blocks.
- The Green function estimate follows from Theorem 1 of Dario and Gu, the quantitative local limit
  theorem for the heat kernel of the walk on `V`, which the copied modules of Percolation-Rigidity
  prove in every dimension `d ≥ 2`
  ([`Green/HeatKernelHolds.lean`](SandpilePercolationBall/Green/HeatKernelHolds.lean)). The local
  limit theorem implies the central limit theorem of the walk, which gives the existence of `κ`
  (`exists_isHomogenizedDiffusivity`); uniqueness is `IsHomogenizedDiffusivity.unique`.

## Scope

- **Theorem 1.1.** The formalization covers Theorem 1.1. Theorem 1.2 of the paper, on the sandpile
  on `ℤ^d`, and the paper's remarks are outside its scope.
- **The objects.** The odometer function, `κ` and the Green function enter the statement through their
  defining properties, as described above, and the theorem asserts or proves that each exists and
  is unique.

## Checking the proofs

- **No `sorry`.** The library has none, and the CI build fails on any warning. The comparator
  challenge under [`SandpileBallAudit/`](SandpileBallAudit/) contains one intentional `sorry`, in
  place of the proof of its theorem, and the matching solution gives the proof.
- **Standard axioms only.** [`SandpileBallAudit/Axioms.lean`](SandpileBallAudit/Axioms.lean) prints
  the axioms of Theorem 1.1 and of its comparator solution, and fails on any axiom other than
  `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statement.**
  [`SandpileBallAudit/Ball/Challenge.lean`](SandpileBallAudit/Ball/Challenge.lean) imports only
  Mathlib and restates Theorem 1.1 with every definition it uses, and
  [`Solution.lean`](SandpileBallAudit/Ball/Solution.lean) proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the two statements
  agree, that only the standard axioms are used, and replays the proof through an independent
  implementation of the Lean kernel.
- **Continuous integration.** The **CI** workflow builds the library, enforces zero warnings, builds
  the comparator pair and checks the axioms; it does not run on changes to documentation alone.
  The **Comparator audit** workflow runs the comparator after each successful CI run on `main`.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain is pinned in
[`lean-toolchain`](lean-toolchain), and Lake fetches Mathlib.

```bash
lake exe cache get                          # prebuilt Mathlib
lake build                                  # the library, with the copied modules it uses
lake build SandpileBallAudit                # the comparator pair and the axiom report
lake env lean SandpileBallAudit/Axioms.lean # the axioms of Theorem 1.1
```

`import SandpilePercolationBall.Main.Theorem` loads Theorem 1.1 and what it uses. The copied
modules have no prebuilt cache, so the first build compiles them as well as the library.

To rebuild the PDF of the paper, run `pdflatex` three times on `main.tex` in [`paper/`](paper/);
the bibliography is included as `main.bbl`, so BibTeX is not needed. The figure is made by
`paper/figures/sandpile/stab.c` and `plot.py`.

### Running the comparator

The comparator pair has the configuration
[`SandpileBallAudit/Ball/comparator.json`](SandpileBallAudit/Ball/comparator.json), which permits
exactly `propext`, `Classical.choice` and `Quot.sound` and enables the nanoda kernel. Build
`leanprover/comparator`, `lean4export`, `landrun` and `nanoda` at the revisions listed in
[`.github/workflows/comparator.yml`](.github/workflows/comparator.yml), then run from the
repository root

```bash
COMPARATOR_BIN=<comparator> COMPARATOR_LANDRUN=<landrun> \
COMPARATOR_LEAN4EXPORT=<lean4export> COMPARATOR_NANODA=<nanoda_bin> \
  ./scripts/run_comparators.sh
```

The four variables default to the paths under `~/tools` where the workflow builds these tools. The
script builds the library and the audit modules, runs the comparator on every pair and fails if a
pair is missing or rejected; its logs are kept under `.lake/comparator-logs/`.

## Repository layout

`SandpilePercolationBall/` and `SandpilePercolationBall.lean` contain 613 Lean files with 140,358
lines; `vendor/` contains 1,794 copied Lean files.

```text
SandpilePercolationBall.lean  the root module
SandpilePercolationBall/
  Main/                       the statement of Theorem 1.1 and its proof from the three parts
  Lattice/, Percolation/      the lattice, bond percolation, the infinite cluster and the results
                              of Dario and Gu
  Sandpile/                   sandpiles, stabilization, odometer functions and growth estimates
  Walk/                       the walk on the cluster, its central limit theorem and κ
  Green/                      Green functions on the cluster and their estimates
  Continuum/                  the limiting profile and the continuum lemmas
  Lifts/                      harmonic functions on the cluster close to harmonic polynomials
  LocalDensity/               the local density theorem
  Shape/                      the good environment and the shape theorem
  Combinatorics/, LinearAlgebra/, Probability/
                              counting, sparsification and probability lemmas
SandpileBallAudit/            the axiom report and the comparator pair of Theorem 1.1
vendor/                       modules copied from three other formalizations, see below
paper/                        the paper (LaTeX and PDF) and the code of its figure
scripts/                      run_comparators.sh and prefetch_toolchain.py
```

## Copied code

Some modules are copied from three other formalizations by Ahmed Bou-Rabee, with attribution, and
not through a Lake dependency, because those repositories are built with older versions of Lean and
Mathlib. The
modules are under [`vendor/`](vendor/), with their original module names, and are ported to the
Lean and Mathlib versions of this repository. Each copied file starts with a header naming its
source repository, commit and path. The changes are limited to porting, and no statement is changed
in substance; [`vendor/README.md`](vendor/README.md) lists the two places where code is also
omitted.

| Source | Commit | Files in this repository |
| --- | --- | --- |
| [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability/tree/7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069) (Apache License 2.0) | `7512f4fbbc3e3d3ecf3e1af8a450ca7f4f082069` | the 194 modules under `vendor/lattice-probability/` |
| [Percolation-Cluster-Homogenization](https://github.com/nitromannitol/Percolation-Cluster-Homogenization/tree/51e38b875e2fdebe3a4ec08b84595ff060be59ea) (Apache License 2.0) | `51e38b875e2fdebe3a4ec08b84595ff060be59ea` | the 1,028 modules under `vendor/percolation-cluster-homogenization/` |
| [Percolation-Rigidity](https://github.com/nitromannitol/Percolation-Rigidity/tree/bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b) (Apache License 2.0) | `bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b` | the 572 modules under `vendor/percolation-rigidity/` |

Percolation-Cluster-Homogenization itself contains modules copied from
[formal-math](https://github.com/anthropics/formal-math), [openai/math](https://github.com/openai/math),
Lattice-High-Contrast-Homogenization (all three under the Apache License 2.0) and Leonardo Bonanno's
[lean-formalizations](https://github.com/leobon12/lean-formalizations), and Lattice-Probability
contains files adapted from other repositories. [`vendor/README.md`](vendor/README.md) lists them,
with their licences.

## Authors and citation

The paper is by **Ahmed Bou-Rabee**. To cite the formalization, use [`CITATION.cff`](CITATION.cff).
It is built on [Lean 4](https://lean-lang.org) and
[Mathlib](https://github.com/leanprover-community/mathlib4).

## License

The Lean library, software, documentation and included paper are distributed under the
[Apache License 2.0](LICENSE). The copied modules listed in [Copied code](#copied-code) keep the
terms of their sources. Cited third-party works and dependencies retain their own licenses.
