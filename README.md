# The sandpile on the supercritical percolation cluster is a ball

A Lean 4 formalization, built on [Mathlib](https://github.com/leanprover-community/mathlib4), of
the shape theorem for the single-source Abelian sandpile on the infinite cluster of
supercritical bond percolation on `ℤ^d`.

## The theorem

Fix `d ≥ 2` and `p_c(d) < p < 1`. Let `V` be the infinite cluster of independent bond
percolation with parameter `p` on `ℤ^d`, let `θ = ℙ(0 ∈ V)`, and let `κΔ` be the homogenized
generator of the random walk on `V` that jumps at rate one along each open bond. Put `a = θκ`,
and let `ω_d` be the volume of the unit ball of `ℝ^d`.

Place `n` grains at a site `o ∈ V`. A site of `V` carrying at least its degree in grains may
fire, sending one grain along each open bond. Let `u_n(x)` be the number of times `x` fires
before the pile is stable, and `s_n = nδ_o − L u_n` the final heights, where
`Lh(x) = Σ_{y∼x} (h(x) − h(y))`. Write `R = n^{1/d}` and `X_x = (x − o)/R`.

There is a deterministic `ρ = ρ(d, p) > 0` such that, with `b = (ω_d ρ)^{−1/d}`, almost surely,
as `n → ∞`:

1. `n⁻¹ Σ_{x∈V} s_n(x) δ_{X_x}` converges weakly to `ρ 1_{B_b} dX`;
2. the fired set `{X_x : u_n(x) > 0}` and the occupied set `{X_x : s_n(x) > 0}` converge to the
   closed ball `B̄_b` in Hausdorff distance;
3. for every `0 < ε < b`, eventually every `x ∈ V` with `|X_x| < b − ε` has fired;
4. `R^{−2} u_n(x) → U(X_x)` locally uniformly off the origin on cluster sites, where for
   `r = |X|`
   `U(X) = Γ(r) − Γ(b) + ρ(r² − b²)/(2da)` for `0 < r < b`, `U(X) = 0` for `r ≥ b`, and
   `Γ(r) = −log r/(2πa)` if `d = 2`, `Γ(r) = r^{2−d}/(d(d−2)ω_d a)` if `d > 2`;
5. `R^{−2} u_n(x_n) → ∞` along every sequence of cluster sites with `X_{x_n} → 0`;
6. uniformly on `V`, including at the pole,
   `R^{−2} u_n(x) − R^{d−2} g_R(x, o) = (U − Γ)(X_x) + o(1)`, where `g` is the Green function of
   `V` normalized at infinity by `Γ`, `g_R = g + 1_{d=2} (log R)/(2πa)`, and `U − Γ` takes its
   continuous value at the origin.

These hold simultaneously for all sources `o` with `|o| ≤ CR`, for each fixed `C`.

## The Lean statement

The headline theorem is `SandpileBall.sandpile_limit_ball` in
[`SandpilePercolationBall/Main/Theorem.lean`](SandpilePercolationBall/Main/Theorem.lean):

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

### How the objects are defined

| Object | Lean | File |
| --- | --- | --- |
| sites, bonds, `ℤ^d ↪ ℝ^d` | `Site`, `Bond`, `toEuclidean` | `Lattice/Basic.lean` |
| bond percolation `ℙ_p`, `p_c(d)`, `θ(p)` | `percolation`, `criticalProbability`, `percolationProbability` | `Percolation/Basic.lean` |
| open bonds, degree, `L`, the infinite cluster `V` | `openGraph`, `degree`, `laplacian`, `infiniteCluster` | `Percolation/Basic.lean` |
| `κ`: `κΔ` is the homogenized generator of the walk | `IsHomogenizedDiffusivity` | `Walk/Diffusivity.lean` |
| firing rule, odometer `u_n`, heights `s_n` | `IsLegalSequence`, `IsOdometer`, `heights` | `Sandpile/Basic.lean` |
| `ω_d`, `Γ`, `b`, `U`, `U − Γ` | `unitBallVolume`, `fundamentalSolution`, `ballRadius`, `odometerProfile`, `poleProfile` | `Continuum/Profile.lean` |
| `a = θκ`, `R`, `X_x`, `g`, `g_R` | `homogenizedConductivity`, `scale`, `scaledPosition`, `IsNormalizedGreenFunction`, `shiftedGreen` | `Main/Statement.lean` |

Some conventions deserve a word.

* `V` is the set of sites whose open cluster is infinite. Almost surely there is exactly one
  infinite cluster, so this is the infinite cluster.
* `p_c(d)` is defined as `sup {p : θ(p) = 0}`. Since `θ` is nondecreasing
  (`monotone_percolationProbability`), it is also `inf {p : θ(p) > 0}`, and `p_c(d) < 1` for
  `d ≥ 2` (`criticalProbability_lt_one` in
  [`Percolation/CriticalBound.lean`](SandpilePercolationBall/Percolation/CriticalBound.lean)), so
  the hypotheses of the theorem can be met.
* The odometer is not a function defined by a formula: the theorem holds for every `u` such that
  `u n` counts the firings of a legal firing sequence that starts from `n` grains at `o n` and
  ends with a configuration stable on `V`. Such a `u n` exists and is unique
  (`exists_isOdometer`, `IsOdometer.unique`).
* `κ` is characterized by the central limit theorem of the walk: `IsHomogenizedDiffusivity d p κ`
  says that `κ > 0` and that for almost every configuration with `0 ∈ V` the walk from `0`, with
  rate one along each open bond, satisfies `E₀[exp(i⟨ξ, X_t⟩/√t)] → exp(−κ|ξ|²)` as `t → ∞`.
  This is the statement that `κΔ` is the generator of the limiting Brownian motion. The walk's
  transition operator is written through the lazy one-step operator `P = I − L/(2d)` as
  `e^{−tL} = Σ_k e^{−2dt}(2dt)^k/k! P^k`. On the full lattice the definition gives `κ = 1`
  (`isHomogenizedDiffusivity_one`). The headline asserts that for `p_c(d) < p < 1` exactly one
  `κ` has this property: existence is `exists_isHomogenizedDiffusivity` (from the local limit
  theorem of Dario and Gu, see below) and uniqueness is `IsHomogenizedDiffusivity.unique`.
* The Green function `g` is likewise characterized by its equation and its normalization at
  infinity (`IsNormalizedGreenFunction`). It is unique on `V` (`IsNormalizedGreenFunction.eq`),
  and it exists almost surely (`ae_exists_isNormalizedGreenFunction`, from the Green function
  estimate of Dario and Gu).
* Formula (4) of the source, which expresses `ρ` through the wired recurrent identity on balls,
  follows the theorem in the source and is not part of it; it is not formalized here.
* Weak convergence is tested against all bounded continuous functions, and Hausdorff distance is
  the extended Hausdorff distance, which is infinite when exactly one of the two sets is empty.

## Published results used by the proof

The headline theorem has no hypothesis beyond `2 ≤ d` and `p_c(d) < p < 1`. The source cites three
results of P. Dario and C. Gu, *Quantitative homogenization of the parabolic and elliptic Green's
functions on percolation clusters*, Ann. Probab. 49 (2021),
[arXiv:1909.10439v4](https://arxiv.org/abs/1909.10439v4). They are stated in
[`Percolation/DarioGu.lean`](SandpilePercolationBall/Percolation/DarioGu.lean) and
[`Percolation/DensityTail.lean`](SandpilePercolationBall/Percolation/DensityTail.lean), and all
three are proved here.

| Result | Source | Proved by |
| --- | --- | --- |
| good cube estimate `GoodCubeEstimate d p` (due to Penrose and Pisztora) | Definitions 2.1–2.2 and Proposition 2.4, estimate (2.1) | `goodCubeEstimate` in [`Percolation/GoodCube.lean`](SandpilePercolationBall/Percolation/GoodCube.lean) |
| concentration of the density of `V` in triadic cubes, used only through the stretched exponential tail `DensityTail d p` | Proposition A.1 | `densityTail_of_goodCube` in [`Percolation/DensityTailProof.lean`](SandpilePercolationBall/Percolation/DensityTailProof.lean) |
| quantitative estimate of the Green function `GreenFunctionEstimate d p κ` | Theorem 2, estimates (1.10)–(1.11), with `ḡ` from (1.9) and `σ̄² = 2κ` | `greenFunctionEstimate` in [`Green/GreenFunction.lean`](SandpilePercolationBall/Green/GreenFunction.lean) |

* The good cube estimate uses, for `d ≥ 3`, Pisztora's crossing estimate from the slab
  percolation theorem of Grimmett and Marstrand, and for `d = 2` Kesten's rectangle crossing
  estimate, both from the vendored formalizations described below.
* The density tail follows from the good cube estimate by Hoeffding's inequality on independent
  blocks.
* The Green function estimate comes from Theorem 1 of Dario and Gu, the quantitative local limit
  theorem for the heat kernel of the walk on `V` with some variance `σ > 0`, which the vendored
  formalizations prove in every dimension `d ≥ 2`
  ([`Green/HeatKernelHolds.lean`](SandpilePercolationBall/Green/HeatKernelHolds.lean)). The local
  limit theorem implies the central limit theorem of the walk with `κ = σ/2`
  (`isHomogenizedDiffusivity_of_heatKernelBody` in
  [`Walk/DiffusivityOfHeatKernel.lean`](SandpilePercolationBall/Walk/DiffusivityOfHeatKernel.lean)),
  and Theorem 2 holds with the diffusivity `σ/2` (`greenFunctionEstimate_of_heatKernelBody` in
  [`Green/GreenFromHeatKernel.lean`](SandpilePercolationBall/Green/GreenFromHeatKernel.lean),
  following the proof of Theorem 2 in Percolation-Rigidity with the variance kept explicit).
  Since `κ` is unique, Theorem 2 holds with the homogenized diffusivity.

### Vendored formalizations

Some results are taken from other formalizations by Ahmed Bou-Rabee: Lattice-Probability,
Percolation-Cluster-Homogenization and Percolation-Rigidity. They are built against older
versions of Lean and Mathlib, so the modules used here are copied into [`vendor/`](vendor/), with
their original module names and a header naming the source repository and commit, and ported.
[`vendor/README.md`](vendor/README.md) lists the sources, commits and licences, including code
from other authors that those repositories themselves contain.

## Status

The headline theorem is proved, with no `sorry` and no hypothesis beyond the setting. It depends
only on the axioms `propext`, `Classical.choice` and `Quot.sound`, as the axiom check below
reports.

The proof of the headline has three parts:

* `local_density` ([`LocalDensity/Theorem.lean`](SandpilePercolationBall/LocalDensity/Theorem.lean)),
  Theorem 2 of the source, proved in Sections 3–7: the median claim and Propositions `row` and
  `test` give the conclusion (`local_density_of_cancelFinite` in
  [`LocalDensity/ListGoodMeasFinal.lean`](SandpilePercolationBall/LocalDensity/ListGoodMeasFinal.lean)),
  with the estimate (cancel) for the phases of Section 7 (`cancelFiniteInput_of_goodCube` in
  [`Percolation/CancelFinite.lean`](SandpilePercolationBall/Percolation/CancelFinite.lean));
* `ae_isGoodEnvironment` ([`Shape/Environment.lean`](SandpilePercolationBall/Shape/Environment.lean)):
  almost every configuration satisfies the properties collected in `IsGoodEnvironment` (unique
  infinite cluster, Green function and density estimates above polylogarithmic thresholds, and
  the conclusion of the local density theorem);
* `shape_of_isGoodEnvironment` ([`Shape/Theorem.lean`](SandpilePercolationBall/Shape/Theorem.lean)),
  the deterministic part of Section 1: in a good environment all conclusions of the headline hold
  with `ρ = θ lam`.

The source proof is organized as follows, and the formalization follows the same order.

1. Shape from a local density (sandpile basics, growth, compactness, identification).
2. Linear estimates on the cluster from the results of Dario and Gu.
3. Integer comparison and the local density theorem.
4. Where a compact potential can be nonzero.
5. Cancellation by changing distant bonds.
6. Detecting a pole by its first moment.
7. Simultaneous tests.

The main ingredients, by topic:

* **Sandpile.** Existence and uniqueness of the odometer, conservation of mass, stability and
  burnability of the final heights, at most `n + 1` fired sites (`Sandpile/`); the one-step
  observation relating fired and occupied sites, and the strict superharmonicity of
  `u + s/(2d+1)` where it is positive off the source (`Sandpile/OneStep.lean`); the torsion
  function of finite parts of the cluster, and the growth estimate `(7)` by repeated doubling,
  deterministically from torsion bounds on balls (`Sandpile/Torsion.lean`, `Sandpile/Growth.lean`).
* **Shape in a good environment (Section 1).** Almost every configuration is good
  (`ae_isGoodEnvironment`); in a good environment, the torsion estimate `(10)` on balls of the
  cluster uniformly over centers and radii above polylogarithmic thresholds, the growth estimate
  `(7)` for positive odometers, the Green representation `(conv)` of the odometer, the bounds
  on the pole term near and far from the source, and the hypotheses of the local density theorem
  for `-u_n` on fired balls (`Shape/`).
* **Percolation.** From the good-cube estimate: measurability of cube events, translation
  invariance, almost sure existence and uniqueness of the infinite cluster, `θ(p) > 0`;
  mutual independence of functions of disjoint sets of bonds, and the tail of the density of
  the cluster in triadic cubes by Hoeffding's inequality. From that tail: convergence of the
  rescaled counting measure of the cluster to `θ`
  times Lebesgue measure, uniformly over centers at distance `O(s)` at scale `s`, also for counts
  in balls; the same with error `O(s^{-1/8})` for Lipschitz tests, at every center above a
  threshold that is polylogarithmic in polynomial boxes. The pointwise ergodic theorem for cube
  averages of shifts of an integrable function of the configuration.
* **Green functions.** Maximum principle on the cluster; uniqueness and almost sure existence of
  the normalized Green function; representation of finitely supported functions as Green
  potentials of their Laplacians; decay of potentials of neutral charges; edge drops at most one;
  from the Dario–Gu Green estimate, almost surely the bound `(dg)` beyond thresholds that are
  polylogarithmic in polynomial boxes, and a polynomial bound near the pole; convergence of
  rescaled Green potentials of weakly convergent bounded charges to Newtonian potentials,
  uniformly on bounded rescaled sets.
* **Integer comparison (Section 3.1).** The comparison principle `(mp)`; existence and
  uniqueness of stable burnable (recurrent) representatives and of phase potentials on finite
  subsets of the cluster; Haar laws on annihilators `Λ^⊥ ⊆ 𝕋^S` with Fourier coefficients the
  indicators of `Λ`, their consistency under restriction, Fourier uniqueness and Lévy continuity
  on tori, and the equidistribution of the fractional parts of `c + tφ`.
* **Choosing one scalar (Section 3.2).** Annealed laws of rescaled phase potentials, their
  tightness and the weak equations of their limits; medians of anchored values along
  subsequences; a compact family of limit profiles with many designated points when the limit
  law is not constant; the cell lemma, valid row choices and their count; the comparison of
  child potentials with the Laplacian coefficients of their cells; the forcing of every limit
  is at least half the density; and the median claim itself: given Proposition `row`, the
  anchored phase potentials concentrate along a subsequence on `lam` times the torsion
  function, with `lam ≥ 1/2` (`exists_median_limit` in `LocalDensity/MedianClaim.lean`).
* **Linear algebra and counting (Sections 4.1 and 4.4).** One-sided spectral sparsification;
  the counting bound `(id)` for words determined by deletion relations; exponential bounds on
  the number of lattice animals and of lattice paths of bounded total length.
* **Continuum and diffusivity.** Elementary properties of the limiting profile, including the
  identification of the homogenized Green function of Dario and Gu with `Γ`; the radial mean
  value identity, Weyl's lemma for continuous weakly harmonic functions (so weak solutions of
  `-κΔW = λ` are smooth classical solutions), the maximum principle for continuous weakly
  subharmonic functions on bounded open sets; the weak equation `-aΔΓ = δ₀`, and continuity,
  the weak equation and the behaviour at infinity of Newtonian potentials of bounded compactly
  supported densities; the explicit potential of a uniform ball and the weak equation
  `aΔU = ρ 1_{B_b} - δ₀` of the profile; a Liouville theorem for continuous weakly harmonic
  functions vanishing at infinity; interior derivative estimates, Taylor expansion and harmonic
  Taylor polynomials of harmonic functions, and the Liouville theorem for harmonic functions of
  polynomial growth; quadratic growth of nonnegative solutions of `0 ≤ aΔU ≤ M` away from
  their zeros, the vanishing of the density on the zero set under nondegeneracy, and the
  identification of the limiting profile with `U` by comparison with the obstacle problem;
  the normalization `κ = 1` of the diffusivity on the full lattice.
* **Linear estimates (Section 2).** Symmetry of the Green function; harmonic measure on finite
  balls of the cluster with the mean value identity and the torsion comparison; energy
  identities; discrete-to-continuum and continuum-to-discrete approximation of harmonic
  functions at good scales; lifts of harmonic polynomials of every degree with the
  approximation estimate `(ad)`, the sublinear Liouville theorem and the coordinate lift `Φ`,
  unique up to constants (`Lifts/`); identification of scaled limits of potentials with weakly
  converging bounded charges as weak solutions of the homogenized equation; the formulas for
  changing finitely many conductances, including for coordinate lifts, and effective
  resistance bounds through bypasses (`Green/Flip*.lean`).
* **Continuum lemmas replacing Calderón–Zygmund theory.** `C¹` regularity and Lipschitz bounds
  for weak solutions with bounded forcing through Newtonian potentials; `L²` Hessian bounds of
  mollified solutions; second-order expansion at Lebesgue points of the forcing by harmonic
  quadratics; the critical set of a weak solution carries no forcing; averages over cells and
  rounding with a common offset; no nonzero dipole plus trace-free Hessian kernel agrees with a
  harmonic polynomial on an open set (`Continuum/`).
* **Tests at the actual phases (Section 3.3).** The local density theorem follows from
  Propositions `row` and `test` (`local_density_of_row_test` in
  `LocalDensity/AssemblyMedian.lean`, through `local_density_of_props` in
  `LocalDensity/Assembly.lean`; the statements are in `LocalDensity/Props.lean`). On a row, the
  Haar law of the phases is the product of the local laws, and annealed probabilities of
  local events at separated centres are close to products. Ingredients: the bounded forcing
  density of every scaled limit, and a rational gap point with a harmonic quadratic and a
  nondegenerate gradient where the density is not constant; stationary thresholds with an
  integrable `d`-th
  moment for the torsion bound and the lift approximations; phase shifts by harmonic functions;
  lower bounds for heights of burnable configurations; membership in the failed test event from
  a stencil bound; the Lipschitz bound `(lip)` for slopes of supports through harmonic
  measure; the slope volume count of maximizers through the ergodic theorem
  (`LocalDensity/`).
* **Where a compact potential can be nonzero (Section 4).** Edge isoperimetry and
  diameter bounds; connectivity of minimal cuts and their count; flow decompositions; the
  exponential form of the deletion counting bound; the drop identity for closing a bond with a
  bypass; sparse failures of local tests along large connected sets of tiles; regular tiles
  and their failure probabilities; observation and test norms, and the decay of distant
  observations; the jets inequality for one or two dipoles; the continuum visibility bound
  (the field of one or two normalized dipoles stays away from every harmonic polynomial on a
  ball of fixed radius), the test norm bound by the jets quantity, and the field of one or two
  dipoles at any separation `s ≥ l^α / 2` as a multiple of the continuum kernel (a second-order
  expansion for close dipoles); good scales of all large sizes from one regular tile, and the
  lower bound of the observation norm of such fields; the perimeter bound `(perim)`, by
  switching letters on monotone paths of the witness potential at far regular boundary edges
  and counting originals through deletion relations; thin extensions and the splitting of rows
  from the perimeter bound, which with the mass moment estimate gives Proposition `row`
  (`exists_rowProperty` in `Percolation/PerimConcreteMain.lean`).
* **Cancellation (Section 5).** Iterated twin differences and the bound on
  characteristic functions of phases with small mixed interactions across blocks of Bernoulli
  bits; Hadamard's inequality, Cramer's rule and drop systems; the walk expansion; the reveal
  of retained candidate bonds and expectations as averages over their bits; mixed kernels of
  the Green function; the local gradient near a signal witness; the supply of bonds with
  bypasses and lift drops in prescribed open sets; blocks of slots with their sign, size,
  kernel and row sum bounds; killed quantities; the second reference and changes of many
  bonds; endpoint replacement in the mixed difference of a block; regularity events failing
  with probability at most `exp(-(log D)^8)`; the estimate `(cancel)` for linear phases
  (`cancel_linear`) and for the phases of Section 7 with several poles and the tangent
  correction (`cancel_finite`).
* **First moments (Section 6).** Small-interval bounds from characteristic function
  bounds; cosine kernels on compact groups; the doubling index for families of norms; shells
  bracket zero for decaying potentials of neutral poles, and small exterior flux of killed
  potentials in failing layers; heavy current paths through failing layers; flux choices
  along them and the uniqueness of the original after a deletion; the passing layer estimate
  `(pass)`, with a regular event failing with probability at most `exp(-(log D)^2)`; the
  determinant lower bound; the signal witness found by a doubling search; the cut identity;
  the small-interval bound `(sinc)` on the reveal and the mass moment estimate
  `(massmoment)`; exceptional patterns, the stationary marking, and the base case and induction
  step proving `(protect)`; local pattern tests.
* **Simultaneous tests (Section 7).** The majorant of a failed local test by a neutral
  trigonometric polynomial with controlled coefficients, and measurability of test events;
  recursive sparse patterns, lists of positions and the entropy bound for labelled lists;
  nested annuli, simultaneous norms, a doubling-free index and the signal witness it gives;
  the lower bound of simultaneous norms by protected first moments; the tangent estimate
  almost surely at all large scales; the catching of violations by list events, their
  majorants and their null measurability; the bound on list events by `(cancel)`, and
  Proposition `test` by Borel–Cantelli.
* **Probability.** Finite energy and mixing of the shift, the switching inequality, medians.
* **The walk on the cluster.** The central limit theorem from a local limit theorem with Gaussian
  error bounds, through Riemann sums over the cluster; uniqueness of the homogenized diffusivity;
  the identification of the heat kernel of the walk with that of the vendored formalizations
  (`Walk/LocalLimit*.lean`, `Walk/HeatKernelBridge.lean`, `Walk/DiffusivityUnique.lean`).

## Building

Install [elan](https://github.com/leanprover/elan), then run

```sh
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
```

The last command prints the axioms used by the headline theorem and fails unless they are among
`propext`, `Classical.choice` and `Quot.sound`. Continuous integration runs the same steps.
