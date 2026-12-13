import SandpilePercolationBall.Walk.Diffusivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Published inputs from Dario and Gu

The proof of the main theorem uses three results of P. Dario and C. Gu, *Quantitative
homogenization of the parabolic and elliptic Green's functions on percolation clusters*,
Ann. Probab. 49 (2021), arXiv:1909.10439v4. This file states them, as faithfully as possible, for
Bernoulli bond percolation (conductances in `{0, 1}`, so `λ = 1` in their notation). The main
theorem takes them as hypotheses.

* `GoodCubeEstimate d p`: Definitions 2.1–2.2 and Proposition 2.4, estimate (2.1) (due to
  Penrose and Pisztora).
* `ClusterDensityEstimate d p`: Proposition A.1, estimate (A.1), with the notation `O_s` of (1.22).
* `GreenFunctionEstimate d p κ`: Theorem 2, estimates (1.10)–(1.11), with the homogenized
  Green function `ḡ` of (1.9) and `σ̄² = 2κ`.

Cubes follow Dario and Gu: the cube of center `z` and size `N` is `ℤ^d ∩ (z + [-N, N]^d)`,
and the triadic cube `□_m(z)` is `ℤ^d ∩ (z + (-3^m/2, 3^m/2)^d)` for `z ∈ 3^m ℤ^d`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The lattice cube `ℤ^d ∩ (z + [-N, N]^d)` of center `z` and size `N`. -/
def latticeCube (z : Site d) (N : ℕ) : Set (Site d) := {x | ∀ i, |x i - z i| ≤ N}

/-- The graph of open bonds with both endpoints in `Q`. Its connected components are the
clusters of open edges of `Q`. -/
def openGraphIn (ω : Config d) (Q : Set (Site d)) : SimpleGraph (Site d) where
  Adj x y := OpenAdj ω x y ∧ x ∈ Q ∧ y ∈ Q
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- Dario–Gu, Definition 2.1. The cube of center `z` and size `N` is *pre-good* if some cluster
of open edges of the cube meets all `2d` faces of the cube, and every other cluster has
diameter less than `N / 10`. Clusters are those of the open bonds with both endpoints in the cube.
The diameter is measured in the Euclidean norm, the strictest of the usual choices; the estimate
of Penrose and Pisztora holds for any fixed fraction of `N` and any norm. -/
def IsPreGoodCube (ω : Config d) (z : Site d) (N : ℕ) : Prop :=
  ∃ c ∈ latticeCube z N,
    (∀ (i : Fin d) (s : ℤ), (s = 1 ∨ s = -1) →
      ∃ y ∈ latticeCube z N, (openGraphIn ω (latticeCube z N)).Reachable c y ∧
        y i = z i + s * N) ∧
    ∀ x ∈ latticeCube z N, ¬ (openGraphIn ω (latticeCube z N)).Reachable c x →
      ∀ y, (openGraphIn ω (latticeCube z N)).Reachable x y →
        dist (toEuclidean x) (toEuclidean y) < (N : ℝ) / 10

/-- Dario–Gu, Definition 2.2. The cube of center `z` and size `N` is *good* if it is pre-good
and every cube of size between `N / 10` and `N` that meets it is pre-good. -/
def IsGoodCube (ω : Config d) (z : Site d) (N : ℕ) : Prop :=
  IsPreGoodCube ω z N ∧
    ∀ (z' : Site d) (N' : ℕ), (N : ℝ) / 10 ≤ N' → N' ≤ N →
      (latticeCube z' N' ∩ latticeCube z N).Nonempty → IsPreGoodCube ω z' N'

/-- Dario–Gu, Proposition 2.4, estimate (2.1): for `p ∈ (p_c(d), 1]` there is `C(d, p) < ∞`
such that every cube of size `N` is good with probability at least `1 - C exp(-N / C)`. -/
def GoodCubeEstimate (d : ℕ) (p : unitInterval) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (z : Site d) (N : ℕ),
    1 - C * Real.exp (-(N : ℝ) / C) ≤ (percolation d p).real {ω | IsGoodCube ω z N}

/-- The triadic cube `□_m(z) = ℤ^d ∩ (z + (-3^m/2, 3^m/2)^d)`; Dario and Gu take `z ∈ 3^m ℤ^d`. -/
def triadicCube (m : ℕ) (z : Site d) : Set (Site d) := {x | ∀ i, 2 * |x i - z i| < 3 ^ m}

/-- The density `|C∞ ∩ □_m(z)| / |□_m(z)|` of the infinite cluster in a triadic cube. -/
noncomputable def clusterDensity (ω : Config d) (m : ℕ) (z : Site d) : ℝ :=
  ((infiniteCluster ω ∩ triadicCube m z).ncard : ℝ) / (3 : ℝ) ^ (d * m)

/-- Dario–Gu, Proposition A.1, estimate (A.1): there is `C(d, p) < ∞` such that for every
triadic cube `□` of size `3^m`,
`| |C∞ ∩ □| / |□| - θ(p) | ≤ O_s(C 3^{-dm/2})` with `s = 2(d-1)/(3d² + 2d - 1)`.
Here `X ≤ O_s(θ)` means `E[exp((X/θ)_+^s)] ≤ 2` (Dario–Gu (1.22)). -/
def ClusterDensityEstimate (d : ℕ) (p : unitInterval) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|clusterDensity ω m z - percolationProbability d p| /
            (C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)))) ^
          ((2 * ((d : ℝ) - 1)) / (3 * (d : ℝ) ^ 2 + 2 * d - 1)))) ∂(percolation d p) ≤ 2

/-- The homogenized Green function `ḡ` of Dario–Gu (1.9), with diffusivity `σ̄² = 2κ` and
density `θ = θ(p)`:
`ḡ(x) = -ln|x| / (π σ̄² θ)` for `d = 2` and
`ḡ(x) = Γ(d/2 - 1) / (2 π^{d/2} σ̄² θ) · |x|^{2-d}` for `d ≥ 3`. -/
noncomputable def homogenizedGreen (d : ℕ) (p : unitInterval) (κ : ℝ) (x : Space d) : ℝ :=
  if d = 2 then -Real.log ‖x‖ / (Real.pi * (2 * κ) * percolationProbability d p)
  else Real.Gamma ((d : ℝ) / 2 - 1) /
      (2 * Real.pi ^ ((d : ℝ) / 2) * (2 * κ) * percolationProbability d p) *
    ‖x‖ ^ ((2 : ℝ) - d)

/-- The elliptic Green function of Dario and Gu with pole `y` on the infinite cluster:
`L g = δ_y` on the infinite cluster, with `g → 0` at infinity when `d ≥ 3`, and with `g(y) = 0`
and `g(x) / |x| → 0` at infinity when `d = 2`. -/
def IsDarioGuGreenFunction (ω : Config d) (y : Site d) (g : Site d → ℝ) : Prop :=
  (∀ x ∈ infiniteCluster ω, laplacian ω g x = if x = y then 1 else 0) ∧
    if d = 2 then
      g y = 0 ∧
        Tendsto (fun x : infiniteCluster ω => g x / ‖toEuclidean (x : Site d)‖) cofinite (𝓝 0)
    else Tendsto (fun x : infiniteCluster ω => g x) cofinite (𝓝 0)

/-- Dario–Gu, Theorem 2, estimates (1.10)–(1.11). For every `δ > 0` there are `C < ∞` and
`s > 0` such that for every `y` there is a random scale `M(y) ≥ 0` with
`ℙ(M(y) ≥ R) ≤ C exp(-R^s / C)`, and on `{y ∈ C∞}` the Green function `g(·, y)` exists and
satisfies, for every `x ∈ C∞` with `x ≠ y` and `|x - y| ≥ M(y)` (at `x = y` the right-hand side
is infinite and the estimate says nothing):
* `d ≥ 3`: `|g(x, y) - ḡ(x - y)| ≤ C |x - y|^{-(1-δ)} |x - y|^{2-d}`;
* `d = 2`: `|g(x, y) - ḡ(x - y) - K(y)| ≤ C |x - y|^{-(1-δ)}`, where
  `K(y) = lim_{x → ∞} (g(x, y) - ḡ(x - y))` exists and `ℙ(|K(y)| ≥ R) ≤ C exp(-R^s / C)`. -/
def GreenFunctionEstimate (d : ℕ) (p : unitInterval) (κ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y : Site d,
    ∃ M K : Config d → ℝ, (∀ ω, 0 ≤ M ω) ∧
      (∀ R : ℝ, 0 ≤ R →
        (percolation d p).real {ω | R ≤ M ω} ≤ C * Real.exp (-(R ^ s) / C)) ∧
      (d = 2 → ∀ R : ℝ, 0 ≤ R →
        (percolation d p).real {ω | R ≤ |K ω|} ≤ C * Real.exp (-(R ^ s) / C)) ∧
      ∀ᵐ ω ∂(percolation d p), y ∈ infiniteCluster ω →
        ∃ g : Site d → ℝ, IsDarioGuGreenFunction ω y g ∧
          (d = 2 → Tendsto (fun x : infiniteCluster ω =>
              g x - homogenizedGreen d p κ (toEuclidean (x : Site d) - toEuclidean y))
            cofinite (𝓝 (K ω))) ∧
          ∀ x ∈ infiniteCluster ω, x ≠ y → M ω ≤ dist (toEuclidean x) (toEuclidean y) →
            |g x - homogenizedGreen d p κ (toEuclidean x - toEuclidean y) -
                (if d = 2 then K ω else 0)| ≤
              C / dist (toEuclidean x) (toEuclidean y) ^ (1 - δ) *
                (if d = 2 then 1
                 else 1 / dist (toEuclidean x) (toEuclidean y) ^ ((d : ℝ) - 2))

end SandpileBall
