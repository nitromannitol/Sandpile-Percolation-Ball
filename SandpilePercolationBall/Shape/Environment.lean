import SandpilePercolationBall.Green.Asymptotics
import SandpilePercolationBall.Percolation.DensityThreshold
import SandpilePercolationBall.Percolation.Uniqueness
import SandpilePercolationBall.LocalDensity.Statement

/-!
# Good environments

The proof of the main theorem in Section 1 of the source is deterministic once the
configuration satisfies a list of almost sure properties. This file collects them.

* `HasGreenInput d a ω`: a normalized Green function exists, and every normalized Green function
  satisfies the Dario–Gu bound `(dg)` beyond thresholds that are polylogarithmic in polynomial
  boxes.
* `HasDensityInput d θ ω`: for every radius `K ∈ ℕ`, the cluster has density within
  `O(s^{-1/8})` of `θ` at every center `z` and scale `s` above a threshold that is
  polylogarithmic in polynomial boxes.
* `HasLocalDensity d κ lam ω`: the conclusion of the local density theorem for the
  configuration `ω`, with the constant `lam`.
* `IsGoodEnvironment d p κ lam ω`: all of the above, together with the uniqueness of the
  infinite cluster.

`ae_isGoodEnvironment` shows that almost every configuration is good, given the local density
theorem.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The Green function input: a normalized Green function exists, and every normalized Green
function satisfies the bound `(dg)` beyond thresholds `T y ≥ 1` that are at most a fixed power
of `log l` on boxes of radius `l^{C₀}`, for every `C₀` and all large `l`. -/
def HasGreenInput (d : ℕ) (a : ℝ) (ω : Config d) : Prop :=
  ∃ C C₁ : ℝ, 0 < C ∧ 0 < C₁ ∧ ∃ T : Site d → ℝ, (∀ y, 1 ≤ T y) ∧
    (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁) ∧
    (∃ g, IsNormalizedGreenFunction d a ω g) ∧
    ∀ g, IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a C ω g T

/-- The density input: for every radius `K ∈ ℕ` there are thresholds `T z ≥ 1`, at most a fixed
power of `log l` on boxes of radius `l^{C₀}` for every `C₀` and all large `l`, such that the
cluster has density `θ` up to `O(s^{-1/8})` at every center `z` and scale `s ≥ T z`. -/
def HasDensityInput (d : ℕ) (θ : ℝ) (ω : Config d) : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ K : ℕ, ∃ T : Site d → ℝ, (∀ z, 1 ≤ T z) ∧
    (∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ z : Site d,
      (∀ i, (|z i| : ℝ) ≤ (l : ℝ) ^ C₀) → T z ≤ Real.log l ^ C₁) ∧
    ∀ z, ∀ s ≥ T z, HasDensityAt ω θ K (densityConstant d K) z s

/-- The conclusion of the local density theorem for one configuration `ω` and constant `lam`:
scaled limits of integer potentials whose Laplacians are stable and burnable on the cluster
solve `-κ ΔW = lam`. -/
def HasLocalDensity (d : ℕ) (κ lam : ℝ) (ω : Config d) : Prop :=
  ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
  ∀ (O : Set (Space d)), IsOpen O →
  ∀ (v : ℕ → Site d → ℤ) (W : Space d → ℝ), ContinuousOn W O →
    (∀ (c : Space d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ O →
      ∀ᶠ k in atTop,
        IsStableOn ω (laplacian ω (v k))
            {x | x ∈ infiniteCluster ω ∧
              (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r} ∧
          IsBurnable ω (laplacian ω (v k))
            {x | x ∈ infiniteCluster ω ∧
              (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r}) →
    (∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) →
    IsWeakPoissonSolution κ lam W O

/-- A configuration is good when the infinite cluster is unique (any two of its sites are
joined by an open path) and the Green function, density and local density inputs hold. -/
structure IsGoodEnvironment (d : ℕ) (p : unitInterval) (κ lam : ℝ) (ω : Config d) : Prop where
  reachable : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, (openGraph ω).Reachable x y
  green : HasGreenInput d (homogenizedConductivity d p κ) ω
  density : HasDensityInput d (percolationProbability d p) ω
  localDensity : HasLocalDensity d κ lam ω

/-- Almost every configuration is good, given the good-cube and Green function estimates of Dario
and Gu, the density tail and the local density theorem for the constant `lam`. -/
theorem ae_isGoodEnvironment (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hgood : GoodCubeEstimate d p) (hdensity : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ)
    (hlocal : ∀ᵐ ω ∂(percolation d p), HasLocalDensity d κ lam ω) :
    ∀ᵐ ω ∂(percolation d p), IsGoodEnvironment d p κ lam ω := by
  obtain ⟨C, C₁, hC, hC₁, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  obtain ⟨C₂, hC₂, hD⟩ := ae_forall_hasDensityAt_of_threshold (by omega) hdensity
  filter_upwards [ae_reachable_of_mem_infiniteCluster hgood, hG, hD, hlocal] with
    ω hreach hGω hDω hLω
  exact ⟨hreach, ⟨C, C₁, hC, hC₁, hGω⟩, ⟨C₂, hC₂, hDω⟩, hLω⟩

end SandpileBall
