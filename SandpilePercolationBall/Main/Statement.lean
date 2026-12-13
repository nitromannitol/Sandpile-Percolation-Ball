import SandpilePercolationBall.Sandpile.Basic
import SandpilePercolationBall.Continuum.Profile
import SandpilePercolationBall.Percolation.DarioGu
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Notation for the main theorem

* `scale d n = R = n^{1/d}`;
* `scaledPosition d o n x = X_x = (x - o) / R`;
* `IsNormalizedGreenFunction d a ω g`: `g` is the Green function of the infinite cluster
  normalized at infinity by `Γ`: for every pole `y` in the infinite cluster, `L g(·, y) = δ_y` on
  the infinite cluster and `g(x, y) - Γ(|x - y|) → 0` as `x → ∞` in the infinite cluster;
* `shiftedGreen d a R g x y = g_R(x, y) = g(x, y) + 1_{d=2} (log R) / (2π a)`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The homogenized conductivity `a = θ κ` per unit ambient volume, where `θ = θ(p)` is the
density of the infinite cluster and `κ Δ` is the homogenized generator of the walk. -/
noncomputable def homogenizedConductivity (d : ℕ) (p : unitInterval) (κ : ℝ) : ℝ :=
  percolationProbability d p * κ

/-- The length scale `R = n^{1/d}` of the sandpile with `n` grains. -/
noncomputable def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)

/-- The scaled position `X_x = (x - o) / R` of a site, `R = n^{1/d}`. -/
noncomputable def scaledPosition (d : ℕ) (o : Site d) (n : ℕ) (x : Site d) : Space d :=
  (scale d n)⁻¹ • (toEuclidean x - toEuclidean o)

/-- `g` is the Green function of the infinite cluster normalized at infinity by `Γ`. -/
def IsNormalizedGreenFunction (d : ℕ) (a : ℝ) (ω : Config d) (g : Site d → Site d → ℝ) :
    Prop :=
  ∀ y ∈ infiniteCluster ω,
    (∀ x ∈ infiniteCluster ω, laplacian ω (fun z => g z y) x = if x = y then 1 else 0) ∧
      Tendsto (fun x : infiniteCluster ω =>
          g x y - fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean y)))
        cofinite (𝓝 0)

/-- The Green function at scale `R`: `g_R = g + 1_{d=2} (log R) / (2π a)`. -/
noncomputable def shiftedGreen (d : ℕ) (a R : ℝ) (g : Site d → Site d → ℝ) (x y : Site d) : ℝ :=
  g x y + if d = 2 then Real.log R / (2 * Real.pi * a) else 0

end SandpileBall
