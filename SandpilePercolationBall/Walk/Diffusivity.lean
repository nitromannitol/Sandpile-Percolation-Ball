import SandpilePercolationBall.Percolation.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The random walk on the open clusters and its diffusivity

The walk with rate one along each open bond has generator `-laplacian ω`. Its transition
operator at time `t` acting on bounded functions is
`exp (-t L) f = ∑ₖ e^{-2dt} (2dt)^k / k! · Pᵏ f`, where `P = I - L / (2d)` is the lazy one-step
operator; this is the usual uniformization with clock rate `2d ≥ degree`.

The homogenized generator of this walk is `κ Δ` when the walk started at the origin of the
infinite cluster satisfies the central limit theorem with covariance `2 κ t I`. We record this
through characteristic functions: for almost every configuration with `0` in the infinite
cluster and every `ξ ∈ ℝ^d`,
`E₀[exp(i ⟪ξ, X_t⟫ / √t)] → exp(-κ |ξ|²)` as `t → ∞`.
This is implied by the quenched invariance principle `ε X_{t/ε²} → √(2κ) B_t`
(Dario and Gu, arXiv:1909.10439v4, equation (1.4), with `σ̄² = 2κ`), and it determines `κ`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- One step of the lazy walk, `P f = f - L f / (2d)`. -/
noncomputable def lazyStep (ω : Config d) (f : Site d → ℂ) : Site d → ℂ :=
  fun x => f x - (1 / (2 * d : ℂ)) * laplacian ω f x

/-- The heat semigroup `exp (-t L) f` of the walk with unit rate along each open bond. -/
noncomputable def heatSemigroup (ω : Config d) (t : ℝ) (f : Site d → ℂ) (x : Site d) : ℂ :=
  ∑' k : ℕ, ((Real.exp (-(2 * d * t)) * (2 * d * t) ^ k / k.factorial : ℝ) : ℂ) *
    (lazyStep ω)^[k] f x

/-- The plane wave `x ↦ exp(i ⟪ξ, x⟫ / √t)` on the lattice. -/
noncomputable def scaledPlaneWave (ξ : Space d) (t : ℝ) (x : Site d) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ ξ (toEuclidean x) / Real.sqrt t : ℝ) : ℂ))

/-- `κ Δ` is the homogenized generator of the walk with rate one along each open bond:
`κ > 0`, and for almost every configuration with the origin in the infinite cluster the walk
from the origin satisfies `E₀[exp(i ⟪ξ, X_t⟫ / √t)] → exp(-κ |ξ|²)` for every `ξ`. -/
def IsHomogenizedDiffusivity (d : ℕ) (p : unitInterval) (κ : ℝ) : Prop :=
  0 < κ ∧
    ∀ᵐ ω ∂(percolation d p), (0 : Site d) ∈ infiniteCluster ω →
      ∀ ξ : Space d,
        Tendsto (fun t : ℝ => heatSemigroup ω t (scaledPlaneWave ξ t) 0) atTop
          (𝓝 (Complex.exp (-(κ * ‖ξ‖ ^ 2 : ℝ))))

end SandpileBall
