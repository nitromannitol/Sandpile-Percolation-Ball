import SandpilePercolationBall.Percolation.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Density of the infinite cluster at a given center and scale

Section 2 of the proof uses the following input (ii): for bounded Lipschitz test functions
supported in a fixed scaled ball, the counting measure of the infinite cluster at scale `s`
around a center `z`, rescaled by `s^{-d}`, differs from `θ` times Lebesgue measure by
`O(s^{-1/8})`, also after restriction to balls. It holds above a random threshold at the center
whose tail is stretched exponential.

`HasDensityAt ω θ K C z s` is this property at the center `z` and scale `s`: for every
test function `φ` that is `L`-Lipschitz, bounded by `B` and vanishes outside the ball of radius
`K`, and every open ball `ball c ρ` inside the ball of radius `K`, the rescaled sum of `φ` over the
sites of the infinite cluster whose rescaled position lies in `ball c ρ` is within
`C (L + B) s^{-1/8}` of `θ ∫_{ball c ρ} φ`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- The density of the infinite cluster at the center `z` and scale `s` is within
`C (L + B) s^{-1/8}` of `θ` for `L`-Lipschitz tests bounded by `B`, supported in the ball of
radius `K` and restricted to any open ball inside it (rescaled coordinates `(x - z) / s`). -/
def HasDensityAt (ω : Config d) (θ K C : ℝ) (z : Site d) (s : ℝ) : Prop :=
  ∀ (φ : Space d → ℝ) (L : NNReal) (B : ℝ) (c : Space d) (ρ : ℝ),
    LipschitzWith L φ → (∀ X, |φ X| ≤ B) → (∀ X, K < ‖X‖ → φ X = 0) → ‖c‖ + ρ ≤ K →
      |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧
          s⁻¹ • (toEuclidean x - toEuclidean z) ∈ Metric.ball c ρ},
            φ (s⁻¹ • (toEuclidean x - toEuclidean z))
        - θ * ∫ X in Metric.ball c ρ, φ X| ≤ C * ((L : ℝ) + B) * s ^ (-(1 / 8 : ℝ))

end SandpileBall
