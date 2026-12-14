import SandpilePercolationBall.Shape.TorsionEstimate
import SandpilePercolationBall.Shape.GrowthEstimateOfTorsion

/-!
# Quadratic growth of the odometer in a good environment

Display (growth) of Section 1: let `u` be the odometer of the sandpile started from `n` grains
at a site `o`, with final heights `s`, and `w = u + (2 d + 1)⁻¹ s`. In a good environment, for
every `C` and `e > 0` and all large `l`, uniformly over the sites `x` of the box `[-C l, C l]^d`
at distance at least `e l` from `o` with `w x > 0`,
`sup_{B_{e l / 2}(x)} w ≥ c (e l)²`.

The constant `c > 0` depends only on `d` and `κ`, not on `C`, `e`, the odometer or the source.
The proof combines the torsion estimate `IsGoodEnvironment.torsion_estimate` with the iterated
doubling argument `growth_of_torsion_estimate`.

## Main statement

* `IsGoodEnvironment.growth`.
-/

open Filter

namespace SandpileBall

variable {d : ℕ}

/-- **Growth of the odometer.** Let `d ≥ 2`, `κ > 0`, `θ(p) > 0`, and let `ω` be a good
environment. There is `c > 0` such that for all `C` and `e > 0`, for all large `l`, for every
odometer `u` of a sandpile started at `o` with final heights `s`, and every site `x` with
`|x|_∞ ≤ C l`, `|x - o| ≥ e l` and `w x > 0`, where `w = u + (2 d + 1)⁻¹ s`, there is a site `y`
with `|y - x| ≤ e l / 2` and `w y ≥ c (e l)²`. -/
theorem IsGoodEnvironment.growth (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ} (hκ : 0 < κ)
    (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ C e : ℝ, 0 < e → ∀ᶠ l : ℕ in atTop,
      ∀ (o : Site d) (n : ℕ) (u : Site d → ℕ), IsOdometer ω o n u →
      ∀ x : Site d, (∀ i, (|x i| : ℝ) ≤ C * l) → e * l ≤ dist (toEuclidean x) (toEuclidean o) →
      0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x →
      ∃ y, dist (toEuclidean y) (toEuclidean x) ≤ e * l / 2 ∧
        c * (e * l) ^ 2 ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := by
  obtain ⟨C₂, -, htors⟩ := hω.torsion_estimate hd hκ hθ
  exact growth_of_torsion_estimate hd hκ htors

end SandpileBall
