import SandpilePercolationBall.Shape.TorsionEstimate
import SandpilePercolationBall.Shape.GrowthEstimateOfTorsion

/-!
# Quadratic growth of the odometer function

A form of Lemma 4.2 and (4.3). Let `u` be the odometer function and `η` the stabilization of the
sandpile with `n` grains at a vertex `o`, and let `w = u + (2 d + 1)⁻¹ η`. For a good configuration,
every `C` and `e > 0`, all large `l`, and every vertex `x` of the box `[-C l, C l]^d` with `w x > 0`
and `|x - o| ≥ e l`, we have `sup_{B_{e l / 2}(x)} w ≥ c (e l)²`. The constant `c > 0` depends
only on `d` and `κ`. The proof combines `IsGoodEnvironment.torsion_estimate` with
`growth_of_torsion_estimate`.
-/

open Filter

namespace SandpileBall

variable {d : ℕ}

/-- **Growth of the odometer function.** There is `c > 0` such that for all `C` and `e > 0` and all
large `l`, every vertex `x` with `|x|_∞ ≤ C l`, `|x - o| ≥ e l` and `w x > 0` has a vertex `y` with
`|y - x| ≤ e l / 2` and `w y ≥ c (e l)²`.
Only the Green function input with the conductivity `θ κ` and the density input with the
density `θ` are used. -/
theorem growth_of_hasGreenInput (hd : 2 ≤ d) {θ κ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdensity : HasDensityInput d θ ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ C e : ℝ, 0 < e → ∀ᶠ l : ℕ in atTop,
      ∀ (o : Site d) (n : ℕ) (u : Site d → ℕ), IsOdometer ω o n u →
      ∀ x : Site d, (∀ i, (|x i| : ℝ) ≤ C * l) → e * l ≤ dist (toEuclidean x) (toEuclidean o) →
      0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x →
      ∃ y, dist (toEuclidean y) (toEuclidean x) ≤ e * l / 2 ∧
        c * (e * l) ^ 2 ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := by
  obtain ⟨C₂, -, htors⟩ := torsion_estimate_of_hasGreenInput hd hκ hθ hgreen hdensity
  exact growth_of_torsion_estimate hd hκ htors

/-- `growth_of_hasGreenInput` for a good environment, with `θ = θ(p)`. -/
theorem IsGoodEnvironment.growth (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ} (hκ : 0 < κ)
    (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ C e : ℝ, 0 < e → ∀ᶠ l : ℕ in atTop,
      ∀ (o : Site d) (n : ℕ) (u : Site d → ℕ), IsOdometer ω o n u →
      ∀ x : Site d, (∀ i, (|x i| : ℝ) ≤ C * l) → e * l ≤ dist (toEuclidean x) (toEuclidean o) →
      0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x →
      ∃ y, dist (toEuclidean y) (toEuclidean x) ≤ e * l / 2 ∧
        c * (e * l) ^ 2 ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y :=
  growth_of_hasGreenInput hd hκ hθ hω.green hω.density

end SandpileBall
