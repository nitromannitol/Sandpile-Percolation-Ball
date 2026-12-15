import SandpilePercolationBall.LocalDensity.SplittingEvent
import SandpilePercolationBall.LocalDensity.Props

/-!
# The row property from the perimeter event

Let `d ≥ 2`, `l ≥ 1`, `C₁ > 0`, `C₂ ≥ 0` and `C_* ≥ 2`. If `PerimAt` at the root `0` has
probability tending to one as its threshold tends to infinity, and Proposition 3.4 holds (the
field `rep`), then `RowProperty`, the content of Propositions 3.4 and 3.5, holds with
`A = splitA l D₀`, `K = splitK l D₀`, `D₀ = splitFactor d C₁ C₂`, and the events
`E = goodRowEvent l C₁ C₂ C_*`. The events are measurable with probability tending to one
(`measurableSet_goodRowEvent`, `tendsto_measure_goodRowEvent`), and the splitting holds for every
configuration (`split_goodRowEvent`).
-/

namespace SandpileBall

open MeasureTheory Filter Topology

variable {d : ℕ} {l : ℕ}

/-- **The row property from `PerimAt`.** Let `d ≥ 2`, `l ≥ 1`, `C₁ > 0`, `C₂ ≥ 0`, `C_* ≥ 2`.
If `PerimAt` at the root `0`, with threshold `n` and constants `C₁, C₂, C_*`, has probability
tending to one as `n → ∞`, and almost surely a neutral integer charge on `V` has pairing zero with
the second harmonic coordinate exactly when it has a compact potential, then `RowProperty` holds
with `A = splitA l D₀`, `K = splitK l D₀`, `D₀ = splitFactor d C₁ C₂`, and the events
`goodRowEvent l C₁ C₂ C_*`. -/
theorem rowProperty_goodRowEvent (hd : 2 ≤ d) (hl : 0 < l) {p : unitInterval}
    {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar)
    (hperim : Tendsto (fun n => percolation d p {ω | PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 1))
    (hrep : ∀ᵐ ω ∂percolation d p, ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
      ∀ i : Fin d, (i : ℕ) = 1 → ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω →
        ∀ f : S → ℤ, ∑ x, f x = 0 → (∑ x, (f x : ℝ) * Φ x i = 0 ↔ f ∈ compactLattice ω S)) :
    RowProperty d p (splitA l (splitFactor d C₁ C₂)) (splitK l (splitFactor d C₁ C₂))
      (goodRowEvent l C₁ C₂ Cstar) where
  lt := lt_splitK l _
  measurableSet := measurableSet_goodRowEvent l C₁ C₂ Cstar
  tendsto := tendsto_measure_goodRowEvent hd hl p hperim
  rep := hrep
  split := Eventually.of_forall fun ω m Z hZ hE f hf z hz =>
    split_goodRowEvent hd hl hC₁ hC₂ hCstar ω m Z hZ hE f hf z hz

end SandpileBall
