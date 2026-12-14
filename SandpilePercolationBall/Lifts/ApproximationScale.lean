import SandpilePercolationBall.Percolation.DensityAt

/-!
# Good centers and scales for the harmonic approximation

Harmonic polynomials are approximated by harmonic functions on the infinite cluster at centers `z`
and scales `s` where two properties hold in `B_{10 s}(z)`: the density estimate of Lemma 2.1(c) at
scale `s`, for Lipschitz tests supported in the scaled ball of radius `10` (`HasDensityAt`), and
the bound `T(y) ≤ s / 10` on the minimal scales `T` of the Green function estimate (2.4)
(`GreenScaleAt`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- The minimal scales `T` of (2.4) are at most `s / 10` at the vertices of the infinite cluster
within distance `10 s` of `z`. Then (2.4) applies to all pairs of these vertices at distance at
least `s / 10`. -/
def GreenScaleAt (ω : Config d) (T : Site d → ℝ) (z : Site d) (s : ℝ) : Prop :=
  ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) ≤ 10 * s → T y ≤ s / 10

/-- The scale `s` is good at the center `z`: the density estimate holds at scale `s` for tests
supported in the scaled ball of radius `10`, with density `θ` and constant `C₀`, and the minimal
scales `T` are at most `s / 10` in `B_{10 s}(z)`. -/
def IsGoodScale (ω : Config d) (θ C₀ : ℝ) (T : Site d → ℝ) (z : Site d) (s : ℝ) : Prop :=
  HasDensityAt ω θ 10 C₀ z s ∧ GreenScaleAt ω T z s

end SandpileBall
