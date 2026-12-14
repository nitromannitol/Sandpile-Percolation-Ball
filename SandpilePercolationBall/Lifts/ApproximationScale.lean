import SandpilePercolationBall.Percolation.DensityAt

/-!
# Good centers and scales for the harmonic approximation

Section 2.1 of the proof ("Harmonic polynomials from the Green estimate") fixes a center `z` and
works at scales `s` at which two local inputs hold in the ball `B_{10 s}(z)`:

* the density estimate (ii) at scale `s`, for Lipschitz tests supported in the scaled ball of
  radius `10` (`HasDensityAt ω θ 10 C₀ z s`);
* the Green function estimate `(dg)` for all pairs of sites of the infinite cluster in
  `B_{10 s}(z)` at distance at least `s / 10`. With `(dg)` stated beyond the thresholds `T`
  (`HasGreenAsymptotics`), this holds as soon as `T(y) ≤ s / 10` at every site `y` of the infinite
  cluster in `B_{10 s}(z)` (`GreenScaleAt`).

The passage from discrete harmonic functions to continuum ones only uses the second input; the
lift of harmonic polynomials uses both.

## Main definitions

* `GreenScaleAt ω T z s`: the Green thresholds are at most `s / 10` in `B_{10 s}(z)`.
* `IsGoodScale ω θ C₀ T z s`: the density estimate at scale `s` together with `GreenScaleAt`.
-/

namespace SandpileBall

variable {d : ℕ}

/-- The Green thresholds `T` are at most `s / 10` at the sites of the infinite cluster within
distance `10 s` of the center `z`. Then `(dg)` applies to all pairs of sites of the infinite
cluster in `B_{10 s}(z)` at distance at least `s / 10`. -/
def GreenScaleAt (ω : Config d) (T : Site d → ℝ) (z : Site d) (s : ℝ) : Prop :=
  ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) ≤ 10 * s → T y ≤ s / 10

/-- The scale `s` is good at the center `z`: the density estimate holds at scale `s` for tests
supported in the scaled ball of radius `10`, with density `θ` and constant `C₀`, and the Green
thresholds are at most `s / 10` in `B_{10 s}(z)`. -/
def IsGoodScale (ω : Config d) (θ C₀ : ℝ) (T : Site d → ℝ) (z : Site d) (s : ℝ) : Prop :=
  HasDensityAt ω θ 10 C₀ z s ∧ GreenScaleAt ω T z s

end SandpileBall
