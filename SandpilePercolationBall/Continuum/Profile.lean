import SandpilePercolationBall.Lattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The limiting profile

For a conductivity `a > 0` and a density `ρ > 0` in dimension `d ≥ 2`:

* `unitBallVolume d = ω_d = |B_1|`;
* `fundamentalSolution d a r = Γ(r)`, equal to `-log r / (2π a)` when `d = 2` and to
  `r^{2-d} / (d (d-2) ω_d a)` when `d > 2`;
* `ballRadius d ρ = b = (ω_d ρ)^{-1/d}`;
* `odometerProfile d a ρ X = U(X)`, equal to `Γ(r) - Γ(b) + ρ (r² - b²) / (2 d a)` for
  `0 < r = |X| < b` and to `0` for `r ≥ b`;
* `poleProfile d a ρ X`, the continuous function equal to `U - Γ` away from the origin:
  `-Γ(b) + ρ (r² - b²) / (2 d a)` for `r < b` and `-Γ(r)` for `r ≥ b`.

The value of `odometerProfile` at the origin is never used.
-/

open MeasureTheory

namespace SandpileBall

/-- The volume `ω_d` of the unit Euclidean ball of `ℝ^d`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Space d) 1)).toReal

/-- The radial fundamental solution `Γ` of `-a Δ` in `ℝ^d`, as a function of the radius. -/
noncomputable def fundamentalSolution (d : ℕ) (a r : ℝ) : ℝ :=
  if d = 2 then -Real.log r / (2 * Real.pi * a)
  else r ^ ((2 : ℝ) - d) / (d * (d - 2) * unitBallVolume d * a)

/-- The radius `b = (ω_d ρ)^{-1/d}` of the ball of volume `1/ρ`. -/
noncomputable def ballRadius (d : ℕ) (ρ : ℝ) : ℝ :=
  (unitBallVolume d * ρ) ^ (-(1 : ℝ) / d)

/-- The limiting odometer profile `U`. -/
noncomputable def odometerProfile (d : ℕ) (a ρ : ℝ) (X : Space d) : ℝ :=
  if ‖X‖ < ballRadius d ρ then
    fundamentalSolution d a ‖X‖ - fundamentalSolution d a (ballRadius d ρ) +
      ρ / (2 * d * a) * (‖X‖ ^ 2 - ballRadius d ρ ^ 2)
  else 0

/-- The continuous extension of `U - Γ` to the whole space, including the origin. -/
noncomputable def poleProfile (d : ℕ) (a ρ : ℝ) (X : Space d) : ℝ :=
  if ‖X‖ < ballRadius d ρ then
    -fundamentalSolution d a (ballRadius d ρ) + ρ / (2 * d * a) * (‖X‖ ^ 2 - ballRadius d ρ ^ 2)
  else -fundamentalSolution d a ‖X‖

end SandpileBall
