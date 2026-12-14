import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The error of the comparison on a small ball

The comparison bounds the normalized value near the center of a small ball to within
`2 (ζ + δ) + ε_{l,k}` of `d_C`. Here `childError c D A e₁ e₄ ρ l m` is `ε_{l,k}`, with small radius
`m`, large radius `l`, `c = ζ + δ`, a bound `D` for `|d_C|`, the displacement `A` of the rounded
centers, the interpolation error `e₁`, the error `e₄` of the harmonic function and the distance
bound `ρ` from the center to the cluster.
-/

namespace SandpileBall

/-- The error `ε_{l,k}` of the comparison on a small ball:
`2 c ((1 + 1/m)² - 1) + (2 l² e₁ + 2 e₄ + D ((ρ + A)² + (1 + A)(2m + 1 + A)) + 1) / m²`. -/
noncomputable def childError (c D A e₁ e₄ ρ : ℝ) (l m : ℕ) : ℝ :=
  2 * c * ((1 + 1 / (m : ℝ)) ^ 2 - 1) +
    (2 * (l : ℝ) ^ 2 * e₁ + 2 * e₄ + D * ((ρ + A) ^ 2 + (1 + A) * (2 * m + 1 + A)) + 1) /
      (m : ℝ) ^ 2

end SandpileBall
