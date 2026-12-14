import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The error of the child comparison

The child comparison bounds the normalized anchored value of a child by
`d_C + 2 (ζ + δ) + ε_{l,k}`, where, with the child radius `m`, the parent radius `l`, the constant
`c = ζ + δ`, a bound `D` for `|d_C|`, the displacement `A` of the rounded centres, the
interpolation error `e₁`, the lift error `e₄` and the anchor distance `ρ`,
```
  ε_{l,k} = 2 c ((1 + 1/m)² - 1) + (2 l² e₁ + 2 e₄ + D ((ρ + A)² + (1 + A)(2m + 1 + A)) + 1) / m².
```

## Main definitions

* `childError c D A e₁ e₄ ρ l m`: the error `ε_{l,k}` above.
-/

namespace SandpileBall

/-- The error `ε_{l,k}` of the child comparison: with `c = ζ + δ`, `D ≥ |d_C|`, the displacement
`A` of the rounded centres, the interpolation error `e₁`, the lift error `e₄` and the anchor
distance `ρ`, it is
`2 c ((1 + 1/m)² - 1) + (2 l² e₁ + 2 e₄ + D ((ρ + A)² + (1 + A)(2m + 1 + A)) + 1) / m²`. -/
noncomputable def childError (c D A e₁ e₄ ρ : ℝ) (l m : ℕ) : ℝ :=
  2 * c * ((1 + 1 / (m : ℝ)) ^ 2 - 1) +
    (2 * (l : ℝ) ^ 2 * e₁ + 2 * e₄ + D * ((ρ + A) ^ 2 + (1 + A) * (2 * m + 1 + A)) + 1) /
      (m : ℝ) ^ 2

end SandpileBall
