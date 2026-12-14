import SandpilePercolationBall.LocalDensity.CellChoice

/-!
# The harmonic part of the polynomial of a cell

The polynomial attached to a cell with centre `X₀` is
`p(X) = c + (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩` (`cellPoly`). With the coefficient
`d_C = -ΔF(X₀) / (2d)` (`cellCoeff`) it decomposes as
```
  p(X) = c + H(X) - d_C |X - X₀|²,
  H(X) = (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩ + d_C |X - X₀|²     (`cellHarmonic`),
```
where `H` vanishes at `X₀` and is a harmonic polynomial of degree at most two: the Laplacian of
the Taylor polynomial is `ΔF(X₀)`, and that of `d_C |X - X₀|²` is `2 d d_C = -ΔF(X₀)`.

## Main definitions

* `cellCoeff F X₀ = -ΔF(X₀) / (2d)`: the coefficient of a cell, which designates it.
* `cellHarmonic F X₀ τ λ`: the harmonic part of the polynomial of a cell.

## Main statements

* `cellPoly_eq`: the decomposition `p = c + H - d_C |· - X₀|²`.
-/

open Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The coefficient `d_C = -ΔF(X₀) / (2d)` of the cell with centre `X₀` for the net member `F`. -/
noncomputable def cellCoeff (F : Space d → ℝ) (X₀ : Space d) : ℝ :=
  -Δ F X₀ / (2 * d)

/-- The harmonic part `H(X) = (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩ + d_C |X - X₀|²` of the
polynomial of the cell with centre `X₀`, label `λ` and label scale `τ`. -/
noncomputable def cellHarmonic (F : Space d → ℝ) (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ)
    (X : Space d) : ℝ :=
  (taylorPoly F X₀ 2 X - F X₀) + τ * ∑ l, (lab l : ℝ) * (X l - X₀ l) +
    cellCoeff F X₀ * ‖X - X₀‖ ^ 2

/-- **Decomposition of the polynomial of a cell**: `p(X) = c + H(X) - d_C |X - X₀|²`. -/
theorem cellPoly_eq (F : Space d → ℝ) (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ) (c : ℝ)
    (X : Space d) :
    cellPoly F X₀ τ lab c X = c + cellHarmonic F X₀ τ lab X - cellCoeff F X₀ * ‖X - X₀‖ ^ 2 := by
  rw [cellPoly, cellHarmonic]
  ring

end SandpileBall
