import SandpilePercolationBall.LocalDensity.CellChoice

/-!
# The harmonic part of the polynomial of a cell

The polynomial `cellPoly` attached to a cell with center `X₀` decomposes, with
`d_C = -ΔF(X₀) / (2d)` (`cellCoeff`), as `p(X) = c + H(X) - d_C |X - X₀|²`, where
`H(X) = (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩ + d_C |X - X₀|²` (`cellHarmonic`) vanishes at `X₀`
and is a harmonic polynomial of degree at most two. This is the decomposition of (7.5).
-/

open Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The coefficient `d_C = -ΔF(X₀) / (2d)` of the cell with center `X₀` for the net member `F`. -/
noncomputable def cellCoeff (F : Space d → ℝ) (X₀ : Space d) : ℝ :=
  -Δ F X₀ / (2 * d)

/-- The harmonic part `H(X) = (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩ + d_C |X - X₀|²` of the
polynomial of the cell with center `X₀`, label `λ` and label scale `τ`. -/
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
