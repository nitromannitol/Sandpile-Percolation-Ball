import SandpilePercolationBall.Main.Statement
import SandpilePercolationBall.Sandpile.Burning
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Theorem 3.3: the statement

Theorem 3.3 is a local statement about integer potentials. Let `v_R` be integer valued on the
infinite cluster with `-Δ v_R` a stable sandpile with no forbidden subconfiguration on every
relatively compact ball at scale `R`. If `v_R / R²` converges locally uniformly in the coordinates
`x / R` to a continuous `W`, then `-κ ΔW = lam`, for a single deterministic `lam > 0` that does
not depend on `v_R`, on `W`, or on the open set.

This file contains the definitions entering that statement. `IsStableOn ω s D` says that
`0 ≤ s < degree` on `D`, and `IsWeakPoissonSolution κ lam W O` says that `-κ ΔW = lam` in the
sense of distributions on `O`. The absence of a forbidden subconfiguration is `IsBurnable`
(`Sandpile/Burning.lean`): every nonempty finite `E ⊆ D` contains a site `x` with `s x` at least
the number of open neighbors of `x` in `E`.
-/

open MeasureTheory Filter Topology Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- A height function is stable on `D` when `0 ≤ s x < degree ω x` for every `x ∈ D`. -/
def IsStableOn (ω : Config d) (s : Site d → ℤ) (D : Set (Site d)) : Prop :=
  ∀ x ∈ D, 0 ≤ s x ∧ s x < degree ω x

/-- `W` solves `-κ ΔW = lam` on the open set `O` in the sense of distributions:
`∫ W · κ Δφ = -lam ∫ φ` for every smooth `φ` with compact support in `O`. -/
def IsWeakPoissonSolution (κ lam : ℝ) (W : Space d → ℝ) (O : Set (Space d)) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ X, W X * (κ * Δ φ X) = -lam * ∫ X, φ X

end SandpileBall
