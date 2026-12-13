import SandpilePercolationBall.Main.Statement
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The local density theorem: statement

The heart of the proof is a local statement about integer potentials. Let `v_R` be integer
valued on the infinite cluster with `L v_R` stable and burnable on every relatively compact
ball at scale `R`. If `v_R / R²` converges locally uniformly in the coordinates `x / R` to a
continuous `W`, then `-κ ΔW = lam`, for a single deterministic `lam > 0` that does not depend on
`v_R`, on `W`, or on the open set.

This file contains the definitions entering that statement.

* `openDegreeIn ω E x`: the number of open bonds joining `x` to `E`.
* `IsStableOn ω s D`: `0 ≤ s < degree` on `D`.
* `IsBurnableOn ω s D`: every nonempty finite `E ⊆ D` contains `x` with `s x ≥ openDegreeIn ω E x`.
* `IsWeakPoissonSolution κ lam W O`: `-κ ΔW = lam` in the sense of distributions on `O`.
-/

open MeasureTheory Filter Topology Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The number of open bonds joining `x` to a site of `E`. -/
noncomputable def openDegreeIn (ω : Config d) (E : Set (Site d)) (x : Site d) : ℕ := by
  classical
  exact ∑ i : Fin d,
    ((if ω (x, i) = true ∧ x + unitVec i ∈ E then 1 else 0) +
      (if ω (x - unitVec i, i) = true ∧ x - unitVec i ∈ E then 1 else 0))

/-- A height function is stable on `D` when `0 ≤ s x < degree ω x` for every `x ∈ D`. -/
def IsStableOn (ω : Config d) (s : Site d → ℤ) (D : Set (Site d)) : Prop :=
  ∀ x ∈ D, 0 ≤ s x ∧ s x < degree ω x

/-- A height function is burnable on `D` when every nonempty finite subset `E ⊆ D` contains a
site `x` carrying at least as many grains as it has open bonds into `E`. -/
def IsBurnableOn (ω : Config d) (s : Site d → ℤ) (D : Set (Site d)) : Prop :=
  ∀ E : Finset (Site d), (E : Set (Site d)) ⊆ D → E.Nonempty →
    ∃ x ∈ E, (openDegreeIn ω E x : ℤ) ≤ s x

/-- `W` solves `-κ ΔW = lam` on the open set `O` in the sense of distributions:
`∫ W · κ Δφ = -lam ∫ φ` for every smooth `φ` with compact support in `O`. -/
def IsWeakPoissonSolution (κ lam : ℝ) (W : Space d → ℝ) (O : Set (Space d)) : Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ X, W X * (κ * Δ φ X) = -lam * ∫ X, φ X

end SandpileBall
