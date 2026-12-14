import SandpilePercolationBall.LocalDensity.ListCatchParts
import SandpilePercolationBall.Percolation.BondSupplySupport
import SandpilePercolationBall.Percolation.FiniteEnergy
import SandpilePercolationBall.Percolation.RevealOverwrite

/-!
# Harmonic coordinates after finitely many changes

Almost surely, on every configuration obtained by overwriting finitely many bonds, harmonic
coordinates exist and are unique up to constants (`liftsUniqueOnOverwrite`). This follows from the
almost sure statement for the configuration itself and finite energy.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- Overwriting the bonds of `S` is the modification of `ω` on `S` by the extension by `false`
of the prescribed values. -/
lemma overwrite_eq_piecewise (ω : Config d) (S : Finset (Bond d)) (x : S → Bool) :
    overwrite ω S x =
      open Classical in
      S.piecewise (fun b => if h : b ∈ S then x ⟨b, h⟩ else false) ω := by
  funext b
  by_cases hb : b ∈ S <;> simp [Finset.piecewise, hb]

/-- **Harmonic coordinates after finitely many changes.** Let `d ≥ 2`, `0 < p < 1`, `κ > 0`, and
assume the good cube and Green function estimates and the density tail. Almost surely, on every
configuration obtained from `ω` by overwriting finitely many bonds, harmonic coordinates exist and
are unique up to constants. -/
theorem liftsUniqueOnOverwrite (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) :
    LiftsUniqueOnOverwrite d p := by
  classical
  have h := ae_forall_piecewise_mem hp₀ hp₁
    (G := {ω | CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ})
    (ae_coordinateLiftsUnique hd hκ hgood hdens hgreen)
  filter_upwards [h] with ω hω S x
  rw [overwrite_eq_piecewise]
  exact hω S _

end SandpileBall
