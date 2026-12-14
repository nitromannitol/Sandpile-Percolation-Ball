import SandpilePercolationBall.LocalDensity.ListMaj
import SandpilePercolationBall.LocalDensity.TangentEventually
import SandpilePercolationBall.Percolation.CancelSupplyData

/-!
# Proposition `test` from the remaining inputs

Section 7 of the source. With the regularity events `cancelReg` of Sections 5 and 7 (direction
`e₁`), built from the published estimates, the tangent estimate proved from the published
estimates, and the majorants of the list events, Proposition `test` follows from (cancel) for
these regularity events, the failure bounds of (protect), Proposition `row`, and the null
measurability of the list events.

## Main statements

* `prop_test_of_all`: Proposition `test` from the remaining inputs.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- **Proposition `test` from the remaining inputs.** Let `d ≥ 2`, `0 < p < 1`, `κ > 0` with the
good-cube and Green function estimates and the density tail, and `A ≥ 1`. Assume (cancel) for the
regularity events `cancelReg` in the direction `e₁`, for all their parameters, the failure bounds
of (protect) for the second coordinate, Proposition `row` with `A, K, E`, and the null
measurability of the list events of these regularity events. Then Proposition `test` holds for
`A`. -/
theorem prop_test_of_all (hd : 2 ≤ d) {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {κ : ℝ} (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hA : 1 ≤ A)
    (hcancel : ∀ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K' : ℕ),
      CancelFiniteInput d p (homogenizedConductivity d p κ)
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B)
    (hprotect : ProtectFailureInput d p A K E ⟨1, by omega⟩) (hrow : RowProperty d p A K E)
    (hmeas : ∀ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K' : ℕ),
      ListGoodNullMeasurable p (listEnvOf hd p κ
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B A K E)) :
    PropTest d p κ A := by
  obtain ⟨sd, B, Cg, M, K₀, hreg⟩ := exists_regularityInput_cancelReg_of_supply hd hp₁
    (percolationProbability_pos (by omega) hgood) hκ hgood hdens hgreen ⟨0, by omega⟩
  have hreg₀ := hreg K₀ le_rfl
  exact prop_test_of_listInputs hd hp₀ hp₁ hκ hgood hdens hgreen (hcancel sd B Cg M K₀)
    hprotect hreg₀ hrow (tangentEventually hd hκ hgood hdens hgreen)
    (listMajorantsProperty hd hκ hgood hA hrow hreg₀) (hmeas sd B Cg M K₀)

end SandpileBall
