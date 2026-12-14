import SandpilePercolationBall.Percolation.PerimConcreteMain
import SandpilePercolationBall.LocalDensity.ListMajFinal
import SandpilePercolationBall.LocalDensity.AssemblyMedian
import SandpilePercolationBall.LocalDensity.ProtectStep

/-!
# Assembly of the local density theorem

Proposition `row` holds with a positive constant `A` (`exists_rowProperty_one_le`). Given the
estimate (cancel) in its finite form, the failure bounds of (protect) and the null measurability
of the list events of Section 7, Proposition `test` follows (`prop_test_of_all`), and with it the
conclusion of the local density theorem (`local_density_of_row_test`).

## Main statements

* `exists_rowProperty_one_le`: Proposition `row` with `1 ≤ A`.
* `local_density_of_cancel_protect`: the conclusion of the local density theorem from the finite
  form of (cancel), the failure bounds of (protect) and the null measurability of list events.
* `local_density_of_cancel`: the same with the failure bounds of (protect) proved.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- **Proposition `row` with a positive constant.** For `d ≥ 2`, `p < 1`, `κ > 0`, the good-cube
and Green function estimates and the density tail, Proposition `row` holds for some `A ≥ 1`, `K`
and events `E`. -/
theorem exists_rowProperty_one_le (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (A K : ℕ) (E : ℕ → Set (Config d)), 1 ≤ A ∧ RowProperty d p A K E := by
  obtain ⟨l, hl, C, hC⟩ := PerimConcrete.perim_tendsto hd hp₁ hκ hgood hdens hgreen
  refine ⟨_, _, _, ?_, rowProperty_goodRowEvent_of_massMoment hd hl (C₁ := max C 1)
    (C₂ := max C 1) (Cstar := 2) (by positivity) (by positivity) le_rfl
    (hC _ _ (le_max_left _ _) (le_max_left _ _) 2 (by norm_num))
    (massMomentInput hd hp₁ hκ hgood hdens hgreen)⟩
  unfold splitA
  omega

/-- **The local density theorem from (cancel), (protect) and measurability.** Let `d ≥ 2`,
`p < 1`, `κ` the homogenized diffusivity, and assume the good-cube and Green function estimates
and the density tail. Suppose that (cancel) holds in its finite form for the regularity events of
the cancellation estimate, that the failure bounds of (protect) hold whenever Proposition `row`
does, and that the list events of Section 7 are null measurable. Then the conclusion of the local
density theorem holds. -/
theorem local_density_of_cancel_protect (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1)
    {κ : ℝ} (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    (hcancel : ∀ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K' : ℕ),
      CancelFiniteInput d p (homogenizedConductivity d p κ)
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B)
    (hprotect : ∀ (A K : ℕ) (E : ℕ → Set (Config d)), RowProperty d p A K E →
      ProtectFailureInput d p A K E ⟨1, by omega⟩)
    (hmeas : ∀ (A K : ℕ) (E : ℕ → Set (Config d)) (sd : SupplyData d) (B : ℕ) (Cg : ℝ)
      (M : Site d → Config d → ℝ) (K' : ℕ), ListGoodNullMeasurable p (listEnvOf hd p κ
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B A K E)) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
        ∀ (O : Set (Space d)), IsOpen O →
        ∀ (v : ℕ → Site d → ℤ) (W : Space d → ℝ), ContinuousOn W O →
          (∀ (c : Space d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ O →
            ∀ᶠ k in atTop,
              IsStableOn ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r} ∧
                IsBurnable ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r}) →
          (∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
              |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) →
          IsWeakPoissonSolution κ lam W O := by
  have hκ0 : 0 < κ := hκ.1
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  have hp₀ : 0 < (p : ℝ) := pos_of_percolationProbability_pos hθ
  obtain ⟨A, K, E, hA, hrow⟩ := exists_rowProperty_one_le hd hp₁ hκ0 hgood hdens hgreen
  have htest : PropTest d p κ A :=
    prop_test_of_all hd hp₀ hp₁ hκ0 hgood hdens hgreen hA hcancel (hprotect A K E hrow) hrow
      (hmeas A K E)
  exact local_density_of_row_test hd hκ hgood hdens hgreen hrow htest

/-- **The local density theorem from (cancel) and measurability.** As
`local_density_of_cancel_protect`, with the failure bounds of (protect) proved
(`protectFailureInput_of_all`). -/
theorem local_density_of_cancel (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1)
    {κ : ℝ} (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ)
    (hcancel : ∀ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K' : ℕ),
      CancelFiniteInput d p (homogenizedConductivity d p κ)
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B)
    (hmeas : ∀ (A K : ℕ) (E : ℕ → Set (Config d)) (sd : SupplyData d) (B : ℕ) (Cg : ℝ)
      (M : Site d → Config d → ℝ) (K' : ℕ), ListGoodNullMeasurable p (listEnvOf hd p κ
        (cancelReg p (homogenizedConductivity d p κ) Cg M K' sd ⟨0, by omega⟩ B) B A K E)) :
    ∃ lam : ℝ, 0 < lam ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (N : ℕ → ℕ), Tendsto N atTop atTop →
        ∀ (O : Set (Space d)), IsOpen O →
        ∀ (v : ℕ → Site d → ℤ) (W : Space d → ℝ), ContinuousOn W O →
          (∀ (c : Space d) (r : ℝ), 0 < r → Metric.closedBall c r ⊆ O →
            ∀ᶠ k in atTop,
              IsStableOn ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r} ∧
                IsBurnable ω (laplacian ω (v k))
                  {x | x ∈ infiniteCluster ω ∧
                    (scale d (N k))⁻¹ • toEuclidean x ∈ Metric.ball c r}) →
          (∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
              |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) →
          IsWeakPoissonSolution κ lam W O :=
  local_density_of_cancel_protect hd hp₁ hκ hgood hdens hgreen hcancel
    (fun _ _ _ hrow => protectFailureInput_of_all hd hp₁ hκ.1 hgood hdens hgreen hrow rfl) hmeas

end SandpileBall
