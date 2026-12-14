import SandpilePercolationBall.Percolation.CancelRegular
import SandpilePercolationBall.Percolation.BondSupplyCompact

/-!
# Supply data of the cancellation estimate

The estimate `(cancel)` uses a fixed finite family of open balls `U_a` of lift increments
(`SupplyData`): every pair of unit directions has fixed signs on some `U_a`, and the pair form of
two increments in one `U_a` is bounded below near a chosen normal. By the supply of bonds with
bypasses (Section 5, step F4(b), `exists_supply_neighbourhoods`), such a family exists with every
`U_a` charged by the supply event of positive probability. Combined with the regularity events
of the cancellation estimate, this gives regularity events with the failure bound of Section 7.

## Main statements

* `exists_supplyData`: supply data whose neighbourhoods all have positive supply probability.
* `exists_regularityInput_cancelReg_of_supply`: regularity events of the cancellation estimate
  for these supply data, failing with probability at most `exp (-(log D)^8)`.
-/

open MeasureTheory Metric

namespace SandpileBall

variable {d : ℕ}

/-- **Supply data with positive supply probability.** For `d ≥ 2`, `p < 1`, the good-cube and
Green function estimates and the density tail, in every direction `i` there are supply data and
a bypass length `B` such that each neighbourhood `U_a` of the data has positive probability of
the supply event: the bond `(0, i)` is open in the infinite cluster, has a bypass of length at
most `B`, and its lift increment lies in `U_a`. -/
theorem exists_supplyData (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hp₁ : (p : ℝ) < 1)
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) :
    ∃ (sd : SupplyData d) (B : ℕ),
      ∀ b, 0 < percolation d p (supplyEvent i (ball (sd.ζ b) (sd.r b)) B) := by
  obtain ⟨N, ζ, n₀, r, B, c, hc, hloc, hpair, hsign⟩ :=
    exists_supply_neighbourhoods hd hp₁ hκ hgood hdens hgreen i
  exact ⟨⟨N, ζ, r, n₀, c, hc, fun a => (hloc a).2.2.2.1, hpair, hsign⟩, B,
    fun a => (hloc a).2.2.2.2.2⟩

/-- **Regularity events of the cancellation estimate.** For `d ≥ 2`, `p < 1`, `θ(p) > 0`,
`κ > 0`, the good-cube and Green function estimates and the density tail, in every direction `i`
there are supply data, a bypass length `B` and Green scales such that for all large `K` the
regularity events `cancelReg` of scale `D` are measurable and fail with probability at most
`exp (-(log D)^8)` for all large `D`, uniformly in the box, with the properties of
`RegularityInput`. -/
theorem exists_regularityInput_cancelReg_of_supply (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hθ : 0 < percolationProbability d p) (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) :
    ∃ (sd : SupplyData d) (B : ℕ) (Cg : ℝ) (M : Site d → Config d → ℝ) (K₀ : ℕ),
      ∀ K : ℕ, K₀ ≤ K →
        RegularityInput d p (cancelReg p (homogenizedConductivity d p κ) Cg M K sd i B) := by
  obtain ⟨sd, B, hsupp⟩ := exists_supplyData hd hp₁ hκ hgood hdens hgreen i
  obtain ⟨Cg, M, K₀, h⟩ :=
    exists_regularityInput_cancelReg_of_estimates hd hθ hκ hgood hdens hgreen sd i B hsupp
  exact ⟨sd, B, Cg, M, K₀, h⟩

end SandpileBall
