import SandpilePercolationBall.Percolation.PerimInputsVisible
import SandpilePercolationBall.Percolation.BondSupplyMeasurable
import SandpilePercolationBall.Percolation.BondSupplyDeletion

/-!
# The configurations used in the concrete setup

The drop `liftDrop ω e` of the harmonic coordinates across a bond is almost everywhere
measurable, and `dropMk p e` is a measurable version of it. The predicate `GoodEnv` holds for the
configurations with the following properties. A normalized Green function exists, and every
normalized Green function satisfies (2.4) beyond the minimal scales `max (M(y), 1)` of the tile
parameters and is symmetric on the infinite cluster. Harmonic coordinates exist and are unique up
to constants. Every open bond of the infinite cluster with a nonzero drop has a bypass, that is,
its endpoints are joined by an open path of `ω^e`. Finally `dropMk p e ω = liftDrop ω e`. The set
`envSet P p` is the complement of a measurable hull of the configurations without these
properties. Under the good-cube and Green function estimates of Dario and Gu and the density
tail it has full measure (`ae_mem_envSet`).
-/

namespace SandpileBall

namespace PerimConcrete

open MeasureTheory

variable {d : ℕ}

open Classical in
/-- A measurable version of the drop of the harmonic coordinates across the bond `e`. -/
noncomputable def dropMk (p : unitInterval) (e : Bond d) : Config d → Space d :=
  if h : ∀ᵐ ω ∂percolation d p, CoordinateLiftsUnique ω ∧ ∃ Φ, IsCoordinateLift ω 0 Φ then
    (aemeasurable_liftDrop p h e).mk _
  else fun _ => 0

theorem measurable_dropMk (p : unitInterval) (e : Bond d) : Measurable (dropMk p e) := by
  unfold dropMk
  split_ifs with h
  · exact (aemeasurable_liftDrop p h e).measurable_mk
  · exact measurable_const

theorem dropMk_ae_eq {p : unitInterval}
    (h : ∀ᵐ ω ∂percolation d p, CoordinateLiftsUnique ω ∧ ∃ Φ, IsCoordinateLift ω 0 Φ)
    (e : Bond d) : ∀ᵐ ω ∂percolation d p, dropMk p e ω = liftDrop ω e := by
  have hmk := (aemeasurable_liftDrop p h e).ae_eq_mk
  filter_upwards [hmk] with ω hω
  simp only [dropMk, h, ↓reduceDIte]
  exact hω.symm

/-- The configurations with the properties listed in the module docstring. -/
def GoodEnv (P : TileParams d) (p : unitInterval) (ω : Config d) : Prop :=
  (∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
    (∀ g, IsNormalizedGreenFunction d P.a ω g →
      HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) ∧
    (∀ g, IsNormalizedGreenFunction d P.a ω g →
      ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) ∧
    CoordinateLiftsUnique ω ∧ (∃ Φ, IsCoordinateLift ω 0 Φ) ∧
    (∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω → liftDrop ω e ≠ 0 →
      ∃ B, HasBypass ω e B) ∧
    ∀ e, dropMk p e ω = liftDrop ω e

/-- The configurations in `GoodEnv`, up to a measurable null set. -/
def envSet (P : TileParams d) (p : unitInterval) : Set (Config d) :=
  (toMeasurable (percolation d p) {ω | ¬ GoodEnv P p ω})ᶜ

theorem measurableSet_envSet (P : TileParams d) (p : unitInterval) :
    MeasurableSet (envSet P p) :=
  (measurableSet_toMeasurable _ _).compl

theorem goodEnv_of_mem_envSet {P : TileParams d} {p : unitInterval} {ω : Config d}
    (h : ω ∈ envSet P p) : GoodEnv P p ω := by
  by_contra hne
  exact h (subset_toMeasurable _ _ hne)

/-- Under the good-cube and Green function estimates of Dario and Gu and the density tail, with
`a = θκ` and (2.4) beyond `max (M(y), 1)` almost surely, almost every configuration lies in
`envSet P p`. -/
theorem ae_mem_envSet (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hp₁ : (p : ℝ) < 1)
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) {P : TileParams d}
    (hPa : P.a = homogenizedConductivity d p κ)
    (hae : ∀ᵐ ω ∂(percolation d p), (∃ g, IsNormalizedGreenFunction d P.a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d P.a ω g →
        HasGreenAsymptotics d P.a P.Cg ω g fun y => max (P.M y ω) 1) :
    ∀ᵐ ω ∂(percolation d p), ω ∈ envSet P p := by
  have hU := ae_coordinateLiftsUnique hd hκ hgood hdens hgreen
  have hgood' : ∀ᵐ ω ∂(percolation d p), GoodEnv P p ω := by
    filter_upwards [hae, ae_isNormalizedGreenFunction_symm hd hgreen, hU,
      ae_exists_hasBypass_of_liftDrop_ne_zero hd hp₁ hκ hgood hdens hgreen,
      ae_all_iff.2 (dropMk_ae_eq hU)] with ω h₁ h₂ h₃ h₄ h₅
    rw [← hPa] at h₂
    exact ⟨h₁.1, h₁.2, h₂, h₃.1, h₃.2, h₄, h₅⟩
  have h0 : percolation d p {ω | ¬ GoodEnv P p ω} = 0 := ae_iff.1 hgood'
  rw [ae_iff]
  refine measure_mono_null (fun ω h => ?_) ((measure_toMeasurable _).trans h0)
  by_contra h'
  exact h (by simpa [envSet] using h')

end PerimConcrete

end SandpileBall
