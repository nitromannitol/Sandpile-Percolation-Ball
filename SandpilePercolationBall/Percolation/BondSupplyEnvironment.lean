import SandpilePercolationBall.Percolation.BondSupplyScales
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.Percolation.DensityThreshold
import SandpilePercolationBall.Percolation.FiniteEnergy
import SandpilePercolationBall.Green.Symmetry

/-!
# The almost sure environment of the bond supply

The argument of Section 5, "A supply of bonds", is deterministic on configurations with the
following properties (`IsLiftEnvironment`):

* the infinite cluster is unique: any two of its sites are joined by an open path;
* there is a symmetric Green function `g` of the infinite cluster normalized at infinity, with
  the bound `(dg)` beyond thresholds `T`;
* for all large `l`, at every center of the box `|z|_∞ ≤ l`, every scale
  `s ≥ (log (l + 2))^{C₁ + 1}` is good (density estimate and Green thresholds).

Almost every configuration has these properties (`ae_isLiftEnvironment`), and by finite energy
almost surely so does every configuration obtained by changing the state of one bond
(`ae_forall_update`). On such configurations coordinate lifts exist and are unique up to
constant vectors on the infinite cluster (`IsLiftEnvironment.coordinateLiftsUnique`,
`IsLiftEnvironment.exists_isCoordinateLift_zero`).

## Main results

* `ae_isLiftEnvironment`, `ae_forall_update`.
* `IsLiftEnvironment.coordinateLiftsUnique`, `IsLiftEnvironment.exists_isCoordinateLift_zero`.
* `pos_of_percolationProbability_pos`: a positive percolation probability forces `p > 0`.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-- The almost sure properties used in the bond supply argument, for the conductivity `a`, the
density `θ`, the density constant `C₀`, the constant `Cg` of `(dg)` and the polylogarithmic
exponent `C₁`. -/
structure IsLiftEnvironment (d : ℕ) (a θ C₀ Cg C₁ : ℝ) (ω : Config d) : Prop where
  reachable : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, (openGraph ω).Reachable x y
  exists_green : ∃ (g : Site d → Site d → ℝ) (T : Site d → ℝ),
    IsNormalizedGreenFunction d a ω g ∧ HasGreenAsymptotics d a Cg ω g T ∧
    (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) ∧
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ z : Site d, (∀ i, (|z i| : ℝ) ≤ l) →
      ∀ s ≥ goodScaleThreshold C₁ l, IsGoodScale ω θ C₀ T z s

namespace IsLiftEnvironment

variable {a θ C₀ Cg C₁ : ℝ} {ω : Config d}

/-- In a lift environment, all large scales are good at the origin. -/
theorem exists_good_origin (h : IsLiftEnvironment d a θ C₀ Cg C₁ ω) :
    ∃ (g : Site d → Site d → ℝ) (T : Site d → ℝ) (T₀ : ℝ),
      IsNormalizedGreenFunction d a ω g ∧ HasGreenAsymptotics d a Cg ω g T ∧
      ∀ s ≥ T₀, IsGoodScale ω θ C₀ T 0 s := by
  obtain ⟨g, T, hg, hG, -, l₀, hl₀⟩ := h.exists_green
  refine ⟨g, T, goodScaleThreshold C₁ l₀, hg, hG, fun s hs => hl₀ l₀ le_rfl 0 (fun i => ?_) s hs⟩
  simp

/-- **Uniqueness of coordinate lifts** in a lift environment. -/
theorem coordinateLiftsUnique (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (h : IsLiftEnvironment d a θ C₀ Cg C₁ ω) : CoordinateLiftsUnique ω := by
  intro z z' Φ Ψ hΦ hΨ
  obtain ⟨g, T, T₀, hg, hG, hgood⟩ := h.exists_good_origin
  exact exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hg hG hgood hΦ.of_center hΨ

/-- **Existence of coordinate lifts** in a lift environment. -/
theorem exists_isCoordinateLift_zero (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (h : IsLiftEnvironment d a θ C₀ Cg C₁ ω) : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ := by
  obtain ⟨g, T, T₀, hg, hG, hgood⟩ := h.exists_good_origin
  obtain ⟨Φ, hΦ, -⟩ := SandpileBall.exists_isCoordinateLift hd ha hθ C₀ Cg hg hG hgood
  exact ⟨Φ, hΦ⟩

end IsLiftEnvironment

/-- A polylogarithmic bound with exponent `C` implies one with any larger exponent. -/
private lemma eventually_polylog_mono {T : Site d → ℝ} {C C' : ℝ} (hCC' : C ≤ C')
    (h : ∀ᶠ l : ℕ in atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ (1 : ℝ)) →
      T y ≤ Real.log l ^ C) :
    ∀ᶠ l : ℕ in atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ l) → T y ≤ Real.log l ^ C' := by
  have hlog : ∀ᶠ l : ℕ in atTop, 1 ≤ Real.log l :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [h, hlog] with l hl hl1 y hy
  refine (hl y fun i => by rw [Real.rpow_one]; exact hy i).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le hl1 hCC'

/-- **Almost every configuration is a lift environment**, for the conductivity `a = θ κ`, the
density `θ = θ(p)` and the density constant of radius `10`. -/
theorem ae_isLiftEnvironment (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgood : GoodCubeEstimate d p) (hdens : ClusterDensityEstimate d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ Cg C₁ : ℝ, 0 < Cg ∧ 0 < C₁ ∧ ∀ᵐ ω ∂percolation d p,
      IsLiftEnvironment d (homogenizedConductivity d p κ) (percolationProbability d p)
        (densityConstant d 10) Cg C₁ ω := by
  obtain ⟨Cg, C₁g, hCg, hC₁g, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  obtain ⟨C₁d, hC₁d, hD⟩ := ae_forall_hasDensityAt_of_threshold hd hdens
  refine ⟨Cg, max C₁g C₁d, hCg, lt_max_of_lt_left hC₁g, ?_⟩
  filter_upwards [ae_reachable_of_mem_infiniteCluster hgood, hG, hD,
    ae_isNormalizedGreenFunction_symm hd hgreen] with ω hreach hGω hDω hsymm
  obtain ⟨T, -, hTpoly, ⟨g, hg⟩, hall⟩ := hGω
  obtain ⟨TD, -, hTDpoly, hTD⟩ := hDω 10
  refine ⟨hreach, g, T, hg, hall g hg, hsymm g hg, ?_⟩
  refine exists_isGoodScale_of_polylog (lt_max_of_lt_left hC₁g)
    (eventually_polylog_mono (le_max_left _ _) (hTpoly 1))
    (eventually_polylog_mono (le_max_right _ _) (hTDpoly 1)) fun z s hs => ?_
  have h := hTD z s hs
  rwa [Nat.cast_ofNat] at h

/-- **Finite energy for almost sure properties.** If a property holds almost surely, then almost
surely it also holds for every configuration obtained by changing the state of one bond. -/
theorem ae_forall_update {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {P : Config d → Prop} (h : ∀ᵐ ω ∂percolation d p, P ω) :
    ∀ᵐ ω ∂percolation d p, ∀ (b : Bond d) (c : Bool), P (Function.update ω b c) := by
  classical
  filter_upwards [ae_forall_piecewise_mem hp₀ hp₁ (G := {ω | P ω}) h] with ω hω b c
  have h₁ := hω {b} fun _ => c
  rwa [Finset.piecewise_singleton] at h₁

/-- If the percolation probability is positive, then `p > 0`: for `p = 0` all bonds are closed
almost surely and every cluster is a single site. -/
theorem pos_of_percolationProbability_pos {p : unitInterval}
    (hθ : 0 < percolationProbability d p) : 0 < (p : ℝ) := by
  refine lt_of_le_of_ne p.2.1 fun hp => hθ.ne' ?_
  have hnull : percolation d p {ω | ∃ b, ω b = true} = 0 := by
    have : {ω : Config d | ∃ b, ω b = true} = ⋃ b : Bond d, {ω | ω b = true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    rw [this]
    refine measure_iUnion_null_iff.2 fun b => ?_
    rw [percolation_setOf_apply_eq_true, ← hp, ENNReal.ofReal_zero]
  have hsub : {ω : Config d | (0 : Site d) ∈ infiniteCluster ω} ⊆ {ω | ∃ b, ω b = true} := by
    intro ω hω
    by_contra hcl
    simp only [Set.mem_ofPred_eq, not_exists, Bool.not_eq_true] at hcl
    refine hω (Set.Finite.subset (Set.finite_singleton (0 : Site d)) fun y hy => ?_)
    obtain ⟨q⟩ := hy
    cases q with
    | nil => rfl
    | cons hadj _ =>
      obtain ⟨i, hi⟩ := hadj
      rcases hi with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [hcl _] at h
  rw [percolationProbability, measureReal_def, measure_mono_null hsub hnull, ENNReal.toReal_zero]

end SandpileBall
