import SandpilePercolationBall.LocalDensity.NoTwoOriginalsSetup
import SandpilePercolationBall.LocalDensity.PassLayerEvent
import SandpilePercolationBall.LocalDensity.PassRegularCube
import SandpilePercolationBall.LocalDensity.PassRegularLift
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.Percolation.DensityThresholdRiemann

/-!
# Regularity for the passing layers

Section 6 of the proof, estimate `(pass)`: "Use the regularity of Sections 4.2 and 5 at scale `D`
about zero, including the specified single deletions." We define the regular configurations at
scale `D` about a center `z` and show that they supply, in every layer `k`, the inputs of the
selection of choices (`PassData.LayerInputs`) and the lift inputs (`PassData.LiftInputs`) used by
the uniqueness of the original.

## The regular configurations

Fix the conductivity `a`, the constant `C_g` of `(dg)` and random Green scales `M(y)`, so that
`(dg)` holds beyond the thresholds `T(y) = max (M(y), 1)`; fix a lift `Φ_ω` for every
configuration, a box radius `R` (in use `R = 2 D`), a lift threshold `T₀`, a cube radius `ρ` and a
connectivity bound `P_t`. A configuration `ω` is *regular* (`IsPassRegular`) when:

* *(almost sure properties)* a normalized Green function exists and every one satisfies `(dg)`
  beyond the thresholds `T`; for every center all large cubes are pre-good; `Φ_ω` is a coordinate
  lift; coordinate lifts are unique up to constants; every open bond of the infinite cluster
  with a nonzero lift drop has a bypass (of some length);
* *(scale `D`)* at every site of the box `Q_R(z)`: the connectivity threshold is at most `P_t`,
  every scale `s ≥ T₀` is good (density estimate and Green scales), and the cube `Q_ρ` about the
  site is pre-good, also after closing any single bond starting at that site.

## Deterministic consequences

In a layer `k < K` the half-layer lies in `Q_{2 D}(z)`. On a regular configuration:

* the Green inputs and the shell inputs are part of the definition;
* the lifts at the sites of the half-layer exist beyond `T₀` (`exists_isLift_one_two`), and the
  lift reproduces displacements up to `‖y - x‖ / 4 + K T₀` (`exists_norm_lift_sub_le`);
* a bond with lift drop at least `t / (2 (2t + 3)^d) > 0` has a bypass, hence its endpoints stay
  in the infinite cluster once it is closed, hence lie in the crossing cluster of the pre-good
  cube `Q_ρ`, and are joined there by a path of length at most `(2ρ + 1)^d`;
* the pre-good cube `Q_ρ(x)` puts the sites of the infinite cluster in `Q_{ρ/4}(x)` into the
  component of `x`, so that the local extension comparison holds with error `K T₀ ρ^{-1/8}`
  (`exists_abs_liftDrop_sub_bondDiff_localExtension_le`).

## Main definitions

* `IsPassRegular p a C_g M Φ z R T₀ ρ P_t ω`: the regular configurations.

## Main statements

* `exists_isPassRegular_layerInputs`: regular configurations supply the layer inputs and the lift
  inputs in every layer, under explicit numeric conditions.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The *regular configurations* at scale `D` about `z`, with box radius `R` (in use `R = 2 D`),
lift threshold `T₀`, cube radius `ρ` and connectivity bound `P_t`, for the conductivity `a`, the
constant `C_g` of `(dg)`, the random Green scales `M(y)` and the lift `Φ_ω`:
* a normalized Green function exists, and every one satisfies `(dg)` with constant `C_g` beyond
  the thresholds `max (M(y), 1)`;
* for every center, all large cubes are pre-good;
* `Φ_ω` is a coordinate lift, and coordinate lifts are unique up to constants;
* every open bond of the infinite cluster with a nonzero lift drop has a bypass;
* at every site of `Q_R(z)`: the connectivity threshold is at most `P_t`; every scale `s ≥ T₀`
  is good, with the density `θ(p)`, the density constant at radius `10` and the thresholds
  `max (M(y), 1)`; the cube of size `ρ` about the site is pre-good, also after closing any single
  bond starting at the site. -/
structure IsPassRegular (p : unitInterval) (a Cg : ℝ) (M : Site d → Config d → ℝ)
    (Φ : Config d → Site d → Space d) (z : Site d) (R : ℕ) (T₀ : ℝ) (ρ Pt : ℕ)
    (ω : Config d) : Prop where
  green : (∃ g, IsNormalizedGreenFunction d a ω g) ∧
    ∀ g, IsNormalizedGreenFunction d a ω g →
      HasGreenAsymptotics d a Cg ω g fun y => max (M y ω) 1
  preGood : ∀ c : Site d, ∀ᶠ N in atTop, IsPreGoodCube ω c N
  isCoordinateLift : ∃ z' : Site d, IsCoordinateLift ω z' (Φ ω)
  liftsUnique : CoordinateLiftsUnique ω
  bypass : ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω → liftDrop ω e ≠ 0 →
    ∃ B : ℕ, HasBypass ω e B
  connThreshold_le : ∀ c ∈ latticeCube z R, connThreshold ω c ≤ Pt
  goodScale : ∀ x ∈ latticeCube z R, ∀ s ≥ T₀,
    IsGoodScale ω (percolationProbability d p) (densityConstant d 10)
      (fun y => max (M y ω) 1) x s
  preGoodCube : ∀ x ∈ latticeCube z R, IsPreGoodCube ω x ρ
  preGoodCube_closeBond : ∀ j : Bond d, j.1 ∈ latticeCube z R →
    IsPreGoodCube (closeBond j ω) j.1 ρ

/-- **Regular configurations supply the inputs of every layer.** In dimension `d ≥ 2`, with
`a > 0` and `θ(p) > 0`, there are constants `C, K ≥ 0` and `T₁ ≥ 2` with the following property.
Let `P` be data of the layer argument with conductivity `a`, constant `C_g` of `(dg)`, bypass
radius `ρ` and bypass length `(2ρ + 1)^d`, let `k < K` be a layer at scale `D` with
`layerStep D ≥ 2`, and assume `16 (P_t + 1) ≤ b_k - a_k`, `T₁ ≤ T₀`, `4 T₀ ≤ ρ`,
`K T₀ ≤ ⌈D^γ⌉ / 8` and `K T₀ ρ^{-1/8} ≤ D^{-βₑ}`. Then every configuration regular in `Q_{2D}(z)`
supplies the layer inputs and the lift inputs (lift threshold `T₀`, lift constant `C`, extension
radius `ρ`, extension error `D^{-βₑ}`) in the layer `k`. -/
theorem exists_isPassRegular_layerInputs (hd : 2 ≤ d) {p : unitInterval} {a : ℝ} (ha : 0 < a)
    (hθ : 0 < percolationProbability d p) (Cg : ℝ) (M : Site d → Config d → ℝ) :
    ∃ C K T₁ : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ 2 ≤ T₁ ∧
      ∀ (P : PassData d) (γ βₑ T₀ : ℝ) (D ρ Pt k : ℕ), P.a = a → P.C = Cg →
        P.ρB = ρ → P.ℓB = (2 * ρ + 1) ^ d → 2 ≤ layerStep D → k < numLayers D →
        16 * (Pt + 1) ≤ layerStep D - 2 → T₁ ≤ T₀ → 4 * T₀ ≤ ρ →
        K * T₀ ≤ (⌈(D : ℝ) ^ γ⌉₊ : ℝ) / 8 →
        K * T₀ * (ρ : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (D : ℝ) ^ (-βₑ) →
        ∀ ω, IsPassRegular p a Cg M P.Φ P.z (2 * D) T₀ ρ Pt ω →
          P.LayerInputs γ D k ω ∧ P.LiftInputs T₀ C βₑ ρ D k ω := by
  obtain ⟨C, T₁a, hC, hT₁a, hlift⟩ := exists_isLift_one_two hd ha hθ (densityConstant d 10) Cg
  obtain ⟨K₁, T₁b, hK₁, hT₁b, hacc⟩ :=
    exists_norm_lift_sub_le hd ha hθ (densityConstant d 10) Cg
  obtain ⟨K₂, T₁c, hK₂, hT₁c, hext⟩ :=
    exists_abs_liftDrop_sub_bondDiff_localExtension_le hd ha hθ (densityConstant d 10) Cg
  refine ⟨C, max K₁ K₂, max (max T₁a T₁b) T₁c, hC, le_max_of_le_left hK₁,
    le_max_of_le_right hT₁c, ?_⟩
  intro P γ βₑ T₀ D ρ Pt k hPa hPC hPρ hPℓ hs hk hPt hT₀ hρ hKγ hKβ ω hreg
  have hT₀a : T₁a ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀b : T₁b ≤ T₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀c : T₁c ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT₀2 : 2 ≤ T₀ := hT₁c.trans hT₀c
  have hρ2 : 2 ≤ ρ := by
    have : (2 : ℝ) ≤ ρ := by linarith
    exact_mod_cast this
  obtain ⟨⟨g, hg⟩, hG⟩ := hreg.green
  have hGg := hG g hg
  obtain ⟨z', hΦ⟩ := hreg.isCoordinateLift
  have hbox : latticeCube P.z (layerMid D k) ⊆ latticeCube P.z (2 * D) :=
    latticeCube_mono ((layerMid_le_layerHi hs k).trans (layerHi_le_two_mul hk))
  have hgoodAt := fun x (hx : x ∈ latticeCube P.z (layerMid D k)) => hreg.goodScale x (hbox hx)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨⟨z', hΦ⟩, ?_, ?_⟩⟩
  · -- the Green inputs
    rw [hPa, hPC]
    exact ⟨g, _, hg, hGg⟩
  · -- the shell inputs
    refine ⟨Pt, by rw [layerHi_sub_layerLo]; exact hPt, fun c hc => ⟨hreg.preGood c, ?_⟩⟩
    refine hreg.connThreshold_le c (latticeCube_mono ?_ hc.1)
    have h₁ := layerHi_le_two_mul hk
    have h₂ := layerHi_sub_layerLo D k
    unfold layerHi at h₁ h₂ ⊢
    omega
  · -- the lift reproduces displacements
    refine ⟨1 / 4, max K₁ K₂ * T₀, by norm_num, hKγ, fun x hx y hy => ?_⟩
    refine (hacc ω g _ hg hGg x T₀ hT₀b (hgoodAt x hx.2.1) hx.1 z' (P.Φ ω) hΦ y hy.1).trans ?_
    have : K₁ * T₀ ≤ max K₁ K₂ * T₀ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  · -- bypasses
    intro j hj hjx hdrop
    have hy : j.1 + unitVec j.2 ∈ infiniteCluster ω :=
      mem_infiniteCluster_of_openAdj hjx.1 ⟨j.2, Or.inl ⟨rfl, hj⟩⟩
    have hD : (0 : ℝ) < D := by
      have : 2 ≤ D := hs.trans (Nat.div_le_self D _)
      exact_mod_cast (by omega : 0 < D)
    have ht : (0 : ℝ) < (⌈(D : ℝ) ^ γ⌉₊ : ℝ) :=
      Nat.cast_pos.2 (Nat.ceil_pos.2 (Real.rpow_pos_of_pos hD γ))
    have hpos : (0 : ℝ) < (⌈(D : ℝ) ^ γ⌉₊ : ℝ) / (2 * (2 * (⌈(D : ℝ) ^ γ⌉₊ : ℝ) + 3) ^ d) := by
      positivity
    have hne : liftDrop ω j ≠ 0 := by
      rw [liftDrop_eq hreg.liftsUnique hΦ hjx.1 hy]
      intro h0
      rw [h0, norm_zero] at hdrop
      linarith
    obtain ⟨B, hB⟩ := hreg.bypass j hj hjx.1 hne
    rw [hPρ, hPℓ]
    exact exists_walk_closeBond_length_le_of_isPreGoodCube hj hjx.1 hB hρ2
      (hreg.preGoodCube_closeBond j (hbox hjx.2.1))
  · -- lifts at the sites of the half-layer
    exact fun x hx => hlift ω g _ hg hGg x T₀ hT₀a (hgoodAt x hx.2.1)
  · -- the local extension comparison
    intro e he hy l
    refine (hext ω g _ hg hGg e.1 T₀ hT₀c (hgoodAt e.1 he.2.1) he.1 ρ hρ
      (fun y hyV hyc => (hreg.preGoodCube e.1 (hbox he.2.1)).mem_reachSites he.1 hyV hyc)
      z' (P.Φ ω) hΦ e.2 hy l).trans (le_trans ?_ hKβ)
    have hρ0 : 0 ≤ (ρ : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg ρ) _
    have h₁ : K₂ * T₀ ≤ max K₁ K₂ * T₀ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact mul_le_mul_of_nonneg_right h₁ hρ0

end SandpileBall
