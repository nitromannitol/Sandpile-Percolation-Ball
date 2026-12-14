import SandpilePercolationBall.LocalDensity.NoTwoOriginalsSetup
import SandpilePercolationBall.LocalDensity.PassLayerEvent
import SandpilePercolationBall.LocalDensity.PassRegularCube
import SandpilePercolationBall.LocalDensity.PassRegularLift
import SandpilePercolationBall.Percolation.BondSupplyDrop
import SandpilePercolationBall.Percolation.DensityThresholdRiemann

/-!
# Regular configurations at scale `D`

We define the regular configurations at scale `D` about a center `z` and show that in every
annulus `k` of `PassLayer` they satisfy the bounds `PassData.LayerInputs` and
`PassData.LiftInputs`.

A configuration is *regular* (`IsPassRegular`) when:

* a normalized Green function exists with the bound (2.4) beyond random scales `T(y)`, large cubes
  are pre-good, `Φ_ω` are harmonic coordinates, unique up to constants, and every open bond on
  which `Φ_ω` has a nonzero drop has another open path joining its endpoints;
* at every site of the box `Q_R(z)`: the connectivity threshold is at most `P_t`, every scale
  `s ≥ T₀` is good, and the cube of size `ρ` about the site is pre-good, also after closing any
  bond starting at the site.

The pre-good cube gives a path of length at most `(2ρ + 1)^d` joining the endpoints of a closed
bond, and the good scales give the harmonic approximations of polynomials.

## Main statements

* `exists_isPassRegular_layerInputs`: regular configurations satisfy `LayerInputs` and
  `LiftInputs` in every annulus, under explicit numeric conditions.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The *regular configurations* at scale `D` about `z`, with box radius `R`, scale `T₀`, cube size
`ρ` and connectivity bound `P_t`:
* a normalized Green function exists, and every one satisfies the bound (2.4) with constant `C_g`
  beyond the scales `max (M(y), 1)`;
* for every center, all large cubes are pre-good;
* `Φ_ω` are harmonic coordinates, unique up to constants;
* every open bond of the infinite cluster on which `Φ_ω` has a nonzero drop has another open path
  joining its endpoints;
* at every site of `Q_R(z)`: the connectivity threshold is at most `P_t`, every scale `s ≥ T₀` is
  good, and the cube of size `ρ` about the site is pre-good, also after closing any single bond
  starting at the site. -/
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

/-- **Regular configurations satisfy the bounds of every annulus.** For `d ≥ 2`, `a > 0` and
`θ(p) > 0`, under numeric conditions on `T₀`, `ρ` and `P_t`, every configuration regular in
`Q_{2D}(z)` satisfies `LayerInputs` and `LiftInputs` in the annulus `k`. -/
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
  · -- the bounds for the Green function
    rw [hPa, hPC]
    exact ⟨g, _, hg, hGg⟩
  · -- the bounds on the shell
    refine ⟨Pt, by rw [layerHi_sub_layerLo]; exact hPt, fun c hc => ⟨hreg.preGood c, ?_⟩⟩
    refine hreg.connThreshold_le c (latticeCube_mono ?_ hc.1)
    have h₁ := layerHi_le_two_mul hk
    have h₂ := layerHi_sub_layerLo D k
    unfold layerHi at h₁ h₂ ⊢
    omega
  · -- the harmonic coordinates reproduce displacements
    refine ⟨1 / 4, max K₁ K₂ * T₀, by norm_num, hKγ, fun x hx y hy => ?_⟩
    refine (hacc ω g _ hg hGg x T₀ hT₀b (hgoodAt x hx.2.1) hx.1 z' (P.Φ ω) hΦ y hy.1).trans ?_
    have : K₁ * T₀ ≤ max K₁ K₂ * T₀ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    linarith
  · -- the paths after closing a bond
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
  · -- the approximations of polynomials in the half annulus
    exact fun x hx => hlift ω g _ hg hGg x T₀ hT₀a (hgoodAt x hx.2.1)
  · -- the local harmonic extensions
    intro e he hy l
    refine (hext ω g _ hg hGg e.1 T₀ hT₀c (hgoodAt e.1 he.2.1) he.1 ρ hρ
      (fun y hyV hyc => (hreg.preGoodCube e.1 (hbox he.2.1)).mem_reachSites he.1 hyV hyc)
      z' (P.Φ ω) hΦ e.2 hy l).trans (le_trans ?_ hKβ)
    have hρ0 : 0 ≤ (ρ : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg ρ) _
    have h₁ : K₂ * T₀ ≤ max K₁ K₂ * T₀ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact mul_le_mul_of_nonneg_right h₁ hρ0

end SandpileBall
