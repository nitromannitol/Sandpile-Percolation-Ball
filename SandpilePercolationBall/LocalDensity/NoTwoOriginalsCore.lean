import SandpilePercolationBall.LocalDensity.NoTwoOriginalsSetup

/-!
# No two originals: the deterministic argument

Section 6 of the proof, uniqueness of the original after deleting one chosen bond (`(pass)`).
Let `ω₁, ω₂` be completions for the layer `k` with flux choices `j₁ ≠ j₂` of the same class at
spacing `q = ⌈D^α⌉`, such that closing `j₁` in `ω₁` and `j₂` in `ω₂` gives the same bonds with
base point in `Q_{b+1}(z)`, `b = b_k`. Take as reference the completion with the smaller
`A = max_{V ∩ (Q_b ∖ Q_r)} |w|`, say `ω₁`. We derive a contradiction from
`unique_original_of_deletion`.

* *Same killed solutions.* The killed solution `w_i` of `L w = f` on `V_i ∩ Q_b(z)` is the killed
  solution on the sites `D₀` joined inside `Q_b(z)` to the poles. The bypasses of `j₁` and `j₂`
  lie in `Q_b(z)`, so `D₀` is the same for `ω₁` and `ω₂` ("internal bypasses preserve the finite
  vertex sets"); it lies in both infinite clusters.
* *Two flips.* Let `ω₃` be `ω₂` on the bonds with base point in `Q_{b+1}(z)` and `ω₁` elsewhere.
  Then `ω₁` and `ω₃` differ exactly at `j₁` (open in `ω₁`) and `j₂` (open in `ω₃`), both bonds
  have bypasses open in both, so `ω₃` has the infinite cluster of `ω₁`, and `G^{ω₃}_{D₀} f = w₂`
  by locality. The dipole relation `L_{ω₁} (w₂ - w₁) = c₁ b_{j₁} + c₂ b_{j₂} + h` holds on
  `Q_{b+1}(z)` with `|c₂| = |D_{j₂} w₂| ≥ D^{-3d} A₂` and `h = L w₂ - L w₁` vanishing on `D₀`
  (`isDipoleRelation_killedPotential_of_two_flips`). The sites where `h ≠ 0` are open neighbours
  of `D₀` outside `Q_b(z)`, in the reference cluster, where `|h| ≤ 16 d D^{-J} A₂` by `(flux)`.
* *The alternative pair.* Since `D_{j₂} w₂ ≠ 0`, an endpoint of `j₂` lies in `D₀`, and the
  bypass of `j₂` is open in `ω₁`: both endpoints lie in the reference cluster.
* *Lift drops.* The reference lift drop `ξ₁` across `j₁` is `Φ_{ω₁}`'s, so `|ξ₁| ≥ D^{-β₀}`. For
  the closed pair `j₂`, the extension comparison gives `|ξ₂| ≥ D^{-β₀} / (2 d)`: pick a
  coordinate `l` with `|η_l| ≥ |η| / d` for the drop `η` of `Φ_{ω₂}` across `j₂`; the local
  extensions of `X_l` about `j₂` are within `D^{-βₑ}` of the lift drops in both completions, and
  the increment of the extension of `ω₁` across the closed pair is at least that of `ω₂` across
  the open bond (`abs_bondDiff_localExtension_le`), since `ω₁` agrees with `ω₂` with `j₂` closed
  near `j₂` (`j₁` is at sup distance at least `q` from `j₂`).

## Main statements

* `PassData.false_of_two_originals`: the contradiction, for the reference with the smaller `A`.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

namespace PassData

variable (P : PassData d)

/-- **Two originals are impossible.** Let `d ≥ 2`, `D ≥ 2` with step `s > 3`, `k < K`, poles in
`Q_D(z)`, `ρ_B ≤ ρ_E`, `1 ≤ ρ_E`, `ρ_E + 2 ≤ q = ⌈D^α⌉ ≤ ⌊(b_k - a_k) / 32⌋`, `1 < T₀ ≤ q`, and,
with `K₀ = 4 C³ + 8 C² + C + 1`: `4 d D^{-βₑ} ≤ D^{-β₀}`, `D^{-1} ≤ D^{-β₀} / (2 d)`,
`48 d K₀ T₀² ≤ q D^{-β₀}`, `24 K₀ ≤ q^{1/8}` and `D` larger than an explicit constant. Let
`ω₁, ω₂` be completions for the layer `k` with the lift inputs, with flux choices `j₁ ≠ j₂` of
the same class such that closing `j₁` in `ω₁` and `j₂` in `ω₂` gives the same bonds with base
point in `Q_{b_k + 1}(z)`. Then `A₁ ≤ A₂` is impossible. -/
theorem false_of_two_originals (hd : 2 ≤ d) {γ β₀ α βₑ T₀ C : ℝ} {D k ρE : ℕ}
    (hD : 2 ≤ D) (hs : 3 < layerStep D) (hk : k < numLayers D)
    (hSD : ∀ x ∈ P.S, x ∈ latticeCube P.z D) (hρB : P.ρB ≤ ρE) (hρE : 1 ≤ ρE)
    (hρq : ρE + 2 ≤ classSpacing α D)
    (hqm : classSpacing α D ≤ (layerHi D k - layerLo D k) / 32) (hT₀ : 1 < T₀)
    (hTq : T₀ ≤ classSpacing α D) (hβₑ : 4 * d * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (-β₀))
    (hβ₁ : (D : ℝ) ^ (-1 : ℝ) ≤ (D : ℝ) ^ (-β₀) / (2 * d))
    (hTβ : 48 * d * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * T₀ ^ 2 ≤
      classSpacing α D * (D : ℝ) ^ (-β₀))
    (hq8 : 24 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) ≤ (classSpacing α D : ℝ) ^ (1 / 8 : ℝ))
    (hlarge : (13 + 2 * (4 * d)) * ((1 + 2 * C) * (7 * d) + (1 + C) / 2 * (7 * d) ^ 2) *
      7 ^ d * (16 * d) < D)
    {ω₁ ω₂ : Config d} {j₁ j₂ : Bond d}
    (hc₁ : P.IsLayerCompletion γ D k ω₁) (hc₂ : P.IsLayerCompletion γ D k ω₂)
    (hl₁ : P.LiftInputs T₀ C βₑ ρE D k ω₁) (hl₂ : P.LiftInputs T₀ C βₑ ρE D k ω₂)
    (hf₁ : P.IsFluxChoice β₀ D k ω₁ j₁) (hf₂ : P.IsFluxChoice β₀ D k ω₂ j₂)
    (hκ : bondClass (classSpacing α D) j₁ = bondClass (classSpacing α D) j₂)
    (hclose : ∀ b ∈ bondsNear P.z ((layerHi D k + 1 : ℕ) : ℝ),
      closeBond j₁ ω₁ b = closeBond j₂ ω₂ b) (hne : j₁ ≠ j₂)
    (hA : annulusMax ω₁ P.z (layerMid D k) (layerHi D k)
        (killedPotential ω₁ (cubeSites ω₁ P.z (layerHi D k)) P.f) ≤
      annulusMax ω₂ P.z (layerMid D k) (layerHi D k)
        (killedPotential ω₂ (cubeSites ω₂ P.z (layerHi D k)) P.f)) : False := by
  classical
  have hs2 : 2 ≤ layerStep D := by omega
  have hd1 : 1 ≤ d := by omega
  have hab : layerLo D k ≤ layerHi D k := by unfold layerHi; omega
  have hqD : classSpacing α D ≤ D := by
    have h₁ := Nat.div_le_self (layerHi D k - layerLo D k) 32
    have h₂ := layerHi_sub_layerLo D k
    have h₃ : layerStep D ≤ D := Nat.div_le_self D _
    omega
  have hbD : layerHi D k ≤ 2 * D := layerHi_le_two_mul hk
  have hρm : ρE + 1 ≤ (layerHi D k - layerLo D k) / 32 := by omega
  obtain ⟨hA₁pos, hflux₁⟩ := hc₁.flux hD hs fun x hx => latticeCube_mono (le_layerLo D k) (hSD x hx)
  obtain ⟨hA₂pos, hflux₂⟩ := hc₂.flux hD hs fun x hx => latticeCube_mono (le_layerLo D k) (hSD x hx)
  set b := layerHi D k with hb
  set q := classSpacing α D with hq
  set A₁ := annulusMax ω₁ P.z (layerMid D k) b
    (killedPotential ω₁ (cubeSites ω₁ P.z b) P.f) with hA₁
  set A₂ := annulusMax ω₂ P.z (layerMid D k) b
    (killedPotential ω₂ (cubeSites ω₂ P.z b) P.f) with hA₂
  /- Geometry. -/
  have hbB : latticeCube P.z b ⊆ latticeCube P.z (b + 1) := latticeCube_mono (Nat.le_succ b)
  have hcube₁ : latticeCube j₁.1 (ρE + 1) ⊆ latticeCube P.z b := hf₁.latticeCube_subset hs2 hρm
  have hcube₂ : latticeCube j₂.1 (ρE + 1) ⊆ latticeCube P.z b := hf₂.latticeCube_subset hs2 hρm
  have hρB₁ : latticeCube j₁.1 P.ρB ⊆ latticeCube P.z b :=
    (latticeCube_mono (by omega)).trans hcube₁
  have hρB₂ : latticeCube j₂.1 P.ρB ⊆ latticeCube P.z b :=
    (latticeCube_mono (by omega)).trans hcube₂
  have hnear : ∀ x ∈ latticeCube P.z b, ∀ i : Fin d,
      (x, i) ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ) := fun x hx _ =>
    mem_bondsNear_natCast_iff.2 (hbB hx)
  have hx₁b : j₁.1 ∈ latticeCube P.z b := hcube₁ (center_mem_latticeCube _ _)
  have hx₂b : j₂.1 ∈ latticeCube P.z b := hcube₂ (center_mem_latticeCube _ _)
  have hj₁near : j₁ ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ) := hnear _ hx₁b _
  have hj₂near : j₂ ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ) := hnear _ hx₂b _
  have hy₁b : j₁.1 + unitVec j₁.2 ∈ latticeCube P.z b :=
    hcube₁ (latticeCube_mono (by omega) (add_unitVec_mem_latticeCube
      (center_mem_latticeCube j₁.1 0) j₁.2))
  have hy₂b : j₂.1 + unitVec j₂.2 ∈ latticeCube P.z b :=
    hcube₂ (latticeCube_mono (by omega) (add_unitVec_mem_latticeCube
      (center_mem_latticeCube j₂.1 0) j₂.2))
  /- The states of the chosen bonds. -/
  have h₁₂ : ω₁ j₂ = false := by
    have h := hclose j₂ hj₂near
    rw [closeBond_apply_of_ne (Ne.symm hne)] at h
    simpa [closeBond] using h
  have h₂₁ : ω₂ j₁ = false := by
    have h := hclose j₁ hj₁near
    rw [closeBond_apply_of_ne hne] at h
    simpa [closeBond] using h.symm
  have hagree : ∀ bd ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ), bd ≠ j₁ → bd ≠ j₂ → ω₁ bd = ω₂ bd :=
    fun bd hbd h₁ h₂ => by
      have h := hclose bd hbd
      rwa [closeBond_apply_of_ne h₁, closeBond_apply_of_ne h₂] at h
  /- The sites joined to the poles inside `Q_b(z)`. -/
  have hSb : (P.S : Set (Site d)) ⊆ latticeCube P.z b := fun x hx =>
    latticeCube_mono ((le_layerLo D k).trans hab) (hSD x hx)
  have hSV₁ : (P.S : Set (Site d)) ⊆ infiniteCluster ω₁ := hc₁.2.2.1
  have hSV₂ : (P.S : Set (Site d)) ⊆ infiniteCluster ω₂ := hc₂.2.2.1
  have hR : reachSites ω₁ P.z b P.S = reachSites ω₂ P.z b P.S := by
    rw [← reachSites_closeBond (hf₁.reachable_bypass hρB₁),
      ← reachSites_closeBond (hf₂.reachable_bypass hρB₂)]
    exact reachSites_congr fun bd hbd =>
      hclose bd (mem_bondsNear_natCast_iff.2 (hbB (mem_bondsNear_natCast_iff.1 hbd)))
  set D₀ := reachSites ω₁ P.z b P.S with hD₀
  have hD₀V₁ : (D₀ : Set (Site d)) ⊆ infiniteCluster ω₁ :=
    coe_reachSites_subset_infiniteCluster hSV₁
  have hD₀V₂ : (D₀ : Set (Site d)) ⊆ infiniteCluster ω₂ := by
    rw [hR]
    exact coe_reachSites_subset_infiniteCluster hSV₂
  have hD₀b : (D₀ : Set (Site d)) ⊆ latticeCube P.z b := reachSites_subset_latticeCube
  have hw₁ : killedPotential ω₁ (cubeSites ω₁ P.z b) P.f = killedPotential ω₁ D₀ P.f :=
    killedPotential_cubeSites_eq_reachSites hSV₁ hSb P.f_eq_zero
  have hw₂ : killedPotential ω₂ (cubeSites ω₂ P.z b) P.f = killedPotential ω₂ D₀ P.f := by
    rw [hR]
    exact killedPotential_cubeSites_eq_reachSites hSV₂ hSb P.f_eq_zero
  /- The configuration `ω₃`: `ω₂` near `Q_b(z)` and `ω₁` elsewhere. -/
  set ω₃ : Config d := fun bd =>
    if bd ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ) then ω₂ bd else ω₁ bd with hω₃
  have h₃near : ∀ bd ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ), ω₃ bd = ω₂ bd := fun bd hbd => by
    simp only [hω₃, hbd, ↓reduceIte]
  have h₃agree : ∀ bd, bd ≠ j₁ → bd ≠ j₂ → ω₁ bd = ω₃ bd := fun bd h₁ h₂ => by
    by_cases hbd : bd ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ)
    · rw [h₃near bd hbd]
      exact hagree bd hbd h₁ h₂
    · simp only [hω₃, hbd, ↓reduceIte]
  have h₃j₁ : ω₃ j₁ = false := (h₃near j₁ hj₁near).trans h₂₁
  have h₃j₂ : ω₃ j₂ = true := (h₃near j₂ hj₂near).trans hf₂.1
  have hbyp₁ : (openGraph (closeBond j₁ ω₁)).Reachable j₁.1 (j₁.1 + unitVec j₁.2) :=
    (hf₁.reachable_bypass subset_rfl).mono (openGraphIn_le_openGraph _ _)
  have hbyp₂ : (openGraph (closeBond j₁ ω₁)).Reachable j₂.1 (j₂.1 + unitVec j₂.2) := by
    have hG : openGraphIn (closeBond j₂ ω₂) (latticeCube j₂.1 P.ρB) =
        openGraphIn (closeBond j₁ ω₁) (latticeCube j₂.1 P.ρB) :=
      openGraphIn_congr fun x hx i => (hclose (x, i) (hnear x (hρB₂ hx) i)).symm
    have h := hf₂.reachable_bypass (Q := latticeCube j₂.1 P.ρB) subset_rfl
    rw [hG] at h
    exact h.mono (openGraphIn_le_openGraph _ _)
  have h₃V : infiniteCluster ω₃ = infiniteCluster ω₁ := by
    refine infiniteCluster_eq_of_bypass (ω₀ := closeBond j₁ ω₁) (S := {j₁, j₂})
      (fun bd hbd => ?_) (closeBond_le j₁ ω₁) (fun bd hbd => ?_) fun bd hbd => ?_
    · by_cases h₁ : bd = j₁
      · rw [h₁] at hbd
        simp [closeBond] at hbd
      · by_cases h₂ : bd = j₂
        · rw [h₂]
          exact h₃j₂
        · rw [← h₃agree bd h₁ h₂]
          rwa [closeBond_apply_of_ne h₁] at hbd
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hbd
      exact (h₃agree bd hbd.1 hbd.2).symm
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbd
      rcases hbd with h | h <;> rw [h]
      · exact hbyp₁
      · exact hbyp₂
  have hD₀V₃ : (D₀ : Set (Site d)) ⊆ infiniteCluster ω₃ := by
    rw [h₃V]
    exact hD₀V₁
  have hw₃ : killedPotential ω₃ D₀ P.f = killedPotential ω₂ D₀ P.f :=
    killedPotential_congr_config hD₀b hD₀V₃ hD₀V₂ h₃near P.f
  have hL₃ : ∀ x, laplacian ω₃ (killedPotential ω₂ D₀ P.f) x =
      laplacian ω₂ (killedPotential ω₂ D₀ P.f) x :=
    laplacian_eq_of_eqOn_bondsNear h₃near fun y hy =>
      killedPotential_eq_zero_of_notMem _ fun hyD => hy (hD₀b hyD)
  have hR₃ : reachSites ω₃ P.z b P.S = D₀ :=
    (reachSites_congr fun bd hbd => h₃near bd (mem_bondsNear_natCast_iff.2
      (hbB (mem_bondsNear_natCast_iff.1 hbd)))).trans hR.symm
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  /- The endpoints of `j₂` lie in the reference cluster. -/
  have hcur₂ : A₂ / (D : ℝ) ^ (3 * d) ≤ |bondDiff (killedPotential ω₂ D₀ P.f) j₂| := by
    rw [← hw₂]
    exact hf₂.2.2.2.1
  have hj₂D₀ : j₂.1 ∈ D₀ ∨ j₂.1 + unitVec j₂.2 ∈ D₀ := by
    by_contra h
    push Not at h
    have h0 : bondDiff (killedPotential ω₂ D₀ P.f) j₂ = 0 := by
      simp only [bondDiff, killedPotential_eq_zero_of_notMem P.f h.1,
        killedPotential_eq_zero_of_notMem P.f h.2, sub_zero]
    rw [h0, abs_zero] at hcur₂
    exact absurd hcur₂ (not_le.2 (div_pos hA₂pos (pow_pos hD0 _)))
  have hreach : (openGraph ω₁).Reachable j₂.1 (j₂.1 + unitVec j₂.2) :=
    hbyp₂.mono (openGraph_mono (closeBond_le j₁ ω₁))
  have hx₂V : j₂.1 ∈ infiniteCluster ω₁ := by
    rcases hj₂D₀ with h | h
    · exact hD₀V₁ h
    · exact mem_infiniteCluster_of_reachable hreach (hD₀V₁ h)
  have hy₂V : j₂.1 + unitVec j₂.2 ∈ infiniteCluster ω₁ :=
    mem_infiniteCluster_of_reachable hreach.symm hx₂V
  /- The reference lifts and the lift drops. -/
  obtain ⟨⟨L, hL⟩, L₂, hQ₁⟩ := hl₁.lift j₁.1 hf₁.mem_halfLayer
  obtain ⟨⟨L', hL'⟩, L₂', hQ₂⟩ := hl₁.lift j₂.1 ⟨hx₂V, hf₂.mem_halfLayer.2⟩
  obtain ⟨z', hz'⟩ := hl₁.isCoordinateLift
  obtain ⟨c, hc⟩ := hL.exists_eq_add (by linarith) (hL.isCoordinateLift (by linarith))
    hz'.of_center
  have hdrop : ∀ x y, x ∈ infiniteCluster ω₁ → y ∈ infiniteCluster ω₁ →
      coordinateLift (L 1) x - coordinateLift (L 1) y = P.Φ ω₁ x - P.Φ ω₁ y :=
    fun x y hx hy => by
      rw [hc x hx, hc y hy]
      abel
  have hξ₁ : (D : ℝ) ^ (-β₀) ≤
      ‖coordinateLift (L 1) j₁.1 - coordinateLift (L 1) (j₁.1 + unitVec j₁.2)‖ := by
    rw [hdrop _ _ hf₁.2.1.1 hf₁.2.2.1.1]
    exact hf₁.2.2.2.2.1
  have hagree₂ : ∀ bd ∈ bondsNear j₂.1 ((ρE + 1 : ℕ) : ℝ), ω₁ bd = closeBond j₂ ω₂ bd := by
    intro bd hbd
    have hbd' : bd ∈ bondsNear P.z ((b + 1 : ℕ) : ℝ) :=
      mem_bondsNear_natCast_iff.2 (hbB (hcube₂ (mem_bondsNear_natCast_iff.1 hbd)))
    have hbj : bd ≠ j₁ := by
      intro h
      rw [h] at hbd
      exact notMem_bondsNear_of_bondClass_eq hκ hne (by omega) hbd
    rw [← hclose bd hbd', closeBond_apply_of_ne hbj]
  have hξ₂ : (D : ℝ) ^ (-β₀) / (2 * d) ≤
      ‖coordinateLift (L 1) j₂.1 - coordinateLift (L 1) (j₂.1 + unitVec j₂.2)‖ := by
    rw [hdrop _ _ hx₂V hy₂V]
    exact P.le_norm_liftDrop_of_closeBond hd1 hl₁ hl₂ hf₂ hx₂V hy₂V hρB hρE hagree₂ hβₑ
  /- The dipole relation on `Q_{b+1}(z)` with reference `ω₁`. -/
  have hB : ∀ x ∈ latticeCube P.z (b + 1), x ∈ siteCubeAt P.z (b + 1) :=
    fun x hx => mem_siteCubeAt.2 hx
  have hexit : exitSet ω₁ D₀ ⊆ siteCubeAt P.z (b + 1) := fun x hx => by
    obtain ⟨-, w, hw, hwx⟩ := mem_exitSet.1 hx
    exact hB x (hwx.mem_latticeCube_succ (hD₀b hw))
  obtain ⟨hrel, hzero⟩ := isDipoleRelation_killedPotential_of_two_flips (ω₁ := ω₁) (ω₂ := ω₃)
    hne hf₁.1 h₃j₁ h₁₂ h₃j₂ h₃agree hD₀V₁ hD₀V₃ P.f (fun x hx => hB x (hbB (hD₀b hx))) hexit
    (hB _ (hbB hx₁b)) (hB _ (hbB hy₁b)) (hB _ (hbB hx₂b)) (hB _ (hbB hy₂b))
  set hfun : Site d → ℝ := fun x => laplacian ω₃ (killedPotential ω₃ D₀ P.f) x -
    laplacian ω₁ (killedPotential ω₁ D₀ P.f) x with hhfun
  set E := (siteCubeAt P.z (b + 1)).filter fun x => hfun x ≠ 0 with hE
  /- Where `h ≠ 0`: open neighbours of `D₀` outside `Q_b(z)`, in the reference cluster. -/
  have hEprop : ∀ x, hfun x ≠ 0 → x ∉ latticeCube P.z b ∧ x ∈ infiniteCluster ω₁ := by
    intro x hx
    have hxD : x ∉ D₀ := fun h => hx (hzero x h)
    by_cases h₃ : laplacian ω₃ (killedPotential ω₃ D₀ P.f) x = 0
    · have h₁ : laplacian ω₁ (killedPotential ω₁ D₀ P.f) x ≠ 0 := fun h =>
        hx (by simp only [hhfun, h₃, h, sub_zero])
      obtain ⟨y, hy, hxy⟩ := exists_openAdj_of_laplacian_ne_zero
        (fun y hy => killedPotential_eq_zero_of_notMem P.f hy) hxD h₁
      exact ⟨fun hxb => hxD (mem_reachSites_of_openAdj hy hxy.symm hxb),
        mem_infiniteCluster_of_openAdj (hD₀V₁ hy) hxy.symm⟩
    · obtain ⟨y, hy, hxy⟩ := exists_openAdj_of_laplacian_ne_zero
        (fun y hy => killedPotential_eq_zero_of_notMem P.f hy) hxD h₃
      have hy₃ : y ∈ reachSites ω₃ P.z b P.S := by
        rw [hR₃]
        exact hy
      refine ⟨fun hxb => hxD ?_, ?_⟩
      · rw [← hR₃]
        exact mem_reachSites_of_openAdj hy₃ hxy.symm hxb
      · rw [← h₃V]
        exact mem_infiniteCluster_of_openAdj (hD₀V₃ hy) hxy.symm
  /- `|h| ≤ 16 d D^{-J} A₂` there, by `(flux)` for both completions and `A₁ ≤ A₂`. -/
  have hhbound : ∀ x ∈ E, |hfun x| ≤ 16 * d * ((D : ℝ) ^ passExponent d)⁻¹ * A₂ := by
    intro x hx
    have hxb := (hEprop x (mem_filter.1 hx).2).1
    have e₃ : laplacian ω₃ (killedPotential ω₃ D₀ P.f) x =
        laplacian ω₂ (killedPotential ω₂ (cubeSites ω₂ P.z b) P.f) x := by
      rw [hw₃, hL₃, hw₂]
    have e₁ : laplacian ω₁ (killedPotential ω₁ D₀ P.f) x =
        laplacian ω₁ (killedPotential ω₁ (cubeSites ω₁ P.z b) P.f) x := by
      rw [hw₁]
    have h₁ := hflux₁ x hxb
    have h₂ := hflux₂ x hxb
    have hJ : (0 : ℝ) ≤ 8 * d * ((D : ℝ) ^ passExponent d)⁻¹ := by positivity
    have h₃ := mul_le_mul_of_nonneg_left hA hJ
    have h₄ := abs_sub (laplacian ω₂ (killedPotential ω₂ (cubeSites ω₂ P.z b) P.f) x)
      (laplacian ω₁ (killedPotential ω₁ (cubeSites ω₁ P.z b) P.f) x)
    simp only [hhfun]
    rw [e₃, e₁]
    linarith
  /- Sizes. -/
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hsqrt : Real.sqrt d ≤ d :=
    (Real.sqrt_le_sqrt (by nlinarith : (d : ℝ) ≤ d ^ 2)).trans_eq (Real.sqrt_sq hd0.le)
  have hbR : (b : ℝ) ≤ 2 * D := by exact_mod_cast hbD
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hcard : ((E.card : ℕ) : ℝ) ≤ 7 ^ d * (D : ℝ) ^ d := by
    have h₁ : E.card ≤ (2 * (b + 1) + 1) ^ d :=
      (card_filter_le _ _).trans (card_siteCubeAt _ _).le
    have h₂ : ((2 * (b + 1) + 1 : ℕ) : ℝ) ≤ 7 * D := by
      push_cast
      have : (2 : ℝ) ≤ D := by exact_mod_cast hD
      linarith
    calc ((E.card : ℕ) : ℝ) ≤ ((2 * (b + 1) + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast h₁
      _ ≤ (7 * D) ^ d := pow_le_pow_left₀ (by positivity) h₂ d
      _ = 7 ^ d * (D : ℝ) ^ d := mul_pow _ _ _
  have hER : E ⊆ clusterBall ω₁ j₁.1 (7 * d * D) := by
    intro x hx
    obtain ⟨hxB, hx0⟩ := mem_filter.1 hx
    refine mem_clusterBall.2 ⟨(hEprop x hx0).2, ?_⟩
    have h₁ := dist_toEuclidean_le_of_mem_latticeCube
      (mem_siteCubeAt.1 hxB : x ∈ latticeCube P.z (b + 1))
    have h₂ := dist_toEuclidean_le_of_mem_latticeCube hx₁b
    have h₃ := dist_triangle_right (toEuclidean x) (toEuclidean j₁.1) (toEuclidean P.z)
    have h₄ := mul_le_mul_of_nonneg_right hsqrt (by positivity : (0 : ℝ) ≤ 2 * b + 1)
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
    have h₅ := mul_le_mul_of_nonneg_left (by linarith : (2 : ℝ) * b + 1 ≤ 5 * D) hd0.le
    have h₆ := mul_pos hd0 hD0
    push_cast at h₁
    linarith
  set s := dist (toEuclidean j₂.1) (toEuclidean j₁.1) with hsdef
  have hsD : s ≤ 4 * d * D := by
    have h₁ := dist_toEuclidean_le_of_mem_latticeCube hx₂b
    have h₂ := dist_toEuclidean_le_of_mem_latticeCube hx₁b
    have h₃ := dist_triangle_right (toEuclidean j₂.1) (toEuclidean j₁.1) (toEuclidean P.z)
    have h₄ := mul_le_mul_of_nonneg_right hsqrt hb0
    have h₅ := mul_le_mul_of_nonneg_left hbR hd0.le
    linarith
  /- The lift drop conditions of `(jets)`. -/
  have hC := hL.nonneg
  set K₀ := 4 * C ^ 3 + 8 * C ^ 2 + C + 1 with hK₀
  have hK₀ : 0 ≤ K₀ * T₀ ^ 2 := by positivity
  have hqs : (q : ℝ) ≤ s := le_dist_of_bondClass_eq hκ hne
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hs0 : 0 < s := by linarith
  have hsT : T₀ ≤ s := hTq.trans hqs
  have hξ₁s : 12 * K₀ * T₀ ^ 2 ≤ s *
      ‖coordinateLift (L 1) j₁.1 - coordinateLift (L 1) (j₁.1 + unitVec j₁.2)‖ := by
    have h₁ := mul_le_mul hqs hξ₁ (by positivity) hs0.le
    have h₂ := mul_le_mul_of_nonneg_right (by linarith : (12 : ℝ) ≤ 48 * d) hK₀
    linarith
  have hξ₂s := mul_add_rpow_le (K₀ := K₀) (T₀ := T₀) hs0 (norm_nonneg _)
    (hq8.trans (Real.rpow_le_rpow (by positivity) hqs (by norm_num))) (by
      have h₁ := mul_le_mul hqs hξ₂ (by positivity) hs0.le
      have h₂ : 24 * K₀ * T₀ ^ 2 ≤ (q : ℝ) * ((D : ℝ) ^ (-β₀) / (2 * d)) := by
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        linarith
      exact h₂.trans h₁)
  have hTR : T₀ ≤ 7 * d * D := by
    have h₁ : (q : ℝ) ≤ D := by exact_mod_cast hqD
    have h₂ := le_mul_of_one_le_left hD0.le (by linarith : (1 : ℝ) ≤ 7 * d)
    linarith
  have hc₂ : ((D : ℝ) ^ (3 * d))⁻¹ * A₂ ≤ |-bondDiff (killedPotential ω₃ D₀ P.f) j₂| := by
    rw [abs_neg, hw₃, ← div_eq_inv_mul]
    exact hcur₂
  exact unique_original_of_deletion hd hrel hD₀V₁ hf₁.2.1.1 hf₁.2.2.1.1 hx₂V hy₂V hL hQ₁ hL'
    hQ₂ hT₀ rfl rfl hsdef.symm hsT hsD hξ₁s hξ₂s (fun x hx h0 => mem_filter.2 ⟨hx, h0⟩) hER
    hTR le_rfl hA₂pos (by positivity) hhbound hcard hc₂ le_rfl (hβ₁.trans hξ₂)
    (by exact_mod_cast (by omega : 1 ≤ D)) (four_mul_add_four_le_passExponent d) hlarge

end PassData

end SandpileBall
