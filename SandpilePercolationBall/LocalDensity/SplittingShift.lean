import SandpilePercolationBall.Combinatorics.ThinExtensionTranslate
import SandpilePercolationBall.Combinatorics.ThinExtensionDefs
import SandpilePercolationBall.LocalDensity.StationaryThresholdShift

/-!
# Translation covariance of the perimeter event

Shifting the configuration by a multiple `l k` of the tile side translates every tile index by
`-k`: the infinite cluster, the Laplacian, the sets `𝒴(w, 𝒞)`, their components, the sets `F(𝒳)`
and the boundaries are all translated, while the numbers of boundary bonds, of tiles of `𝒞`
and of cubes are unchanged. Hence `PerimAt` at the root `ρ` for `shiftConfig (l k) ω` is
`PerimAt` at the root `ρ + k` for `ω` (`perimAt_shiftConfig_smul_iff`). The covariance of the
Laplacian is `laplacian_shiftConfig`.

## Main statements

* `tileIndex_add_smul`: `tileIndex l (x + l k) = tileIndex l x + k` for `l ≥ 1`.
* `perimAt_shiftConfig_smul_iff`: translation covariance of `PerimAt`, for `d ≥ 2`, `l ≥ 1`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- Translating a site by `l k` translates its tile index by `k`. -/
theorem tileIndex_add_smul {l : ℕ} (hl : 0 < l) (x k : Site d) :
    tileIndex l (x + (l : ℤ) • k) = tileIndex l x + k := by
  funext i
  simp only [tileIndex_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.add_mul_ediv_left _ _ (by exact_mod_cast hl.ne')

private theorem mem_image_add_neg_iff_shift {M : Finset (Site d)} {k τ : Site d} :
    τ ∈ M.image (· + -k) ↔ τ + k ∈ M := by
  constructor
  · rintro h
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h
    simpa using ha
  · intro h
    exact mem_image.2 ⟨τ + k, h, by simp⟩

private theorem card_filter_image_add_neg_shift (C A : Finset (Site d)) (k : Site d) :
    #{a ∈ C.image (· + -k) | a ∈ A.image (· + -k)} = #{a ∈ C | a ∈ A} := by
  have h : {a ∈ C.image (· + -k) | a ∈ A.image (· + -k)} = {a ∈ C | a ∈ A}.image (· + -k) := by
    ext a
    simp only [mem_filter, mem_image_add_neg_iff_shift]
  rw [h, card_image_of_injective _ (add_left_injective _)]

variable {l : ℕ} {ω : Config d}

private theorem markedTiles_shift (hl : 0 < l) (w : Site d → ℝ) (S A : Finset (Site d))
    (k : Site d) :
    markedTiles l (fun x => w (x + (l : ℤ) • k)) (S.image (· + -((l : ℤ) • k))) (A.image (· + -k))
      = (markedTiles l w S A).image (· + -k) := by
  ext τ
  rw [mem_image_add_neg_iff_shift, mem_markedTiles, mem_markedTiles, mem_image_add_neg_iff_shift]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro ⟨x, hx, hwx, rfl⟩
    refine ⟨x + (l : ℤ) • k, mem_image_add_neg_iff_shift.1 hx, hwx, ?_⟩
    rw [tileIndex_add_smul hl]
  · rintro ⟨y, hy, hwy, hyτ⟩
    refine ⟨y + -((l : ℤ) • k), mem_image_of_mem _ hy, by simpa using hwy, ?_⟩
    have h := tileIndex_add_smul hl (y + -((l : ℤ) • k)) k
    rw [neg_add_cancel_right, hyτ] at h
    exact (add_right_cancel h).symm

/-- One direction of the covariance of the first line. -/
private theorem perimLineOne_of_shiftConfig (hd : 2 ≤ d) (hl : 0 < l) {ρ k : Site d} {n : ℕ}
    {C₁ Cstar : ℝ} (H : PerimLineOne (shiftConfig ((l : ℤ) • k) ω) l ρ n C₁ Cstar) :
    PerimLineOne ω l (ρ + k) n C₁ Cstar := by
  intro w S A τ hSV hS hA hn hc hnear
  set v : Site d := (l : ℤ) • k with hv
  have hcomp : markedComponent l (fun x => w (x + v)) (S.image (· + -v)) (A.image (· + -k))
      (τ + -k) = (markedComponent l w S A τ).image (· + -k) := by
    unfold markedComponent
    rw [markedTiles_shift hl, componentFor_supAdj_image_add]
  have hF := filledThickening_image_add hd (markedComponent l w S A τ) (-k)
  have hN := card_edgeBoundary_image_add (filledThickening (markedComponent l w S A τ)) (-k)
  have key := H (fun x => w (x + v)) (S.image (· + -v)) (A.image (· + -k)) (τ + -k)
    (fun x hx => mem_infiniteCluster_shiftConfig.2 (hSV (by
      simpa using mem_image_add_neg_iff_shift.1 hx)))
    (fun x hx => hS _ fun h => hx (mem_image_add_neg_iff_shift.2 h))
    (fun x hx => by
      rw [laplacian_shiftConfig] at hx
      have h := hA _ hx
      rw [tileIndex_add_smul hl] at h
      exact mem_image_add_neg_iff_shift.2 h)
    (by rw [hcomp, hF, hN]; exact hn)
    (by
      obtain ⟨c, hc, hcρ⟩ := hc
      refine ⟨c + -k, by rw [hcomp]; exact mem_image_of_mem _ hc, fun i => ?_⟩
      rw [hcomp, hF, hN]
      have h := hcρ i
      simp only [Pi.add_apply, Pi.neg_apply] at h ⊢
      rwa [show c i + -k i - ρ i = c i - (ρ i + k i) by ring])
    (by
      intro a ha haA
      rw [hcomp] at ha ⊢
      rw [hF]
      have ha' := mem_image_add_neg_iff_shift.1 ha
      obtain ⟨b, hb, hab⟩ := hnear (a + k) ha' (mem_image_add_neg_iff_shift.1 haA)
      refine ⟨(b.1 + -k, b.2), mem_edgeBoundary_image_add.2 (by simpa using hb), fun i => ?_⟩
      have h := hab i
      simp only [Pi.add_apply, Pi.neg_apply] at h ⊢
      rwa [show a i - (b.1 i + -k i) = a i + k i - b.1 i by ring])
  rw [hcomp, hF, hN, card_filter_image_add_neg_shift] at key
  exact key

private theorem cubeTiles_image_add_neg_shift (Y : Finset (Site d)) (M : ℕ) (k : Site d) :
    cubeTiles (Y.image (· + -k)) M = (cubeTiles Y M).image (· + -k) := by
  ext τ
  rw [mem_image_add_neg_iff_shift, mem_cubeTiles, mem_cubeTiles]
  constructor
  · rintro ⟨y', hy', hτ⟩
    refine ⟨y' + k, mem_image_add_neg_iff_shift.1 hy', fun i => ?_⟩
    simpa [add_sub_add_right_eq_sub] using hτ i
  · rintro ⟨y, hy, hτ⟩
    refine ⟨y + -k, mem_image_of_mem _ hy, fun i => ?_⟩
    have h := hτ i
    simp only [Pi.add_apply, Pi.neg_apply] at h ⊢
    rwa [show τ i - (y i + -k i) = τ i + k i - y i by ring]

/-- One direction of the covariance of the second line. -/
private theorem perimLineTwo_of_shiftConfig (hd : 2 ≤ d) (hl : 0 < l) {ρ k : Site d} {n : ℕ}
    {C₂ Cstar : ℝ} (H : PerimLineTwo (shiftConfig ((l : ℤ) • k) ω) l ρ n C₂ Cstar) :
    PerimLineTwo ω l (ρ + k) n C₂ Cstar := by
  intro w S Y M τ hSV hS hM hrow hgap hA hn hc
  set v : Site d := (l : ℤ) • k with hv
  have hcomp : markedComponent l (fun x => w (x + v)) (S.image (· + -v))
      (cubeTiles (Y.image (· + -k)) M) (τ + -k) =
      (markedComponent l w S (cubeTiles Y M) τ).image (· + -k) := by
    unfold markedComponent
    rw [cubeTiles_image_add_neg_shift, markedTiles_shift hl, componentFor_supAdj_image_add]
  have hF := filledThickening_image_add hd (markedComponent l w S (cubeTiles Y M) τ) (-k)
  have hN := card_edgeBoundary_image_add
    (filledThickening (markedComponent l w S (cubeTiles Y M) τ)) (-k)
  have key := H (fun x => w (x + v)) (S.image (· + -v)) (Y.image (· + -k)) M (τ + -k)
    (fun x hx => mem_infiniteCluster_shiftConfig.2 (hSV (by
      simpa using mem_image_add_neg_iff_shift.1 hx)))
    (fun x hx => hS _ fun h => hx (mem_image_add_neg_iff_shift.2 h)) hM
    (fun y hy y' hy' i hi => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      obtain ⟨a', ha', rfl⟩ := mem_image.1 hy'
      simp only [Pi.add_apply, Pi.neg_apply, hrow a ha a' ha' i hi])
    (fun y hy y' hy' hne => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
      obtain ⟨a', ha', rfl⟩ := mem_image.1 hy'
      obtain ⟨i, hi⟩ := hgap a ha a' ha' fun h => hne (h ▸ rfl)
      refine ⟨i, ?_⟩
      simp only [Pi.add_apply, Pi.neg_apply]
      rwa [show a i + -k i - (a' i + -k i) = a i - a' i by ring])
    (fun x hx => by
      rw [laplacian_shiftConfig] at hx
      have h := hA _ hx
      rw [tileIndex_add_smul hl] at h
      rw [cubeTiles_image_add_neg_shift]
      exact mem_image_add_neg_iff_shift.2 h)
    (by rw [hcomp, hF, hN]; exact hn)
    (by
      obtain ⟨c, hc, hcρ⟩ := hc
      refine ⟨c + -k, by rw [hcomp]; exact mem_image_of_mem _ hc, fun i => ?_⟩
      rw [hcomp, hF, hN]
      have h := hcρ i
      simp only [Pi.add_apply, Pi.neg_apply] at h ⊢
      rwa [show c i + -k i - ρ i = c i - (ρ i + k i) by ring])
  rw [hcomp, hF, hN, card_filter_image_add_neg_shift] at key
  exact key

private theorem perimAt_of_shiftConfig_smul (hd : 2 ≤ d) (hl : 0 < l) {ρ k : Site d} {n : ℕ}
    {C₁ C₂ Cstar : ℝ} (H : PerimAt (shiftConfig ((l : ℤ) • k) ω) l ρ n C₁ C₂ Cstar) :
    PerimAt ω l (ρ + k) n C₁ C₂ Cstar :=
  ⟨perimLineOne_of_shiftConfig hd hl H.lineOne, perimLineTwo_of_shiftConfig hd hl H.lineTwo⟩

/-- **Translation covariance of `PerimAt`.** For `d ≥ 2` and `l ≥ 1`, `PerimAt` holds at the root
`ρ` for the configuration shifted by `l k` exactly when it holds at the root `ρ + k` for the
original configuration. -/
theorem perimAt_shiftConfig_smul_iff (hd : 2 ≤ d) (hl : 0 < l) (ρ k : Site d) (n : ℕ)
    (C₁ C₂ Cstar : ℝ) :
    PerimAt (shiftConfig ((l : ℤ) • k) ω) l ρ n C₁ C₂ Cstar ↔
      PerimAt ω l (ρ + k) n C₁ C₂ Cstar := by
  refine ⟨perimAt_of_shiftConfig_smul hd hl, fun H => ?_⟩
  have hω : shiftConfig ((l : ℤ) • -k) (shiftConfig ((l : ℤ) • k) ω) = ω := by
    funext b
    simp only [shiftConfig, smul_neg, add_assoc, neg_add_cancel, add_zero]
  rw [← hω] at H
  have h := perimAt_of_shiftConfig_smul hd hl H
  rwa [add_neg_cancel_right] at h

end SandpileBall
