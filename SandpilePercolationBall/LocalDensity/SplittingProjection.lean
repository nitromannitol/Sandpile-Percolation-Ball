import SandpilePercolationBall.Combinatorics.Isoperimetry

/-!
# Transverse exits of separated slabs

Let `T j ⊆ F` be finite sets of sites of `ℤ^d`, `d ≥ 2`, each contained in a box of radius `h`,
with the centers of the boxes separated by more than `2h` in the first coordinate. Then the
edge boundary of `F` has at least `2 ∑ⱼ |T j| / (2h + 1)` bonds.

## Main statements

* `SandpileBall.two_mul_sum_card_le_mul_card_edgeBoundary`:
  `2 ∑_{j ∈ J} |T j| ≤ (2h + 1) |∂F|`.

## Proof

Let `π` be the projection along the second direction `e₁`. Each fiber of `π` on `T j` lies on
a line parallel to `e₁` inside a box of radius `h`, so it has at most `2h + 1` points and
`|T j| ≤ (2h + 1) |π(T j)|`. The projection keeps the first coordinate, so the images
`π(T j)` are pairwise disjoint subsets of `π(F)`. Finally each line parallel to `e₁` meeting
`F` carries two boundary bonds in direction `e₁`: `2 |π(F)| ≤ |∂F|`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- A fiber of the projection along `e_{i₁}` inside a box of radius `h` has at most `2h + 1`
points. -/
private theorem card_le_mul_card_image_update_of_subset_box {i₁ : Fin d} {T : Finset (Site d)}
    {z : Site d} {h : ℕ} (hT : T ⊆ boxFinsetAt z h) :
    #T ≤ (2 * h + 1) * #(T.image fun x => Function.update x i₁ 0) := by
  refine card_le_mul_card_image _ _ fun a _ => le_trans
    (card_le_card_of_injOn (t := Icc (z i₁ - h) (z i₁ + h)) (fun x => x i₁) ?_ ?_) ?_
  · intro x hx
    have hx' := abs_le.1 ((mem_boxFinsetAt.1 (hT (mem_filter.1 hx).1)) i₁)
    exact mem_Icc.2 ⟨by linarith, by linarith⟩
  · intro x hx y hy hxy
    have hxa := (mem_filter.1 hx).2
    have hya := (mem_filter.1 hy).2
    funext k
    by_cases hk : k = i₁
    · rw [hk]
      exact hxy
    · simpa [Function.update_of_ne hk] using congrFun (hxa.trans hya.symm) k
  · rw [Int.card_Icc]
    omega

/-- The general form of `two_mul_sum_card_le_mul_card_edgeBoundary`, for two distinct
directions `i₀` (separation) and `i₁` (projection). -/
private theorem two_mul_sum_card_le_mul_card_edgeBoundary_aux {i₀ i₁ : Fin d} (hi : i₀ ≠ i₁)
    {ι : Type*} {J : Finset ι} {T : ι → Finset (Site d)} {c : ι → Site d} {h : ℕ}
    {F : Finset (Site d)} (hTF : ∀ j ∈ J, T j ⊆ F) (hTc : ∀ j ∈ J, T j ⊆ boxFinsetAt (c j) h)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' → 2 * (h : ℤ) < |c j i₀ - c j' i₀|) :
    2 * ∑ j ∈ J, #(T j) ≤ (2 * h + 1) * #(edgeBoundary F) := by
  set π : Site d → Site d := fun x => Function.update x i₁ 0
  have hπ₀ : ∀ x, π x i₀ = x i₀ := fun x => Function.update_of_ne hi _ _
  have hdisj : (J : Set ι).PairwiseDisjoint fun j => (T j).image π := by
    intro j hj j' hj' hne
    rw [Function.onFun, disjoint_left]
    intro y hy hy'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    obtain ⟨x', hx', hxx'⟩ := mem_image.1 hy'
    have h₁ := abs_le.1 ((mem_boxFinsetAt.1 (hTc j hj hx)) i₀)
    have h₂ := abs_le.1 ((mem_boxFinsetAt.1 (hTc j' hj' hx')) i₀)
    have h₃ : x' i₀ = x i₀ := by rw [← hπ₀ x', hxx', hπ₀]
    have h₄ := hsep j hj j' hj' hne
    rw [lt_abs] at h₄
    omega
  have hsub : J.biUnion (fun j => (T j).image π) ⊆ F.image π := by
    intro y hy
    obtain ⟨j, hj, hy⟩ := mem_biUnion.1 hy
    exact image_subset_image (hTF j hj) hy
  have hsum : ∑ j ∈ J, #((T j).image π) ≤ #(F.image π) := by
    rw [← card_biUnion hdisj]
    exact card_le_card hsub
  have hF : 2 * #(F.image π) ≤ #(edgeBoundary F) :=
    (two_mul_card_image_update_le F i₁).trans (card_le_card (edgeBoundaryIn_subset F {i₁}))
  calc 2 * ∑ j ∈ J, #(T j) ≤ 2 * ∑ j ∈ J, (2 * h + 1) * #((T j).image π) := by
        gcongr with j hj
        exact card_le_mul_card_image_update_of_subset_box (hTc j hj)
    _ = (2 * h + 1) * (2 * ∑ j ∈ J, #((T j).image π)) := by
        rw [← mul_sum]
        ring
    _ ≤ (2 * h + 1) * #(edgeBoundary F) := by
        gcongr
        omega

/-- **Transverse exits of separated slabs.** For `d ≥ 2`, let `T j ⊆ F` (`j ∈ J`) be finite sets
of sites with `T j` in the box of radius `h` about `c j`, the centers being separated in the
first coordinate by more than `2h`. Then `2 ∑_{j ∈ J} #(T j) ≤ (2h + 1) #(∂F)`. -/
theorem two_mul_sum_card_le_mul_card_edgeBoundary (hd : 2 ≤ d) {ι : Type*} {J : Finset ι}
    {T : ι → Finset (Site d)} {c : ι → Site d} {h : ℕ} {F : Finset (Site d)}
    (hTF : ∀ j ∈ J, T j ⊆ F) (hTc : ∀ j ∈ J, T j ⊆ boxFinsetAt (c j) h)
    (hsep : ∀ j ∈ J, ∀ j' ∈ J, j ≠ j' →
      2 * (h : ℤ) < |c j ⟨0, by omega⟩ - c j' ⟨0, by omega⟩|) :
    2 * ∑ j ∈ J, #(T j) ≤ (2 * h + 1) * #(edgeBoundary F) :=
  two_mul_sum_card_le_mul_card_edgeBoundary_aux (i₀ := ⟨0, by omega⟩) (i₁ := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) hTF hTc hsep

end SandpileBall
