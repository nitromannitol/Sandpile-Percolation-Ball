import SandpilePercolationBall.Combinatorics.FilledThickening

/-!
# Selecting separated boundary bonds

Let `F` be a finite set of sites of `ℤ^d` (in the application, the filled thickening of a
component of marked tiles) with `N` boundary bonds. Each boundary bond is oriented from its inner
endpoint (`innerEnd F`, in `F`) to its outer endpoint. Given a set of *bad* sites (non-regular
tiles) that is sparse among the inner endpoints, and a set of *near* sites (sites close to allowed
tiles) that is the inner endpoint of few boundary bonds, at least half the boundary bonds have a
good inner endpoint, and a fixed proportion of the boundary bonds can be selected with good and
pairwise well-separated inner endpoints.

## Main statements

* `SandpileBall.card_filter_innerEnd_eq_le`: each site is the inner endpoint of at most `2d`
  bonds; hence `N ≤ 2d #(inner endpoints)`
  (`SandpileBall.card_le_two_mul_card_image_innerEnd`).
* `SandpileBall.IsConnectedFor.supAdj_image_innerEnd`: the inner endpoints of a
  plaquette-connected set of bonds are connected for sup-distance adjacency of range one.
* `SandpileBall.card_filter_innerEnd_near_le`: proximity cost of one site; at most
  `2d (2K+1)^d` bonds have their inner endpoint within sup distance `K` of a given site.
* `SandpileBall.exists_subset_good_pairwise_supSeparated`: the abstract selection by packing.
* `SandpileBall.exists_separated_boundary_bonds`: selection with an abstract proximity budget
  `P`, when `4P ≤ N`.
* `SandpileBall.exists_separated_boundary_bonds_far`,
  `SandpileBall.exists_separated_boundary_bonds_far_of_le_mul`: selection far from a set `A` of
  allowed tiles, when `8d (2K+1)^d #A ≤ N` and the bad inner endpoints number at most `εN` with
  `8dε ≤ 1`.

In each case the selected family has exactly `⌊N / (4d (2K₀+1)^d)⌋` bonds whose inner endpoints
are pairwise at sup distance greater than `K₀`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Fibres of the inner endpoint map -/

section Fibres

private theorem unitVec_apply (i k : Fin d) : unitVec i k = if k = i then 1 else 0 :=
  Pi.single_apply i 1 k

private theorem card_boxFinsetAt' (z : Site d) (r : ℕ) :
    #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- Each site is the inner endpoint of at most `2d` bonds: the `d` bonds based at it and the `d`
bonds ending at it. -/
theorem card_filter_innerEnd_eq_le (F : Finset (Site d)) (E : Finset (Bond d)) (x : Site d) :
    #{b ∈ E | innerEnd F b = x} ≤ 2 * d := by
  calc #{b ∈ E | innerEnd F b = x}
      ≤ #((univ.image fun i : Fin d => (x, i)) ∪
          univ.image fun i : Fin d => (x - unitVec i, i)) := by
        refine card_le_card fun b hb => ?_
        obtain ⟨-, hbx⟩ := mem_filter.1 hb
        obtain ⟨y, i⟩ := b
        unfold innerEnd at hbx
        split_ifs at hbx
        · subst hbx
          exact mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩)
        · exact mem_union_right _ (mem_image.2 ⟨i, mem_univ _, by rw [← hbx, add_sub_cancel_right]⟩)
    _ ≤ d + d := (card_union_le _ _).trans
        (add_le_add (card_image_le.trans (by simp)) (card_image_le.trans (by simp)))
    _ = 2 * d := by ring

/-- At most `2d #U` bonds of `E` have their inner endpoint in `U`. -/
theorem card_filter_innerEnd_mem_le (F : Finset (Site d)) (E : Finset (Bond d))
    (U : Finset (Site d)) : #{b ∈ E | innerEnd F b ∈ U} ≤ 2 * d * #U := by
  calc #{b ∈ E | innerEnd F b ∈ U}
      ≤ 2 * d * #({b ∈ E | innerEnd F b ∈ U}.image (innerEnd F)) :=
        card_le_mul_card_image _ _ fun x _ => card_filter_innerEnd_eq_le F _ x
    _ ≤ 2 * d * #U := by
        gcongr
        intro x hx
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
        exact (mem_filter.1 hb).2

/-- A set of bonds has at most `2d` times as many members as inner endpoints. In particular the
number `N` of boundary bonds of `F` is at most `2d` times the number of their inner endpoints. -/
theorem card_le_two_mul_card_image_innerEnd (F : Finset (Site d)) (E : Finset (Bond d)) :
    #E ≤ 2 * d * #(E.image (innerEnd F)) :=
  card_le_mul_card_image _ _ fun x _ => card_filter_innerEnd_eq_le F E x

/-- **Proximity cost of one site.** At most `2d (2K+1)^d` bonds of `E` have their inner endpoint
within sup distance `K` of the site `a`. -/
theorem card_filter_innerEnd_near_le (F : Finset (Site d)) (E : Finset (Bond d)) (a : Site d)
    (K : ℕ) : #{b ∈ E | ∀ i, |innerEnd F b i - a i| ≤ K} ≤ 2 * d * (2 * K + 1) ^ d := by
  rw [← card_boxFinsetAt' a K]
  refine le_trans (card_le_card fun b hb => ?_) (card_filter_innerEnd_mem_le F E _)
  obtain ⟨hbE, hb⟩ := mem_filter.1 hb
  exact mem_filter.2 ⟨hbE, mem_boxFinsetAt.2 hb⟩

/-- **Proximity cost of a set of sites.** At most `2d (2K+1)^d #A` bonds of `E` have their inner
endpoint within sup distance `K` of a point of `A`. -/
theorem card_filter_innerEnd_near_set_le (F : Finset (Site d)) (E : Finset (Bond d))
    (A : Finset (Site d)) (K : ℕ) :
    #{b ∈ E | ∃ a ∈ A, ∀ i, |innerEnd F b i - a i| ≤ K} ≤ 2 * d * (2 * K + 1) ^ d * #A := by
  calc #{b ∈ E | ∃ a ∈ A, ∀ i, |innerEnd F b i - a i| ≤ K}
      ≤ #{b ∈ E | innerEnd F b ∈ A.biUnion fun a => boxFinsetAt a K} := by
        refine card_le_card fun b hb => ?_
        obtain ⟨hbE, a, ha, hb⟩ := mem_filter.1 hb
        exact mem_filter.2 ⟨hbE, mem_biUnion.2 ⟨a, ha, mem_boxFinsetAt.2 hb⟩⟩
    _ ≤ 2 * d * #(A.biUnion fun a => boxFinsetAt a K) := card_filter_innerEnd_mem_le F E _
    _ ≤ 2 * d * ((2 * K + 1) ^ d * #A) := by
        gcongr
        refine card_biUnion_le.trans ?_
        rw [sum_congr rfl fun a _ => card_boxFinsetAt' a K, sum_const, smul_eq_mul, mul_comm]
    _ = 2 * d * (2 * K + 1) ^ d * #A := by ring

end Fibres

/-! ### Connectivity of the inner endpoints -/

section Connectivity

/-- For distinct directions `i, j`, the endpoints of the bonds of the unit square `(x; i, j)` lie
in the unit cube with lowest corner `x`. -/
private theorem innerEnd_mem_unitCube {x : Site d} {i j : Fin d} (hij : i ≠ j) {b : Bond d}
    (hb : b ∈ squareBonds x i j) (F : Finset (Site d)) (k : Fin d) :
    x k ≤ innerEnd F b k ∧ innerEnd F b k ≤ x k + 1 := by
  have hi : 0 ≤ unitVec i k ∧ unitVec i k ≤ 1 := by
    rw [unitVec_apply]
    split_ifs <;> simp
  have hj : 0 ≤ unitVec j k ∧ unitVec j k ≤ 1 := by
    rw [unitVec_apply]
    split_ifs <;> simp
  have hij' : unitVec i k + unitVec j k ≤ 1 := by
    rw [unitVec_apply, unitVec_apply]
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hij
    all_goals simp
  rcases mem_squareBonds.1 hb with rfl | rfl | rfl | rfl <;> unfold innerEnd <;> split_ifs <;>
    simp only [Pi.add_apply] <;> omega

/-- Inner endpoints of plaquette-adjacent bonds are at sup distance at most one. -/
theorem abs_innerEnd_sub_le_one_of_plaquetteAdj {b b' : Bond d} (h : PlaquetteAdj b b')
    (F : Finset (Site d)) (k : Fin d) : |innerEnd F b k - innerEnd F b' k| ≤ 1 := by
  obtain ⟨-, x, i, j, hij, hb, hb'⟩ := h
  have h₁ := innerEnd_mem_unitCube hij hb F k
  have h₂ := innerEnd_mem_unitCube hij hb' F k
  rw [abs_le]
  constructor <;> omega

/-- **The inner endpoints are connected.** The inner endpoints of a plaquette-connected set of
bonds form a set connected for sup-distance adjacency of range one. -/
theorem IsConnectedFor.supAdj_image_innerEnd {E : Finset (Bond d)}
    (hE : IsConnectedFor PlaquetteAdj E) (F : Finset (Site d)) :
    IsConnectedFor (supAdj 1) (E.image (innerEnd F)) := by
  have key : ∀ b c, Relation.ReflTransGen (fun a b => a ∈ E ∧ b ∈ E ∧ PlaquetteAdj a b) b c →
      Relation.ReflTransGen (fun u v => u ∈ E.image (innerEnd F) ∧ v ∈ E.image (innerEnd F) ∧
        supAdj 1 u v) (innerEnd F b) (innerEnd F c) := by
    intro b c h
    induction h with
    | refl => exact .refl
    | @tail c e _ hce ih =>
      by_cases heq : innerEnd F c = innerEnd F e
      · rwa [← heq]
      · exact ih.tail ⟨mem_image_of_mem _ hce.1, mem_image_of_mem _ hce.2.1, heq,
          fun k => by exact_mod_cast abs_innerEnd_sub_le_one_of_plaquetteAdj hce.2.2 F k⟩
  intro u hu v hv
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hu
  obtain ⟨b', hb', rfl⟩ := mem_image.1 hv
  exact key b b' (hE b hb b' hb')

/-- The inner endpoints of the boundary bonds of the filled thickening of `C` lie in the
thickening of `C`. -/
theorem image_innerEnd_subset_thicken (C : Finset (Site d)) :
    (edgeBoundary (filledThickening C)).image (innerEnd (filledThickening C)) ⊆ thicken C := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hx
  exact innerEnd_mem_thicken hb

/-- **The inner endpoints of the boundary of a filled thickening.** For `d ≥ 2` and `C` connected
for sup-distance adjacency of range two, the inner endpoints of the boundary bonds of the filled
thickening of `C` form a set connected for sup-distance adjacency of range one. -/
theorem isConnectedFor_supAdj_image_innerEnd_filledThickening (hd : 2 ≤ d)
    {C : Finset (Site d)} (hC : IsConnectedFor (supAdj 2) C) :
    IsConnectedFor (supAdj 1)
      ((edgeBoundary (filledThickening C)).image (innerEnd (filledThickening C))) :=
  (isConnectedFor_plaquetteAdj_edgeBoundary_filledThickening hd hC).supAdj_image_innerEnd _

end Connectivity

/-! ### Selection -/

section Selection

/-- Separation of two sites is decidable: it asks for one of finitely many coordinates. -/
instance decidableRelSupSeparated (D : ℕ) : DecidableRel (SupSeparated (d := d) D) :=
  fun x y => inferInstanceAs (Decidable (∃ i, (D : ℤ) < |x i - y i|))

/-- If at most a quarter of the members of `E` are bad and at most a quarter are near, then at
least half of them are neither bad nor near. -/
theorem card_le_two_mul_card_filter_not_and_not {α : Type*} (E : Finset α) (bad near : α → Prop)
    [DecidablePred bad] [DecidablePred near] (hbad : 4 * #{b ∈ E | bad b} ≤ #E)
    (hnear : 4 * #{b ∈ E | near b} ≤ #E) : #E ≤ 2 * #{b ∈ E | ¬bad b ∧ ¬near b} := by
  classical
  have h₁ : #{b ∈ E | bad b ∨ near b} ≤ #{b ∈ E | bad b} + #{b ∈ E | near b} := by
    rw [filter_or]
    exact card_union_le _ _
  have h₂ := card_filter_add_card_filter_not (s := E) (fun b => bad b ∨ near b)
  have h₃ : {b ∈ E | ¬(bad b ∨ near b)} = {b ∈ E | ¬bad b ∧ ¬near b} := by
    simp only [not_or]
  rw [h₃] at h₂
  omega

/-- **Selection by packing.** Let `ι` map the finite set `E` of bonds to sites, with fibres of
size at most `m`, and suppose that at least half the bonds of `E` are good. Then for every `K₀`
some `⌊#E / (2m (2K₀+1)^d)⌋` good bonds of `E` have images pairwise at sup distance greater than
`K₀`. -/
theorem exists_subset_good_pairwise_supSeparated {ι : Bond d → Site d} {E : Finset (Bond d)}
    {m : ℕ} (hm : ∀ x, #{b ∈ E | ι b = x} ≤ m) (good : Bond d → Prop) [DecidablePred good]
    (hgood : #E ≤ 2 * #{b ∈ E | good b}) (K₀ : ℕ) :
    ∃ J ⊆ E, #J = #E / (2 * m * (2 * K₀ + 1) ^ d) ∧ (∀ b ∈ J, good b) ∧
      (J : Set (Bond d)).Pairwise fun b b' => SupSeparated K₀ (ι b) (ι b') := by
  classical
  set G := {b ∈ E | good b}
  have hG : #G ≤ m * #(G.image ι) := card_le_mul_card_image _ _ fun x _ =>
    (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hm x)
  obtain ⟨S, hSI, hSsep, hScard⟩ := exists_subset_pairwise_supSeparated K₀ (G.image ι)
  have hsurj : Set.SurjOn ι (↑G : Set (Bond d)) (↑S : Set (Site d)) := fun s hs => by
    obtain ⟨b, hb, rfl⟩ := mem_image.1 (hSI (mem_coe.1 hs))
    exact ⟨b, mem_coe.2 hb, rfl⟩
  obtain ⟨J, hJG, hJinj, hJS⟩ := exists_subset_injOn_image_eq_of_surjOn (f := ι)
    (↑G : Set (Bond d)) S hsurj
  have hJcard : #J = #S := by rw [← hJS, card_image_of_injOn hJinj]
  have hle : #E / (2 * m * (2 * K₀ + 1) ^ d) ≤ #J := by
    refine Nat.div_le_of_le_mul ?_
    rw [hJcard]
    calc #E ≤ 2 * #G := hgood
      _ ≤ 2 * (m * #(G.image ι)) := by gcongr
      _ ≤ 2 * (m * (#S * (2 * K₀ + 1) ^ d)) := by gcongr
      _ = 2 * m * (2 * K₀ + 1) ^ d * #S := by ring
  obtain ⟨J', hJ'J, hJ'card⟩ := exists_subset_card_eq hle
  have hJ'G : ∀ b ∈ J', b ∈ G := fun b hb => mem_coe.1 (hJG (mem_coe.2 (hJ'J hb)))
  refine ⟨J', fun b hb => (mem_filter.1 (hJ'G b hb)).1, hJ'card,
    fun b hb => (mem_filter.1 (hJ'G b hb)).2, ?_⟩
  intro b hb b' hb' hne
  have hι : ι b ≠ ι b' := fun h => hne (hJinj (mem_coe.2 (hJ'J hb)) (mem_coe.2 (hJ'J hb')) h)
  have hbS : ι b ∈ S := hJS ▸ mem_image_of_mem ι (hJ'J hb)
  have hb'S : ι b' ∈ S := hJS ▸ mem_image_of_mem ι (hJ'J hb')
  exact hSsep (mem_coe.2 hbS) (mem_coe.2 hb'S) hι

variable (F : Finset (Site d))

/-- **Selection of boundary bonds, abstract proximity budget.** Let `F` be a finite set of sites
with `N` boundary bonds. Suppose that the bad sites among the inner endpoints number at most
`N / (8d)`, and that at most `P` boundary bonds have a near inner endpoint, where `4P ≤ N`. Then
at least half the boundary bonds have an inner endpoint that is neither bad nor near, and some
`⌊N / (4d (2K₀+1)^d)⌋` of these have pairwise `K₀`-separated inner endpoints. -/
theorem exists_separated_boundary_bonds (bad near : Site d → Prop) [DecidablePred bad]
    [DecidablePred near] (K₀ P : ℕ)
    (hbad : 8 * d * #{x ∈ (edgeBoundary F).image (innerEnd F) | bad x} ≤ #(edgeBoundary F))
    (hP : #{b ∈ edgeBoundary F | near (innerEnd F b)} ≤ P) (hN : 4 * P ≤ #(edgeBoundary F)) :
    #(edgeBoundary F) ≤
        2 * #{b ∈ edgeBoundary F | ¬bad (innerEnd F b) ∧ ¬near (innerEnd F b)} ∧
      ∃ J ⊆ edgeBoundary F, #J = #(edgeBoundary F) / (4 * d * (2 * K₀ + 1) ^ d) ∧
        (∀ b ∈ J, ¬bad (innerEnd F b) ∧ ¬near (innerEnd F b)) ∧
        (J : Set (Bond d)).Pairwise fun b b' => SupSeparated K₀ (innerEnd F b) (innerEnd F b') := by
  classical
  set E := edgeBoundary F
  have hbad' : #{b ∈ E | bad (innerEnd F b)} ≤
      2 * d * #{x ∈ E.image (innerEnd F) | bad x} :=
    le_trans (card_le_card fun b hb => by
      obtain ⟨hbE, hb⟩ := mem_filter.1 hb
      exact mem_filter.2 ⟨hbE, mem_filter.2 ⟨mem_image_of_mem _ hbE, hb⟩⟩)
      (card_filter_innerEnd_mem_le F E _)
  have hgood := card_le_two_mul_card_filter_not_and_not E (fun b => bad (innerEnd F b))
    (fun b => near (innerEnd F b)) (by nlinarith) (by omega)
  refine ⟨hgood, ?_⟩
  have h := exists_subset_good_pairwise_supSeparated (card_filter_innerEnd_eq_le F E)
    (fun b => ¬bad (innerEnd F b) ∧ ¬near (innerEnd F b)) hgood K₀
  rwa [show 2 * (2 * d) = 4 * d by ring] at h

/-- **Selection of boundary bonds far from the allowed tiles.** Let `F` be a finite set of sites
with `N` boundary bonds and `A` a finite set of allowed sites. Suppose that the bad sites among
the inner endpoints number at most `N / (8d)` and that `8d (2K+1)^d #A ≤ N`. Then at least half
the boundary bonds have a good inner endpoint at sup distance greater than `K` from `A`, and some
`⌊N / (4d (2K₀+1)^d)⌋` of these have pairwise `K₀`-separated inner endpoints. -/
theorem exists_separated_boundary_bonds_far (bad : Site d → Prop) [DecidablePred bad]
    (A : Finset (Site d)) (K K₀ : ℕ)
    (hbad : 8 * d * #{x ∈ (edgeBoundary F).image (innerEnd F) | bad x} ≤ #(edgeBoundary F))
    (hA : 8 * d * (2 * K + 1) ^ d * #A ≤ #(edgeBoundary F)) :
    #(edgeBoundary F) ≤ 2 * #{b ∈ edgeBoundary F |
        ¬bad (innerEnd F b) ∧ ∀ a ∈ A, SupSeparated K (innerEnd F b) a} ∧
      ∃ J ⊆ edgeBoundary F, #J = #(edgeBoundary F) / (4 * d * (2 * K₀ + 1) ^ d) ∧
        (∀ b ∈ J, ¬bad (innerEnd F b) ∧ ∀ a ∈ A, SupSeparated K (innerEnd F b) a) ∧
        (J : Set (Bond d)).Pairwise fun b b' => SupSeparated K₀ (innerEnd F b) (innerEnd F b') := by
  classical
  have hiff : ∀ x : Site d,
      (¬∃ a ∈ A, ∀ i, |x i - a i| ≤ K) ↔ ∀ a ∈ A, SupSeparated K x a := by
    intro x
    simp only [SupSeparated, not_exists, not_and, not_forall, not_le]
  have h := exists_separated_boundary_bonds F bad (fun x => ∃ a ∈ A, ∀ i, |x i - a i| ≤ K) K₀
    (2 * d * (2 * K + 1) ^ d * #A) hbad (card_filter_innerEnd_near_set_le F _ A K)
    (by linarith)
  simp only [hiff] at h
  exact h

/-- **Selection of boundary bonds far from the allowed tiles**, with a sparse proportion `ε` of
bad inner endpoints: the same conclusion as `exists_separated_boundary_bonds_far` when the bad
sites among the inner endpoints number at most `ε N` with `8dε ≤ 1`. -/
theorem exists_separated_boundary_bonds_far_of_le_mul (bad : Site d → Prop) [DecidablePred bad]
    (A : Finset (Site d)) (K K₀ : ℕ) {ε : ℝ} (hε : 8 * d * ε ≤ 1)
    (hbad : (#{x ∈ (edgeBoundary F).image (innerEnd F) | bad x} : ℝ) ≤
      ε * #(edgeBoundary F))
    (hA : 8 * d * (2 * K + 1) ^ d * #A ≤ #(edgeBoundary F)) :
    #(edgeBoundary F) ≤ 2 * #{b ∈ edgeBoundary F |
        ¬bad (innerEnd F b) ∧ ∀ a ∈ A, SupSeparated K (innerEnd F b) a} ∧
      ∃ J ⊆ edgeBoundary F, #J = #(edgeBoundary F) / (4 * d * (2 * K₀ + 1) ^ d) ∧
        (∀ b ∈ J, ¬bad (innerEnd F b) ∧ ∀ a ∈ A, SupSeparated K (innerEnd F b) a) ∧
        (J : Set (Bond d)).Pairwise fun b b' => SupSeparated K₀ (innerEnd F b) (innerEnd F b') := by
  refine exists_separated_boundary_bonds_far F bad A K K₀ ?_ hA
  have hN : (0 : ℝ) ≤ #(edgeBoundary F) := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ 8 * d := by positivity
  have h : ((8 * d * #{x ∈ (edgeBoundary F).image (innerEnd F) | bad x} : ℕ) : ℝ) ≤
      #(edgeBoundary F) := by
    push_cast
    calc 8 * (d : ℝ) * #{x ∈ (edgeBoundary F).image (innerEnd F) | bad x}
        ≤ 8 * d * (ε * #(edgeBoundary F)) := mul_le_mul_of_nonneg_left hbad hd
      _ = 8 * d * ε * #(edgeBoundary F) := by ring
      _ ≤ 1 * #(edgeBoundary F) := mul_le_mul_of_nonneg_right hε hN
      _ = #(edgeBoundary F) := one_mul _
  exact_mod_cast h

end Selection

end SandpileBall
