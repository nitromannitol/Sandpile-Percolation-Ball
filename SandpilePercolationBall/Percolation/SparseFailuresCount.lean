import SandpilePercolationBall.Lattice.Animals

/-!
# Counting subsets of lattice animals, and greedy separated selections

We bound the number of `h`-point subsets of connected sets of sites (lattice animals) that meet a
box, and we prove a greedy selection lemma for well-separated points.

## Main statements

* `SandpileBall.pathTravel`: the `ℓ¹` length of the path through a list of sites.
* `SandpileBall.exists_nodup_pathTravel_le`: a subset of the points visited by a walk can be
  listed, without repetition, along a path no longer than the walk.
* `SandpileBall.card_le_of_pathTravel_le`: counting finite sets listed by short paths.
* `SandpileBall.card_subsets_isConnectedFor_le` and
  `SandpileBall.card_subsets_isConnectedFor_le_exp`: counting `h`-point subsets of connected
  sets of `N` sites meeting a box of radius `R`.
* `SandpileBall.exists_subset_pairwise_supSeparated`: every finite set contains a pairwise
  separated subset that captures a fixed proportion of its points.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The total `ℓ¹` length of the path that starts at `z` and then visits the points of `ys` in
order. -/
def pathTravel : Site d → List (Site d) → ℕ
  | _, [] => 0
  | z, y :: ys => l1Norm (y - z) + pathTravel y ys

@[simp]
theorem pathTravel_nil (z : Site d) : pathTravel z [] = 0 := rfl

@[simp]
theorem pathTravel_cons (z y : Site d) (ys : List (Site d)) :
    pathTravel z (y :: ys) = l1Norm (y - z) + pathTravel y ys := rfl

/-- The triangle inequality for the `ℓ¹` norm. -/
theorem l1Norm_add_le (a b : Site d) : l1Norm (a + b) ≤ l1Norm a + l1Norm b := by
  unfold l1Norm
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => Int.natAbs_add_le _ _

@[simp]
theorem l1Norm_zero : l1Norm (0 : Site d) = 0 := by simp [l1Norm]

/-- Triangle inequality for the first leg: starting the path at `w` instead of `z` costs at
most the `ℓ¹` distance from `z` to `w`. -/
theorem pathTravel_le_l1Norm_add (z w : Site d) (ys : List (Site d)) :
    pathTravel z ys ≤ l1Norm (w - z) + pathTravel w ys := by
  cases ys with
  | nil => simp
  | cons y ys =>
    rw [pathTravel_cons, pathTravel_cons]
    have h := l1Norm_add_le (w - z) (y - w)
    rw [show w - z + (y - w) = y - z by abel] at h
    omega

/-- **Visiting a subset along a walk.** Any subset `T` of the points visited by a walk from `z`
can be listed without repetition in an order whose path from `z` is no longer than the walk. -/
theorem exists_nodup_pathTravel_le (z : Site d) (steps : List (Site d)) {T : Finset (Site d)}
    (hT : T ⊆ walkSupport z steps) :
    ∃ ys : List (Site d), ys.Nodup ∧ ys.toFinset = T ∧
      pathTravel z ys ≤ (steps.map l1Norm).sum := by
  induction steps generalizing z T with
  | nil =>
    rw [walkSupport_nil, subset_singleton_iff] at hT
    rcases hT with rfl | rfl
    · exact ⟨[], by simp⟩
    · exact ⟨[z], by simp⟩
  | cons s l ih =>
    rw [walkSupport_cons] at hT
    have hT' : T.erase z ⊆ walkSupport (z + s) l := by
      intro x hx
      rcases mem_insert.1 (hT (mem_of_mem_erase hx)) with rfl | h
      · exact absurd rfl (ne_of_mem_erase hx)
      · exact h
    obtain ⟨ys, hnd, hys, hle⟩ := ih (z + s) hT'
    have hle' : pathTravel z ys ≤ l1Norm s + (l.map l1Norm).sum := by
      have := pathTravel_le_l1Norm_add z (z + s) ys
      rw [add_sub_cancel_left] at this
      omega
    rw [List.map_cons, List.sum_cons]
    by_cases hz : z ∈ T
    · refine ⟨z :: ys, ?_, ?_, ?_⟩
      · refine hnd.cons fun hmem => ?_
        have : z ∈ ys.toFinset := List.mem_toFinset.2 hmem
        rw [hys] at this
        exact notMem_erase z T this
      · rw [List.toFinset_cons, hys, insert_erase hz]
      · rw [pathTravel_cons, sub_self, l1Norm_zero]
        omega
    · refine ⟨ys, hnd, ?_, by omega⟩
      rw [hys, erase_eq_of_notMem hz]

/-- The sites `y 0, …, y h` of the path that starts at `z` and visits the points of `ys`. -/
private def pathFn (z : Site d) (ys : List (Site d)) (h : ℕ) (j : Fin (h + 1)) : Site d :=
  (z :: ys).getD j z

private theorem pathFn_zero (z : Site d) (ys : List (Site d)) (h : ℕ) :
    pathFn z ys h 0 = z := by
  simp [pathFn]

private theorem sum_l1Norm_pathFn (ys : List (Site d)) :
    ∀ (z : Site d) (h : ℕ), ys.length = h →
      ∑ j : Fin h, l1Norm (pathFn z ys h j.succ - pathFn z ys h j.castSucc) = pathTravel z ys := by
  induction ys with
  | nil =>
    intro z h hlen
    subst hlen
    simp
  | cons y ys ih =>
    intro z h hlen
    rw [List.length_cons] at hlen
    subst hlen
    rw [Fin.sum_univ_succ, pathTravel_cons, ← ih y ys.length rfl]
    congr 1
    simp [pathFn]

private theorem image_pathFn (z : Site d) (ys : List (Site d)) (h : ℕ) (hlen : ys.length = h) :
    (univ : Finset (Fin h)).image (fun j => pathFn z ys h j.succ) = ys.toFinset := by
  subst hlen
  ext x
  simp only [mem_image, mem_univ, true_and, List.mem_toFinset, List.mem_iff_getElem]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨j.1, by simp, by simp [pathFn]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [pathFn, List.getElem?_eq_getElem hi]⟩

/-- **Counting sets listed by short paths.** A family of finite sets, each listed by `h` sites
whose path from `z` has `ℓ¹` length at most `L`, has at most `2^(dh) binom(L + dh, dh)`
members. -/
theorem card_le_of_pathTravel_le {z : Site d} {h L : ℕ} {𝒯 : Finset (Finset (Site d))}
    (h𝒯 : ∀ T ∈ 𝒯, ∃ ys : List (Site d), ys.length = h ∧ ys.toFinset = T ∧
      pathTravel z ys ≤ L) :
    #𝒯 ≤ 2 ^ (d * h) * (L + d * h).choose (d * h) := by
  classical
  choose! ys hlen hys hle using h𝒯
  let f : Finset (Site d) → Fin (h + 1) → Site d := fun T => pathFn z (ys T) h
  have hinj : Set.InjOn f 𝒯 := by
    intro T hT T' hT' hf
    rw [← hys T hT, ← hys T' hT', ← image_pathFn z (ys T) h (hlen T hT),
      ← image_pathFn z (ys T') h (hlen T' hT')]
    have : f T = f T' := hf
    simp only [f] at this
    rw [this]
  refine le_trans (card_le_card_of_injOn f (fun T hT => ?_) hinj)
    (card_le_of_sum_l1Norm_sub_le (z := z) (L := L) (𝒮 := 𝒯.image f) ?_)
  · exact mem_coe.2 (mem_image_of_mem f hT)
  · intro y hy
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
    refine ⟨pathFn_zero z _ h, ?_⟩
    simp only [f]
    rw [sum_l1Norm_pathFn (ys T) z h (hlen T hT)]
    exact hle T hT

/-- A site of the box `[-k, k]^d` has `ℓ¹` norm at most `d k`. -/
theorem l1Norm_le_of_mem_boxFinset {k : ℕ} {x : Site d} (hx : x ∈ boxFinset k) :
    l1Norm x ≤ d * k := by
  calc l1Norm x ≤ ∑ _i : Fin d, k := sum_le_sum fun i _ => by
        have := mem_boxFinset.1 hx i
        rw [← Int.natCast_natAbs] at this
        exact_mod_cast this
    _ = d * k := by simp

/-- **Subsets of lattice animals.** At most
`(2 R + 1)^d * 2^(dh) * binom(2 (N - 1) d k + dh, dh)` subsets of `h` points are contained in
`supAdj k`-connected sets of `N` sites that meet the box of radius `R`. -/
theorem card_subsets_isConnectedFor_le {k N h R : ℕ} {𝒯 : Finset (Finset (Site d))}
    (h𝒯 : ∀ T ∈ 𝒯, #T = h ∧ ∃ A : Finset (Site d), IsConnectedFor (supAdj k) A ∧ #A = N ∧
      T ⊆ A ∧ ∃ z ∈ A, z ∈ boxFinset R) :
    #𝒯 ≤ (2 * R + 1) ^ d * (2 ^ (d * h) * (2 * (N - 1) * (d * k) + d * h).choose (d * h)) := by
  classical
  have hcover : 𝒯 ⊆ (boxFinset R).biUnion (fun z => 𝒯.filter (fun T => ∃ ys : List (Site d),
      ys.length = h ∧ ys.toFinset = T ∧ pathTravel z ys ≤ 2 * (N - 1) * (d * k))) := by
    intro T hT
    obtain ⟨hcard, A, hA, hAN, hTA, z, hzA, hzR⟩ := h𝒯 T hT
    obtain ⟨steps, hlen, hmem, hsupp⟩ := hA.exists_walkSupport_eq
      (S := (boxFinset k).erase 0)
      (fun _ _ hxy => ⟨supAdj_iff_sub_mem.1 hxy, supAdj_iff_sub_mem.1 hxy.symm⟩) hzA
    obtain ⟨ys, hnd, hys, hle⟩ := exists_nodup_pathTravel_le z steps (T := T) (by
      rw [hsupp]; exact hTA)
    refine mem_biUnion.2 ⟨z, hzR, mem_filter.2 ⟨hT, ys, ?_, hys, ?_⟩⟩
    · rw [← List.toFinset_card_of_nodup hnd, hys, hcard]
    · refine hle.trans ?_
      have h₁ : (steps.map l1Norm).sum ≤ (steps.map l1Norm).length • (d * k) :=
        List.sum_le_length_nsmul _ _ fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
          exact l1Norm_le_of_mem_boxFinset (mem_of_mem_erase (hmem s hs))
      rw [List.length_map, hlen, smul_eq_mul, hAN] at h₁
      exact h₁
  calc #𝒯 ≤ #((boxFinset R).biUnion (fun z => 𝒯.filter (fun T => ∃ ys : List (Site d),
      ys.length = h ∧ ys.toFinset = T ∧ pathTravel z ys ≤ 2 * (N - 1) * (d * k)))) :=
        card_le_card hcover
    _ ≤ #(boxFinset (d := d) R) * (2 ^ (d * h) * (2 * (N - 1) * (d * k) + d * h).choose (d * h)) :=
        card_biUnion_le_card_mul _ _ _ fun z _ =>
          card_le_of_pathTravel_le fun T hT => (mem_filter.1 hT).2
    _ = _ := by rw [card_boxFinset]

/-- **Subsets of lattice animals, exponential form.** For `h > 0`, at most
`(2R + 1)^d (2e (1 + 2kN/h))^(dh)` subsets of `h` points are contained in `supAdj k`-connected
sets of `N` sites that meet the box of radius `R`. -/
theorem card_subsets_isConnectedFor_le_exp {k N h R : ℕ} {𝒯 : Finset (Finset (Site d))}
    (hh : 0 < h)
    (h𝒯 : ∀ T ∈ 𝒯, #T = h ∧ ∃ A : Finset (Site d), IsConnectedFor (supAdj k) A ∧ #A = N ∧
      T ⊆ A ∧ ∃ z ∈ A, z ∈ boxFinset R) :
    (#𝒯 : ℝ) ≤ (2 * (R : ℝ) + 1) ^ d * (2 * Real.exp 1 * (1 + 2 * k * N / h)) ^ (d * h) := by
  have h₁ := card_subsets_isConnectedFor_le h𝒯
  set L := 2 * (N - 1) * (d * k) with hL
  have h₂ := choose_add_le_exp_mul_div_pow L (d * h)
  have hR : (0 : ℝ) ≤ (2 * (R : ℝ) + 1) ^ d := by positivity
  calc (#𝒯 : ℝ) ≤ (((2 * R + 1) ^ d * (2 ^ (d * h) * (L + d * h).choose (d * h)) : ℕ) : ℝ) := by
        exact_mod_cast h₁
    _ = (2 * (R : ℝ) + 1) ^ d * (2 ^ (d * h) * ((L + d * h).choose (d * h) : ℝ)) := by
        push_cast; ring
    _ ≤ (2 * (R : ℝ) + 1) ^ d * (2 ^ (d * h) * (Real.exp 1 * (L + (d * h : ℕ)) /
        ((d * h : ℕ) : ℝ)) ^ (d * h)) := by gcongr
    _ ≤ (2 * (R : ℝ) + 1) ^ d * (2 * Real.exp 1 * (1 + 2 * k * N / h)) ^ (d * h) := by
        refine mul_le_mul_of_nonneg_left ?_ hR
        rw [← mul_pow]
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · simp
        have hdh : (0 : ℝ) < ((d * h : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd hh
        have hh' : (0 : ℝ) < h := by exact_mod_cast hh
        have hLle : (L : ℝ) ≤ 2 * k * N * d := by
          have : L ≤ 2 * k * N * d := by
            calc L ≤ 2 * N * (d * k) := by rw [hL]; gcongr; omega
              _ = 2 * k * N * d := by ring
          exact_mod_cast this
        have hq : (L + ((d * h : ℕ) : ℝ)) / ((d * h : ℕ) : ℝ) ≤ 1 + 2 * k * N / h := by
          rw [div_le_iff₀ hdh]
          have : (1 + 2 * (k : ℝ) * N / h) * ((d * h : ℕ) : ℝ) = d * h + 2 * k * N * d := by
            push_cast
            field_simp
          rw [this]
          push_cast
          linarith
        refine pow_le_pow_left₀ (by positivity) ?_ _
        calc 2 * (Real.exp 1 * (L + ((d * h : ℕ) : ℝ)) / ((d * h : ℕ) : ℝ))
            = 2 * Real.exp 1 * ((L + ((d * h : ℕ) : ℝ)) / ((d * h : ℕ) : ℝ)) := by ring
          _ ≤ 2 * Real.exp 1 * (1 + 2 * k * N / h) := by gcongr

/-- Two sites are `D`-separated if some coordinate differs by more than `D`. -/
def SupSeparated (D : ℕ) (x y : Site d) : Prop := ∃ i, (D : ℤ) < |x i - y i|

theorem SupSeparated.symm {D : ℕ} {x y : Site d} (h : SupSeparated D x y) :
    SupSeparated D y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rwa [abs_sub_comm]⟩

private theorem card_boxFinsetAt (z : Site d) (r : ℕ) : #(boxFinsetAt z r) = (2 * r + 1) ^ d := by
  rw [boxFinsetAt, Fintype.card_piFinset]
  rw [prod_congr rfl (g := fun _ => 2 * r + 1) fun i _ => by rw [Int.card_Icc]; omega]
  simp

/-- **Greedy selection of separated points.** Every finite set `F` of sites contains a subset `S`
of pairwise `D`-separated points with `#F ≤ #S * (2 D + 1)^d`. -/
theorem exists_subset_pairwise_supSeparated (D : ℕ) (F : Finset (Site d)) :
    ∃ S ⊆ F, (S : Set (Site d)).Pairwise (SupSeparated D) ∧ #F ≤ #S * (2 * D + 1) ^ d := by
  classical
  induction F using Finset.strongInduction with
  | H F ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨τ, hτ⟩
    · exact ⟨∅, by simp⟩
    · set F' := F.filter (fun x => SupSeparated D x τ) with hF'
      have hτ' : τ ∉ F' := fun h => by
        obtain ⟨i, hi⟩ := (mem_filter.1 h).2
        simp at hi
        omega
      have hss : F' ⊂ F := filter_ssubset.2 ⟨τ, hτ, fun h => hτ' (mem_filter.2 ⟨hτ, h⟩)⟩
      obtain ⟨S', hS'F', hS'p, hS'c⟩ := ih F' hss
      have hnot : #(F.filter fun x => ¬ SupSeparated D x τ) ≤ (2 * D + 1) ^ d := by
        rw [← card_boxFinsetAt τ D]
        refine card_le_card fun x hx => ?_
        obtain ⟨-, hx⟩ := mem_filter.1 hx
        exact mem_boxFinsetAt.2 fun i => by
          by_contra hlt
          exact hx ⟨i, not_le.1 hlt⟩
      have hτS' : τ ∉ S' := fun h => hτ' (hS'F' h)
      refine ⟨insert τ S', ?_, ?_, ?_⟩
      · exact insert_subset hτ fun x hx => (mem_filter.1 (hS'F' hx)).1
      · rw [coe_insert, Set.pairwise_insert]
        refine ⟨hS'p, fun b hb _ => ?_⟩
        have hb' := (mem_filter.1 (hS'F' hb)).2
        exact ⟨hb'.symm, hb'⟩
      · rw [card_insert_of_notMem hτS']
        have : #F' + #(F.filter fun x => ¬ SupSeparated D x τ) = #F :=
          card_filter_add_card_filter_not (s := F) (fun x => SupSeparated D x τ)
        calc #F ≤ #F' + (2 * D + 1) ^ d := by omega
          _ ≤ #S' * (2 * D + 1) ^ d + (2 * D + 1) ^ d := by omega
          _ = (#S' + 1) * (2 * D + 1) ^ d := by ring

end SandpileBall
