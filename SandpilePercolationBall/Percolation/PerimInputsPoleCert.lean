import SandpilePercolationBall.Percolation.PerimInputsPoles
import SandpilePercolationBall.Combinatorics.FilledThickeningSelection

/-!
# Poles of a failure of the perimeter bound

Let `(w, A, τ)` witness a failure of (perim) with constants `C₁, C₂ ≥ 0`, let `C` be the
component, `F` its filled thickening, `E` the boundary of `F` with `N` bonds, `u` the potential
of the component and `A₀` the allowed tiles of `C`. Since `L u` is the restriction of `L w` to the
tiles of `C` (`laplacian_tileRestrict_componentFor`), it vanishes off the sites of the tiles of
`A₀` (`tileIndex_mem_of_laplacian_witnessPot_ne_zero`).

There are pole sites `T` and reduction sites `R` in the pole family of `E` with
`#T min(C₁, C₂) ≤ λ_T N`, `λ_T = 2d 3^d l^d`, `L u = 0` off `T ∪ R`, the neighbours of reduction
sites in `R ∪ T`, and the reduction sites in tiles of `A₀` (`exists_mem_perimPoles`). If the first
line fails, `T` is the set of sites of the tiles of `A₀` and `R = ∅`. If the second line fails,
`A₀` is the union of the `j` participating cubes (`exists_mem_witnessComp_of_mem`), which lie on
the row of a boundary bond (`exists_add_smul_unitVec_mem_edgeBoundary`), and `T` and `R` are the
sites of the tiles of their outer layers and of their cubes of radius `M - 1`: then
`#T ≤ 2d 3^(d-1) l^d j M^(d-1)`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Preliminaries -/

/-- The pole density factor `λ_T = 2d 3^d l^d`. -/
noncomputable def perimLamT (d l : ℕ) : ℝ := 2 * d * 3 ^ d * (l : ℝ) ^ d

/-- The Laplacian of the potential of a component vanishes off the allowed tiles of the
component. -/
theorem tileIndex_mem_of_laplacian_witnessPot_ne_zero {ω : Config d} {l : ℕ} {w : Site d →₀ ℚ}
    {A : Finset (Site d)} (h : IsAllowedRat ω l w A) (τ : Site d) {x : Site d}
    (hx : laplacian ω (witnessPot l w A τ) x ≠ 0) :
    tileIndex l x ∈ witnessComp l w A τ ∧ tileIndex l x ∈ A := by
  obtain ⟨-, hS, hA⟩ := h.real
  have hL : laplacian ω (witnessPot l w A τ) =
      tileRestrict l ↑(witnessComp l w A τ) (laplacian ω fun y => (w y : ℝ)) :=
    laplacian_tileRestrict_componentFor hS hA τ
  rw [hL] at hx
  by_cases hxC : tileIndex l x ∈ (witnessComp l w A τ : Set (Site d))
  · rw [tileRestrict_of_mem hxC] at hx
    exact ⟨hxC, hA x hx⟩
  · exact absurd (tileRestrict_of_notMem hxC) hx

/-- A cube of allowed tiles about a centre of the component lies in the component. -/
theorem boxFinsetAt_subset_witnessComp {l : ℕ} {w : Site d →₀ ℚ} {Y : Finset (Site d)}
    {M : ℕ} {τ y : Site d} (hy : y ∈ Y)
    (hyC : y ∈ witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ) :
    boxFinsetAt y M ⊆ witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ := by
  have hsub : boxFinsetAt y M ⊆ markedTiles l (fun y => (w y : ℝ)) w.support
      (Y.biUnion fun y => boxFinsetAt y M) :=
    fun z hz => subset_markedTiles (mem_biUnion.2 ⟨y, hy, hz⟩)
  rw [witnessComp, ← componentFor_eq_of_mem (fun _ _ h => h.symm) hyC]
  exact boxFinsetAt_subset_componentFor hsub

/-- An allowed tile of the component lies in the cube of a centre in the component. -/
theorem exists_mem_witnessComp_of_mem {l : ℕ} {w : Site d →₀ ℚ} {Y : Finset (Site d)}
    {M : ℕ} {τ a : Site d} (haC : a ∈ witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ)
    (ha : a ∈ Y.biUnion fun y => boxFinsetAt y M) :
    ∃ y ∈ Y, y ∈ witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ ∧
      a ∈ boxFinsetAt y M := by
  obtain ⟨y, hy, hay⟩ := mem_biUnion.1 ha
  refine ⟨y, hy, ?_, hay⟩
  have hsub : boxFinsetAt y M ⊆ markedTiles l (fun y => (w y : ℝ)) w.support
      (Y.biUnion fun y => boxFinsetAt y M) :=
    fun z hz => subset_markedTiles (mem_biUnion.2 ⟨y, hy, hz⟩)
  have hyy : y ∈ boxFinsetAt y M := mem_boxFinsetAt.2 fun i => by simp
  have hay' := boxFinsetAt_subset_componentFor hsub hay
  rw [witnessComp, ← componentFor_eq_of_mem (fun _ _ h => h.symm) haC,
    componentFor_eq_of_mem (fun _ _ h => h.symm) hay']
  exact boxFinsetAt_subset_componentFor hsub hyy

/-- Walking from a point of a finite set `F` in the direction `eᵢ`, the last point of `F` is the
base point of a boundary bond of direction `i`. -/
theorem exists_add_smul_unitVec_mem_edgeBoundary {F : Finset (Site d)} {x : Site d} (hx : x ∈ F)
    (i : Fin d) : ∃ k : ℕ, (x + (k : ℤ) • unitVec i, i) ∈ edgeBoundary F := by
  classical
  have hinj : Function.Injective fun k : ℕ => x + ((k + 1 : ℕ) : ℤ) • unitVec i := by
    intro k k' h
    have h' := congrFun h i
    simp only [Pi.add_apply, Pi.smul_apply, unitVec, Pi.single_eq_same, smul_eq_mul, mul_one,
      add_right_inj] at h'
    exact_mod_cast Nat.succ_injective (by exact_mod_cast h')
  have hex : ∃ k : ℕ, x + ((k + 1 : ℕ) : ℤ) • unitVec i ∉ F := by
    by_contra hall
    push Not at hall
    have hle : #((range (#F + 1)).image fun k : ℕ => x + ((k + 1 : ℕ) : ℤ) • unitVec i) ≤ #F :=
      card_le_card fun y hy => by
        obtain ⟨k, -, rfl⟩ := mem_image.1 hy
        exact hall k
    rw [card_image_of_injective _ hinj, card_range] at hle
    omega
  refine ⟨Nat.find hex, mem_edgeBoundary.2 fun hiff => Nat.find_spec hex ?_⟩
  have hmem : x + ((Nat.find hex : ℕ) : ℤ) • unitVec i ∈ F := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_smul, add_zero]
      exact hx
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      push Not at h
      have he : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel hpos
      rwa [he] at h
  have h := hiff.1 hmem
  have he : x + ((Nat.find hex : ℕ) : ℤ) • unitVec i + unitVec i =
      x + ((Nat.find hex + 1 : ℕ) : ℤ) • unitVec i := by
    rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
  rw [← he]
  exact h

/-- The tiles of lattice neighbours are at sup distance at most one. -/
theorem abs_tileIndex_sub_le_one_of_latticeAdj {x y : Site d} (h : LatticeAdj x y) (l : ℕ)
    (i : Fin d) : |tileIndex l y i - tileIndex l x i| ≤ 1 :=
  abs_ediv_sub_ediv_le_one l (by rw [abs_sub_comm]; exact h.abs_sub_le_one i)

/-- The inner endpoint of a boundary bond of the filled thickening of `C` lies outside `C`. -/
theorem innerEnd_notMem_of_mem_edgeBoundary {C : Finset (Site d)} {b : Bond d}
    (hb : b ∈ edgeBoundary (filledThickening C)) : innerEnd (filledThickening C) b ∉ C := by
  intro hx
  obtain ⟨i, hi⟩ := supSeparated_outerEnd hb hx
  have h := (latticeAdj_innerEnd_outerEnd (filledThickening C) b).abs_sub_le_one i
  rw [abs_sub_comm] at h
  push_cast at hi
  linarith

/-- The factor `2d 3^d` of `λ_T` is at least one. -/
private theorem one_le_two_mul_three_pow (hd : 2 ≤ d) : (1 : ℝ) ≤ 2 * d * 3 ^ d := by
  have h₁ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  nlinarith

/-! ### Poles -/

/-- If the allowed tiles of the component lie within sup distance five of the base points of the
boundary, the sites of their tiles, without reduction sites, are a pole choice off which the
Laplacian of the potential vanishes. -/
private theorem poles_tileSites {ω : Config d} {l : ℕ} (hl : 0 < l) {w : Site d →₀ ℚ}
    {A : Finset (Site d)} {τ : Site d} (h : IsAllowedRat ω l w A)
    (hnear : {a ∈ witnessComp l w A τ | a ∈ A} ⊆ nearTiles (edgeBoundary (witnessFill l w A τ))) :
    (tileSites l {a ∈ witnessComp l w A τ | a ∈ A}, ∅) ∈
        perimPoles l (edgeBoundary (witnessFill l w A τ)) ∧
      ∀ x, x ∉ tileSites l {a ∈ witnessComp l w A τ | a ∈ A} →
        laplacian ω (witnessPot l w A τ) x = 0 := by
  refine ⟨mem_union_left _ (mem_image.2 ⟨_, mem_powerset.2 hnear, rfl⟩), fun x hx => ?_⟩
  by_contra hne
  obtain ⟨hxC, hxA⟩ := tileIndex_mem_of_laplacian_witnessPot_ne_zero h τ hne
  exact hx ((mem_tileSites hl).2 (mem_filter.2 ⟨hxC, hxA⟩))

/-- **Poles of a failure.** A failure of (perim) with `C₁, C₂ ≥ 0` has pole sites `T` and
reduction sites `R` in the pole family of its boundary, with `#T min(C₁, C₂) ≤ λ_T N`, `L u = 0`
off `T ∪ R`, the neighbours of reduction sites in `R ∪ T`, and the tiles of reduction sites
allowed tiles of the component. -/
theorem exists_mem_perimPoles (hd : 2 ≤ d) {l : ℕ} (hl : 0 < l) {ω : Config d} {ρ : Site d}
    {n : ℕ} {C₁ C₂ Cstar : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) {w : Site d →₀ ℚ}
    {A : Finset (Site d)} {τ : Site d} (h : IsPerimFailure ω l ρ n C₁ C₂ Cstar w A τ) :
    ∃ T R, (T, R) ∈ perimPoles l (edgeBoundary (witnessFill l w A τ)) ∧
      (#T : ℝ) * min C₁ C₂ ≤ perimLamT d l * #(edgeBoundary (witnessFill l w A τ)) ∧
      (∀ x, x ∉ T → x ∉ R → laplacian ω (witnessPot l w A τ) x = 0) ∧
      (∀ x ∈ R, ∀ y, LatticeAdj x y → y ∈ R ∨ y ∈ T) ∧
      ∀ x ∈ R, tileIndex l x ∈ witnessComp l w A τ ∧ tileIndex l x ∈ A := by
  obtain ⟨hw, -, -, hcase⟩ := h
  have hmin : 0 ≤ min C₁ C₂ := le_min hC₁ hC₂
  have hlam : (l : ℝ) ^ d ≤ perimLamT d l := by
    unfold perimLamT
    exact le_mul_of_one_le_left (by positivity) (one_le_two_mul_three_pow hd)
  rcases hcase with ⟨hnear, hlt⟩ | ⟨Y, M, rfl, hM, hrow, -, hlt⟩
  · -- the first line fails: the tiles of the allowed tiles of the component
    obtain ⟨hmem, hL⟩ := poles_tileSites hl (τ := τ) hw fun a ha => by
      obtain ⟨haC, haA⟩ := mem_filter.1 ha
      obtain ⟨b, hb, hab⟩ := hnear a haC haA
      exact mem_biUnion.2 ⟨b.1, mem_image_of_mem _ hb, mem_boxFinsetAt.2 hab⟩
    refine ⟨_, _, hmem, ?_, fun x hx _ => hL x hx, by simp, by simp⟩
    have hT : (#(tileSites l {a ∈ witnessComp l w A τ | a ∈ A}) : ℝ) ≤
        (l : ℝ) ^ d * #{a ∈ witnessComp l w A τ | a ∈ A} := by
      exact_mod_cast card_tileSites_le _ _
    calc (#(tileSites l {a ∈ witnessComp l w A τ | a ∈ A}) : ℝ) * min C₁ C₂
        ≤ ((l : ℝ) ^ d * #{a ∈ witnessComp l w A τ | a ∈ A}) * C₁ :=
          mul_le_mul hT (min_le_left _ _) hmin (by positivity)
      _ = (l : ℝ) ^ d * (C₁ * #{a ∈ witnessComp l w A τ | a ∈ A}) := by ring
      _ ≤ (l : ℝ) ^ d * #(edgeBoundary (witnessFill l w A τ)) :=
          mul_le_mul_of_nonneg_left hlt.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hlam (Nat.cast_nonneg _)
  -- the second line fails: the participating cubes
  set C := witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ with hCdef
  set Y' := {y ∈ Y | y ∈ C} with hY'def
  rcases Y'.eq_empty_or_nonempty with hY' | ⟨y₀, hy₀⟩
  · have hA₀ : {a ∈ C | a ∈ Y.biUnion fun y => boxFinsetAt y M} = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha => ?_
      obtain ⟨haC, haA⟩ := mem_filter.1 ha
      obtain ⟨y, hy, hyC, -⟩ := exists_mem_witnessComp_of_mem haC haA
      have : y ∈ Y' := mem_filter.2 ⟨hy, hyC⟩
      rw [hY'] at this
      exact notMem_empty _ this
    obtain ⟨hmem, hL⟩ := poles_tileSites hl (τ := τ) hw (by rw [hA₀]; exact empty_subset _)
    refine ⟨_, _, hmem, ?_, fun x hx _ => hL x hx, by simp, by simp⟩
    rw [hA₀, tileSites, biUnion_empty, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by unfold perimLamT; positivity) (Nat.cast_nonneg _)
  set F := witnessFill l w (Y.biUnion fun y => boxFinsetAt y M) τ with hFdef
  set E := edgeBoundary F with hEdef
  have hconn : IsConnectedFor (supAdj 2) C := isConnectedFor_componentFor fun _ _ h => h.symm
  obtain ⟨hy₀Y, hy₀C⟩ := mem_filter.1 hy₀
  have hcube : ∀ y ∈ Y', boxFinsetAt y M ⊆ C := fun y hy =>
    boxFinsetAt_subset_witnessComp (mem_filter.1 hy).1 (mem_filter.1 hy).2
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  obtain ⟨k, hb₀⟩ := exists_add_smul_unitVec_mem_edgeBoundary
    (subset_filledThickening C hy₀C) i₀
  set b₀ : Bond d := (y₀ + (k : ℤ) • unitVec i₀, i₀) with hb₀def
  have hbound : ∀ c ∈ C, |b₀.1 i₀ - c i₀| ≤ #E := fun c hc =>
    abs_fst_sub_le_card_edgeBoundary_filledThickening hd hconn hc hb₀ i₀
  have hb₀i : b₀.1 i₀ = y₀ i₀ + k := by
    simp [hb₀def, unitVec]
  have hb₀j : ∀ j, j ≠ i₀ → b₀.1 j = y₀ j := by
    intro j hj
    simp [hb₀def, unitVec, Pi.single_eq_of_ne hj]
  -- the radius of the cubes is at most `N`
  have hMN : M ≤ #E := by
    have hc : y₀ - (M : ℤ) • unitVec i₀ ∈ C := hcube y₀ hy₀ (mem_boxFinsetAt.2 fun j => by
      by_cases hj : j = i₀
      · subst hj
        simp [unitVec]
      · simp [unitVec, Pi.single_eq_of_ne hj])
    have h := hbound _ hc
    have hc' : (y₀ - (M : ℤ) • unitVec i₀) i₀ = y₀ i₀ - M := by simp [unitVec]
    rw [hc', hb₀i, abs_le] at h
    omega
  -- the centres lie on the row of `b₀`
  have hrowmem : Y' ⊆ rowCands b₀ #E := by
    intro y hy
    obtain ⟨hyY, hyC⟩ := mem_filter.1 hy
    refine mem_image.2 ⟨y i₀ - b₀.1 i₀, mem_Icc.2 ?_, funext fun j => ?_⟩
    · have h := hbound y hyC
      rw [abs_sub_comm, abs_le] at h
      exact h
    · by_cases hj : j = i₀
      · subst hj
        simp [hb₀def, unitVec]
      · have hj' : (j : ℕ) ≠ 0 := fun h0 => hj (Fin.ext h0)
        have hu : unitVec b₀.2 j = 0 := Pi.single_eq_of_ne hj 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu, mul_zero, add_zero]
        rw [hb₀j j hj]
        exact (hrow y hyY y₀ hy₀Y j hj').symm
  have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
  have hsub : ∀ y : Site d, boxFinsetAt y (M - 1) ⊆ boxFinsetAt y M := fun y z hz =>
    mem_boxFinsetAt.2 fun i => (mem_boxFinsetAt.1 hz i).trans (by exact_mod_cast Nat.sub_le M 1)
  refine ⟨_, _, mem_union_right _ (mem_biUnion.2 ⟨b₀, hb₀, mem_biUnion.2 ⟨M,
    mem_range.2 (Nat.lt_succ_of_le hMN), mem_image.2 ⟨Y', mem_powerset.2 hrowmem, rfl⟩⟩⟩),
    ?_, ?_, ?_, ?_⟩
  · -- the number of poles
    have hshell : ∀ y ∈ Y', #(boxFinsetAt y M \ boxFinsetAt y (M - 1)) ≤
        d * 2 * (3 ^ (d - 1) * M ^ (d - 1)) := by
      intro y _
      have h := card_boxFinsetAt_sdiff_le y (M - 1) 1
      rw [hM1, mul_one] at h
      refine h.trans (Nat.mul_le_mul_left _ ?_)
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (by omega) _
    have hTn : #(cubePoles l M Y').1 ≤ l ^ d * (#Y' * (d * 2 * (3 ^ (d - 1) * M ^ (d - 1)))) :=
      (card_tileSites_le _ _).trans (Nat.mul_le_mul_left _ (card_biUnion_le.trans
        ((sum_le_card_nsmul _ _ _ hshell).trans (by rw [smul_eq_mul]))))
    have hTr : (#(cubePoles l M Y').1 : ℝ) ≤
        (l : ℝ) ^ d * (2 * d * 3 ^ (d - 1)) * (#Y' * (M : ℝ) ^ (d - 1)) := by
      have := (Nat.cast_le (α := ℝ)).2 hTn
      push_cast at this
      linarith
    have h3 : (3 : ℝ) ^ (d - 1) ≤ 3 ^ d := pow_le_pow_right₀ (by norm_num) (Nat.sub_le d 1)
    have hlt' : C₂ * (#Y' * (M : ℝ) ^ (d - 1)) ≤ #E := by
      rw [← mul_assoc]
      exact hlt.le
    calc (#(cubePoles l M Y').1 : ℝ) * min C₁ C₂
        ≤ ((l : ℝ) ^ d * (2 * d * 3 ^ (d - 1)) * (#Y' * (M : ℝ) ^ (d - 1))) * C₂ :=
          mul_le_mul hTr (min_le_right _ _) hmin (by positivity)
      _ = (l : ℝ) ^ d * (2 * d * 3 ^ (d - 1)) * (C₂ * (#Y' * (M : ℝ) ^ (d - 1))) := by ring
      _ ≤ (l : ℝ) ^ d * (2 * d * 3 ^ (d - 1)) * #E :=
          mul_le_mul_of_nonneg_left hlt' (by positivity)
      _ ≤ perimLamT d l * #E := by
          unfold perimLamT
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          have : (l : ℝ) ^ d * (2 * d * 3 ^ (d - 1)) ≤ (l : ℝ) ^ d * (2 * d * 3 ^ d) := by gcongr
          linarith
  · -- the Laplacian vanishes off the cubes
    intro x hxT hxR
    by_contra hne
    obtain ⟨hxC, hxA⟩ := tileIndex_mem_of_laplacian_witnessPot_ne_zero hw τ hne
    obtain ⟨y, hy, hyC, hxy⟩ := exists_mem_witnessComp_of_mem hxC hxA
    have hyY' : y ∈ Y' := mem_filter.2 ⟨hy, hyC⟩
    by_cases hin : tileIndex l x ∈ boxFinsetAt y (M - 1)
    · exact hxR ((mem_tileSites hl).2 (mem_biUnion.2 ⟨y, hyY', hin⟩))
    · exact hxT ((mem_tileSites hl).2 (mem_biUnion.2 ⟨y, hyY', mem_sdiff.2 ⟨hxy, hin⟩⟩))
  · -- the neighbours of reduction sites lie in the cubes
    intro x hx z hxz
    obtain ⟨y, hyY', hxy⟩ := mem_biUnion.1 ((mem_tileSites hl).1 hx)
    have hzy : tileIndex l z ∈ boxFinsetAt y M := mem_boxFinsetAt.2 fun i => by
      have h₁ := abs_tileIndex_sub_le_one_of_latticeAdj hxz l i
      have h₂ := mem_boxFinsetAt.1 hxy i
      have h₃ : ((M - 1 : ℕ) : ℤ) + 1 = M := by exact_mod_cast hM1
      calc |tileIndex l z i - y i|
          ≤ |tileIndex l z i - tileIndex l x i| + |tileIndex l x i - y i| := abs_sub_le _ _ _
        _ ≤ 1 + ((M - 1 : ℕ) : ℤ) := add_le_add h₁ h₂
        _ = M := by rw [add_comm, h₃]
    by_cases hin : tileIndex l z ∈ boxFinsetAt y (M - 1)
    · exact Or.inl ((mem_tileSites hl).2 (mem_biUnion.2 ⟨y, hyY', hin⟩))
    · exact Or.inr ((mem_tileSites hl).2 (mem_biUnion.2 ⟨y, hyY', mem_sdiff.2 ⟨hzy, hin⟩⟩))
  · -- reduction sites lie in allowed tiles of the component
    intro x hx
    obtain ⟨y, hyY', hxy⟩ := mem_biUnion.1 ((mem_tileSites hl).1 hx)
    exact ⟨hcube y hyY' (hsub y hxy),
      mem_biUnion.2 ⟨y, (mem_filter.1 hyY').1, hsub y hxy⟩⟩

end SandpileBall
