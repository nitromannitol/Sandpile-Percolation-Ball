import SandpilePercolationBall.Percolation.PerimInputsPoleCert

/-!
# The potential of a component near a boundary bond

Let `w` be supported in the infinite cluster with `Δ w ≠ 0` only on the tiles of `A`. Let `C` be
the component containing `τ` of the union of `A` and the tiles where `w` is nonzero, let `F` be
the set `F(C)` of Section 6.5, and let `u` be the restriction of `w` to the tiles of `C`. Let `b`
be a boundary bond of `F` whose inner endpoint is at sup distance more than `K ≥ 1` from every
tile of `A` in `C`, and let `o` be its outer endpoint.

* `u` vanishes on the tile `o`, which is not in `F ⊇ C`.
* `Δ u` vanishes at the sites whose tile is at sup distance at most `K - 1` from `o`, since
  `Δ u ≠ 0` only on the tiles of `A` in `C`, and the inner endpoint is adjacent to `o`.
* The inner endpoint lies within sup distance one of a tile of `C` (`innerEnd_mem_thicken`).
  This tile is not in `A`, so it contains a site of the support of `w`, where `u = w ≠ 0`. This
  site lies in the infinite cluster, in a tile at sup distance at most `2` from `o`.
-/

namespace SandpileBall

namespace PerimConcrete

variable {d : ℕ} {ω : Config d} {l K : ℕ} {w : Site d →₀ ℚ} {A : Finset (Site d)}
  {τ : Site d} {b : Bond d}

/-- The potential of `C` vanishes on the tile of the outer endpoint. -/
theorem witnessPot_eq_zero_of_tileIndex_eq (hb : b ∈ edgeBoundary (witnessFill l w A τ))
    {x : Site d} (hx : tileIndex l x = outerEnd (witnessFill l w A τ) b) :
    witnessPot l w A τ x = 0 := by
  refine tileRestrict_of_notMem fun h => outerEnd_notMem hb ?_
  rw [← hx]
  exact subset_filledThickening _ h

/-- The potential of `C` is harmonic at the sites whose tile is near the outer endpoint. -/
theorem laplacian_witnessPot_eq_zero (hw : IsAllowedRat ω l w A)
    (hsep : ∀ a ∈ witnessComp l w A τ, a ∈ A →
      SupSeparated K (innerEnd (witnessFill l w A τ) b) a)
    {x : Site d} (hx : ∀ i, |tileIndex l x i - outerEnd (witnessFill l w A τ) b i| + 1 ≤ K) :
    laplacian ω (witnessPot l w A τ) x = 0 := by
  by_contra hne
  obtain ⟨hxC, hxA⟩ := tileIndex_mem_of_laplacian_witnessPot_ne_zero hw τ hne
  obtain ⟨i, hi⟩ := hsep _ hxC hxA
  have h₁ := (latticeAdj_innerEnd_outerEnd (witnessFill l w A τ) b).abs_sub_le_one i
  have h₂ := hx i
  have h₃ : |innerEnd (witnessFill l w A τ) b i - tileIndex l x i| ≤
      |innerEnd (witnessFill l w A τ) b i - outerEnd (witnessFill l w A τ) b i| +
        |outerEnd (witnessFill l w A τ) b i - tileIndex l x i| := abs_sub_le _ _ _
  rw [abs_sub_comm (outerEnd _ _ i)] at h₃
  linarith

/-- The potential of `C` has a nonzero value at a site of the infinite cluster near the outer
endpoint. -/
theorem exists_witnessPot_ne_zero (hw : IsAllowedRat ω l w A)
    (hb : b ∈ edgeBoundary (witnessFill l w A τ)) (hK : 1 ≤ K)
    (hsep : ∀ a ∈ witnessComp l w A τ, a ∈ A →
      SupSeparated K (innerEnd (witnessFill l w A τ) b) a) :
    ∃ y, witnessPot l w A τ y ≠ 0 ∧ y ∈ infiniteCluster ω ∧
      ∀ i, |tileIndex l y i - outerEnd (witnessFill l w A τ) b i| ≤ 2 := by
  obtain ⟨c, hcC, hc⟩ := mem_thicken.1 (innerEnd_mem_thicken hb)
  replace hc : ∀ i, |innerEnd (witnessFill l w A τ) b i - c i| ≤ 1 := hc
  have hcM := componentFor_subset hcC
  have hadj := latticeAdj_innerEnd_outerEnd (witnessFill l w A τ) b
  rcases mem_markedTiles.1 hcM with ⟨y, hyS, hy0, hyc⟩ | hcA
  · refine ⟨y, ?_, hw.1 y hyS, fun i => ?_⟩
    · have hcC' : tileIndex l y ∈ (witnessComp l w A τ : Set (Site d)) := by
        rw [hyc]
        exact hcC
      rw [witnessPot, tileRestrict_of_mem hcC']
      exact_mod_cast hy0
    · have h₁ := hadj.abs_sub_le_one i
      have h₂ : |c i - innerEnd (witnessFill l w A τ) b i| ≤ 1 := by
        rw [abs_sub_comm]
        exact hc i
      have h₃ : |c i - outerEnd (witnessFill l w A τ) b i| ≤
          |c i - innerEnd (witnessFill l w A τ) b i| +
            |innerEnd (witnessFill l w A τ) b i - outerEnd (witnessFill l w A τ) b i| :=
        abs_sub_le _ _ _
      rw [hyc]
      linarith
  · obtain ⟨i, hi⟩ := hsep c hcC hcA
    have h₂ := hc i
    have hK' : (1 : ℤ) ≤ K := by exact_mod_cast hK
    linarith

end PerimConcrete

end SandpileBall
