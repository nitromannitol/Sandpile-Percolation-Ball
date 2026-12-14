import SandpilePercolationBall.Percolation.PerimInputsPoleCert

/-!
# Proximity cost of the allowed tiles

Let `(w, A, τ)` witness a failure of (perim), with component `C`, filled thickening `F`,
boundary `E` of `N` bonds and allowed tiles `A₀` of `C`. If `C₁, C₂` are at least
`8d (2K+1)^d + 16 K d² (2K+3)^(d-1)` (`perimNearConst`), at most `N / 4` boundary bonds have their
inner endpoint within sup distance `K` of `A₀` (`four_mul_card_filter_near_le`).

* If the first line fails, at most `2d (2K+1)^d #A₀` bonds have such an inner endpoint, and
  `C₁ #A₀ < N`.
* If the second line fails, `A₀` is the union of the `j` participating cubes of radius `M`. The
  inner endpoints lie outside `C` (`innerEnd_notMem_of_mem_edgeBoundary`), hence outside the
  cubes, so only the layers of width `K` around the cubes matter: at most
  `2d j d (2K) (2K+3)^(d-1) M^(d-1)` bonds, and `C₂ j M^(d-1) < N`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The threshold `8d (2K+1)^d + 16 K d² (2K+3)^(d-1)` on `C₁, C₂` for the proximity cost. -/
def perimNearConst (d K : ℕ) : ℕ :=
  8 * d * (2 * K + 1) ^ d + 16 * K * d ^ 2 * (2 * K + 3) ^ (d - 1)

/-- **Proximity cost.** For a failure of (perim) with `C₁, C₂ ≥ perimNearConst d K`, at most a
quarter of the boundary bonds have their inner endpoint within sup distance `K` of an allowed
tile of the component. -/
theorem four_mul_card_filter_near_le {l : ℕ} {ω : Config d} {ρ : Site d} {n : ℕ}
    {C₁ C₂ Cstar : ℝ} (K : ℕ) (hC₁ : (perimNearConst d K : ℝ) ≤ C₁)
    (hC₂ : (perimNearConst d K : ℝ) ≤ C₂) {w : Site d →₀ ℚ} {A : Finset (Site d)} {τ : Site d}
    (h : IsPerimFailure ω l ρ n C₁ C₂ Cstar w A τ) :
    4 * #{b ∈ edgeBoundary (witnessFill l w A τ) | ∃ a ∈ witnessComp l w A τ, a ∈ A ∧
      ∀ i, |innerEnd (witnessFill l w A τ) b i - a i| ≤ K} ≤
      #(edgeBoundary (witnessFill l w A τ)) := by
  obtain ⟨-, -, -, hcase⟩ := h
  rcases hcase with ⟨-, hlt⟩ | ⟨Y, M, rfl, hM, -, -, hlt⟩
  · -- the first line fails
    set A₀ := {a ∈ witnessComp l w A τ | a ∈ A}
    have hnear := card_filter_innerEnd_near_set_le (witnessFill l w A τ)
      (edgeBoundary (witnessFill l w A τ)) A₀ K
    have hle : #{b ∈ edgeBoundary (witnessFill l w A τ) | ∃ a ∈ witnessComp l w A τ, a ∈ A ∧
        ∀ i, |innerEnd (witnessFill l w A τ) b i - a i| ≤ K} ≤ 2 * d * (2 * K + 1) ^ d * #A₀ :=
      le_trans (card_le_card fun b hb => by
        obtain ⟨hbE, a, haC, haA, hab⟩ := mem_filter.1 hb
        exact mem_filter.2 ⟨hbE, a, mem_filter.2 ⟨haC, haA⟩, hab⟩) hnear
    have hle' := (Nat.cast_le (α := ℝ)).2 hle
    have hconst : ((8 * d * (2 * K + 1) ^ d : ℕ) : ℝ) ≤ perimNearConst d K := by
      exact_mod_cast Nat.le_add_right _ _
    have hA₀ : (0 : ℝ) ≤ #A₀ := Nat.cast_nonneg _
    have key : ((4 * #{b ∈ edgeBoundary (witnessFill l w A τ) | ∃ a ∈ witnessComp l w A τ,
        a ∈ A ∧ ∀ i, |innerEnd (witnessFill l w A τ) b i - a i| ≤ K} : ℕ) : ℝ) ≤
        #(edgeBoundary (witnessFill l w A τ)) := by
      push_cast at hle' hconst ⊢
      calc 4 * (#{b ∈ edgeBoundary (witnessFill l w A τ) | ∃ a ∈ witnessComp l w A τ,
            a ∈ A ∧ ∀ i, |innerEnd (witnessFill l w A τ) b i - a i| ≤ K} : ℝ)
          ≤ 8 * d * (2 * K + 1) ^ d * #A₀ := by linarith
        _ ≤ C₁ * #A₀ := mul_le_mul_of_nonneg_right (hconst.trans hC₁) hA₀
        _ ≤ _ := hlt.le
    exact_mod_cast key
  -- the second line fails
  set C := witnessComp l w (Y.biUnion fun y => boxFinsetAt y M) τ
  set F := witnessFill l w (Y.biUnion fun y => boxFinsetAt y M) τ
  set E := edgeBoundary F
  set Y' := {y ∈ Y | y ∈ C}
  set U := Y'.biUnion fun y => boxFinsetAt y (M + K) \ boxFinsetAt y M
  have hsub : {b ∈ E | ∃ a ∈ C, a ∈ Y.biUnion (fun y => boxFinsetAt y M) ∧
      ∀ i, |innerEnd F b i - a i| ≤ K} ⊆ {b ∈ E | innerEnd F b ∈ U} := by
    intro b hb
    obtain ⟨hbE, a, haC, haA, hab⟩ := mem_filter.1 hb
    obtain ⟨y, hy, hyC, hay⟩ := exists_mem_witnessComp_of_mem haC haA
    refine mem_filter.2 ⟨hbE, mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, hyC⟩, mem_sdiff.2 ⟨?_, ?_⟩⟩⟩
    · refine mem_boxFinsetAt.2 fun i => ?_
      have h₁ := mem_boxFinsetAt.1 hay i
      calc |innerEnd F b i - y i| ≤ |innerEnd F b i - a i| + |a i - y i| := abs_sub_le _ _ _
        _ ≤ K + M := add_le_add (hab i) h₁
        _ = ((M + K : ℕ) : ℤ) := by push_cast; ring
    · exact fun hin => innerEnd_notMem_of_mem_edgeBoundary hbE
        (boxFinsetAt_subset_witnessComp hy hyC hin)
  have hshell : ∀ y ∈ Y', #(boxFinsetAt y (M + K) \ boxFinsetAt y M) ≤
      d * (2 * K) * ((2 * K + 3) ^ (d - 1) * M ^ (d - 1)) := by
    intro y _
    refine (card_boxFinsetAt_sdiff_le y M K).trans (Nat.mul_le_mul_left _ ?_)
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hU : #U ≤ #Y' * (d * (2 * K) * ((2 * K + 3) ^ (d - 1) * M ^ (d - 1))) :=
    card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ hshell).trans (by rw [smul_eq_mul]))
  have hnat : 4 * #{b ∈ E | ∃ a ∈ C, a ∈ Y.biUnion (fun y => boxFinsetAt y M) ∧
      ∀ i, |innerEnd F b i - a i| ≤ K} ≤
      16 * K * d ^ 2 * (2 * K + 3) ^ (d - 1) * (#Y' * M ^ (d - 1)) := by
    have h₁ := (card_le_card hsub).trans (card_filter_innerEnd_mem_le F E U)
    calc 4 * #{b ∈ E | ∃ a ∈ C, a ∈ Y.biUnion (fun y => boxFinsetAt y M) ∧
          ∀ i, |innerEnd F b i - a i| ≤ K}
        ≤ 4 * (2 * d * (#Y' * (d * (2 * K) * ((2 * K + 3) ^ (d - 1) * M ^ (d - 1))))) := by
          gcongr
          exact h₁.trans (Nat.mul_le_mul_left _ hU)
      _ = 16 * K * d ^ 2 * (2 * K + 3) ^ (d - 1) * (#Y' * M ^ (d - 1)) := by ring
  have hnat' := (Nat.cast_le (α := ℝ)).2 hnat
  have hconst : ((16 * K * d ^ 2 * (2 * K + 3) ^ (d - 1) : ℕ) : ℝ) ≤ perimNearConst d K := by
    exact_mod_cast Nat.le_add_left _ _
  have hjM : (0 : ℝ) ≤ ((#Y' * M ^ (d - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have key : ((4 * #{b ∈ E | ∃ a ∈ C, a ∈ Y.biUnion (fun y => boxFinsetAt y M) ∧
      ∀ i, |innerEnd F b i - a i| ≤ K} : ℕ) : ℝ) ≤ #E := by
    calc ((4 * #{b ∈ E | ∃ a ∈ C, a ∈ Y.biUnion (fun y => boxFinsetAt y M) ∧
          ∀ i, |innerEnd F b i - a i| ≤ K} : ℕ) : ℝ)
        ≤ ((16 * K * d ^ 2 * (2 * K + 3) ^ (d - 1) : ℕ) : ℝ) * ((#Y' * M ^ (d - 1) : ℕ) : ℝ) := by
          rw [← Nat.cast_mul]
          exact hnat'
      _ ≤ C₂ * ((#Y' * M ^ (d - 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_right (hconst.trans hC₂) hjM
      _ = C₂ * #Y' * (M : ℝ) ^ (d - 1) := by push_cast; ring
      _ ≤ #E := hlt.le
  exact_mod_cast key

end SandpileBall
