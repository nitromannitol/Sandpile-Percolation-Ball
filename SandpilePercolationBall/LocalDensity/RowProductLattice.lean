import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.LocalDensity.RowProductPieces

/-!
# Charges with compact potentials on a row that splits

Fix `ω`, a finite set `Z` of centers and `m`, and put `S_z = V ∩ Q_{m+1}(z)` and
`S = ⋃_{z ∈ Z} S_z`. The row *splits* (`RowSplits`) if every `f ∈ L(S)` restricts on each `S_z`
to an element of `L_z`, as in Proposition 3.5. If the sets `S_z` are disjoint and the row splits,
then `f ∈ L(S)` exactly when `f|_{S_z} ∈ L_z` for every `z ∈ Z`. On a row that splits,
`L(S_z) = L_z` for every `z ∈ Z`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Disjointness of the cubes on a row -/

/-- On a row with mutual distances larger than `2 n`, the sets `V ∩ Q_n(z)` are pairwise
disjoint. -/
theorem IsRow.pairwiseDisjoint_cubeSites {Z : Finset (Site d)} {sep n : ℕ} (hZ : IsRow Z sep)
    (h : 2 * n < sep) : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z n := by
  intro z hz y hy hzy
  obtain ⟨i, hi⟩ := hZ.2 z hz y hy hzy
  refine Finset.disjoint_left.2 fun x hxz hxy => ?_
  have h₁ := (mem_cubeSites.1 hxz).1 i
  have h₂ := (mem_cubeSites.1 hxy).1 i
  have h₃ := abs_sub_le (z i) (x i) (y i)
  rw [abs_sub_comm (z i) (x i)] at h₃
  have h₄ : 2 * (n : ℤ) < sep := by exact_mod_cast h
  linarith

/-! ### Adding potentials -/

section Glue

variable {I : Type*} {Z : Finset I} {T : I → Finset (Site d)}

/-- Extension by zero from a disjoint union `⋃_{z ∈ Z} T_z` is the sum over `z ∈ Z` of the
extensions by zero of the restrictions to `T_z`. -/
theorem extendByZero_biUnion (hT : (Z : Set I).PairwiseDisjoint T) (f : Z.biUnion T → ℤ)
    (x : Site d) :
    extendByZero (Z.biUnion T) f x = ∑ z : Z, extendByZero (T z) (restrictPieces f z) x := by
  by_cases hx : x ∈ Z.biUnion T
  · obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    rw [Finset.sum_eq_single (⟨z, hz⟩ : Z) (fun z' _ hz' => extendByZero_of_notMem _
      fun h => hz' (eq_of_mem_piece hT h hxz)) (fun h => absurd (Finset.mem_univ _) h),
      extendByZero_of_mem _ hx, extendByZero_of_mem _ hxz]
    rfl
  · rw [extendByZero_of_notMem _ hx]
    exact (Finset.sum_eq_zero fun z _ => extendByZero_of_notMem _
      fun h => hx (mem_biUnion_of_mem_piece z ⟨x, h⟩)).symm

/-- On a disjoint union `⋃_{z ∈ Z} T_z`, if each restriction `f|_{T_z}` is `-Δ w_z` for a finitely
supported `w_z` vanishing off `V ∩ P_z`, then `f` is `-Δ (∑_z w_z)`, with `∑_z w_z` vanishing off
`V ∩ ⋃_{z ∈ Z} P_z`. -/
theorem mem_representableLattice_biUnion (hT : (Z : Set I).PairwiseDisjoint T)
    {P : I → Set (Site d)} {f : Z.biUnion T → ℤ}
    (hf : ∀ z : Z, restrictPieces f z ∈ representableLattice ω (T z) (P z)) :
    f ∈ representableLattice ω (Z.biUnion T) (⋃ z ∈ Z, P z) := by
  choose w hwf hwP hw using hf
  have hsupp : ∀ x, ∑ z : Z, w z x ≠ 0 → ∃ z : Z, w z x ≠ 0 := fun x hx => by
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨z, hz⟩
  refine ⟨fun x => ∑ z : Z, w z x, ?_, fun x hx => ?_, fun x => ?_⟩
  · refine (Set.finite_iUnion hwf).subset fun x hx => ?_
    obtain ⟨z, hz⟩ := hsupp x hx
    exact Set.mem_iUnion.2 ⟨z, hz⟩
  · obtain ⟨z, hz⟩ := hsupp x hx
    obtain ⟨hzP, hzV⟩ := hwP z hz
    exact ⟨Set.mem_biUnion (Finset.mem_coe.2 z.2) hzP, hzV⟩
  · rw [laplacian_finset_sum_apply, extendByZero_biUnion hT, Int.cast_sum]
    exact Finset.sum_congr rfl fun z _ => hw z x

end Glue

/-! ### Rows that split -/

section Split

variable {Z : Finset (Site d)} {m A : ℕ}

/-- The splitting of Proposition 3.5 for the centers `Z` at scale `m`: every charge with a compact
potential on `S = ⋃_{z ∈ Z} S_z`, where `S_z = V ∩ Q_{m+1}(z)`, restricts on each `S_z` to
`-Δ w_z` with `w_z` supported in `V ∩ Q_{A m}(z)`. -/
def RowSplits (ω : Config d) (Z : Finset (Site d)) (m A : ℕ) : Prop :=
  ∀ f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)),
    ∀ z : Z, restrictPieces f z ∈ localLattice ω z m A

/-- If the sets `S_z`, `z ∈ Z`, are pairwise disjoint and the row splits, a charge `f` on
`S = ⋃_{z ∈ Z} S_z` has a compact potential exactly when each restriction `f|_{S_z}` lies in
`L_z`. -/
theorem mem_compactLattice_biUnion_iff
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) (f : Z.biUnion (fun z => cubeSites ω z (m + 1)) → ℤ) :
    f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)) ↔
      ∀ z : Z, restrictPieces f z ∈ localLattice ω z m A :=
  ⟨hsplit f, fun h => representableLattice_le_compactLattice _
    (mem_representableLattice_biUnion (P := fun z => latticeCube z (A * m)) hT h)⟩

/-- On a row with pairwise disjoint sets `S_z` that splits, the charges on `S` with a compact
potential are those with a potential supported in `V ∩ ⋃_{z ∈ Z} Q_{A m}(z)`. -/
theorem compactLattice_biUnion_eq_representableLattice
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) :
    compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)) =
      representableLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1))
        (⋃ z ∈ Z, latticeCube z (A * m)) :=
  le_antisymm
    (fun f hf => mem_representableLattice_biUnion (P := fun z => latticeCube z (A * m)) hT
      (hsplit f hf))
    (representableLattice_le_compactLattice _)

/-- **`L_z = L(S_z)` on a row that splits.** For every center `z` of a row that splits, a charge on
`S_z = V ∩ Q_{m+1}(z)` has a compact potential exactly when it has one supported in
`V ∩ Q_{A m}(z)`. -/
theorem compactLattice_cubeSites_eq_localLattice (hsplit : RowSplits ω Z m A) (z : Z) :
    compactLattice ω (cubeSites ω z (m + 1)) = localLattice ω z m A := by
  refine le_antisymm (fun f hf => ?_) (localLattice_le_compactLattice ω z m A)
  have hsub : cubeSites ω z (m + 1) ⊆ Z.biUnion fun z => cubeSites ω z (m + 1) :=
    Finset.subset_biUnion_of_mem (fun z => cubeSites ω z (m + 1)) z.2
  rw [← comap_compactLattice hsub, AddSubgroup.mem_comap] at hf
  have hinj : Function.Injective fun s : cubeSites ω z (m + 1) =>
      (⟨s, hsub s.2⟩ : Z.biUnion fun z => cubeSites ω z (m + 1)) :=
    fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)
  convert hsplit _ hf z using 1
  funext x
  exact (hinj.extend_apply f 0 x).symm

end Split

end SandpileBall
