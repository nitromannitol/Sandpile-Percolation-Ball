import SandpilePercolationBall.Combinatorics.ThinExtensionDefs
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.Percolation.LaplacianMap
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The outer boundary event

A form of the event of Definition 6.16, whose probability tends to one by Lemma 6.17. Tiles of
side `l` are indexed by `ℤ^d` (`tileIndex`). Let `w` be a real function vanishing outside a finite
set `S` of vertices of the infinite cluster `V`, and let `A` be a finite set of tiles such that
`Δ w` is supported in the tiles of `A`. Let `C` be a component of `A` together with the tiles
where `w` is nonzero, for adjacency `|t - t'|_∞ ≤ 2`. Let `F` be the filled set of `C` and `N` the
number of bonds leaving `F`.

The event `perimEvent l ρ n C₁ C₂ C_*` asks that for all such `w`, `A` and `C` with `N ≥ n` and
some tile of `C` within sup distance `C_* N` of the root `ρ`:

* `N ≤ C₁ b₀` if all `b₀` tiles of `A` in `C` lie within sup distance five of the base point of a
  bond leaving `F`, as in Definition 6.16(a);
* `N ≤ C₂ j M^(d-1)` if `A` is the union of the cubes of radius `M ≥ 1` about `j` centers on a row,
  at mutual distance at least `2M + 3`, as in Definition 6.16(b).

The constants do not depend on `C_*`.

## Measurability

Replacing `w` by a rational function with the same nonzero values and `Δ w' = 0` wherever
`Δ w = 0` is done as in Step 1 in the proof of Lemma 6.17: compose `w` with a `ℚ`-linear functional
`ℝ → ℚ` that is nonzero at the finitely many nonzero values of `w`
(`Module.exists_dual_forall_apply_ne_zero`). Hence the event is a countable intersection of
events over rational functions and finite sets of tiles (`measurableSet_perimEvent`).
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-! ### The outer boundary event -/

/-- **The outer boundary event** at the root `ρ` with threshold `n`, constants `C₁, C₂` and range
factor `C_*`: both properties of Definition 6.16 hold in the form of `PerimAt`. -/
def perimEvent (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) : Set (Config d) :=
  {ω | PerimAt ω l ρ n C₁ C₂ Cstar}

theorem mem_perimEvent {ω : Config d} {l : ℕ} {ρ : Site d} {n : ℕ} {C₁ C₂ Cstar : ℝ} :
    ω ∈ perimEvent l ρ n C₁ C₂ Cstar ↔ PerimAt ω l ρ n C₁ C₂ Cstar :=
  Iff.rfl

/-! ### Rational replacements -/

/-- The tiles of `A` together with the tiles where `w` is nonzero depend only on the nonzero
values of `w`. -/
theorem markedTiles_congr {l : ℕ} {w w' : Site d → ℝ} {S S' A : Finset (Site d)}
    (hS : ∀ x ∉ S, w x = 0) (hS' : ∀ x ∉ S', w' x = 0) (hw : ∀ x, w x ≠ 0 ↔ w' x ≠ 0) :
    markedTiles l w S A = markedTiles l w' S' A := by
  ext τ
  simp only [mem_markedTiles]
  refine or_congr_left ⟨fun ⟨x, _, hx, hxτ⟩ => ⟨x, ?_, (hw x).1 hx, hxτ⟩,
    fun ⟨x, _, hx, hxτ⟩ => ⟨x, ?_, (hw x).2 hx, hxτ⟩⟩
  · by_contra h
    exact (hw x).1 hx (hS' x h)
  · by_contra h
    exact (hw x).2 hx (hS x h)

/-- **Rational replacement.** For a real function `w` vanishing outside a finite set `S`, there
is a finitely supported rational function `w'` with the same nonzero values and `Δ w' = 0`
wherever `Δ w = 0`, for every configuration. -/
theorem exists_rat_nonzero_iff {w : Site d → ℝ} {S : Finset (Site d)} (hS : ∀ x ∉ S, w x = 0) :
    ∃ w' : Site d →₀ ℚ, (∀ x, (w' x : ℝ) ≠ 0 ↔ w x ≠ 0) ∧
      ∀ (ω : Config d) (x : Site d), laplacian ω w x = 0 →
        laplacian ω (fun y => (w' y : ℝ)) x = 0 := by
  classical
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun x : {x // x ∈ S.filter fun x => w x ≠ 0} => w x) fun x => (mem_filter.1 x.2).2
  have hφ' : ∀ x, φ (w x) ≠ 0 ↔ w x ≠ 0 := by
    intro x
    refine ⟨fun h hx => h (by rw [hx, map_zero]), fun hx => ?_⟩
    have hxS : x ∈ S := by
      by_contra h
      exact hx (hS x h)
    exact hφ ⟨x, mem_filter.2 ⟨hxS, hx⟩⟩
  have hfin : (Function.support fun x => φ (w x)).Finite :=
    S.finite_toSet.subset fun x hx => by
      by_contra h
      exact hx (show φ (w x) = 0 by rw [hS x h, map_zero])
  refine ⟨Finsupp.ofSupportFinite _ hfin, fun x => ?_, fun ω x hx => ?_⟩
  · rw [Finsupp.ofSupportFinite_coe, Ne, Rat.cast_eq_zero]
    exact hφ' x
  · set ψ : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom with hψ
    have h := map_laplacian ψ ω w x
    simp only [hψ, AddMonoidHom.coe_comp, Function.comp_apply, hx, map_zero] at h
    simp only [Finsupp.ofSupportFinite_coe]
    exact h.symm.trans (by rfl)

/-! ### Measurability -/

section Measurability

open scoped Classical in
/-- The function `w` is supported in the infinite cluster and `Δ w ≠ 0` only on the tiles of `A`. -/
def IsAllowedRat (ω : Config d) (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) : Prop :=
  (∀ x ∈ w.support, x ∈ infiniteCluster ω) ∧
    ∀ x, laplacian ω (fun y => (w y : ℝ)) x ≠ 0 → tileIndex l x ∈ A

theorem measurable_isAllowedRat (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) :
    Measurable fun ω : Config d => IsAllowedRat ω l w A := by
  refine Measurable.and (Measurable.forall fun x => Measurable.forall fun _ =>
    measurable_mem_infiniteCluster x) (Measurable.forall fun x => Measurable.imp ?_
    measurable_const)
  exact (measurable_laplacian_eq _ x 0).not

/-- A real function with these properties gives a rational one with the same nonzero values. -/
theorem exists_isAllowedRat {ω : Config d} {l : ℕ} {w : Site d → ℝ} {S A : Finset (Site d)}
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ x ∉ S, w x = 0)
    (hA : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A) :
    ∃ w' : Site d →₀ ℚ, IsAllowedRat ω l w' A ∧ ∀ A' : Finset (Site d),
      markedTiles l w S A' = markedTiles l (fun y => (w' y : ℝ)) w'.support A' := by
  classical
  obtain ⟨w', hw', hL⟩ := exists_rat_nonzero_iff hS
  refine ⟨w', ⟨fun x hx => hSV ?_, fun x hx => hA x fun h => hx (hL ω x h)⟩,
    fun A' => markedTiles_congr hS (fun x hx => ?_) fun x => (hw' x).symm⟩
  · by_contra h
    have h₁ : (w' x : ℝ) ≠ 0 := by exact_mod_cast Finsupp.mem_support_iff.1 hx
    exact (hw' x).1 h₁ (hS x h)
  · simp only [Finsupp.notMem_support_iff.1 hx, Rat.cast_zero]

/-- A rational function with these properties is a real one. -/
theorem IsAllowedRat.real {ω : Config d} {l : ℕ} {w : Site d →₀ ℚ} {A : Finset (Site d)}
    (h : IsAllowedRat ω l w A) :
    ((w.support : Set (Site d)) ⊆ infiniteCluster ω) ∧
      (∀ x ∉ w.support, (w x : ℝ) = 0) ∧
      ∀ x, laplacian ω (fun y => (w y : ℝ)) x ≠ 0 → tileIndex l x ∈ A :=
  ⟨fun x hx => h.1 x hx, fun x hx => by simp [Finsupp.notMem_support_iff.1 hx], h.2⟩

/-- Property (a) as a countable conjunction. -/
theorem perimLineOne_iff {ω : Config d} {l : ℕ} {ρ : Site d} {n : ℕ} {C₁ Cstar : ℝ} :
    PerimLineOne ω l ρ n C₁ Cstar ↔ ∀ (w : Site d →₀ ℚ) (A : Finset (Site d)) (τ : Site d),
      IsAllowedRat ω l w A → (fun C : Finset (Site d) =>
        n ≤ #(edgeBoundary (filledThickening C)) →
        (∃ c ∈ C, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤ Cstar * #(edgeBoundary (filledThickening C))) →
        (∀ a ∈ C, a ∈ A → ∃ b ∈ edgeBoundary (filledThickening C), ∀ i, |a i - b.1 i| ≤ 5) →
        (#(edgeBoundary (filledThickening C)) : ℝ) ≤ C₁ * #{a ∈ C | a ∈ A})
        (componentFor (supAdj 2) (markedTiles l (fun y => (w y : ℝ)) w.support A) τ) := by
  constructor
  · intro h w A τ hw
    obtain ⟨hSV, hS, hA⟩ := hw.real
    exact h _ _ A τ hSV hS hA
  · intro h w S A τ hSV hS hA
    obtain ⟨w', hw', hmark⟩ := exists_isAllowedRat hSV hS hA
    unfold markedComponent
    rw [hmark A]
    exact h w' A τ hw'

/-- Property (b) as a countable conjunction. -/
theorem perimLineTwo_iff {ω : Config d} {l : ℕ} {ρ : Site d} {n : ℕ} {C₂ Cstar : ℝ} :
    PerimLineTwo ω l ρ n C₂ Cstar ↔ ∀ (w : Site d →₀ ℚ) (Y : Finset (Site d)) (M : ℕ)
      (τ : Site d), IsAllowedRat ω l w (Y.biUnion fun y => boxFinsetAt y M) →
      (fun C : Finset (Site d) => 1 ≤ M →
        (∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i) →
        (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∃ i, ((2 * M + 3 : ℕ) : ℤ) ≤ |y i - y' i|) →
        n ≤ #(edgeBoundary (filledThickening C)) →
        (∃ c ∈ C, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤ Cstar * #(edgeBoundary (filledThickening C))) →
        (#(edgeBoundary (filledThickening C)) : ℝ) ≤ C₂ * #{y ∈ Y | y ∈ C} * (M : ℝ) ^ (d - 1))
        (componentFor (supAdj 2)
          (markedTiles l (fun y => (w y : ℝ)) w.support (Y.biUnion fun y => boxFinsetAt y M))
          τ) := by
  constructor
  · intro h w Y M τ hw hM hrow hgap
    obtain ⟨hSV, hS, hA⟩ := hw.real
    exact h _ _ Y M τ hSV hS hM hrow hgap hA
  · intro h w S Y M τ hSV hS hM hrow hgap hA
    obtain ⟨w', hw', hmark⟩ := exists_isAllowedRat hSV hS hA
    unfold markedComponent cubeTiles
    rw [hmark]
    exact h w' Y M τ hw' hM hrow hgap

/-- **Measurability of the outer boundary event.** -/
theorem measurableSet_perimEvent (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) :
    MeasurableSet (perimEvent (d := d) l ρ n C₁ C₂ Cstar) := by
  have h : perimEvent (d := d) l ρ n C₁ C₂ Cstar =
      {ω | PerimLineOne ω l ρ n C₁ Cstar} ∩ {ω | PerimLineTwo ω l ρ n C₂ Cstar} := by
    ext ω
    exact ⟨fun h => ⟨h.lineOne, h.lineTwo⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]
  refine MeasurableSet.inter (Measurable.setOf ?_) (Measurable.setOf ?_)
  · simp only [perimLineOne_iff]
    exact Measurable.forall fun w => Measurable.forall fun A => Measurable.forall fun τ =>
      (measurable_isAllowedRat l w A).imp measurable_const
  · simp only [perimLineTwo_iff]
    exact Measurable.forall fun w => Measurable.forall fun Y => Measurable.forall fun M =>
      Measurable.forall fun τ => (measurable_isAllowedRat l w _).imp measurable_const

end Measurability

end SandpileBall
