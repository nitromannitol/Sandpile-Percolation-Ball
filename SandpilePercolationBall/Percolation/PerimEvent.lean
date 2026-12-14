import SandpilePercolationBall.Combinatorics.ThinExtensionDefs
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.Percolation.LaplacianMap
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The perimeter event

Tiles of side `l` are indexed by `ℤ^d` (`tileIndex`). Let `w` be a real function vanishing
outside a finite set `S` of sites of the infinite cluster `V`, and let `A` be a finite set of
*allowed* tiles containing every tile where `L w ≠ 0`. The marked tiles are the tiles of the
nonzero values of `w` together with the allowed tiles, and `C` is a component of the marked tiles
under sup-distance adjacency of range two. Write `F` for the filled thickening of `C` and
`N = #(∂F)` for the number of its outgoing oriented edges.

The perimeter event `perimEvent l ρ n C₁ C₂ C_*` asks that simultaneously for all such `w`, `A`
and components `C` with `N ≥ n` and some tile within sup distance `C_* N` of the root `ρ`:

* (first line) `N ≤ C₁ b₀`, when all `b₀` allowed tiles of `C` lie within sup distance five of
  the base point of a bond of `∂F`;
* (second line) `N ≤ C₂ j M^(d-1)`, when the allowed tiles are exactly the tiles of index cubes
  of radius `M ≥ 1` about centres `Y` on a row with gaps at least three between the cubes, and
  `j` of the centres lie in `C`.

The constants do not depend on `C_*`.

## Measurability

The hypotheses on `(w, S, A)` depend on `ω` only through the states of finitely many bonds and
the memberships of finitely many sites in `V`, and the conclusion depends on `w` only through the
set of its nonzero values. A real `w` may be replaced by a rational one with the same nonzero
values and with `L w' = 0` wherever `L w = 0`: compose `w` with a `ℚ`-linear functional
`φ : ℝ → ℚ` which does not vanish at the finitely many nonzero values of `w`
(`Module.exists_dual_forall_apply_ne_zero`), so that `L (φ ∘ w) = φ ∘ L w`. Hence the event is a
countable intersection over finitely supported rational functions, finite sets of tiles and tiles
of measurable events (`measurableSet_perimEvent`).

## Main definitions

* `perimEvent l ρ n C₁ C₂ C_*`: the configurations satisfying both lines of (perim), that is
  `PerimAt ω l ρ n C₁ C₂ C_*` (with `PerimLineOne`, `PerimLineTwo`).

## Main statements

* `exists_rat_nonzero_iff`: rational replacements with the same nonzero values.
* `markedTiles_congr`: the marked tiles depend only on the nonzero values of `w`.
* `measurableSet_perimEvent`: the perimeter event is measurable.
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-! ### The perimeter event -/

/-- **The perimeter event** at the root `ρ` with threshold `n`, constants `C₁, C₂` and range
factor `C_*`: both lines of (perim) hold (`PerimAt`). -/
def perimEvent (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) : Set (Config d) :=
  {ω | PerimAt ω l ρ n C₁ C₂ Cstar}

theorem mem_perimEvent {ω : Config d} {l : ℕ} {ρ : Site d} {n : ℕ} {C₁ C₂ Cstar : ℝ} :
    ω ∈ perimEvent l ρ n C₁ C₂ Cstar ↔ PerimAt ω l ρ n C₁ C₂ Cstar :=
  Iff.rfl

/-! ### Rational replacements -/

/-- The marked tiles depend only on the nonzero values of `w`. -/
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
is a finitely supported rational function `w'` with the same nonzero values, whose Laplacian
vanishes wherever that of `w` does, for every configuration. -/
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
/-- The hypotheses of the perimeter bound on a rational function `w` and allowed tiles `A`:
`w` is supported in the infinite cluster and `L w ≠ 0` only on allowed tiles. -/
def IsAllowedRat (ω : Config d) (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) : Prop :=
  (∀ x ∈ w.support, x ∈ infiniteCluster ω) ∧
    ∀ x, laplacian ω (fun y => (w y : ℝ)) x ≠ 0 → tileIndex l x ∈ A

theorem measurable_isAllowedRat (l : ℕ) (w : Site d →₀ ℚ) (A : Finset (Site d)) :
    Measurable fun ω : Config d => IsAllowedRat ω l w A := by
  refine Measurable.and (Measurable.forall fun x => Measurable.forall fun _ =>
    measurable_mem_infiniteCluster x) (Measurable.forall fun x => Measurable.imp ?_
    measurable_const)
  exact (measurable_laplacian_eq _ x 0).not

/-- A real instance of the hypotheses yields a rational instance with the same marked tiles. -/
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

/-- A rational instance is a real instance. -/
theorem IsAllowedRat.real {ω : Config d} {l : ℕ} {w : Site d →₀ ℚ} {A : Finset (Site d)}
    (h : IsAllowedRat ω l w A) :
    ((w.support : Set (Site d)) ⊆ infiniteCluster ω) ∧
      (∀ x ∉ w.support, (w x : ℝ) = 0) ∧
      ∀ x, laplacian ω (fun y => (w y : ℝ)) x ≠ 0 → tileIndex l x ∈ A :=
  ⟨fun x hx => h.1 x hx, fun x hx => by simp [Finsupp.notMem_support_iff.1 hx], h.2⟩

/-- **First line as a countable conjunction.** -/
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

/-- **Second line as a countable conjunction.** -/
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

/-- **Measurability of the perimeter event.** -/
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
