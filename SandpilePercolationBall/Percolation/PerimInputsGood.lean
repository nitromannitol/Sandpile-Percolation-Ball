import SandpilePercolationBall.Percolation.PerimBound
import SandpilePercolationBall.Percolation.SparseFailures
import SandpilePercolationBall.Combinatorics.FilledThickeningSelection
import SandpilePercolationBall.Combinatorics.ThinExtensionGeometry
import SandpilePercolationBall.Green.Normalized

/-!
# The good event of the perimeter bound and Green functions

## Green functions

Almost surely a normalized Green function exists (`ae_exists_isNormalizedGreenFunction`). The
configurations outside a measurable null hull of the exceptional set form a measurable set of full
measure on which a normalized Green function exists (`normalizedGreenSet`), and a choice of it
is `normalizedGreen`.

## The good event

Let `fail l j τ` be a sparse failure family (`IsSparseFailureFamily`), a tile `τ` being irregular
when `ω ∈ fail l j τ` for some `j`. The good event `perimGood fail l ρ C_* n` asks that every
connected (sup-distance two) set of at least `n / (2d)` tile indices meeting the box of radius
`R #A`, with `R = 1 + 2d(⌈C_*⌉ + 1) + |ρ|₁`, contains at most a fraction
`ε = 1 / (8 (d + 1) 9^d)` of irregular tiles. It is measurable (`measurableSet_perimGood`) and
for tile sides `l` beyond a threshold its probability tends to one as `n → ∞`
(`tendsto_perimGood`), by the sparse failure bound.

On the good event, for a connected set `C` of tiles within `C_* N` of the root whose filled
thickening has `N ≥ n` boundary bonds, the inner endpoints within sup distance one of an
irregular tile number at most `N / (8d)` (`card_filter_irregular_le_of_mem_perimGood`): they lie
within one of the irregular tiles of the thickening of the inner endpoints, a connected set of
between `N / (2d)` and `3^d N` tiles.
-/

namespace SandpileBall

open Finset MeasureTheory Filter Topology

variable {d : ℕ}

/-! ### Green functions almost surely -/

/-- A measurable set of configurations admitting a normalized Green function with conductivity
`a`: the complement of a measurable hull of the configurations without one. -/
def normalizedGreenSet (p : unitInterval) (a : ℝ) : Set (Config d) :=
  (toMeasurable (percolation d p) {ω | ¬∃ g, IsNormalizedGreenFunction d a ω g})ᶜ

theorem measurableSet_normalizedGreenSet (p : unitInterval) (a : ℝ) :
    MeasurableSet (normalizedGreenSet (d := d) p a) :=
  (measurableSet_toMeasurable _ _).compl

theorem exists_isNormalizedGreenFunction_of_mem_normalizedGreenSet {p : unitInterval} {a : ℝ}
    {ω : Config d} (h : ω ∈ normalizedGreenSet p a) :
    ∃ g, IsNormalizedGreenFunction d a ω g := by
  by_contra hne
  exact h (subset_toMeasurable _ _ hne)

/-- **Green functions almost surely.** Given the Green function estimate of Dario and Gu, the
configurations of `normalizedGreenSet` with `a = θκ` have full measure. -/
theorem measure_normalizedGreenSet_compl (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) :
    percolation d p (normalizedGreenSet p (homogenizedConductivity d p κ))ᶜ = 0 := by
  rw [normalizedGreenSet, compl_compl, measure_toMeasurable]
  exact ae_iff.1 (ae_exists_isNormalizedGreenFunction hd hgreen)

/-- Almost every configuration lies in a set containing `normalizedGreenSet`. -/
theorem ae_mem_of_normalizedGreenSet_subset (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hgreen : GreenFunctionEstimate d p κ) {G : Set (Config d)}
    (hG : normalizedGreenSet p (homogenizedConductivity d p κ) ⊆ G) :
    ∀ᵐ ω ∂(percolation d p), ω ∈ G :=
  ae_iff.2 (measure_mono_null (fun _ h => fun h' => h (hG h'))
    (measure_normalizedGreenSet_compl hd hgreen))

open scoped Classical in
/-- A choice of normalized Green function, when one exists. -/
noncomputable def normalizedGreen (a : ℝ) (ω : Config d) : Site d → Site d → ℝ :=
  if h : ∃ g, IsNormalizedGreenFunction d a ω g then h.choose else 0

theorem isNormalizedGreenFunction_normalizedGreen {a : ℝ} {ω : Config d}
    (h : ∃ g, IsNormalizedGreenFunction d a ω g) :
    IsNormalizedGreenFunction d a ω (normalizedGreen a ω) := by
  simp only [normalizedGreen, h, ↓reduceDIte]
  exact h.choose_spec

/-! ### The good event -/

/-- The proportion `1 / (8 (d + 1) 9^d)` of irregular tiles tolerated by the good event. -/
noncomputable def perimSparseFrac (d : ℕ) : ℝ := 1 / (8 * ((d : ℝ) + 1) * 9 ^ d)

theorem perimSparseFrac_pos (d : ℕ) : 0 < perimSparseFrac d := by
  unfold perimSparseFrac
  positivity

/-- The range factor `1 + 2d(⌈C_*⌉ + 1) + |ρ|₁` of the good event at the root `ρ`. -/
noncomputable def perimSparseRadius (ρ : Site d) (Cstar : ℝ) : ℕ :=
  1 + 2 * d * (⌈Cstar⌉₊ + 1) + ∑ i, (ρ i).natAbs

open scoped Classical in
/-- **The good event** at the root `ρ` with range factor `C_*` and threshold `n`: every
connected set `A` of at least `n / (2d)` tile indices meeting the box of radius `R #A` about the
origin, `R = perimSparseRadius ρ C_*`, contains at most `ε #A` irregular tiles,
`ε = perimSparseFrac d`. -/
def perimGood (fail : ℕ → ℕ → Site d → Set (Config d)) (l : ℕ) (ρ : Site d) (Cstar : ℝ)
    (n : ℕ) : Set (Config d) :=
  {ω | ∀ A : Finset (Site d), IsConnectedFor (supAdj 2) A → n / (2 * d) ≤ #A →
    (∃ τ ∈ A, τ ∈ boxFinset (perimSparseRadius ρ Cstar * #A)) →
      (#{τ ∈ A | ∃ j, ω ∈ fail l j τ} : ℝ) ≤ perimSparseFrac d * #A}

variable {p : unitInterval} {fail : ℕ → ℕ → Site d → Set (Config d)} {C c : ℝ}

/-- **Measurability of the good event.** -/
theorem measurableSet_perimGood (hfail : IsSparseFailureFamily p fail C c) {l : ℕ} (hl : 0 < l)
    (ρ : Site d) (Cstar : ℝ) (n : ℕ) : MeasurableSet (perimGood fail l ρ Cstar n) := by
  classical
  have hcard : ∀ A : Finset (Site d),
      Measurable fun ω : Config d => (#{τ ∈ A | ∃ j, ω ∈ fail l j τ} : ℝ) := by
    intro A
    have h : (fun ω : Config d => (#{τ ∈ A | ∃ j, ω ∈ fail l j τ} : ℝ)) =
        fun ω => ∑ τ ∈ A, (⋃ j, fail l j τ).indicator (fun _ => (1 : ℝ)) ω := by
      funext ω
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun τ _ => ?_
      by_cases hτ : ∃ j, ω ∈ fail l j τ
      · rw [Set.indicator_of_mem (Set.mem_iUnion.2 hτ)]
        simp only [hτ, ↓reduceIte, Nat.cast_one]
      · rw [Set.indicator_of_notMem fun h => hτ (Set.mem_iUnion.1 h)]
        simp only [hτ, ↓reduceIte, Nat.cast_zero]
    rw [h]
    exact Finset.measurable_sum _ fun τ _ => measurable_const.indicator
      (MeasurableSet.iUnion fun j => hfail.measurableSet l j τ hl)
  refine Measurable.setOf (Measurable.forall fun A => measurable_const.imp
    (measurable_const.imp (measurable_const.imp ?_)))
  exact measurableSet_setOfPred.1 (measurableSet_le (hcard A) measurable_const)

/-- A tile side from which the good events have probability tending to one. -/
noncomputable def perimSparseLength (hfail : IsSparseFailureFamily p fail C c) : ℕ :=
  max 1 (tendsto_measure_sparseFailures_good hfail 2 (perimSparseFrac_pos d)).choose

theorem one_le_perimSparseLength (hfail : IsSparseFailureFamily p fail C c) :
    1 ≤ perimSparseLength hfail :=
  le_max_left _ _

/-- **The good event is typical.** For tile sides `l` from `perimSparseLength`, the good event
has probability tending to one as `n → ∞`. -/
theorem tendsto_perimGood (hd : 2 ≤ d) (hfail : IsSparseFailureFamily p fail C c) {l : ℕ}
    (hl : perimSparseLength hfail ≤ l) (ρ : Site d) (Cstar : ℝ) :
    Tendsto (fun n => percolation d p (perimGood fail l ρ Cstar n)) atTop (𝓝 1) := by
  have h := (tendsto_measure_sparseFailures_good hfail 2 (perimSparseFrac_pos d)).choose_spec l
    ((le_max_right _ _).trans hl) (perimSparseRadius ρ Cstar)
  exact h.comp (Nat.tendsto_div_const_atTop (by omega))

/-! ### Sparse irregular inner endpoints -/

/-- The position of an inner endpoint: within `R #X` of the origin when `#E ≤ 2d #X`. -/
private theorem abs_innerEnd_le (hd : 2 ≤ d) {ρ : Site d} {Cstar : ℝ} {C : Finset (Site d)}
    (hC : IsConnectedFor (supAdj 2) C) {c : Site d} (hc : c ∈ C)
    (hcρ : ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤ Cstar * #(edgeBoundary (filledThickening C)))
    {b : Bond d} (hb : b ∈ edgeBoundary (filledThickening C)) {X : ℕ} (hX : 1 ≤ X)
    (hEX : #(edgeBoundary (filledThickening C)) ≤ 2 * d * X) (k : Fin d) :
    |innerEnd (filledThickening C) b k| ≤ ((perimSparseRadius ρ Cstar * X : ℕ) : ℤ) := by
  set N := #(edgeBoundary (filledThickening C))
  set m := ⌈Cstar⌉₊ with hm
  set s := ∑ i, (ρ i).natAbs with hs
  have h₁ := abs_fst_sub_innerEnd_le_one (filledThickening C) b k
  have h₂ := abs_fst_sub_le_card_edgeBoundary_filledThickening hd hC hc hb k
  have h₃ : |c k - ρ k| ≤ ((m * N : ℕ) : ℤ) := by
    have h : ((|c k - ρ k| : ℤ) : ℝ) ≤ ((m * N : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact (hcρ k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil Cstar) (Nat.cast_nonneg _))
    exact_mod_cast h
  have h₄ : |ρ k| ≤ (s : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast single_le_sum (fun i _ => Nat.zero_le ((ρ i).natAbs)) (mem_univ k)
  have hR : ((perimSparseRadius ρ Cstar * X : ℕ) : ℤ) = X + 2 * d * (m + 1) * X + s * X := by
    rw [show perimSparseRadius ρ Cstar = 1 + 2 * d * (m + 1) + s from rfl]
    push_cast
    ring
  have hN : (N : ℤ) ≤ 2 * d * X := by exact_mod_cast hEX
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg _
  have hm0 : (0 : ℤ) ≤ m := Nat.cast_nonneg _
  have e₁ : ((m * N : ℕ) : ℤ) + N ≤ 2 * d * (m + 1) * X := by
    push_cast
    nlinarith
  have e₂ : (s : ℤ) ≤ s * X := by nlinarith
  rw [hR]
  rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith

open scoped Classical in
/-- **Sparse irregular inner endpoints.** On the good event, let `C` be a connected set of tiles
with a tile within `C_* N` of the root, where `N ≥ n` is the number of boundary bonds of the filled
thickening of `C`. Then the inner endpoints of the boundary bonds within sup distance one of an
irregular tile number at most `N / (8d)`. -/
theorem card_filter_irregular_le_of_mem_perimGood (hd : 2 ≤ d) {l : ℕ} {ρ : Site d}
    {Cstar : ℝ} {n : ℕ} {ω : Config d} (hω : ω ∈ perimGood fail l ρ Cstar n)
    {C : Finset (Site d)} (hC : IsConnectedFor (supAdj 2) C) {c : Site d} (hc : c ∈ C)
    (hcρ : ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤ Cstar * #(edgeBoundary (filledThickening C)))
    (hn : n ≤ #(edgeBoundary (filledThickening C))) :
    8 * d * #{x ∈ (edgeBoundary (filledThickening C)).image (innerEnd (filledThickening C)) |
        ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ∃ j, ω ∈ fail l j y} ≤
      #(edgeBoundary (filledThickening C)) := by
  set F := filledThickening C
  set E := edgeBoundary F
  set I := E.image (innerEnd F)
  set X := thicken I
  rcases E.eq_empty_or_nonempty with hE | ⟨b, hb⟩
  · have hI : I = ∅ := by simp only [I, hE, image_empty]
    simp only [hI, filter_empty, card_empty, mul_zero, zero_le]
  have hEI : #E ≤ 2 * d * #I := card_le_two_mul_card_image_innerEnd F E
  have hIX : #I ≤ #X := card_le_card (subset_thicken I)
  have hXI : #X ≤ 3 ^ d * #I := card_thicken_le I
  have hIE : #I ≤ #E := card_image_le
  have hbI : innerEnd F b ∈ I := mem_image_of_mem _ hb
  have hX1 : 1 ≤ #X := card_pos.2 ⟨_, subset_thicken I hbI⟩
  -- the thickening of the inner endpoints is connected
  have hXc : IsConnectedFor (supAdj 2) X := by
    have hIc : IsConnectedFor (supAdj 2) I :=
      (isConnectedFor_supAdj_image_innerEnd_filledThickening hd hC).mono
        fun _ _ h => h.mono (by norm_num)
    exact (isConnectedFor_thicken hIc).mono fun _ _ h => h.supAdj.mono (by norm_num)
  have hnX : n / (2 * d) ≤ #X := Nat.div_le_of_le_mul (by nlinarith)
  have hpos : ∃ τ ∈ X, τ ∈ boxFinset (perimSparseRadius ρ Cstar * #X) :=
    ⟨_, subset_thicken I hbI, mem_boxFinset.2 fun k =>
      abs_innerEnd_le hd hC hc hcρ hb hX1 (by nlinarith) k⟩
  have hsparse := hω X hXc hnX hpos
  -- the irregular inner endpoints lie within one of the irregular tiles of `X`
  have hsub : {x ∈ I | ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ∃ j, ω ∈ fail l j y} ⊆
      thicken {y ∈ X | ∃ j, ω ∈ fail l j y} := by
    intro x hx
    obtain ⟨hxI, y, hy, hyf⟩ := mem_filter.1 hx
    refine mem_thicken.2 ⟨y, mem_filter.2 ⟨mem_thicken.2 ⟨x, hxI, hy⟩, hyf⟩, fun i => ?_⟩
    rw [abs_sub_comm]
    exact hy i
  have hbad : (#{x ∈ I | ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ∃ j, ω ∈ fail l j y} : ℝ) ≤
      3 ^ d * #{y ∈ X | ∃ j, ω ∈ fail l j y} := by
    exact_mod_cast (card_le_card hsub).trans (card_thicken_le _)
  have hXE : (#X : ℝ) ≤ 3 ^ d * #E := by
    have : #X ≤ 3 ^ d * #E := hXI.trans (Nat.mul_le_mul_left _ hIE)
    exact_mod_cast this
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hfrac : 8 * (d : ℝ) * 9 ^ d * perimSparseFrac d ≤ 1 := by
    unfold perimSparseFrac
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 9) d]
  have key : (8 * d * #{x ∈ I | ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ∃ j, ω ∈ fail l j y} : ℝ) ≤
      #E := by
    have h9 : (9 : ℝ) ^ d = 3 ^ d * 3 ^ d := by rw [← mul_pow]; norm_num
    have hε := (perimSparseFrac_pos d).le
    have hE0 : (0 : ℝ) ≤ #E := Nat.cast_nonneg _
    calc (8 * d * #{x ∈ I | ∃ y, (∀ i, |y i - x i| ≤ 1) ∧ ∃ j, ω ∈ fail l j y} : ℝ)
        ≤ 8 * d * (3 ^ d * (perimSparseFrac d * #X)) := by gcongr; exact hbad.trans (by gcongr)
      _ ≤ 8 * d * (3 ^ d * (perimSparseFrac d * (3 ^ d * #E))) := by gcongr
      _ = (8 * d * 9 ^ d * perimSparseFrac d) * #E := by rw [h9]; ring
      _ ≤ 1 * #E := mul_le_mul_of_nonneg_right hfrac hE0
      _ = #E := one_mul _
  exact_mod_cast key

end SandpileBall
