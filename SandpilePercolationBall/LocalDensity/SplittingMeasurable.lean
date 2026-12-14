import SandpilePercolationBall.Combinatorics.ThinExtensionDefs
import SandpilePercolationBall.Percolation.Density

/-!
# Measurability of the perimeter bound at a root

The two lines of the perimeter bound `PerimAt ω l ρ n C₁ C₂ C_*` quantify over all real functions
`w`, an uncountable family. They are nevertheless measurable events in `ω`.

The ω-independent part of each line (the hypotheses on the component and the conclusion) only
depends on `w` through its marked tiles, hence through the finite set `T` of sites of `S` where
`w` does not vanish. The ω-dependent hypotheses on `w` (its support lies in the infinite cluster,
its Laplacian vanishes outside the allowed tiles) are, for fixed `T` and allowed tiles `A`,
captured by the *realizability event*: `T ⊆ C∞(ω)` and some `w` with nonzero set exactly `T` has
`L w ≠ 0` only on tiles of `A`. The first condition is a finite intersection of the events
`{x ∈ C∞}`. The second is local: a function with nonzero set `T` has vanishing Laplacian outside
the thickening of `T`, whatever the configuration, and the Laplacian at a site only depends on
the bonds at that site. Each line is then a countable intersection, over `T`, the allowed data
and the root tile `τ`, of events "a fixed proposition fails, or the configuration is not
realizable".

## Main results

* `measurableSet_perimLineOne`, `measurableSet_perimLineTwo`: each line of (perim) is a
  measurable event.
* `measurableSet_perimAt`: the perimeter bound at a root is a measurable event.
-/

namespace SandpileBall

open Finset MeasureTheory

variable {d : ℕ}

/-! ### The Laplacian of a function with a given nonzero set -/

/-- The Laplacian at `x` only depends on the bonds `(x, i)` and `(x - eᵢ, i)`. -/
private lemma laplacian_congr_config_perimMeas {ω ω' : Config d} (h : Site d → ℝ) {x : Site d}
    (hω : ∀ i : Fin d, ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    laplacian ω h x = laplacian ω' h x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hω i).1, (hω i).2]

/-- A function vanishing at `x` and at its lattice neighbours has vanishing Laplacian at `x`. -/
private lemma laplacian_eq_zero_perimMeas {ω : Config d} {h : Site d → ℝ} {x : Site d}
    (hx : h x = 0) (hp : ∀ i, h (x + unitVec i) = 0) (hm : ∀ i, h (x - unitVec i) = 0) :
    laplacian ω h x = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [hx, hp i, hm i]

private lemma abs_unitVec_apply_le_one_perimMeas (i j : Fin d) : |unitVec i j| ≤ 1 := by
  unfold unitVec
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [h]

/-- If `ω` and `ω'` agree on the bonds at the sites of the thickening of `T`, then every function
vanishing outside `T` has the same Laplacian under `ω` and `ω'`. -/
private lemma laplacian_congr_of_thicken_perimMeas {T : Finset (Site d)} {ω ω' : Config d}
    (hωω' : ∀ x ∈ thicken T, ∀ i : Fin d,
      ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i))
    {w : Site d → ℝ} (hw : ∀ x ∉ T, w x = 0) (x : Site d) :
    laplacian ω w x = laplacian ω' w x := by
  by_cases hx : x ∈ thicken T
  · exact laplacian_congr_config_perimMeas w (hωω' x hx)
  · have key : ∀ y, (∀ j, |x j - y j| ≤ 1) → w y = 0 := fun y hy =>
      hw y fun hyT => hx (mem_thicken.2 ⟨y, hyT, hy⟩)
    have h0 : ∀ ω₀ : Config d, laplacian ω₀ w x = 0 := fun _ =>
      laplacian_eq_zero_perimMeas (key x fun j => by simp)
        (fun i => key _ fun j => by simpa using abs_unitVec_apply_le_one_perimMeas i j)
        (fun i => key _ fun j => by simpa using abs_unitVec_apply_le_one_perimMeas i j)
    rw [h0, h0]

/-! ### The realizability event -/

/-- The configurations for which the finite set `T` lies in the infinite cluster and some real
function with nonzero set exactly `T` has nonvanishing Laplacian only on tiles of `A`. -/
private def realizable_perimMeas (l : ℕ) (T A : Finset (Site d)) : Set (Config d) :=
  {ω | (T : Set (Site d)) ⊆ infiniteCluster ω ∧ ∃ w : Site d → ℝ, (∀ x, w x ≠ 0 ↔ x ∈ T) ∧
    ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A}

private lemma measurableSet_realizable_perimMeas (l : ℕ) (T A : Finset (Site d)) :
    MeasurableSet (realizable_perimMeas l T A) := by
  have h₁ : MeasurableSet {ω : Config d | (T : Set (Site d)) ⊆ infiniteCluster ω} := by
    have h : {ω : Config d | (T : Set (Site d)) ⊆ infiniteCluster ω} =
        ⋂ x ∈ (T : Set (Site d)), {ω | x ∈ infiniteCluster ω} := by
      ext ω
      simp [Set.subset_def]
    rw [h]
    exact MeasurableSet.biInter T.countable_toSet fun x _ => measurableSet_mem_infiniteCluster x
  have h₂ : MeasurableSet {ω : Config d | ∃ w : Site d → ℝ, (∀ x, w x ≠ 0 ↔ x ∈ T) ∧
      ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A} := by
    refine measurableSet_of_local (S := ⋃ x ∈ (thicken T : Set (Site d)),
      ((Set.range fun i : Fin d => (x, i)) ∪ Set.range fun i : Fin d => (x - unitVec i, i)))
      ((thicken T).finite_toSet.biUnion fun _ _ =>
        (Set.finite_range _).union (Set.finite_range _)) fun ω ω' hωω' => ?_
    have hagree : ∀ x ∈ thicken T, ∀ i : Fin d,
        ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i) :=
      fun x hx i => ⟨hωω' _ (Set.mem_biUnion (Finset.mem_coe.2 hx) (.inl ⟨i, rfl⟩)),
        hωω' _ (Set.mem_biUnion (Finset.mem_coe.2 hx) (.inr ⟨i, rfl⟩))⟩
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun w => and_congr_right fun hw => forall_congr' fun x => ?_
    rw [laplacian_congr_of_thicken_perimMeas hagree
      (fun y hy => by_contra fun h => hy ((hw y).1 h)) x]
  exact h₁.inter h₂

/-- For a fixed proposition `P`, the event "`P` fails or `ω` is not realizable" is measurable. -/
private lemma measurable_imp_not_mem_realizable_perimMeas (P : Prop) (l : ℕ)
    (T A : Finset (Site d)) :
    Measurable fun ω : Config d => ¬ P → ω ∉ realizable_perimMeas l T A :=
  measurable_const.imp (measurableSet_realizable_perimMeas l T A).mem.not

/-- The marked tiles of `w` on `S` only depend on the nonzero set `T` of `w` on `S`. -/
private lemma markedTiles_eq_image_union_perimMeas {l : ℕ} {w : Site d → ℝ}
    {S T A : Finset (Site d)} (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ w x ≠ 0) :
    markedTiles l w S A = T.image (tileIndex l) ∪ A := by
  ext τ
  simp only [mem_markedTiles, mem_union, mem_image, hT, and_assoc]

/-- The realizability event for the nonzero set of a function satisfying the hypotheses of the
perimeter bound. -/
private lemma mem_realizable_filter_perimMeas {l : ℕ} {ω : Config d} {w : Site d → ℝ}
    {S A : Finset (Site d)} [DecidablePred fun x => w x ≠ 0]
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) (hw0 : ∀ x ∉ S, w x = 0)
    (hL : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A) :
    ω ∈ realizable_perimMeas l (S.filter fun x => w x ≠ 0) A :=
  ⟨fun x hx => hS (mem_filter.1 hx).1, w, fun x => by
    rw [mem_filter]
    exact ⟨fun h0 => ⟨by_contra fun hx => h0 (hw0 x hx), h0⟩, And.right⟩, hL⟩

/-- A realizing function `w` of `T` vanishes outside `T`. -/
private lemma eq_zero_of_realizing_perimMeas {T : Finset (Site d)} {w : Site d → ℝ}
    (hwT : ∀ x, w x ≠ 0 ↔ x ∈ T) : ∀ x ∉ T, w x = 0 :=
  fun x hx => by_contra fun h0 => hx ((hwT x).1 h0)

/-- The nonzero set on `T` of a realizing function `w` of `T` is `T`. -/
private lemma mem_iff_of_realizing_perimMeas {T : Finset (Site d)} {w : Site d → ℝ}
    (hwT : ∀ x, w x ≠ 0 ↔ x ∈ T) (x : Site d) : x ∈ T ↔ x ∈ T ∧ w x ≠ 0 :=
  ⟨fun hx => ⟨hx, (hwT x).2 hx⟩, And.left⟩

/-! ### The first line -/

/-- The configuration-independent part of the first line, for the marked tiles `K`. -/
private def LineOneConcl_perimMeas (ρ : Site d) (n : ℕ) (C₁ Cstar : ℝ) (K A : Finset (Site d))
    (τ : Site d) : Prop :=
  n ≤ #(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ))) →
    (∃ c ∈ componentFor (supAdj 2) K τ, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤
      Cstar * #(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ)))) →
    (∀ a ∈ componentFor (supAdj 2) K τ, a ∈ A →
      ∃ b ∈ edgeBoundary (filledThickening (componentFor (supAdj 2) K τ)),
        ∀ i, |a i - b.1 i| ≤ 5) →
    (#(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ))) : ℝ) ≤
      C₁ * #{a ∈ componentFor (supAdj 2) K τ | a ∈ A}

private lemma setOf_perimLineOne_eq_perimMeas (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ Cstar : ℝ) :
    {ω : Config d | PerimLineOne ω l ρ n C₁ Cstar} =
      {ω | ∀ (T A : Finset (Site d)) (τ : Site d),
        ¬ LineOneConcl_perimMeas ρ n C₁ Cstar (T.image (tileIndex l) ∪ A) A τ →
          ω ∉ realizable_perimMeas l T A} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro h T A τ hbad ⟨hT, w, hwT, hL⟩
    have h' : LineOneConcl_perimMeas ρ n C₁ Cstar (markedTiles l w T A) A τ :=
      h w T A τ hT (eq_zero_of_realizing_perimMeas hwT) hL
    rw [markedTiles_eq_image_union_perimMeas (mem_iff_of_realizing_perimMeas hwT)] at h'
    exact hbad h'
  · intro h w S A τ hS hw0 hL
    classical
    change LineOneConcl_perimMeas ρ n C₁ Cstar (markedTiles l w S A) A τ
    rw [markedTiles_eq_image_union_perimMeas fun x => mem_filter (p := fun x => w x ≠ 0)]
    by_contra hbad
    exact h _ A τ hbad (mem_realizable_filter_perimMeas hS hw0 hL)

/-- The first line of the perimeter bound at a root is a measurable event. -/
theorem measurableSet_perimLineOne (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ Cstar : ℝ) :
    MeasurableSet {ω : Config d | PerimLineOne ω l ρ n C₁ Cstar} := by
  rw [setOf_perimLineOne_eq_perimMeas]
  exact Measurable.setOf (Measurable.forall fun T => Measurable.forall fun A =>
    Measurable.forall fun τ => measurable_imp_not_mem_realizable_perimMeas _ l T A)

/-! ### The second line -/

/-- The configuration-independent part of the second line, for the marked tiles `K`. -/
private def LineTwoConcl_perimMeas (ρ : Site d) (n : ℕ) (C₂ Cstar : ℝ) (K Y : Finset (Site d))
    (M : ℕ) (τ : Site d) : Prop :=
  1 ≤ M →
    (∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i) →
    (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∃ i, ((2 * M + 3 : ℕ) : ℤ) ≤ |y i - y' i|) →
    n ≤ #(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ))) →
    (∃ c ∈ componentFor (supAdj 2) K τ, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤
      Cstar * #(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ)))) →
    (#(edgeBoundary (filledThickening (componentFor (supAdj 2) K τ))) : ℝ) ≤
      C₂ * #{y ∈ Y | y ∈ componentFor (supAdj 2) K τ} * (M : ℝ) ^ (d - 1)

private lemma setOf_perimLineTwo_eq_perimMeas (l : ℕ) (ρ : Site d) (n : ℕ) (C₂ Cstar : ℝ) :
    {ω : Config d | PerimLineTwo ω l ρ n C₂ Cstar} =
      {ω | ∀ (T Y : Finset (Site d)) (M : ℕ) (τ : Site d),
        ¬ LineTwoConcl_perimMeas ρ n C₂ Cstar (T.image (tileIndex l) ∪ cubeTiles Y M) Y M τ →
          ω ∉ realizable_perimMeas l T (cubeTiles Y M)} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro h T Y M τ hbad ⟨hT, w, hwT, hL⟩
    have h' : LineTwoConcl_perimMeas ρ n C₂ Cstar (markedTiles l w T (cubeTiles Y M)) Y M τ :=
      fun hM hrow hgap => h w T Y M τ hT (eq_zero_of_realizing_perimMeas hwT) hM hrow hgap hL
    rw [markedTiles_eq_image_union_perimMeas (mem_iff_of_realizing_perimMeas hwT)] at h'
    exact hbad h'
  · intro h w S Y M τ hS hw0 hM hrow hgap hL
    classical
    have key : LineTwoConcl_perimMeas ρ n C₂ Cstar (markedTiles l w S (cubeTiles Y M)) Y M τ := by
      rw [markedTiles_eq_image_union_perimMeas fun x => mem_filter (p := fun x => w x ≠ 0)]
      by_contra hbad
      exact h _ Y M τ hbad (mem_realizable_filter_perimMeas hS hw0 hL)
    exact key hM hrow hgap

/-- The second line of the perimeter bound at a root is a measurable event. -/
theorem measurableSet_perimLineTwo (l : ℕ) (ρ : Site d) (n : ℕ) (C₂ Cstar : ℝ) :
    MeasurableSet {ω : Config d | PerimLineTwo ω l ρ n C₂ Cstar} := by
  rw [setOf_perimLineTwo_eq_perimMeas]
  exact Measurable.setOf (Measurable.forall fun T => Measurable.forall fun Y =>
    Measurable.forall fun M => Measurable.forall fun τ =>
      measurable_imp_not_mem_realizable_perimMeas _ l T (cubeTiles Y M))

/-! ### The perimeter bound -/

/-- The perimeter bound at a root is a measurable event. -/
theorem measurableSet_perimAt (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) :
    MeasurableSet {ω : Config d | PerimAt ω l ρ n C₁ C₂ Cstar} := by
  have h : {ω : Config d | PerimAt ω l ρ n C₁ C₂ Cstar} =
      {ω | PerimLineOne ω l ρ n C₁ Cstar} ∩ {ω | PerimLineTwo ω l ρ n C₂ Cstar} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [h]
  exact (measurableSet_perimLineOne l ρ n C₁ Cstar).inter
    (measurableSet_perimLineTwo l ρ n C₂ Cstar)

end SandpileBall
