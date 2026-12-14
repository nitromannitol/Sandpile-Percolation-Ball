import SandpilePercolationBall.Percolation.FiniteEnergy
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent

/-!
# Mixing of the shift of bond percolation

The shifts `shiftConfig v` of bond percolation are mixing: for all measurable events `A` and `B`,
`ℙ_p(A ∩ shiftConfig v ⁻¹' B) → ℙ_p(A) ℙ_p(B)` as `‖v‖ → ∞`, that is, along the cofinite filter
of `ℤ^d` (`comap_norm_atTop_eq_cofinite`).

* If `A` depends on the bonds of `S` and `B` on the bonds of `T`, then `shiftConfig v ⁻¹' B`
  depends on the bonds of `T` translated by `v`. When this translate is disjoint from `S`, the two
  events are independent and `ℙ_p(A ∩ shiftConfig v ⁻¹' B) = ℙ_p(A) ℙ_p(B)`, since the shift
  preserves `ℙ_p`. For finite `S` and `T` this holds for all but finitely many `v`.
* Measurable events are approximated in measure by local events (cylinder events), which form a
  ring of sets generating the product σ-algebra. The general case follows.

## Main statements

* `measure_inter_preimage_shiftConfig_eq_mul`: the exact product formula for events depending on
  disjoint sets of bonds after translation.
* `tendsto_measure_inter_shift_cylinder`: mixing for local events.
* `exists_dependsOn_measure_symmDiff_lt`: approximation of measurable events by local events.
* `tendsto_measure_inter_shift`, `tendsto_measureReal_inter_shift`: the shift is mixing.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal symmDiff

namespace SandpileBall

variable {d : ℕ}

/-- On `ℤ^d`, the cofinite filter is the filter of `‖v‖ → ∞`. -/
lemma comap_norm_atTop_eq_cofinite : comap (fun v : Site d => ‖v‖) atTop = cofinite := by
  rw [← cocompact_eq_cofinite, ← Metric.cobounded_eq_cocompact]
  exact comap_norm_atTop

/-- A local event is measurable. -/
lemma measurableSet_of_dependsOn {A : Set (Config d)} {S : Finset (Bond d)}
    (hA : DependsOn (· ∈ A) (S : Set (Bond d))) : MeasurableSet A :=
  measurableSet_of_local S.finite_toSet fun _ _ h => (hA h).to_iff

/-- If `B` depends on the bonds of `T`, then `shiftConfig v ⁻¹' B` depends on the bonds of `T`
translated by `v`. -/
lemma dependsOn_preimage_shiftConfig {B : Set (Config d)} {T : Set (Bond d)}
    (hB : DependsOn (· ∈ B) T) (v : Site d) :
    DependsOn (· ∈ shiftConfig v ⁻¹' B) ((fun b : Bond d => (b.1 + v, b.2)) '' T) :=
  fun _ _ h => hB fun _ hb => h _ (Set.mem_image_of_mem _ hb)

/-- If `A` depends on the bonds of `S`, `B` depends on the bonds of `T`, and the translate of `T`
by `v` is disjoint from `S`, then `A` and `shiftConfig v ⁻¹' B` are independent. -/
theorem measure_inter_preimage_shiftConfig_eq_mul (p : unitInterval) {A B : Set (Config d)}
    {S T : Set (Bond d)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAS : DependsOn (· ∈ A) S) (hBT : DependsOn (· ∈ B) T) {v : Site d}
    (hv : Disjoint S ((fun b : Bond d => (b.1 + v, b.2)) '' T)) :
    percolation d p (A ∩ shiftConfig v ⁻¹' B) = percolation d p A * percolation d p B := by
  have hm := measurePreserving_shiftConfig p v
  rw [measure_inter_eq_mul_of_dependsOn p hA (hm.measurable hB) hAS
    (dependsOn_preimage_shiftConfig hBT v) hv, hm.measure_preimage hB.nullMeasurableSet]

/-- For finite sets of bonds `S` and `T`, the translate of `T` by `v` is disjoint from `S` for all
but finitely many `v`. -/
lemma eventually_disjoint_image_shift (S T : Finset (Bond d)) :
    ∀ᶠ v in cofinite, Disjoint (S : Set (Bond d)) ((fun b : Bond d => (b.1 + v, b.2)) '' T) := by
  refine ((S ×ˢ T).image fun x : Bond d × Bond d => x.1.1 - x.2.1).finite_toSet
    |>.eventually_cofinite_notMem.mono fun v hv => ?_
  rw [Set.disjoint_left]
  rintro b hb ⟨t, ht, rfl⟩
  exact hv (Finset.mem_coe.2 (Finset.mem_image.2
    ⟨((t.1 + v, t.2), t), Finset.mem_product.2 ⟨hb, ht⟩, by simp⟩))

/-- **Mixing for local events.** If `A` and `B` depend on finitely many bonds, then
`ℙ_p(A ∩ shiftConfig v ⁻¹' B) = ℙ_p(A) ℙ_p(B)` for all but finitely many `v`; in particular
`ℙ_p(A ∩ shiftConfig v ⁻¹' B) → ℙ_p(A) ℙ_p(B)` as `‖v‖ → ∞`. -/
theorem tendsto_measure_inter_shift_cylinder (p : unitInterval) {A B : Set (Config d)}
    {S T : Finset (Bond d)} (hAS : DependsOn (· ∈ A) (S : Set (Bond d)))
    (hBT : DependsOn (· ∈ B) (T : Set (Bond d))) :
    Tendsto (fun v => percolation d p (A ∩ shiftConfig v ⁻¹' B)) cofinite
      (𝓝 (percolation d p A * percolation d p B)) :=
  tendsto_const_nhds.congr' ((eventually_disjoint_image_shift S T).mono fun _ hv =>
    (measure_inter_preimage_shiftConfig_eq_mul p (measurableSet_of_dependsOn hAS)
      (measurableSet_of_dependsOn hBT) hAS hBT hv).symm)

/-- **Approximation by local events.** Every measurable event is approximated in measure by
events depending on finitely many bonds. -/
theorem exists_dependsOn_measure_symmDiff_lt (p : unitInterval) {A : Set (Config d)}
    (hA : MeasurableSet A) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (S : Finset (Bond d)) (A' : Set (Config d)), DependsOn (· ∈ A') (S : Set (Bond d)) ∧
      percolation d p (A' ∆ A) < ε := by
  obtain ⟨t, ht, hlt⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := percolation d p) isSetRing_measurableCylinders ⟨{Set.univ}, Set.countable_singleton _,
      Set.singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
    generateFrom_measurableCylinders.symm hA hε
  obtain ⟨s, S, -, rfl⟩ := (mem_measurableCylinders t).1 ht
  refine ⟨s, cylinder s S, fun ω ω' h => ?_, hlt⟩
  have : s.restrict ω = s.restrict ω' := funext fun b => h b (Finset.mem_coe.2 b.2)
  simp only [mem_cylinder, this]

private lemma inter_symmDiff_inter_subset {α : Type*} (s t u v : Set α) :
    (s ∩ t) ∆ (u ∩ v) ⊆ s ∆ u ∪ t ∆ v := by
  intro x hx
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at hx ⊢
  tauto

/-- **The shift of bond percolation is mixing**, with real-valued probabilities. -/
theorem tendsto_measureReal_inter_shift (p : unitInterval) {A B : Set (Config d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun v => (percolation d p).real (A ∩ shiftConfig v ⁻¹' B)) cofinite
      (𝓝 ((percolation d p).real A * (percolation d p).real B)) := by
  set μ := percolation d p
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 5) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨S, A', hA'S, hA'⟩ := exists_dependsOn_measure_symmDiff_lt p hA hε'
  obtain ⟨T, B', hB'T, hB'⟩ := exists_dependsOn_measure_symmDiff_lt p hB hε'
  have hA'm := measurableSet_of_dependsOn hA'S
  have hB'm := measurableSet_of_dependsOn hB'T
  have hδA : μ.real (A ∆ A') < ε / 5 := by
    rw [symmDiff_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hA'
  have hδB : μ.real (B ∆ B') < ε / 5 := by
    rw [symmDiff_comm]
    exact ENNReal.toReal_lt_of_lt_ofReal hB'
  have hAA' : |μ.real A - μ.real A'| ≤ μ.real (A ∆ A') :=
    abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet hA'm.nullMeasurableSet
  have hBB' : |μ.real B - μ.real B'| ≤ μ.real (B ∆ B') :=
    abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hB'm.nullMeasurableSet
  filter_upwards [eventually_disjoint_image_shift S T] with v hv
  have hm : MeasurePreserving (shiftConfig v) μ μ := measurePreserving_shiftConfig p v
  have heq : μ.real (A' ∩ shiftConfig v ⁻¹' B') = μ.real A' * μ.real B' := by
    have h : μ (A' ∩ shiftConfig v ⁻¹' B') = μ A' * μ B' :=
      measure_inter_preimage_shiftConfig_eq_mul p hA'm hB'm hA'S hB'T hv
    rw [measureReal_def, h, ENNReal.toReal_mul, measureReal_def, measureReal_def]
  have h₁ : |μ.real (A ∩ shiftConfig v ⁻¹' B) - μ.real (A' ∩ shiftConfig v ⁻¹' B')| ≤
      μ.real (A ∆ A') + μ.real (B ∆ B') := by
    refine (abs_measureReal_sub_le_measureReal_symmDiff
      (hA.inter (hm.measurable hB)).nullMeasurableSet
      (hA'm.inter (hm.measurable hB'm)).nullMeasurableSet).trans ?_
    calc μ.real ((A ∩ shiftConfig v ⁻¹' B) ∆ (A' ∩ shiftConfig v ⁻¹' B'))
        ≤ μ.real (A ∆ A' ∪ shiftConfig v ⁻¹' (B ∆ B')) := by
          rw [Set.preimage_symmDiff]
          exact measureReal_mono (inter_symmDiff_inter_subset _ _ _ _)
      _ ≤ μ.real (A ∆ A') + μ.real (shiftConfig v ⁻¹' (B ∆ B')) := measureReal_union_le _ _
      _ = μ.real (A ∆ A') + μ.real (B ∆ B') := by
          congr 1
          rw [measureReal_def, measureReal_def,
            hm.measure_preimage (hB.symmDiff hB'm).nullMeasurableSet]
  have h₂ : |μ.real A' * μ.real B' - μ.real A * μ.real B| ≤
      μ.real (A ∆ A') + μ.real (B ∆ B') := by
    have hB1 : μ.real B ≤ 1 := measureReal_le_one
    have hA'1 : μ.real A' ≤ 1 := measureReal_le_one
    have hB0 : 0 ≤ μ.real B := measureReal_nonneg
    have hA'0 : 0 ≤ μ.real A' := measureReal_nonneg
    have : μ.real A' * μ.real B' - μ.real A * μ.real B =
        (μ.real A' - μ.real A) * μ.real B + μ.real A' * (μ.real B' - μ.real B) := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hB0, abs_of_nonneg hA'0, abs_sub_comm _ (μ.real A),
      abs_sub_comm _ (μ.real B)]
    gcongr
    · exact (mul_le_of_le_one_right (abs_nonneg _) hB1).trans hAA'
    · exact (mul_le_of_le_one_left (abs_nonneg _) hA'1).trans hBB'
  rw [Real.dist_eq]
  calc |μ.real (A ∩ shiftConfig v ⁻¹' B) - μ.real A * μ.real B|
      ≤ |μ.real (A ∩ shiftConfig v ⁻¹' B) - μ.real (A' ∩ shiftConfig v ⁻¹' B')| +
          |μ.real A' * μ.real B' - μ.real A * μ.real B| := by
        rw [← heq]
        exact abs_sub_le _ _ _
    _ ≤ 2 * (μ.real (A ∆ A') + μ.real (B ∆ B')) := by linarith
    _ < ε := by linarith

/-- **The shift of bond percolation is mixing**: for all measurable events `A` and `B`,
`ℙ_p(A ∩ shiftConfig v ⁻¹' B) → ℙ_p(A) ℙ_p(B)` as `‖v‖ → ∞`. -/
theorem tendsto_measure_inter_shift (p : unitInterval) {A B : Set (Config d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun v => percolation d p (A ∩ shiftConfig v ⁻¹' B)) cofinite
      (𝓝 (percolation d p A * percolation d p B)) := by
  rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)), ENNReal.toReal_mul]
  exact tendsto_measureReal_inter_shift p hA hB

end SandpileBall
