import SandpilePercolationBall.Percolation.SparseFailuresIndep
import Mathlib.Probability.Independence.Integration

/-!
# Products of nearly local functions of bond percolation

Under bond percolation, functions `ψ_i ≥ 0` of the states of pairwise disjoint sets of bonds are
independent, so the integral of their product is the product of their integrals. This file
transfers the product formula, up to an additive error, to functions `φ_i` with values in
`[0, 1]` which agree with such local proxies `ψ_i` outside events of probability at most `ε`.

Since `φ_i, ψ_i ∈ [0, 1]`, a product changes by at most the number of factors which change:
`∏ φ_i ≤ ∏ ψ_i + ∑ 1{φ_i ≠ ψ_i}`. Integrating gives `∫ ∏ φ_i ≤ ∫ ∏ ψ_i + n ε`, the product
formula gives `∫ ∏ ψ_i = ∏ ∫ ψ_i`, and `∫ ψ_i ≤ ∫ φ_i + ε` with the same telescoping bound gives
`∏ ∫ ψ_i ≤ ∏ ∫ φ_i + n ε`. Hence `∫ ∏ φ_i ≤ ∏ ∫ φ_i + 2 n ε`, and symmetrically. No measurability
of the `φ_i` is needed: the integrals are lower Lebesgue integrals and the events `{φ_i ≠ ψ_i}`
are only measured by the outer measure.

## Main statements

* `lintegral_mul_eq_of_dependsOn`, `lintegral_prod_eq_prod_lintegral_of_dependsOn`: the product
  formula for measurable functions of disjoint sets of bonds.
* `prod_le_prod_add_sum`: the telescoping bound for products of numbers in `[0, 1]`.
* `lintegral_prod_le_prod_lintegral_add`, `prod_lintegral_le_lintegral_prod_add`: the comparison
  of the integral of a product with the product of the integrals.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The product formula -/

section Product

/-- A measurable function which only depends on the bonds of `S` is measurable for the σ-algebra
of the bonds of `S`. -/
theorem measurable_bondSigmaAlgebra_of_dependsOn {β : Type*} [MeasurableSpace β]
    {F : Config d → β} {S : Set (Bond d)} (hF : Measurable F) (hFS : DependsOn F S) :
    Measurable[bondSigmaAlgebra S] F := fun _ hU =>
  measurableSet_bondSigmaAlgebra (hF hU) fun ω ω' h => by simp only [Set.mem_preimage, hFS h]

/-- Under bond percolation, the integral of the product of two measurable functions of disjoint
sets of bonds is the product of their integrals. -/
theorem lintegral_mul_eq_of_dependsOn (p : unitInterval) {F G : Config d → ℝ≥0∞}
    {S T : Set (Bond d)} (hF : Measurable F) (hG : Measurable G) (hFS : DependsOn F S)
    (hGT : DependsOn G T) (hST : Disjoint S T) :
    ∫⁻ ω, F ω * G ω ∂percolation d p =
      (∫⁻ ω, F ω ∂percolation d p) * ∫⁻ ω, G ω ∂percolation d p :=
  lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (bondSigmaAlgebra_le S)
    (bondSigmaAlgebra_le T) (indep_bondSigmaAlgebra p hST)
    (measurable_bondSigmaAlgebra_of_dependsOn hF hFS)
    (measurable_bondSigmaAlgebra_of_dependsOn hG hGT)

/-- **Product formula.** Under bond percolation, the integral of the product of finitely many
measurable functions of pairwise disjoint sets of bonds is the product of their integrals. -/
theorem lintegral_prod_eq_prod_lintegral_of_dependsOn (p : unitInterval) {ι : Type*}
    (I : Finset ι) {ψ : ι → Config d → ℝ≥0∞} {S : ι → Set (Bond d)}
    (hψ : ∀ i ∈ I, Measurable (ψ i)) (hψS : ∀ i ∈ I, DependsOn (ψ i) (S i))
    (hS : (I : Set ι).PairwiseDisjoint S) :
    ∫⁻ ω, ∏ i ∈ I, ψ i ω ∂percolation d p = ∏ i ∈ I, ∫⁻ ω, ψ i ω ∂percolation d p := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hψ' : ∀ i ∈ I, Measurable (ψ i) := fun i hi => hψ i (Finset.mem_insert_of_mem hi)
    have hψS' : ∀ i ∈ I, DependsOn (ψ i) (S i) :=
      fun i hi => hψS i (Finset.mem_insert_of_mem hi)
    have hS' : (I : Set ι).PairwiseDisjoint S :=
      hS.subset (by simp only [Finset.coe_insert]; exact Set.subset_insert a I)
    have hdisj : Disjoint (S a) (⋃ i ∈ I, S i) := by
      refine Set.disjoint_iUnion₂_right.2 fun i hi => ?_
      refine hS (Finset.mem_coe.2 (Finset.mem_insert_self a I))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    have hdep : DependsOn (fun ω => ∏ i ∈ I, ψ i ω) (⋃ i ∈ I, S i) := fun ω ω' h =>
      Finset.prod_congr rfl fun i hi => hψS' i hi fun b hb => h b (Set.mem_biUnion hi hb)
    simp only [Finset.prod_insert ha]
    rw [lintegral_mul_eq_of_dependsOn p (hψ a (Finset.mem_insert_self a I))
      (Finset.measurable_prod I hψ') (hψS a (Finset.mem_insert_self a I)) hdep hdisj,
      ih hψ' hψS' hS']

end Product

/-! ### Comparison of products -/

section Comparison

/-- **Telescoping bound.** For numbers `a_i, b_i ∈ [0, 1]` with `a_i ≤ b_i + c_i`,
`∏ a_i ≤ ∏ b_i + ∑ c_i`. -/
theorem prod_le_prod_add_sum {ι : Type*} (I : Finset ι) {a b c : ι → ℝ≥0∞}
    (ha : ∀ i ∈ I, a i ≤ 1) (hb : ∀ i ∈ I, b i ≤ 1) (hab : ∀ i ∈ I, a i ≤ b i + c i) :
    ∏ i ∈ I, a i ≤ ∏ i ∈ I, b i + ∑ i ∈ I, c i := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert j I hj ih =>
    have hjI := Finset.mem_insert_self j I
    have hmem : ∀ i ∈ I, i ∈ insert j I := fun i hi => Finset.mem_insert_of_mem hi
    have hA : ∏ i ∈ I, a i ≤ 1 := Finset.prod_le_one fun i hi => ha i (hmem i hi)
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    calc a j * ∏ i ∈ I, a i ≤ (b j + c j) * ∏ i ∈ I, a i := by gcongr; exact hab j hjI
      _ = b j * ∏ i ∈ I, a i + c j * ∏ i ∈ I, a i := add_mul _ _ _
      _ ≤ b j * (∏ i ∈ I, b i + ∑ i ∈ I, c i) + c j * 1 := by
          gcongr
          exact ih (fun i hi => ha i (hmem i hi)) (fun i hi => hb i (hmem i hi))
            fun i hi => hab i (hmem i hi)
      _ = b j * ∏ i ∈ I, b i + b j * ∑ i ∈ I, c i + c j := by rw [mul_add, mul_one]
      _ ≤ b j * ∏ i ∈ I, b i + 1 * ∑ i ∈ I, c i + c j := by gcongr; exact hb j hjI
      _ = b j * ∏ i ∈ I, b i + (c j + ∑ i ∈ I, c i) := by ring

variable (p : unitInterval) {ι : Type*} (I : Finset ι) {ε : ℝ≥0∞}

/-- A function with values in `[0, 1]` is at most another one plus the indicator of a set
containing the points where they differ. -/
private theorem le_add_indicator {f g : Config d → ℝ≥0∞} {N : Set (Config d)}
    (hf : ∀ ω, f ω ≤ 1) (hN : ∀ ω, f ω ≠ g ω → ω ∈ N) (ω : Config d) :
    f ω ≤ g ω + N.indicator 1 ω := by
  by_cases h : f ω = g ω
  · rw [h]
    exact le_self_add
  · rw [Set.indicator_of_mem (hN ω h), Pi.one_apply]
    exact (hf ω).trans le_add_self

/-- If `f ≤ g + 1_N` for a measurable `N` with `ℙ(N) ≤ ε`, then `∫ f ≤ ∫ g + ε`. -/
private theorem lintegral_le_lintegral_add {f g : Config d → ℝ≥0∞} {N : Set (Config d)}
    (hN : MeasurableSet N) (hNε : percolation d p N ≤ ε) (h : ∀ ω, f ω ≤ g ω + N.indicator 1 ω) :
    ∫⁻ ω, f ω ∂percolation d p ≤ ∫⁻ ω, g ω ∂percolation d p + ε := by
  calc ∫⁻ ω, f ω ∂percolation d p ≤ ∫⁻ ω, g ω + N.indicator 1 ω ∂percolation d p :=
        lintegral_mono h
    _ = ∫⁻ ω, g ω ∂percolation d p + percolation d p N := by
        rw [lintegral_add_right _ (measurable_one.indicator hN), lintegral_indicator_one hN]
    _ ≤ _ := by gcongr

/-- If `F ≤ G + ∑ 1_{N_i}` for measurable `N_i` with `ℙ(N_i) ≤ ε`, then
`∫ F ≤ ∫ G + n ε`. -/
private theorem lintegral_le_lintegral_add_card {F G : Config d → ℝ≥0∞}
    {N : ι → Set (Config d)} (hN : ∀ i, MeasurableSet (N i))
    (hNε : ∀ i ∈ I, percolation d p (N i) ≤ ε)
    (h : ∀ ω, F ω ≤ G ω + ∑ i ∈ I, (N i).indicator 1 ω) :
    ∫⁻ ω, F ω ∂percolation d p ≤ ∫⁻ ω, G ω ∂percolation d p + I.card * ε := by
  calc ∫⁻ ω, F ω ∂percolation d p
      ≤ ∫⁻ ω, G ω + ∑ i ∈ I, (N i).indicator 1 ω ∂percolation d p := lintegral_mono h
    _ = ∫⁻ ω, G ω ∂percolation d p + ∑ i ∈ I, percolation d p (N i) := by
        rw [lintegral_add_right _ (Finset.measurable_sum I fun i _ =>
          measurable_one.indicator (hN i)), lintegral_finsetSum I fun i _ =>
          measurable_one.indicator (hN i)]
        simp only [lintegral_indicator_one (hN _)]
    _ ≤ _ := by
        gcongr
        exact (Finset.sum_le_card_nsmul I _ ε hNε).trans_eq (nsmul_eq_mul _ _)

private theorem lintegral_le_one {f : Config d → ℝ≥0∞} (hf : ∀ ω, f ω ≤ 1) :
    ∫⁻ ω, f ω ∂percolation d p ≤ 1 :=
  (lintegral_mono hf).trans_eq (by simp)

/-- The events `{φ_i ≠ ψ_i}` lie in measurable events of the same probability. -/
private theorem exists_measurableSet_ne {φ ψ : ι → Config d → ℝ≥0∞}
    (hε : ∀ i ∈ I, percolation d p {ω | φ i ω ≠ ψ i ω} ≤ ε) :
    ∃ N : ι → Set (Config d), (∀ i, MeasurableSet (N i)) ∧
      (∀ i ∈ I, percolation d p (N i) ≤ ε) ∧ ∀ i ω, φ i ω ≠ ψ i ω → ω ∈ N i :=
  ⟨fun i => toMeasurable (percolation d p) {ω | φ i ω ≠ ψ i ω},
    fun _ => measurableSet_toMeasurable _ _,
    fun i hi => (measure_toMeasurable _).trans_le (hε i hi),
    fun _ _ h => subset_toMeasurable _ _ h⟩

/-- **Integral of a product of nearly local functions, upper bound.** Let `φ_i, ψ_i` take values
in `[0, 1]`, the `ψ_i` be measurable functions of pairwise disjoint sets of bonds, and
`ℙ(φ_i ≠ ψ_i) ≤ ε`. Then `∫ ∏ φ_i ≤ ∏ ∫ φ_i + 2 n ε`, where `n` is the number of factors. -/
theorem lintegral_prod_le_prod_lintegral_add {φ ψ : ι → Config d → ℝ≥0∞} {S : ι → Set (Bond d)}
    (hφ : ∀ i ∈ I, ∀ ω, φ i ω ≤ 1) (hψ : ∀ i ∈ I, ∀ ω, ψ i ω ≤ 1)
    (hψm : ∀ i ∈ I, Measurable (ψ i)) (hψS : ∀ i ∈ I, DependsOn (ψ i) (S i))
    (hS : (I : Set ι).PairwiseDisjoint S)
    (hε : ∀ i ∈ I, percolation d p {ω | φ i ω ≠ ψ i ω} ≤ ε) :
    ∫⁻ ω, ∏ i ∈ I, φ i ω ∂percolation d p ≤
      ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p + 2 * I.card * ε := by
  obtain ⟨N, hN, hNε, hmem⟩ := exists_measurableSet_ne p I hε
  have hpt : ∀ ω, ∏ i ∈ I, φ i ω ≤ ∏ i ∈ I, ψ i ω + ∑ i ∈ I, (N i).indicator 1 ω := fun ω =>
    prod_le_prod_add_sum I (fun i hi => hφ i hi ω) (fun i hi => hψ i hi ω)
      fun i hi => le_add_indicator (hφ i hi) (hmem i) ω
  have hint : ∏ i ∈ I, ∫⁻ ω, ψ i ω ∂percolation d p ≤
      ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p + ∑ _i ∈ I, ε :=
    prod_le_prod_add_sum I (fun i hi => lintegral_le_one p (hψ i hi))
      (fun i hi => lintegral_le_one p (hφ i hi)) fun i hi =>
        lintegral_le_lintegral_add p (hN i) (hNε i hi)
          (le_add_indicator (hψ i hi) fun ω h => hmem i ω (Ne.symm h))
  calc ∫⁻ ω, ∏ i ∈ I, φ i ω ∂percolation d p
      ≤ ∫⁻ ω, ∏ i ∈ I, ψ i ω ∂percolation d p + I.card * ε :=
        lintegral_le_lintegral_add_card p I hN hNε hpt
    _ = ∏ i ∈ I, ∫⁻ ω, ψ i ω ∂percolation d p + I.card * ε := by
        rw [lintegral_prod_eq_prod_lintegral_of_dependsOn p I hψm hψS hS]
    _ ≤ ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p + ∑ _i ∈ I, ε + I.card * ε := by gcongr
    _ = ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p + 2 * I.card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-- **Integral of a product of nearly local functions, lower bound.** Under the hypotheses of
`lintegral_prod_le_prod_lintegral_add`, `∏ ∫ φ_i ≤ ∫ ∏ φ_i + 2 n ε`. -/
theorem prod_lintegral_le_lintegral_prod_add {φ ψ : ι → Config d → ℝ≥0∞} {S : ι → Set (Bond d)}
    (hφ : ∀ i ∈ I, ∀ ω, φ i ω ≤ 1) (hψ : ∀ i ∈ I, ∀ ω, ψ i ω ≤ 1)
    (hψm : ∀ i ∈ I, Measurable (ψ i)) (hψS : ∀ i ∈ I, DependsOn (ψ i) (S i))
    (hS : (I : Set ι).PairwiseDisjoint S)
    (hε : ∀ i ∈ I, percolation d p {ω | φ i ω ≠ ψ i ω} ≤ ε) :
    ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p ≤
      ∫⁻ ω, ∏ i ∈ I, φ i ω ∂percolation d p + 2 * I.card * ε := by
  obtain ⟨N, hN, hNε, hmem⟩ := exists_measurableSet_ne p I hε
  have hpt : ∀ ω, ∏ i ∈ I, ψ i ω ≤ ∏ i ∈ I, φ i ω + ∑ i ∈ I, (N i).indicator 1 ω := fun ω =>
    prod_le_prod_add_sum I (fun i hi => hψ i hi ω) (fun i hi => hφ i hi ω)
      fun i hi => le_add_indicator (hψ i hi) (fun ω h => hmem i ω (Ne.symm h)) ω
  have hint : ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p ≤
      ∏ i ∈ I, ∫⁻ ω, ψ i ω ∂percolation d p + ∑ _i ∈ I, ε :=
    prod_le_prod_add_sum I (fun i hi => lintegral_le_one p (hφ i hi))
      (fun i hi => lintegral_le_one p (hψ i hi)) fun i hi =>
        lintegral_le_lintegral_add p (hN i) (hNε i hi) (le_add_indicator (hφ i hi) (hmem i))
  calc ∏ i ∈ I, ∫⁻ ω, φ i ω ∂percolation d p
      ≤ ∏ i ∈ I, ∫⁻ ω, ψ i ω ∂percolation d p + ∑ _i ∈ I, ε := hint
    _ = ∫⁻ ω, ∏ i ∈ I, ψ i ω ∂percolation d p + ∑ _i ∈ I, ε := by
        rw [lintegral_prod_eq_prod_lintegral_of_dependsOn p I hψm hψS hS]
    _ ≤ ∫⁻ ω, ∏ i ∈ I, φ i ω ∂percolation d p + I.card * ε + ∑ _i ∈ I, ε := by
        gcongr
        exact lintegral_le_lintegral_add_card p I hN hNε hpt
    _ = ∫⁻ ω, ∏ i ∈ I, φ i ω ∂percolation d p + 2 * I.card * ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

end Comparison

end SandpileBall
