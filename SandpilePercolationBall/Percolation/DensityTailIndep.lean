import SandpilePercolationBall.Percolation.ErgodicLocal
import SandpilePercolationBall.Percolation.SparseFailuresIndep
import Mathlib.Probability.Moments.SubGaussian

/-!
# Hoeffding's inequality for local functions of bond percolation

Under bond percolation the states of the bonds are independent. Hence real functions of the
states of pairwise disjoint finite sets of bonds are mutually independent
(`iIndepFun_of_dependsOn`); this extends the pairwise statement `indepFun_of_dependsOn`. For such
functions with values in `[0, 1]`, Hoeffding's lemma and the Chernoff bound give Hoeffding's
inequality: the sum of `n` of the centred functions is at least `ε ≥ 0` in absolute value with
probability at most `2 exp(-2 ε² / n)`.

## Main statements

* `iIndepFun_of_dependsOn`: mutual independence of functions of disjoint finite sets of bonds.
* `measureReal_le_abs_sum_sub_integral_le`: Hoeffding's inequality for such functions.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-- A function of the states of the bonds of a finite set is measurable. -/
lemma measurable_of_dependsOn_finite {F : Config d → ℝ} {S : Set (Bond d)} (hS : S.Finite)
    (hF : DependsOn F S) : Measurable F := fun _ _ =>
  measurableSet_of_local hS fun ω ω' h => by rw [Set.mem_preimage, Set.mem_preimage, hF h]

/-- **Mutual independence.** Under bond percolation, real functions of the states of pairwise
disjoint finite sets of bonds are mutually independent. -/
theorem iIndepFun_of_dependsOn (p : unitInterval) {ι : Type*} {F : ι → Config d → ℝ}
    {S : ι → Set (Bond d)} (hS : ∀ i, (S i).Finite) (hF : ∀ i, DependsOn (F i) (S i))
    (hdisj : Pairwise fun i j => Disjoint (S i) (S j)) : iIndepFun F (percolation d p) := by
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.2 fun I sets hsets => ?_
  refine measure_biInter_eq_prod_of_dependsOn p I
    (fun i hi => measurable_of_dependsOn_finite (hS i) (hF i) (hsets i hi))
    (fun i _ ω ω' h => ?_) fun i _ j _ hij => hdisj hij
  change (F i ω ∈ sets i) = (F i ω' ∈ sets i)
  rw [hF i h]

/-- **Hoeffding's inequality** for local functions of bond percolation. Let `F i` take values in
`[0, 1]` and depend only on the states of the bonds of a finite set `S i`, the sets `S i` being
pairwise disjoint. Then for `ε ≥ 0` the sum over a finite set `s` of the centred functions
`F i - 𝔼[F i]` is at least `ε` in absolute value with probability at most
`2 exp(-2 ε² / |s|)`. -/
theorem measureReal_le_abs_sum_sub_integral_le (p : unitInterval) {ι : Type*}
    {F : ι → Config d → ℝ} {S : ι → Set (Bond d)} (hS : ∀ i, (S i).Finite)
    (hF : ∀ i, DependsOn (F i) (S i)) (hdisj : Pairwise fun i j => Disjoint (S i) (S j))
    (hF01 : ∀ i ω, F i ω ∈ Set.Icc (0 : ℝ) 1) (s : Finset ι) {ε : ℝ} (hε : 0 ≤ ε) :
    (percolation d p).real
        {ω | ε ≤ |∑ i ∈ s, (F i ω - ∫ ω', F i ω' ∂(percolation d p))|} ≤
      2 * Real.exp (-2 * ε ^ 2 / #s) := by
  set μ := percolation d p
  set X : ι → Config d → ℝ := fun i ω => F i ω - ∫ ω', F i ω' ∂μ
  have hXdep : ∀ i, DependsOn (X i) (S i) := fun i ω ω' h => by simp only [X, hF i h]
  have hXdep' : ∀ i, DependsOn (fun ω => -X i ω) (S i) := fun i ω ω' h => by
    change -X i ω = -X i ω'
    rw [hXdep i h]
  have hsub : ∀ i, HasSubgaussianMGF (X i) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun i =>
    hasSubgaussianMGF_of_mem_Icc (measurable_of_dependsOn_finite (hS i) (hF i)).aemeasurable
      (ae_of_all _ (hF01 i))
  have hc : ((∑ _i ∈ s, (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = #s / 4 := by
    simp
    ring
  have h₁ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
    (iIndepFun_of_dependsOn p hS hXdep hdisj) (fun i _ => hsub i) hε
  have h₂ := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
    (iIndepFun_of_dependsOn p hS hXdep' hdisj) (fun i _ => (hsub i).neg) hε
  rw [hc] at h₁ h₂
  have hexp : -ε ^ 2 / (2 * (#s / 4 : ℝ)) = -2 * ε ^ 2 / #s := by ring
  rw [hexp] at h₁ h₂
  have hsubset : {ω | ε ≤ |∑ i ∈ s, X i ω|} ⊆
      {ω | ε ≤ ∑ i ∈ s, X i ω} ∪ {ω | ε ≤ ∑ i ∈ s, -X i ω} := by
    intro ω hω
    change ε ≤ |∑ i ∈ s, X i ω| at hω
    change ε ≤ ∑ i ∈ s, X i ω ∨ ε ≤ ∑ i ∈ s, -X i ω
    rw [Finset.sum_neg_distrib]
    rcases le_total 0 (∑ i ∈ s, X i ω) with h | h
    · exact Or.inl (hω.trans_eq (abs_of_nonneg h))
    · exact Or.inr (hω.trans_eq (abs_of_nonpos h))
  calc μ.real {ω | ε ≤ |∑ i ∈ s, X i ω|}
      ≤ μ.real ({ω | ε ≤ ∑ i ∈ s, X i ω} ∪ {ω | ε ≤ ∑ i ∈ s, -X i ω}) :=
        measureReal_mono hsubset
    _ ≤ μ.real {ω | ε ≤ ∑ i ∈ s, X i ω} + μ.real {ω | ε ≤ ∑ i ∈ s, -X i ω} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * ε ^ 2 / #s) := by linarith

end SandpileBall
