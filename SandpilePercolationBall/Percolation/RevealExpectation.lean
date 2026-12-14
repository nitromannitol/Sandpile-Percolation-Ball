import SandpilePercolationBall.Percolation.RevealOverwrite
import SandpilePercolationBall.Percolation.FiniteEnergy
import SandpilePercolationBall.Probability.MixedCancellationLast
import Mathlib.Probability.Independence.Integration

/-!
# Averaging over the unrevealed bonds

Under bond percolation with parameter `p`, the states of the bonds of a finite set `S` are
independent Bernoulli bits with parameter `p`, independent of the other bonds. Hence the
expectation of a bounded function `F` is the expectation of its *average over `S`*,
`revealAverage p S F ω = ∑_x w_p(x) F(overwrite ω S x)`, `w_p(x) = ∏_{b ∈ S} p^{x_b}(1-p)^{1-x_b}`,
in which the states of the bonds of `S` are averaged out and the other bonds keep their states.

The same holds when `S = R ω` is a random set, provided `R` lies in a fixed finite set, the events
`b ∈ R` are measurable, and `R ω` does not change when the states of the bonds of `R ω` are
overwritten (`IsUnrevealedSet R`). Then the event `{R = S}` only depends on the bonds outside
`S`; splitting according to the finitely many values of `R` reduces to a fixed set `S`.

A bounded function `G` which is not changed by overwriting the bonds of `R ω` (a function of the
revealed bonds) can be put in front of the average. In particular, conditional bounds on the
average on a revealed event `A` integrate to unconditional bounds on `A`.

## Main definitions

* `revealAverage p S F ω`: the average of `F` over the states of the bonds of `S`.
* `IsUnrevealedSet R`: `R ω` is determined by the states of the bonds outside `R ω`.

## Main statements

* `integral_indicator_bondCylinder`: `E[1_{ω = x on S} h(ω)] = P(ω = x on S) E[h(overwrite ω S x)]`.
* `integral_revealAverage`: `E[revealAverage p S F] = E[F]` for a fixed finite set `S`.
* `IsUnrevealedSet.integral_eq_integral_revealAverage`: `E[F] = E[revealAverage p (R ω) F ω]`.
* `IsUnrevealedSet.integral_smul_eq_integral_smul_revealAverage`: the same with a factor `G`
  depending only on the revealed bonds.
* `IsUnrevealedSet.norm_integral_indicator_le`, `IsUnrevealedSet.integral_indicator_le`,
  `IsUnrevealedSet.measureReal_inter_le`: conditional bounds on a revealed event give
  unconditional bounds.
-/

open MeasureTheory ProbabilityTheory Finset

namespace SandpileBall

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Averaging over the states of a finite set of bonds -/

/-- The average of `F` over the states of the bonds of `S`, taken as independent Bernoulli bits
with parameter `p`, the other bonds keeping their states in `ω`. -/
noncomputable def revealAverage (p : ℝ) (S : Finset (Bond d)) (F : Config d → E)
    (ω : Config d) : E :=
  ∑ x : S → Bool, (∏ b, bitWeight p (x b)) • F (overwrite ω S x)

/-- The average over `S` does not depend on the states of the bonds of `S`. -/
@[simp]
lemma revealAverage_overwrite (p : ℝ) (S : Finset (Bond d)) (F : Config d → E) (ω : Config d)
    (y : S → Bool) : revealAverage p S F (overwrite ω S y) = revealAverage p S F ω := by
  simp only [revealAverage, overwrite_overwrite]

lemma norm_revealAverage_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) {S : Finset (Bond d)}
    {F : Config d → E} {ω : Config d} {C : ℝ} (hC : ∀ x : S → Bool, ‖F (overwrite ω S x)‖ ≤ C) :
    ‖revealAverage p S F ω‖ ≤ C := by
  have hw : ∀ x : S → Bool, 0 ≤ ∏ b, bitWeight p (x b) :=
    prod_bitWeight_nonneg (fun _ => hp₀) fun _ => hp₁
  calc ‖revealAverage p S F ω‖ ≤ ∑ x : S → Bool, (∏ b, bitWeight p (x b)) * C := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw x)]
        exact mul_le_mul_of_nonneg_left (hC x) (hw x)
    _ = C := by rw [← sum_mul, sum_prod_bitWeight (fun _ : S => p), one_mul]

lemma stronglyMeasurable_revealAverage (p : ℝ) (S : Finset (Bond d)) {F : Config d → E}
    (hF : StronglyMeasurable F) : StronglyMeasurable (revealAverage p S F) := by
  unfold revealAverage
  exact Finset.stronglyMeasurable_fun_sum _ fun x _ =>
    (hF.comp_measurable (measurable_overwrite S x)).const_smul _

/-- A factor which does not depend on the states of the bonds of `S` can be put in front of the
average over `S`. -/
lemma revealAverage_smul {p : ℝ} {S : Finset (Bond d)} {F : Config d → E} {G : Config d → ℝ}
    {ω : Config d} (hG : ∀ x : S → Bool, G (overwrite ω S x) = G ω) :
    revealAverage p S (fun ω => G ω • F ω) ω = G ω • revealAverage p S F ω := by
  simp only [revealAverage, smul_sum, hG]
  exact sum_congr rfl fun x _ => smul_comm _ _ _

/-! ### Cylinders and independence -/

/-- The configurations whose states on `S` are given by `x`. -/
def bondCylinder (S : Finset (Bond d)) (x : S → Bool) : Set (Config d) :=
  {ω | ∀ b : S, ω b = x b}

lemma measurableSet_bondCylinder (S : Finset (Bond d)) (x : S → Bool) :
    MeasurableSet (bondCylinder S x) :=
  measurableSet_of_local S.finite_toSet fun ω ω' h =>
    forall_congr' fun b => by rw [h b (Finset.mem_coe.2 b.2)]

lemma overwrite_eq_self_of_mem_bondCylinder {S : Finset (Bond d)} {x : S → Bool} {ω : Config d}
    (hω : ω ∈ bondCylinder S x) : overwrite ω S x = ω :=
  overwrite_eq_iff.2 ⟨hω, fun _ _ => rfl⟩

lemma bernoulliMeasure_real_singleton (p : unitInterval) (c : Bool) :
    (bernoulliMeasure true false p).real {c} = bitWeight p c := by
  cases c
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp)
      (by simp), bitWeight_false]
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) (by simp)
      (by simp), bitWeight_true]

/-- The probability that the states of the bonds of `S` are given by `x`. -/
theorem measureReal_bondCylinder (p : unitInterval) (S : Finset (Bond d)) (x : S → Bool) :
    (percolation d p).real (bondCylinder S x) = ∏ b, bitWeight p (x b) := by
  obtain ⟨η, hη⟩ : ∃ η : Config d, ∀ b : S, η b = x b :=
    ⟨overwrite (fun _ => false) S x, overwrite_apply_coe x⟩
  have hcyl : bondCylinder S x = (S : Set (Bond d)).pi fun b => {η b} := by
    ext ω
    simp only [bondCylinder, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff]
    constructor
    · intro h b hb
      rw [hη ⟨b, hb⟩]
      exact h ⟨b, hb⟩
    · intro h b
      rw [← hη b]
      exact h b b.2
  rw [hcyl, measureReal_def, percolation,
    Measure.infinitePi_pi _ fun b _ => measurableSet_singleton _, ENNReal.toReal_prod,
    ← Finset.prod_coe_sort S]
  refine prod_congr rfl fun b _ => ?_
  rw [← measureReal_def, hη b, bernoulliMeasure_real_singleton]

/-- The states of the bonds of `S` are independent of the configuration in which they are
overwritten. -/
lemma indepFun_restrict_overwrite (p : unitInterval) (S : Finset (Bond d)) (x : S → Bool) :
    IndepFun (fun ω : Config d => fun b : S => ω b) (fun ω => overwrite ω S x)
      (percolation d p) := by
  have hX : Measurable[bondSigmaAlgebra (S : Set (Bond d))]
      fun ω : Config d => fun b : S => ω b :=
    (@measurable_pi_iff _ _ _ (bondSigmaAlgebra _) _ _).2 fun b =>
      measurable_apply_bondSigmaAlgebra (Finset.mem_coe.2 b.2)
  have hY : Measurable[bondSigmaAlgebra (S : Set (Bond d))ᶜ]
      fun ω : Config d => overwrite ω S x := by
    refine (@measurable_pi_iff _ _ _ (bondSigmaAlgebra _) _ _).2 fun b => ?_
    by_cases hb : b ∈ S
    · simp only [overwrite_apply_of_mem x hb]
      exact measurable_const
    · simp only [overwrite_apply_of_notMem x hb]
      exact measurable_apply_bondSigmaAlgebra (by simpa using hb)
  exact (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le
    (indep_bondSigmaAlgebra p disjoint_compl_right) hX.comap_le hY.comap_le)

section Integral

variable (p : unitInterval)

/-- **Independence of the bonds of `S` from the other bonds.** For every `h`,
`E[1_{ω = x on S} h(ω)] = P(ω = x on S) E[h(overwrite ω S x)]`. -/
theorem integral_indicator_bondCylinder (S : Finset (Bond d)) (x : S → Bool)
    {h : Config d → E} (hh : StronglyMeasurable h) :
    ∫ ω, (bondCylinder S x).indicator h ω ∂(percolation d p) =
      (∏ b, bitWeight p (x b)) • ∫ ω, h (overwrite ω S x) ∂(percolation d p) := by
  set f : (S → Bool) → ℝ := fun y => if y = x then 1 else 0
  have hfX : ∀ ω, (bondCylinder S x).indicator h ω =
      f (fun b : S => ω b) • h (overwrite ω S x) := by
    intro ω
    by_cases hω : ω ∈ bondCylinder S x
    · have : (fun b : S => ω b) = x := funext hω
      simp [Set.indicator_of_mem hω, this, f, overwrite_eq_self_of_mem_bondCylinder hω]
    · have : (fun b : S => ω b) ≠ x := fun h => hω fun b => congrFun h b
      simp [Set.indicator_of_notMem hω, this, f]
  have hf : (fun ω : Config d => f fun b : S => ω b) = (bondCylinder S x).indicator 1 := by
    funext ω
    by_cases hω : ω ∈ bondCylinder S x
    · have : (fun b : S => ω b) = x := funext hω
      simp [Set.indicator_of_mem hω, this, f]
    · have : (fun b : S => ω b) ≠ x := fun h => hω fun b => congrFun h b
      simp [Set.indicator_of_notMem hω, this, f]
  simp_rw [hfX]
  rw [(indepFun_restrict_overwrite p S x).integral_fun_comp_smul_comp
    (Measurable.of_eval fun b => measurable_pi_apply _).aemeasurable
    (measurable_overwrite S x).aemeasurable (measurable_of_countable f).aestronglyMeasurable
    hh.aestronglyMeasurable, hf, integral_indicator_one (measurableSet_bondCylinder S x),
    measureReal_bondCylinder]

omit [NormedSpace ℝ E] in
lemma integrable_of_norm_le {F : Config d → E} (hF : StronglyMeasurable F) {C : ℝ}
    (hC : ∀ ω, ‖F ω‖ ≤ C) : Integrable F (percolation d p) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- **Averaging out the bonds of a fixed finite set.** For bounded measurable `F`,
`E[F] = E[revealAverage p S F]`. -/
theorem integral_revealAverage (S : Finset (Bond d)) {F : Config d → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ ω, revealAverage p S F ω ∂(percolation d p) = ∫ ω, F ω ∂(percolation d p) := by
  have hsplit : ∀ ω, ∑ x : S → Bool, (bondCylinder S x).indicator F ω = F ω := by
    intro ω
    rw [sum_eq_single (fun b : S => ω b)]
    · exact Set.indicator_of_mem (show ω ∈ bondCylinder S fun b => ω b from fun _ => rfl) F
    · intro y _ hy
      exact Set.indicator_of_notMem (fun h => hy (funext fun b => (h b).symm)) F
    · simp
  have hint : ∀ x : S → Bool, Integrable (fun ω => F (overwrite ω S x)) (percolation d p) :=
    fun x => integrable_of_norm_le p (hF.comp_measurable (measurable_overwrite S x))
      fun ω => hC _
  calc ∫ ω, revealAverage p S F ω ∂(percolation d p)
      = ∑ x : S → Bool, ∫ ω, (∏ b, bitWeight p (x b)) • F (overwrite ω S x)
          ∂(percolation d p) :=
        integral_finsetSum _ fun x _ => (hint x).smul _
    _ = ∑ x : S → Bool, ∫ ω, (bondCylinder S x).indicator F ω ∂(percolation d p) := by
        refine sum_congr rfl fun x _ => ?_
        rw [integral_smul, integral_indicator_bondCylinder p S x hF]
    _ = ∫ ω, ∑ x : S → Bool, (bondCylinder S x).indicator F ω ∂(percolation d p) :=
        (integral_finsetSum _ fun x _ =>
          (integrable_of_norm_le p hF hC).indicator (measurableSet_bondCylinder S x)).symm
    _ = ∫ ω, F ω ∂(percolation d p) := by simp only [hsplit]

end Integral

/-! ### Random sets of unrevealed bonds -/

/-- A random finite set of bonds `R` can be left unrevealed when it lies in a fixed finite set,
the events `{b ∈ R}` are measurable, and `R ω` does not change when the states of the bonds of
`R ω` are overwritten. Then `R ω` is determined by the states of the bonds outside `R ω`. -/
structure IsUnrevealedSet (R : Config d → Finset (Bond d)) : Prop where
  exists_subset : ∃ K : Finset (Bond d), ∀ ω, R ω ⊆ K
  measurableSet_mem : ∀ b, MeasurableSet {ω | b ∈ R ω}
  overwrite_eq : ∀ ω (x : R ω → Bool), R (overwrite ω (R ω) x) = R ω

namespace IsUnrevealedSet

variable {R : Config d → Finset (Bond d)} (hR : IsUnrevealedSet R)
include hR

/-- The event `{R = S}` only depends on the bonds outside `S`. -/
lemma eq_of_eqOn {ω ω' : Config d} {S : Finset (Bond d)} (hω : R ω = S)
    (h : ∀ b ∉ S, ω' b = ω b) : R ω' = S := by
  subst hω
  have := hR.overwrite_eq ω fun b => ω' b
  rwa [overwrite_eq_of_eqOn h] at this

lemma overwrite_eq_iff {ω : Config d} {S : Finset (Bond d)} (x : S → Bool) :
    R (overwrite ω S x) = S ↔ R ω = S :=
  ⟨fun h => hR.eq_of_eqOn h fun _ hb => (overwrite_apply_of_notMem x hb).symm,
    fun h => hR.eq_of_eqOn h fun _ hb => overwrite_apply_of_notMem x hb⟩

lemma measurableSet_eq (S : Finset (Bond d)) : MeasurableSet {ω | R ω = S} := by
  classical
  obtain ⟨K, hK⟩ := hR.exists_subset
  have h : {ω | R ω = S} = ⋂ b ∈ K ∪ S, {ω | b ∈ R ω ↔ b ∈ S} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter₂]
    constructor
    · rintro rfl b _
      exact Iff.rfl
    · intro h
      ext b
      by_cases hb : b ∈ K ∪ S
      · exact h b hb
      · simp only [Finset.mem_union, not_or] at hb
        exact iff_of_false (fun h' => hb.1 (hK ω h')) hb.2
  rw [h]
  refine Finset.measurableSet_biInter _ fun b _ => ?_
  by_cases hbS : b ∈ S
  · simpa only [hbS, iff_true] using hR.measurableSet_mem b
  · simp only [hbS, iff_false]
    exact (hR.measurableSet_mem b).compl

omit hR in
/-- Sum over the finitely many values of `R`. -/
lemma sum_indicator_eq {M : Type*} [AddCommMonoid M] {K : Finset (Bond d)}
    (hK : ∀ ω, R ω ⊆ K) (Φ : Finset (Bond d) → Config d → M) (ω : Config d) :
    ∑ S ∈ K.powerset, {ω | R ω = S}.indicator (Φ S) ω = Φ (R ω) ω := by
  rw [sum_eq_single (R ω)]
  · exact Set.indicator_of_mem (show ω ∈ {ω | R ω = R ω} from rfl) _
  · intro S _ hS
    exact Set.indicator_of_notMem (show ω ∉ {ω | R ω = S} from fun h => hS h.symm) _
  · exact fun h => absurd (Finset.mem_powerset.2 (hK ω)) h

lemma stronglyMeasurable_revealAverage (p : ℝ) {F : Config d → E} (hF : StronglyMeasurable F) :
    StronglyMeasurable fun ω => revealAverage p (R ω) F ω := by
  obtain ⟨K, hK⟩ := hR.exists_subset
  simp_rw [← sum_indicator_eq hK fun S => revealAverage p S F]
  exact Finset.stronglyMeasurable_fun_sum _ fun S _ =>
    (SandpileBall.stronglyMeasurable_revealAverage p S hF).indicator (hR.measurableSet_eq S)

lemma integrable_revealAverage (p : unitInterval) {F : Config d → E} (hF : StronglyMeasurable F)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    Integrable (fun ω => revealAverage p (R ω) F ω) (percolation d p) :=
  integrable_of_norm_le p (hR.stronglyMeasurable_revealAverage p hF) fun _ =>
    norm_revealAverage_le p.2.1 p.2.2 fun _ => hC _

/-- **Averaging out the unrevealed bonds.** If `R` is a random set of unrevealed bonds, then for
bounded measurable `F`, `E[F] = E[∑_x w_p(x) F(overwrite ω (R ω) x)]`. -/
theorem integral_eq_integral_revealAverage (p : unitInterval) {F : Config d → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ ω, F ω ∂(percolation d p) = ∫ ω, revealAverage p (R ω) F ω ∂(percolation d p) := by
  obtain ⟨K, hK⟩ := hR.exists_subset
  have hloc : ∀ S, revealAverage p S ({ω | R ω = S}.indicator F) =
      {ω | R ω = S}.indicator (revealAverage p S F) := by
    intro S
    funext ω
    by_cases hω : R ω = S
    · rw [Set.indicator_of_mem (show ω ∈ {ω | R ω = S} from hω)]
      refine sum_congr rfl fun x _ => ?_
      rw [Set.indicator_of_mem
        (show overwrite ω S x ∈ {ω | R ω = S} from (hR.overwrite_eq_iff x).2 hω)]
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | R ω = S} from hω)]
      refine sum_eq_zero fun x _ => ?_
      rw [Set.indicator_of_notMem
        (show overwrite ω S x ∉ {ω | R ω = S} from mt (hR.overwrite_eq_iff x).1 hω), smul_zero]
  have hFi := integrable_of_norm_le p hF hC
  calc ∫ ω, F ω ∂(percolation d p)
      = ∫ ω, ∑ S ∈ K.powerset, {ω | R ω = S}.indicator F ω ∂(percolation d p) := by
        simp only [sum_indicator_eq hK fun _ => F]
    _ = ∑ S ∈ K.powerset, ∫ ω, revealAverage p S ({ω | R ω = S}.indicator F) ω
          ∂(percolation d p) := by
        rw [integral_finsetSum _ fun S _ => hFi.indicator (hR.measurableSet_eq S)]
        refine sum_congr rfl fun S _ => (integral_revealAverage p S
          (hF.indicator (hR.measurableSet_eq S)) (C := C) fun ω => ?_).symm
        exact (norm_indicator_le_norm_self F ω).trans (hC ω)
    _ = ∫ ω, ∑ S ∈ K.powerset, {ω | R ω = S}.indicator (revealAverage p S F) ω
          ∂(percolation d p) := by
        simp only [hloc]
        refine (integral_finsetSum _ fun S _ => ?_).symm
        have hS := SandpileBall.stronglyMeasurable_revealAverage p S hF
        exact (integrable_of_norm_le p hS fun _ => norm_revealAverage_le p.2.1 p.2.2
          fun _ => hC _).indicator (hR.measurableSet_eq S)
    _ = ∫ ω, revealAverage p (R ω) F ω ∂(percolation d p) := by
        simp only [sum_indicator_eq hK fun S => revealAverage p S F]

/-- **Averaging out the unrevealed bonds, with a revealed factor.** If `G` is bounded,
measurable, and does not change when the bonds of `R ω` are overwritten, then
`E[G F] = E[G(ω) ∑_x w_p(x) F(overwrite ω (R ω) x)]`. -/
theorem integral_smul_eq_integral_smul_revealAverage (p : unitInterval) {F : Config d → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) {G : Config d → ℝ}
    (hG : StronglyMeasurable G) {C' : ℝ} (hGC : ∀ ω, |G ω| ≤ C')
    (hGR : ∀ ω (x : R ω → Bool), G (overwrite ω (R ω) x) = G ω) :
    ∫ ω, G ω • F ω ∂(percolation d p) =
      ∫ ω, G ω • revealAverage p (R ω) F ω ∂(percolation d p) := by
  have h := hR.integral_eq_integral_revealAverage p (F := fun ω => G ω • F ω) (hG.smul hF)
    (C := C' * C) fun ω => ?_
  · rw [h]
    simp only [revealAverage_smul (hGR _)]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hGC ω) (hC ω) (norm_nonneg _) ((abs_nonneg _).trans (hGC ω))

variable {A : Set (Config d)} (hA : MeasurableSet A)
  (hAR : ∀ ω (x : R ω → Bool), overwrite ω (R ω) x ∈ A ↔ ω ∈ A)
include hA hAR

/-- **Averaging out the unrevealed bonds on a revealed event.** -/
theorem integral_indicator_eq (p : unitInterval) {F : Config d → E} (hF : StronglyMeasurable F)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) :
    ∫ ω, A.indicator F ω ∂(percolation d p) =
      ∫ ω, A.indicator (fun ω => revealAverage p (R ω) F ω) ω ∂(percolation d p) := by
  have h : ∀ (H : Config d → E) ω, A.indicator H ω = A.indicator (fun _ => (1 : ℝ)) ω • H ω := by
    intro H ω
    by_cases hω : ω ∈ A <;> simp [hω]
  simp only [h]
  refine hR.integral_smul_eq_integral_smul_revealAverage p hF hC
    (stronglyMeasurable_const.indicator hA) (C' := 1) (fun ω => ?_) fun ω x => ?_
  · by_cases hω : ω ∈ A <;> simp [hω]
  · by_cases hω : ω ∈ A
    · simp [hω, (hAR ω x).2 hω]
    · simp [hω, mt (hAR ω x).1 hω]

/-- **Conditional bounds integrate.** If the average over the unrevealed bonds of `F` has norm at
most `ε` on a revealed event `A`, then `‖E[1_A F]‖ ≤ ε P(A)`. -/
theorem norm_integral_indicator_le (p : unitInterval) {F : Config d → E}
    (hF : StronglyMeasurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) {ε : ℝ}
    (hε : ∀ ω ∈ A, ‖revealAverage p (R ω) F ω‖ ≤ ε) :
    ‖∫ ω, A.indicator F ω ∂(percolation d p)‖ ≤ ε * (percolation d p).real A := by
  rw [hR.integral_indicator_eq hA hAR p hF hC, integral_indicator hA]
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) hε

/-- **Conditional bounds integrate**, real form: if the average over the unrevealed bonds of `F`
is at most `ε` on a revealed event `A`, then `E[1_A F] ≤ ε P(A)`. -/
theorem integral_indicator_le (p : unitInterval) {F : Config d → ℝ} (hF : StronglyMeasurable F)
    {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) {ε : ℝ} (hε : ∀ ω ∈ A, revealAverage p (R ω) F ω ≤ ε) :
    ∫ ω, A.indicator F ω ∂(percolation d p) ≤ ε * (percolation d p).real A := by
  rw [hR.integral_indicator_eq hA hAR p hF hC, integral_indicator hA]
  calc ∫ ω in A, revealAverage p (R ω) F ω ∂(percolation d p)
      ≤ ∫ _ in A, ε ∂(percolation d p) :=
        setIntegral_mono_on (hR.integrable_revealAverage p hF hC).integrableOn
          (integrable_const ε).integrableOn hA hε
    _ = ε * (percolation d p).real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- **Conditional probabilities integrate.** If, on a revealed event `A`, the probability of `T`
given the revealed bonds, `revealAverage p (R ω) 1_T ω`, is at most `ε`, then
`P(A ∩ T) ≤ ε P(A)`. -/
theorem measureReal_inter_le (p : unitInterval) {T : Set (Config d)} (hT : MeasurableSet T)
    {ε : ℝ} (hε : ∀ ω ∈ A, revealAverage p (R ω) (T.indicator 1) ω ≤ ε) :
    (percolation d p).real (A ∩ T) ≤ ε * (percolation d p).real A := by
  have h := hR.integral_indicator_le hA hAR p (F := T.indicator 1)
    (stronglyMeasurable_one.indicator hT) (C := 1) (fun ω => ?_) hε
  · rwa [Set.indicator_indicator, integral_indicator_one (hA.inter hT)] at h
  · by_cases hω : ω ∈ T <;> simp [hω]

end IsUnrevealedSet

end SandpileBall
