import SandpilePercolationBall.Percolation.RevealRetained
import SandpilePercolationBall.Percolation.RevealExpectation
import SandpilePercolationBall.Probability.MixedCancellationCondition

/-!
# Conditioning on the bonds outside the retained candidates

A form of Lemma 8.6. Fix a finite set `Cand` of candidate bonds and a length `B`. A candidate is
retained when its endpoints are joined by an open path of length at most `B` that avoids `Cand`.
The infinite cluster `V` does not depend on the states of the retained candidates. Given the
states of the bonds outside `Π ω = retainedBondsInCluster Cand B ω`, the retained candidates with
an endpoint in `V`, the states of the bonds of `Π ω` are independent Bernoulli variables with
parameter `p`. Formally, `retainedBonds Cand B` and `retainedBondsInCluster Cand B` satisfy
`IsUnrevealedSet`, so `E[F] = E[∑_x w_p(x) F(overwrite ω (Π ω) x)]` with
`w_p(x) = ∏_b p^{x_b} (1-p)^{1-x_b}`, also with a factor depending only on the bonds outside `Π ω`.

The conditional characteristic function of `F` is
`condChar p ω Π F = ∑_x w_p(x) exp(2πi F(overwrite ω Π x))`. A bound `‖condChar‖ ≤ ε` on an event
`A` determined by the bonds outside `Π ω` gives `‖E[1_A exp(2πiF)]‖ ≤ ε P(A)`.
-/

open MeasureTheory Complex Finset
open scoped Real

namespace SandpileBall

variable {d : ℕ}

/-! ### The retained candidates satisfy `IsUnrevealedSet` -/

theorem isUnrevealedSet_retainedBonds (Cand : Finset (Bond d)) (B : ℕ) :
    IsUnrevealedSet (retainedBonds Cand B) :=
  ⟨⟨Cand, fun _ => retainedBonds_subset⟩, measurableSet_mem_retainedBonds,
    fun _ x => retainedBonds_overwrite_retainedBonds x⟩

theorem isUnrevealedSet_retainedBondsInCluster (Cand : Finset (Bond d)) (B : ℕ) :
    IsUnrevealedSet (retainedBondsInCluster Cand B) :=
  ⟨⟨Cand, fun _ => retainedBondsInCluster_subset⟩, measurableSet_mem_retainedBondsInCluster,
    fun _ x => retainedBondsInCluster_overwrite_retainedBondsInCluster x⟩

/-! ### Averaging over the retained candidates -/

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : unitInterval)
  (Cand : Finset (Bond d)) (B : ℕ) {F : Config d → E} (hF : StronglyMeasurable F) {C : ℝ}
  (hC : ∀ ω, ‖F ω‖ ≤ C)
include hF hC

/-- Averaging over the states of the retained candidates. -/
theorem integral_eq_integral_sum_overwrite_retainedBonds :
    ∫ ω, F ω ∂(percolation d p) =
      ∫ ω, ∑ x : retainedBonds Cand B ω → Bool,
        (∏ b, bitWeight p (x b)) • F (overwrite ω (retainedBonds Cand B ω) x)
        ∂(percolation d p) :=
  (isUnrevealedSet_retainedBonds Cand B).integral_eq_integral_revealAverage p hF hC

/-- Averaging over the states of the retained candidates with an endpoint in `V`. -/
theorem integral_eq_integral_sum_overwrite_retainedBondsInCluster :
    ∫ ω, F ω ∂(percolation d p) =
      ∫ ω, ∑ x : retainedBondsInCluster Cand B ω → Bool,
        (∏ b, bitWeight p (x b)) • F (overwrite ω (retainedBondsInCluster Cand B ω) x)
        ∂(percolation d p) :=
  (isUnrevealedSet_retainedBondsInCluster Cand B).integral_eq_integral_revealAverage p hF hC

/-- If `G` is bounded, measurable, and does not depend on the states of the retained candidates
with an endpoint in `V`, then `E[G F] = E[G(ω) ∑_x w_p(x) F(overwrite ω (Π ω) x)]`. -/
theorem integral_smul_eq_integral_smul_sum_overwrite_retainedBondsInCluster
    {G : Config d → ℝ} (hG : StronglyMeasurable G) {C' : ℝ} (hGC : ∀ ω, |G ω| ≤ C')
    (hGR : ∀ ω (x : retainedBondsInCluster Cand B ω → Bool),
      G (overwrite ω (retainedBondsInCluster Cand B ω) x) = G ω) :
    ∫ ω, G ω • F ω ∂(percolation d p) =
      ∫ ω, G ω • ∑ x : retainedBondsInCluster Cand B ω → Bool,
        (∏ b, bitWeight p (x b)) • F (overwrite ω (retainedBondsInCluster Cand B ω) x)
        ∂(percolation d p) :=
  (isUnrevealedSet_retainedBondsInCluster Cand B).integral_smul_eq_integral_smul_revealAverage
    p hF hC hG hGC hGR

end Average

/-! ### Conditional characteristic functions -/

/-- The characteristic function `E[exp(2πiF)]` averaged over the states of the bonds of `S`,
taken as independent Bernoulli variables with parameter `p`, the other bonds keeping their states
in `ω`. -/
noncomputable def condChar (p : ℝ) (ω : Config d) (S : Finset (Bond d)) (F : Config d → ℝ) : ℂ :=
  ∑ x : S → Bool, ((∏ b, bitWeight p (x b) : ℝ) : ℂ) * exp (2 * π * I * F (overwrite ω S x))

lemma exp_two_pi_mul_I_mul (t : ℝ) : exp (2 * π * I * t) = exp (((2 * π * t : ℝ) : ℂ) * I) := by
  congr 1
  push_cast
  ring

lemma norm_exp_two_pi_mul_I_mul (t : ℝ) : ‖exp (2 * π * I * t)‖ = 1 := by
  rw [exp_two_pi_mul_I_mul, norm_exp_ofReal_mul_I]

lemma condChar_eq_revealAverage (p : ℝ) (ω : Config d) (S : Finset (Bond d))
    (F : Config d → ℝ) :
    condChar p ω S F = revealAverage p S (fun ω => exp (2 * π * I * F ω)) ω := by
  simp only [condChar, revealAverage, Complex.real_smul]

/-- `condChar` as a Bernoulli average of `exp(iΦ)` with the real phase
`Φ(x) = 2π F(overwrite ω S x)`. -/
lemma condChar_eq_sum_exp_mul_I (p : ℝ) (ω : Config d) (S : Finset (Bond d))
    (F : Config d → ℝ) :
    condChar p ω S F = ∑ x : S → Bool, ((∏ b, bitWeight p (x b) : ℝ) : ℂ) *
      exp (((2 * π * F (overwrite ω S x) : ℝ) : ℂ) * I) := by
  simp only [condChar, exp_two_pi_mul_I_mul]

lemma norm_condChar_le_one {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ω : Config d)
    (S : Finset (Bond d)) (F : Config d → ℝ) : ‖condChar p ω S F‖ ≤ 1 := by
  rw [condChar_eq_revealAverage]
  exact norm_revealAverage_le hp₀ hp₁ fun _ => (norm_exp_two_pi_mul_I_mul _).le

/-- If, for every value of the bonds outside the selected blocks, the block expectation of the
phase is at most `ε` in modulus, then so is `condChar`. -/
theorem norm_condChar_le_of_forall_blockExpect {p ε : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    {ω : Config d} {S : Finset (Bond d)} {F : Config d → ℝ} {J k : ℕ} {κ : Type*}
    (σ : S ≃ (Fin J × Fin k) ⊕ κ) (x₀ : S → Bool)
    (h : ∀ v : κ → Bool, ‖blockExpect (fun b c => if x₀ (σ.symm (.inl (b, c))) then 1 - p else p)
      (fun X => exp (((2 * π * F (overwrite ω S (flipConfig σ x₀ X v)) : ℝ) : ℂ) * I))‖ ≤ ε) :
    ‖condChar p ω S F‖ ≤ ε := by
  rw [condChar_eq_sum_exp_mul_I]
  exact norm_sum_bitWeight_exp_le_of_forall_blockExpect hp₀ hp₁ σ x₀
    (fun x => 2 * π * F (overwrite ω S x)) h

lemma stronglyMeasurable_exp_two_pi_mul_I_mul {F : Config d → ℝ} (hF : Measurable F) :
    StronglyMeasurable fun ω => exp (2 * π * I * F ω) :=
  (by fun_prop : Measurable fun ω => exp (2 * π * I * F ω)).stronglyMeasurable

namespace IsUnrevealedSet

variable {R : Config d → Finset (Bond d)} (hR : IsUnrevealedSet R) (p : unitInterval)
  {F : Config d → ℝ} (hF : Measurable F) {A : Set (Config d)} (hA : MeasurableSet A)
  (hAR : ∀ ω (x : R ω → Bool), overwrite ω (R ω) x ∈ A ↔ ω ∈ A)
include hR hF hA hAR

/-- `E[1_A exp(2πiF)] = E[1_A condChar]` on an event `A` determined by the bonds outside `R ω`. -/
theorem integral_indicator_exp_eq_integral_indicator_condChar :
    ∫ ω, A.indicator (fun ω => exp (2 * π * I * F ω)) ω ∂(percolation d p) =
      ∫ ω, A.indicator (fun ω => condChar p ω (R ω) F) ω ∂(percolation d p) := by
  simp only [condChar_eq_revealAverage]
  exact hR.integral_indicator_eq hA hAR p (stronglyMeasurable_exp_two_pi_mul_I_mul hF) (C := 1)
    fun _ => (norm_exp_two_pi_mul_I_mul _).le

/-- If `‖condChar p ω (R ω) F‖ ≤ ε` on an event `A` determined by the bonds outside `R ω`, then
`‖E[1_A exp(2πiF)]‖ ≤ ε P(A)`. -/
theorem norm_integral_indicator_exp_le {ε : ℝ}
    (hε : ∀ ω ∈ A, ‖condChar p ω (R ω) F‖ ≤ ε) :
    ‖∫ ω, A.indicator (fun ω => exp (2 * π * I * F ω)) ω ∂(percolation d p)‖ ≤
      ε * (percolation d p).real A :=
  hR.norm_integral_indicator_le hA hAR p (stronglyMeasurable_exp_two_pi_mul_I_mul hF) (C := 1)
    (fun _ => (norm_exp_two_pi_mul_I_mul _).le) fun ω hω => by
      rw [← condChar_eq_revealAverage]
      exact hε ω hω

end IsUnrevealedSet

section RetainedInCluster

variable (p : unitInterval) (Cand : Finset (Bond d)) (B : ℕ) {A : Set (Config d)}
  (hA : MeasurableSet A)
  (hAR : ∀ ω (x : retainedBondsInCluster Cand B ω → Bool),
    overwrite ω (retainedBondsInCluster Cand B ω) x ∈ A ↔ ω ∈ A)
include hA hAR

/-- `E[1_A exp(2πiF)] = E[1_A condChar p ω (Π ω) F]` on an event `A` determined by the bonds
outside `Π ω`, where `Π = retainedBondsInCluster Cand B`. -/
theorem integral_indicator_exp_eq_integral_indicator_condChar {F : Config d → ℝ}
    (hF : Measurable F) :
    ∫ ω, A.indicator (fun ω => exp (2 * π * I * F ω)) ω ∂(percolation d p) =
      ∫ ω, A.indicator (fun ω => condChar p ω (retainedBondsInCluster Cand B ω) F) ω
        ∂(percolation d p) :=
  IsUnrevealedSet.integral_indicator_exp_eq_integral_indicator_condChar
    (isUnrevealedSet_retainedBondsInCluster Cand B) p hF hA hAR

/-- If `‖condChar p ω (Π ω) F‖ ≤ ε` for all `ω` in an event `A` determined by the bonds outside
`Π ω`, where `Π = retainedBondsInCluster Cand B`, then `‖E[1_A exp(2πiF)]‖ ≤ ε P(A)`. -/
theorem norm_integral_indicator_exp_le_of_norm_condChar_le {F : Config d → ℝ}
    (hF : Measurable F) {ε : ℝ}
    (hε : ∀ ω ∈ A, ‖condChar p ω (retainedBondsInCluster Cand B ω) F‖ ≤ ε) :
    ‖∫ ω, A.indicator (fun ω => exp (2 * π * I * F ω)) ω ∂(percolation d p)‖ ≤
      ε * (percolation d p).real A :=
  (isUnrevealedSet_retainedBondsInCluster Cand B).norm_integral_indicator_exp_le p hF hA hAR hε

/-- If, for all `ω` in an event `A` determined by the bonds outside `Π ω`, the probability of `T`
over the states of the bonds of `Π ω` is at most `ε`, where `Π = retainedBondsInCluster Cand B`,
then `P(A ∩ T) ≤ ε P(A)`. -/
theorem measureReal_inter_le_of_revealAverage_indicator_le {T : Set (Config d)}
    (hT : MeasurableSet T) {ε : ℝ}
    (hε : ∀ ω ∈ A, ∑ x : retainedBondsInCluster Cand B ω → Bool, (∏ b, bitWeight p (x b)) *
      T.indicator 1 (overwrite ω (retainedBondsInCluster Cand B ω) x) ≤ ε) :
    (percolation d p).real (A ∩ T) ≤ ε * (percolation d p).real A :=
  (isUnrevealedSet_retainedBondsInCluster Cand B).measureReal_inter_le hA hAR p hT hε

end RetainedInCluster

end SandpileBall
