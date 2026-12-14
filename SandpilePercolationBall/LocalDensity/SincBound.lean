import SandpilePercolationBall.Percolation.CancelLinear
import SandpilePercolationBall.Percolation.LayerSwitching
import SandpilePercolationBall.Probability.SincMajorant

/-!
# The small-interval bound `(sinc)`

Section 6 of the proof, display `(sinc)`. Take the reveal of Section 5 with a regular reference
completion `ω₀` and the display `(signal)` for a neutral pole `f` on `V` at level `W`, and let
`β(f) = ∑_{y ∈ S} f(y) Φ(y)_i` be the moment of `f` against the `i`-th coordinate of a family `Φ`
of coordinate lifts of the completions. Then for `b ≤ (log D)^{1.9}`,
`ℙ{|β(f)| ≤ W / (2 e^b) | reveal} ≤ (π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`.

The conditional probability is the average over the unrevealed bits, which are independent
Bernoulli bits with parameter `p`: it is the probability under the law `bitsMeasure p S` of these
bits on the finite set `S` of unrevealed bonds. Use the majorant `(π² / 4) sinc(π t x)²` of the
indicator of `|x| ≤ 1 / (2t)`, `t = e^b / W`, whose Fourier transform is supported on `[-t, t]`
(`prob_abs_le_of_char_bound`). The frequencies `|τ| < τ₀ = D^{100 d} / W` contribute at most
`τ₀ / t = D^{100 d} e^{-b}`. The frequencies `τ₀ ≤ |τ| ≤ t` lie in the band
`D^{100 d} ≤ |τ| W ≤ e^b ≤ exp ((log D)^{1.9})`, so the estimate `(cancel)` with `T = |τ|` and the
direction `v = ± eᵢ` bounds the conditional characteristic function of `τ β(f)` by
`e^{-D^{0.1}}`.

Conditional bounds integrate: if on a set `A` of configurations (not necessarily measurable) the
average over the unrevealed bits of the indicator of a measurable event `T` is at most `ε`, then
`ℙ(A ∩ T) ≤ ε`. Indeed the configurations with this property form a measurable event determined
by the reveal.

## Main definitions

* `bitsMeasure p S`: the law of independent Bernoulli bits with parameter `p` on `S`.

## Main statements

* `revealAverage_indicator_eq_measureReal`, `condChar_eq_integral_bitsMeasure`: the average over
  the unrevealed bits and the conditional characteristic function as integrals.
* `revealAverage_abs_le_of_condChar`: the small-interval bound from the conditional
  characteristic function.
* `sinc_bound`: the estimate `(sinc)`.
* `measureReal_inter_le_of_forall_revealAverage_le`: conditional bounds integrate.
-/

open MeasureTheory Finset Real
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### The law of the unrevealed bits -/

/-- The law of independent Bernoulli bits with parameter `p` on a finite set `S` of bonds: the
bits `x` have weight `∏_{b ∈ S} p^{x_b} (1 - p)^{1 - x_b}`. -/
noncomputable def bitsMeasure (p : ℝ) (S : Finset (Bond d)) : Measure (S → Bool) :=
  ∑ x : S → Bool, ENNReal.ofReal (∏ b, bitWeight p (x b)) • Measure.dirac x

section Bits

variable {p : ℝ} {S : Finset (Bond d)}

lemma bitsMeasure_singleton (x : S → Bool) :
    bitsMeasure p S {x} = ENNReal.ofReal (∏ b, bitWeight p (x b)) := by
  classical
  simp only [bitsMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton x)]
  rw [sum_eq_single x]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

lemma isProbabilityMeasure_bitsMeasure (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bitsMeasure p S) := by
  classical
  constructor
  simp only [bitsMeasure, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    prod_bitWeight_nonneg (fun _ => hp₀) (fun _ => hp₁) x, sum_prod_bitWeight (fun _ : S => p),
    ENNReal.ofReal_one]

lemma measureReal_bitsMeasure_singleton (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (x : S → Bool) :
    (bitsMeasure p S).real {x} = ∏ b, bitWeight p (x b) := by
  rw [measureReal_def, bitsMeasure_singleton,
    ENNReal.toReal_ofReal (prod_bitWeight_nonneg (fun _ => hp₀) (fun _ => hp₁) x)]

/-- Integrals against the law of the bits are weighted sums. -/
lemma integral_bitsMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (F : (S → Bool) → E) :
    ∫ x, F x ∂(bitsMeasure p S) = ∑ x, (∏ b, bitWeight p (x b)) • F x := by
  have := isProbabilityMeasure_bitsMeasure (S := S) hp₀ hp₁
  rw [integral_fintype Integrable.of_finite]
  exact sum_congr rfl fun x _ => by rw [measureReal_bitsMeasure_singleton hp₀ hp₁]

/-- The average over the bits of `S` of the indicator of `T` is the probability that the
overwritten configuration lies in `T`. -/
theorem revealAverage_indicator_eq_measureReal (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (T : Set (Config d))
    (ω : Config d) :
    revealAverage p S (T.indicator (1 : Config d → ℝ)) ω =
      (bitsMeasure p S).real {x | overwrite ω S x ∈ T} := by
  rw [← integral_indicator_one (Set.toFinite _).measurableSet, integral_bitsMeasure hp₀ hp₁,
    revealAverage]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : overwrite ω S x ∈ T
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ {x | overwrite ω S x ∈ T} from hx)]
    rfl
  · rw [Set.indicator_of_notMem hx,
      Set.indicator_of_notMem (show x ∉ {x | overwrite ω S x ∈ T} from hx)]

/-- The conditional characteristic function is the characteristic function under the law of the
bits. -/
theorem condChar_eq_integral_bitsMeasure (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ω : Config d)
    (F : Config d → ℝ) :
    condChar p ω S F =
      ∫ x, Complex.exp (2 * π * Complex.I * F (overwrite ω S x)) ∂(bitsMeasure p S) := by
  rw [integral_bitsMeasure hp₀ hp₁, condChar]
  simp only [Complex.real_smul]

/-- **Small-interval bound from the conditional characteristic function.** Let `0 < t`,
`0 ≤ τ₀`, `0 ≤ η`, and suppose that the conditional characteristic function of `τ X` given the
states off `S` has modulus at most `η` for all `τ₀ ≤ |τ| ≤ t`. Then the conditional probability
that `|X| ≤ 1 / (2t)` is at most `(π² / 2) (τ₀ / t + η)`. -/
theorem revealAverage_abs_le_of_condChar (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (ω : Config d)
    (X : Config d → ℝ) {t τ₀ η : ℝ} (ht : 0 < t) (hτ₀ : 0 ≤ τ₀) (hη : 0 ≤ η)
    (hchar : ∀ τ : ℝ, τ₀ ≤ |τ| → |τ| ≤ t → ‖condChar p ω S (fun ω => τ * X ω)‖ ≤ η) :
    revealAverage p S ({ω | |X ω| ≤ 1 / (2 * t)}.indicator 1) ω ≤ π ^ 2 / 2 * (τ₀ / t + η) := by
  have := isProbabilityMeasure_bitsMeasure (S := S) hp₀ hp₁
  rw [revealAverage_indicator_eq_measureReal hp₀ hp₁]
  refine prob_abs_le_of_char_bound (X := fun x => X (overwrite ω S x)) (measurable_of_countable _)
    ht hτ₀ hη fun τ h₁ h₂ => ?_
  have h := hchar τ h₁ h₂
  rw [condChar_eq_integral_bitsMeasure hp₀ hp₁] at h
  convert h using 4 with x
  push_cast
  rw [mul_assoc]

end Bits

/-! ### The estimate `(sinc)` -/

/-- The phase `T ⟨f, v · Φ⟩` with `T = |τ|` and `v = sign(τ) eᵢ` is `τ ∑_{y ∈ S} f(y) Φ(y)_i`. -/
lemma linearPhase_abs_smul_single (τ : ℝ) (i : Fin d) (S : Finset (Site d)) (f : Site d → ℝ)
    (Φ : Site d → Space d) :
    linearPhase |τ| ((if 0 ≤ τ then 1 else -1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) S f Φ =
      τ * ∑ y ∈ S, f y * Φ y i := by
  simp only [linearPhase, inner_smul_left, EuclideanSpace.inner_single_left, map_one, one_mul,
    conj_trivial]
  split_ifs with hτ
  · rw [abs_of_nonneg hτ]
    simp
  · rw [abs_of_neg (not_le.1 hτ)]
    simp only [neg_mul, one_mul, mul_neg, sum_neg_distrib, neg_neg]

lemma norm_sign_smul_single (τ : ℝ) (i : Fin d) :
    ‖(if 0 ≤ τ then 1 else -1 : ℝ) • EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [norm_smul]
  split_ifs <;> simp

/-- **The estimate `(sinc)`.** Let `d ≥ 2`, `0 < p < 1`, and fix the constants of the regularity,
the supply data and the bypass length `B`. For all large `D` the following holds. Take a reveal
of scale `D` with bypass length `B` whose reference `ω₀` is regular with the normalized Green
function `g`, a neutral pole `f` carried by `S` with the display `(signal)` at level `W`, a real
`b ≤ (log D)^{1.9}`, a family `Φ` of coordinate lifts at the origin of the completions, and a
coordinate `i`. Then the conditional probability given the reveal that the moment
`β(f) = ∑_{y ∈ S} f(y) Φ(y)_i` satisfies `|β(f)| ≤ W / (2 e^b)` is at most
`(π² / 2) (D^{100 d} e^{-b} + e^{-D^{0.1}})`. -/
theorem sinc_bound (hd : 2 ≤ d) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {a θ C₀ Cg CP : ℝ} (ha : 0 < a) (hθ : 0 < θ) (hCP : 0 < CP) (sd : SupplyData d) (B : ℕ) :
    ∃ D₀ : ℕ, ∀ rd : RevealData d, D₀ ≤ rd.D → rd.B = B →
      ∀ g : Site d → Site d → ℝ, rd.Regular sd g a θ C₀ Cg CP →
      ∀ (S : Finset (Site d)) (f : Site d → ℝ) (W : ℝ) (xs : Site d),
      rd.SignalWitness CP g S f W xs →
      ∀ b : ℝ, b ≤ Real.log rd.D ^ (1.9 : ℝ) →
      ∀ Φ : Config d → Site d → Space d,
        (∀ x, IsCoordinateLift (rd.completion x) 0 (Φ (rd.completion x))) →
      ∀ i : Fin d,
        revealAverage p rd.unrevealed
            ({ω | |∑ y ∈ S, f y * Φ ω y i| ≤ W / (2 * Real.exp b)}.indicator 1) rd.ω₀ ≤
          π ^ 2 / 2 * ((rd.D : ℝ) ^ (100 * d) * Real.exp (-b) +
            Real.exp (-(rd.D : ℝ) ^ (0.1 : ℝ))) := by
  obtain ⟨D₀, hD₀⟩ := cancel_linear hd hp₀ hp₁ ha hθ hCP sd B
  refine ⟨D₀, fun rd hD hB g hreg S f W xs hsig b hb Φ hΦ i => ?_⟩
  have hW := hsig.pos
  have heb := Real.exp_pos b
  set t := Real.exp b / W with ht_def
  have ht : 0 < t := div_pos heb hW
  have hhalf : 1 / (2 * t) = W / (2 * Real.exp b) := by
    rw [ht_def]
    field_simp
  have hratio : (rd.D : ℝ) ^ (100 * d) / W / t = (rd.D : ℝ) ^ (100 * d) * Real.exp (-b) := by
    rw [ht_def, Real.exp_neg]
    field_simp
  rw [← hhalf, ← hratio]
  refine revealAverage_abs_le_of_condChar hp₀.le hp₁.le rd.ω₀
    (fun ω => ∑ y ∈ S, f y * Φ ω y i) ht (by positivity) (Real.exp_pos _).le
    fun τ hτ₀ hτt => ?_
  have hlo : (rd.D : ℝ) ^ (100 * d) ≤ |τ| * W := by rwa [div_le_iff₀ hW] at hτ₀
  have hhi : |τ| * W ≤ Real.exp (Real.log rd.D ^ (1.9 : ℝ)) := by
    calc |τ| * W ≤ t * W := mul_le_mul_of_nonneg_right hτt hW.le
      _ = Real.exp b := by rw [ht_def]; field_simp
      _ ≤ _ := Real.exp_le_exp.2 hb
  have h := hD₀ rd hD hB g hreg S f W xs hsig |τ| _ (norm_sign_smul_single τ i) hlo hhi Φ hΦ
  have hfun : (fun ω => linearPhase |τ|
      ((if 0 ≤ τ then 1 else -1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) S f (Φ ω)) =
      fun ω => τ * ∑ y ∈ S, f y * Φ ω y i :=
    funext fun ω => linearPhase_abs_smul_single τ i S f (Φ ω)
  rwa [hfun] at h

/-! ### Conditional bounds integrate -/

/-- **Conditional bounds integrate.** Let `Π = retainedBondsInCluster Cand B` be the unrevealed
bonds of a reveal, `T` an event and `ε ≥ 0`. If for every configuration `ω` of a set `A` the
average over the bits of `Π ω` of the indicator of `T` is at most `ε`, then `ℙ(A ∩ T) ≤ ε`. -/
theorem measureReal_inter_le_of_forall_revealAverage_le (p : unitInterval)
    (Cand : Finset (Bond d)) (B : ℕ) {T : Set (Config d)} (hT : MeasurableSet T) {ε : ℝ}
    (hε : 0 ≤ ε) {A : Set (Config d)}
    (hA : ∀ ω ∈ A, revealAverage p (retainedBondsInCluster Cand B ω) (T.indicator 1) ω ≤ ε) :
    (percolation d p).real (A ∩ T) ≤ ε := by
  have hR := isUnrevealedSet_retainedBondsInCluster Cand B
  set A' : Set (Config d) :=
    {ω | revealAverage p (retainedBondsInCluster Cand B ω) (T.indicator 1) ω ≤ ε}
  have hA' : MeasurableSet A' := measurableSet_le
    (hR.stronglyMeasurable_revealAverage p (stronglyMeasurable_one.indicator hT)).measurable
    measurable_const
  have hAR : ∀ ω (x : retainedBondsInCluster Cand B ω → Bool),
      overwrite ω (retainedBondsInCluster Cand B ω) x ∈ A' ↔ ω ∈ A' := by
    intro ω x
    simp only [A', Set.mem_ofPred_eq, retainedBondsInCluster_overwrite_retainedBondsInCluster,
      revealAverage_overwrite]
  calc (percolation d p).real (A ∩ T) ≤ (percolation d p).real (A' ∩ T) :=
        measureReal_mono (Set.inter_subset_inter_left _ hA) (measure_ne_top _ _)
    _ ≤ ε * (percolation d p).real A' := hR.measureReal_inter_le hA' hAR p hT fun _ h => h
    _ ≤ ε * 1 := mul_le_mul_of_nonneg_left measureReal_le_one hε
    _ = ε := mul_one ε

end SandpileBall
