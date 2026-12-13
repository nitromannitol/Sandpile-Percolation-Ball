import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ConditionalProbability
import SandpilePercolationBall.Probability.TorusHaar

/-!
# Equidistribution of a random line in a finite-dimensional torus

Let `S` be a finite set, `𝕋 = ℝ / ℤ` and `φ : S → ℝ`. For `T > 0`, let `lineLaw φ T` be the law
of the point `r = (c + t φ_s mod 1)_{s ∈ S}` of `𝕋^S`, where `c` is uniform on `[0, 1]` and `t` is
uniform on `[0, T]`, independent of `c`. As `T → ∞`, these laws converge weakly to the Haar
probability measure of the annihilator of
`Λ_φ = {f ∈ ℤ^S | ∑_s f_s = 0 and ∑_s f_s φ_s = 0}`.

The proof is by characters: the Fourier coefficient of `lineLaw φ T` at `f` is
`(∫_0^1 e(c ∑_s f_s) dc) · (T⁻¹ ∫_0^T e(t ∑_s f_s φ_s) dt)`, where `e(x) = exp(2πix)`; the first
factor is the indicator of `∑_s f_s = 0` and the second one tends to the indicator of
`∑_s f_s φ_s = 0`. One concludes with the Lévy continuity theorem on the torus.

## Main statements

* `lineLattice φ`: the subgroup `Λ_φ`.
* `lineLaw φ T`: the law of `(c + t φ_s mod 1)_s`.
* `tendsto_integral_mFourier_lineLaw`: convergence of the Fourier coefficients.
* `tendsto_integral_lineLaw`: weak convergence, tested against continuous functions.
* `tendsto_lineProbabilityMeasure`: weak convergence as probability measures.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set UnitAddTorus Complex

open scoped Real

namespace SandpileBall

variable {S : Type*}

/-- The law of the point `(c + t φ_s mod 1)_{s ∈ S}` of `𝕋^S`, for `c` uniform on `[0, 1]` and `t`
uniform on `[0, T]`, independent of `c`. -/
noncomputable def lineLaw (φ : S → ℝ) (T : ℝ) : Measure (S → UnitAddCircle) :=
  ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume[|Icc 0 T])).map
    fun p s ↦ ((p.1 + p.2 * φ s : ℝ) : UnitAddCircle)

instance (φ : S → ℝ) (T : ℝ) : IsFiniteMeasure (lineLaw φ T) := by
  unfold lineLaw
  infer_instance

lemma isProbabilityMeasure_lineLaw (φ : S → ℝ) {T : ℝ} (hT : 0 < T) :
    IsProbabilityMeasure (lineLaw φ T) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have : IsProbabilityMeasure (volume[|Icc (0 : ℝ) T]) :=
    cond_isProbabilityMeasure_of_finite (by simp [hT]) (by simp)
  unfold lineLaw
  infer_instance

variable [Fintype S]

/-- The subgroup `Λ_φ = {f ∈ ℤ^S | ∑_s f_s = 0 and ∑_s f_s φ_s = 0}`. -/
def lineLattice (φ : S → ℝ) : AddSubgroup (S → ℤ) where
  carrier := {f | ∑ s, f s = 0 ∧ ∑ s, (f s : ℝ) * φ s = 0}
  add_mem' {f g} hf hg := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hf.1, hg.1, add_zero]
    · simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hf.2, hg.2,
        add_zero]
  zero_mem' := by simp
  neg_mem' {f} hf := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.neg_apply, Finset.sum_neg_distrib, hf.1, neg_zero]
    · simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, hf.2, neg_zero]

lemma mem_lineLattice {φ : S → ℝ} {f : S → ℤ} :
    f ∈ lineLattice φ ↔ ∑ s, f s = 0 ∧ ∑ s, (f s : ℝ) * φ s = 0 :=
  Iff.rfl

/-- The character `mFourier f` at the image of a point of `ℝ^S`. -/
lemma mFourier_coe_apply (f : S → ℤ) (x : S → ℝ) :
    mFourier f (fun s ↦ (x s : UnitAddCircle)) = exp (2 * π * I * ∑ s, (f s : ℝ) * x s) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, ofReal_one, div_one,
    ← Complex.exp_sum]
  push_cast
  rw [Finset.mul_sum]
  exact congrArg exp (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- The character `mFourier f` at the point `(c + t φ_s mod 1)_s` is
`e(c ∑_s f_s) e(t ∑_s f_s φ_s)`. -/
lemma mFourier_coe_add_mul (f : S → ℤ) (φ : S → ℝ) (c t : ℝ) :
    mFourier f (fun s ↦ ((c + t * φ s : ℝ) : UnitAddCircle)) =
      exp (2 * π * I * ((∑ s, f s : ℤ) : ℝ) * c) *
        exp (2 * π * I * (∑ s, (f s : ℝ) * φ s : ℝ) * t) := by
  rw [mFourier_coe_apply, ← Complex.exp_add]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact congrArg exp (Finset.sum_congr rfl fun s _ ↦ by ring)

/-- `∫_0^L e(β x) dx = (e(β L) - 1) / (2πiβ)` for `β ≠ 0`. -/
lemma integral_Icc_exp {β L : ℝ} (hL : 0 ≤ L) (hβ : β ≠ 0) :
    ∫ x in Icc 0 L, exp (2 * π * I * β * x) =
      (exp (2 * π * I * β * L) - 1) / (2 * π * I * β) := by
  have hc : (2 * π * I * β : ℂ) ≠ 0 := by simp [hβ, Real.pi_ne_zero, I_ne_zero]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
    integral_exp_mul_complex hc]
  simp

/-- The Fourier coefficients of the uniform law on `[0, 1]`, seen on the circle. -/
lemma integral_Icc_zero_one_exp_int (n : ℤ) :
    ∫ x in Icc (0 : ℝ) 1, exp (2 * π * I * (n : ℝ) * x) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · simp [hn]
  · rw [integral_Icc_exp zero_le_one (by exact_mod_cast hn)]
    have : exp (2 * π * I * ((n : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I n]
      push_cast
      ring_nf
    rw [this, sub_self, zero_div]

/-- Integration against the uniform law on `[0, T]`. -/
lemma integral_cond_Icc (g : ℝ → ℂ) {T : ℝ} (hT : 0 < T) :
    ∫ t, g t ∂volume[|Icc 0 T] = (T⁻¹ : ℝ) • ∫ t in Icc 0 T, g t := by
  rw [ProbabilityTheory.cond, integral_smul_measure, Real.volume_Icc, sub_zero,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hT.le]

/-- The averages `T⁻¹ ∫_0^T e(α t) dt` tend to the indicator of `α = 0`. -/
lemma tendsto_integral_cond_Icc_exp (α : ℝ) :
    Tendsto (fun T : ℝ ↦ ∫ t : ℝ, exp (2 * π * I * α * t) ∂volume[|Icc 0 T]) atTop
      (𝓝 (if α = 0 then 1 else 0)) := by
  split_ifs with hα
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    have : IsProbabilityMeasure (volume[|Icc (0 : ℝ) T]) :=
      cond_isProbabilityMeasure_of_finite (by simp [hT]) (by simp)
    simp [hα]
  · set c : ℂ := 2 * π * I * α
    have hbound : ∀ᶠ T : ℝ in atTop,
        ‖∫ t : ℝ, exp (2 * π * I * α * t) ∂volume[|Icc 0 T]‖ ≤ T⁻¹ * (2 / ‖c‖) := by
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [integral_cond_Icc _ hT, integral_Icc_exp hT.le hα, norm_smul, norm_div,
        Real.norm_eq_abs, abs_inv, abs_of_pos hT]
      gcongr
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_exp]
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero, I_re,
        mul_im, zero_mul, add_zero, I_im, mul_one, sub_self, zero_add, Real.exp_zero, norm_one]
      norm_num
    refine squeeze_zero_norm' hbound ?_
    simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖c‖)

/-- The Fourier coefficient of `lineLaw φ T` at `f` is
`(∫_0^1 e(c ∑_s f_s) dc) · (T⁻¹ ∫_0^T e(t ∑_s f_s φ_s) dt)`. -/
lemma integral_mFourier_lineLaw (φ : S → ℝ) (f : S → ℤ) (T : ℝ) :
    ∫ r, mFourier f r ∂lineLaw φ T =
      (∫ x in Icc (0 : ℝ) 1, exp (2 * π * I * ((∑ s, f s : ℤ) : ℝ) * x)) *
        ∫ t : ℝ, exp (2 * π * I * (∑ s, (f s : ℝ) * φ s : ℝ) * t) ∂volume[|Icc 0 T] := by
  have hmeas : Measurable fun (p : ℝ × ℝ) (s : S) ↦ ((p.1 + p.2 * φ s : ℝ) : UnitAddCircle) :=
    (by fun_prop : Continuous fun (p : ℝ × ℝ) (s : S) ↦
      ((p.1 + p.2 * φ s : ℝ) : UnitAddCircle)).measurable
  rw [lineLaw, integral_map hmeas.aemeasurable (mFourier f).continuous.aestronglyMeasurable]
  simp only [mFourier_coe_add_mul]
  exact integral_prod_mul (fun x : ℝ ↦ exp (2 * π * I * ((∑ s, f s : ℤ) : ℝ) * x))
    (fun t : ℝ ↦ exp (2 * π * I * (∑ s, (f s : ℝ) * φ s : ℝ) * t))

/-- The Fourier coefficients of `lineLaw φ T` converge to the indicator of `Λ_φ` as `T → ∞`. -/
theorem tendsto_integral_mFourier_lineLaw (φ : S → ℝ) (f : S → ℤ)
    [DecidablePred (· ∈ lineLattice φ)] :
    Tendsto (fun T ↦ ∫ r, mFourier f r ∂lineLaw φ T) atTop
      (𝓝 (if f ∈ lineLattice φ then 1 else 0)) := by
  simp only [integral_mFourier_lineLaw, integral_Icc_zero_one_exp_int]
  convert (tendsto_integral_cond_Icc_exp (∑ s, (f s : ℝ) * φ s)).const_mul
    (if ∑ s, f s = 0 then (1 : ℂ) else 0) using 2
  simp only [mem_lineLattice]
  split_ifs <;> simp_all

/-- **Equidistribution of a random line**: as `T → ∞`, the law of `(c + t φ_s mod 1)_s`, for
independent `c` uniform on `[0, 1]` and `t` uniform on `[0, T]`, converges weakly to the Haar
probability measure of the annihilator of `Λ_φ`. -/
theorem tendsto_integral_lineLaw (φ : S → ℝ) (g : C(S → UnitAddCircle, ℂ)) :
    Tendsto (fun T ↦ ∫ r, g r ∂lineLaw φ T) atTop
      (𝓝 (∫ r, g r ∂haarAnnihilator (lineLattice φ))) := by
  classical
  have hmax : Tendsto (fun T : ℝ ↦ max T 1) atTop atTop :=
    tendsto_atTop_mono (fun T ↦ le_max_left T 1) tendsto_id
  have (T : ℝ) : IsProbabilityMeasure (lineLaw φ (max T 1)) :=
    isProbabilityMeasure_lineLaw φ (one_pos.trans_le (le_max_right T 1))
  have h := tendsto_integral_of_tendsto_integral_mFourier_of_isProbabilityMeasure
    (μs := fun T ↦ lineLaw φ (max T 1)) (μ := haarAnnihilator (lineLattice φ))
    (fun f ↦ by
      rw [integral_mFourier_haarAnnihilator]
      exact (tendsto_integral_mFourier_lineLaw φ f).comp hmax) g
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [max_eq_left hT]

/-- `lineLaw φ T` as a probability measure, for `T > 0`. -/
noncomputable def lineProbabilityMeasure (φ : S → ℝ) (T : Ioi (0 : ℝ)) :
    ProbabilityMeasure (S → UnitAddCircle) :=
  ⟨lineLaw φ T, isProbabilityMeasure_lineLaw φ T.2⟩

/-- **Equidistribution of a random line**, as weak convergence of probability measures. -/
theorem tendsto_lineProbabilityMeasure (φ : S → ℝ) :
    Tendsto (lineProbabilityMeasure φ) atTop
      (𝓝 (haarAnnihilatorProbabilityMeasure (lineLattice φ))) := by
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mpr fun g ↦ ?_
  exact tendsto_comp_val_Ioi_atTop.mpr (tendsto_integral_lineLaw φ g.toContinuousMap)

end SandpileBall
