import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Fourier analysis of measures on finite-dimensional tori

Let `S` be a finite set and `𝕋 = ℝ / ℤ`. The characters of the torus `𝕋^S` are the functions
`r ↦ e(⟨f, r⟩) = ∏_s e(f_s r_s)` for `f : S → ℤ`, where `e(x) = exp(2πix)`; in Mathlib they are the
continuous functions `UnitAddTorus.mFourier f`. The integral of `mFourier f` against a finite
measure `μ` is its Fourier coefficient at `f`.

Since the linear span of the characters is dense in `C(𝕋^S, ℂ)` (Stone–Weierstrass, see
`UnitAddTorus.span_mFourier_closure_eq_top`), and since integration against a finite measure is a
Lipschitz functional on `C(𝕋^S, ℂ)`, Fourier coefficients determine finite measures, and pointwise
convergence of Fourier coefficients of probability measures is equivalent to weak convergence.

## Main statements

* `mFourier_apply_eq_toCircle`: `mFourier f r = e(∑_s f_s r_s)`.
* `tendsto_integral_of_tendsto_integral_mFourier`: if the Fourier coefficients of a family of
  finite measures of uniformly bounded mass converge to those of a finite measure, then so do the
  integrals of every continuous function.
* `ext_of_integral_mFourier_eq`: two finite measures on `𝕋^S` with the same Fourier coefficients
  are equal.
* `tendsto_iff_tendsto_integral_mFourier`: the Lévy continuity theorem on `𝕋^S`, i.e. a family of
  probability measures converges weakly if and only if its Fourier coefficients converge
  pointwise.
-/

open MeasureTheory Filter Topology Set UnitAddTorus

namespace SandpileBall

section Character

/-- `e(∑_i x_i) = ∏_i e(x_i)` on the circle `ℝ / ℤ`. -/
lemma coe_toCircle_sum {ι : Type*} (t : Finset ι) (x : ι → UnitAddCircle) :
    ((∑ i ∈ t, x i).toCircle : ℂ) = ∏ i ∈ t, ((x i).toCircle : ℂ) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, Circle.coe_mul, ih]

variable {S : Type*} [Fintype S]

/-- The character `mFourier f` of the torus is `r ↦ e(∑_s f_s r_s)`. -/
lemma mFourier_apply_eq_toCircle (f : S → ℤ) (r : S → UnitAddCircle) :
    mFourier f r = ((∑ s, f s • r s).toCircle : ℂ) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_apply, coe_toCircle_sum]

/-- The characters of the torus are additive characters. -/
lemma mFourier_add_apply (f : S → ℤ) (r r' : S → UnitAddCircle) :
    mFourier f (r + r') = mFourier f r * mFourier f r' := by
  simp only [mFourier_apply_eq_toCircle, Pi.add_apply, smul_add, Finset.sum_add_distrib,
    AddCircle.toCircle_add, Circle.coe_mul]

lemma mFourier_eq_one_iff (f : S → ℤ) (r : S → UnitAddCircle) :
    mFourier f r = 1 ↔ ∑ s, f s • r s = 0 := by
  rw [mFourier_apply_eq_toCircle, ← Circle.coe_one, Circle.coe_inj,
    ← AddCircle.toCircle_zero (T := 1), (AddCircle.injective_toCircle one_ne_zero).eq_iff]

end Character

section Integral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- Continuous functions on a compact space are integrable against finite measures. -/
lemma integrable_continuousMap (μ : Measure X) [IsFiniteMeasure μ] (g : C(X, ℂ)) :
    Integrable g μ :=
  .of_bound g.continuous.aestronglyMeasurable ‖g‖ (ae_of_all _ g.norm_coe_le_norm)

/-- Integration against a finite measure is Lipschitz on `C(X, ℂ)`, with constant the total
mass. -/
lemma dist_integral_continuousMap_le (μ : Measure X) [IsFiniteMeasure μ] (g h : C(X, ℂ)) :
    dist (∫ x, g x ∂μ) (∫ x, h x ∂μ) ≤ μ.real univ * dist g h := by
  rw [dist_eq_norm, ← integral_sub (integrable_continuousMap μ g) (integrable_continuousMap μ h),
    mul_comm]
  refine norm_integral_le_of_norm_le_const (ae_of_all _ fun x ↦ ?_)
  rw [dist_eq_norm, ← ContinuousMap.sub_apply]
  exact (g - h).norm_coe_le_norm x

/-- Integration against a finite measure is continuous on `C(X, ℂ)`. -/
lemma continuous_integral_continuousMap (μ : Measure X) [IsFiniteMeasure μ] :
    Continuous fun g : C(X, ℂ) ↦ ∫ x, g x ∂μ := by
  refine (LipschitzWith.of_dist_le_mul (K := (μ.real univ).toNNReal) fun g h ↦ ?_).continuous
  rw [Real.coe_toNNReal _ measureReal_nonneg]
  exact dist_integral_continuousMap_le μ g h

end Integral

variable {S : Type*} [Fintype S]

/-- If the Fourier coefficients of a family of finite measures on `𝕋^S` of uniformly bounded mass
converge to those of a finite measure `μ`, then the integrals of every continuous function
converge to its integral against `μ`. -/
theorem tendsto_integral_of_tendsto_integral_mFourier {ι : Type*} {l : Filter ι}
    {μs : ι → Measure (S → UnitAddCircle)} {μ : Measure (S → UnitAddCircle)}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ] {C : ℝ} (hC : ∀ i, (μs i).real univ ≤ C)
    (h : ∀ f : S → ℤ, Tendsto (fun i ↦ ∫ r, mFourier f r ∂μs i) l (𝓝 (∫ r, mFourier f r ∂μ)))
    (g : C(S → UnitAddCircle, ℂ)) :
    Tendsto (fun i ↦ ∫ r, g r ∂μs i) l (𝓝 (∫ r, g r ∂μ)) := by
  let V : Submodule ℂ C(S → UnitAddCircle, ℂ) :=
    { carrier := {g | Tendsto (fun i ↦ ∫ r, g r ∂μs i) l (𝓝 (∫ r, g r ∂μ))}
      add_mem' := fun {g₁ g₂} h₁ h₂ ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.add_apply] at h₁ h₂ ⊢
        rw [integral_add (integrable_continuousMap μ g₁) (integrable_continuousMap μ g₂)]
        refine (h₁.add h₂).congr fun i ↦ ?_
        rw [integral_add (integrable_continuousMap _ g₁) (integrable_continuousMap _ g₂)]
      zero_mem' := by simp [tendsto_const_nhds]
      smul_mem' := fun c g hg ↦ by
        simp only [Set.mem_ofPred_eq, ContinuousMap.smul_apply, integral_smul] at hg ⊢
        exact hg.const_smul c }
  have hequi : Equicontinuous fun i (g : C(S → UnitAddCircle, ℂ)) ↦ ∫ r, g r ∂μs i := by
    refine (Metric.uniformEquicontinuous_of_continuity_modulus (fun t ↦ |C| * t) ?_ _
      fun g₁ g₂ i ↦ ?_).equicontinuous
    · simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul |C|
    · exact (dist_integral_continuousMap_le _ g₁ g₂).trans
        (mul_le_mul_of_nonneg_right ((hC i).trans (le_abs_self C)) dist_nonneg)
  have hV : IsClosed (V : Set C(S → UnitAddCircle, ℂ)) :=
    hequi.isClosed_setOfPred_tendsto (continuous_integral_continuousMap μ)
  have hspan : Submodule.span ℂ (range (mFourier (d := S))) ≤ V :=
    Submodule.span_le.mpr (range_subset_iff.mpr h)
  have hg : g ∈ (Submodule.span ℂ (range (mFourier (d := S)))).topologicalClosure := by
    rw [span_mFourier_closure_eq_top]
    exact Submodule.mem_top
  exact Submodule.topologicalClosure_minimal _ hspan hV hg

/-- **Fourier uniqueness on the torus**: two finite measures on `𝕋^S` with the same Fourier
coefficients are equal. -/
theorem ext_of_integral_mFourier_eq {μ ν : Measure (S → UnitAddCircle)} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (h : ∀ f : S → ℤ, ∫ r, mFourier f r ∂μ = ∫ r, mFourier f r ∂ν) :
    μ = ν := by
  have key (g : C(S → UnitAddCircle, ℂ)) : ∫ r, g r ∂μ = ∫ r, g r ∂ν := by
    refine tendsto_nhds_unique tendsto_const_nhds
      (tendsto_integral_of_tendsto_integral_mFourier (l := (⊤ : Filter Unit))
        (μs := fun _ ↦ μ) (C := μ.real univ) (fun _ ↦ le_rfl) (fun f ↦ ?_) g)
    simp only [h f, tendsto_const_nhds]
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
  have := key ⟨fun r ↦ (g r : ℂ), by fun_prop⟩
  simp only [ContinuousMap.coe_mk, integral_complex_ofReal] at this
  exact_mod_cast this

/-- **Lévy continuity theorem on the torus**, integral form: if the Fourier coefficients of a
family of probability measures on `𝕋^S` converge pointwise to those of a probability measure `μ`,
then the integrals of every continuous function converge to its integral against `μ`. -/
theorem tendsto_integral_of_tendsto_integral_mFourier_of_isProbabilityMeasure {ι : Type*}
    {l : Filter ι} {μs : ι → Measure (S → UnitAddCircle)} {μ : Measure (S → UnitAddCircle)}
    [∀ i, IsProbabilityMeasure (μs i)] [IsProbabilityMeasure μ]
    (h : ∀ f : S → ℤ, Tendsto (fun i ↦ ∫ r, mFourier f r ∂μs i) l (𝓝 (∫ r, mFourier f r ∂μ)))
    (g : C(S → UnitAddCircle, ℂ)) :
    Tendsto (fun i ↦ ∫ r, g r ∂μs i) l (𝓝 (∫ r, g r ∂μ)) :=
  tendsto_integral_of_tendsto_integral_mFourier (C := 1) (fun _ ↦ by simp) h g

/-- **Lévy continuity theorem on the torus**: a family of probability measures on `𝕋^S` converges
weakly to a probability measure `μ` if and only if its Fourier coefficients converge pointwise to
those of `μ`. -/
theorem tendsto_iff_tendsto_integral_mFourier {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure (S → UnitAddCircle)} {μ : ProbabilityMeasure (S → UnitAddCircle)} :
    Tendsto μs l (𝓝 μ) ↔ ∀ f : S → ℤ,
      Tendsto (fun i ↦ ∫ r, mFourier f r ∂(μs i : Measure (S → UnitAddCircle))) l
        (𝓝 (∫ r, mFourier f r ∂(μ : Measure (S → UnitAddCircle)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  refine ⟨fun h f ↦ h (BoundedContinuousFunction.mkOfCompact (mFourier f)), fun h g ↦ ?_⟩
  exact tendsto_integral_of_tendsto_integral_mFourier_of_isProbabilityMeasure h g.toContinuousMap

end SandpileBall
