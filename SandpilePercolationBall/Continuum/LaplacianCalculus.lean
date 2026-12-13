import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Calculus with the Laplacian

Let `E` be a finite-dimensional real inner product space. This file collects the elementary
facts about the Laplacian `Δ` used in the regularity theory of weakly harmonic functions.

* `laplacian_eq_sum_fderiv_fderiv`: `Δ f x = ∑ᵢ D²f(x)(eᵢ, eᵢ)` for any orthonormal basis `(eᵢ)`,
  where `D²f = fderiv (fderiv f)`.
* `laplacian_comp_const_sub`: the Laplacian commutes with the reflection `s ↦ a - s`.
* `laplacian_norm_sq`: `Δ ‖x‖² = 2 dim E`.
* `laplacian_eq_zero_of_notMem_tsupport`: `Δ φ` vanishes outside the closed support of `φ`.
* `integral_mul_laplacian_eq`: Green's second identity `∫ f Δφ = ∫ Δf φ` when `φ` has compact
  support.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology

namespace SandpileBall

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a directional derivative is a second derivative. -/
theorem fderiv_fderiv_apply_eq {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ (fderiv ℝ f) x)
    (v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w = fderiv ℝ (fderiv ℝ f) x w v := by
  rw [fderiv_clm_apply hf (differentiableAt_const v)]
  simp

/-- Derivative of a function composed with the reflection `s ↦ a - s`. -/
theorem hasFDerivAt_comp_const_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E →L[ℝ] F} {a s : E} (hf : HasFDerivAt f f' (a - s)) :
    HasFDerivAt (fun s => f (a - s)) (-f') s := by
  refine (hf.comp s ((hasFDerivAt_id s).const_sub a)).congr_fderiv ?_
  ext v
  simp

theorem fderiv_comp_const_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : Differentiable ℝ f) (a : E) :
    fderiv ℝ (fun s => f (a - s)) = fun s => -fderiv ℝ f (a - s) :=
  funext fun s => (hasFDerivAt_comp_const_sub (hf (a - s)).hasFDerivAt).fderiv

end General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian is the trace of the second derivative, computed in any orthonormal basis. -/
theorem laplacian_eq_sum_fderiv_fderiv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) (x : E) :
    Δ f x = ∑ i, fderiv ℝ (fderiv ℝ f) x (b i) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  simp [iteratedFDeriv_two_apply]

/-- The Laplacian commutes with the reflection `s ↦ a - s`. -/
theorem laplacian_comp_const_sub {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a s : E) :
    Δ (fun s => f (a - s)) s = Δ f (a - s) := by
  have h1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have h2 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h3 : fderiv ℝ (fderiv ℝ fun s => f (a - s)) s = fderiv ℝ (fderiv ℝ f) (a - s) := by
    rw [fderiv_comp_const_sub h1 a, fderiv_fun_neg, fderiv_comp_const_sub h2 a]
    simp
  rw [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E),
    laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E), h3]

/-- The Laplacian of `‖x‖²` equals twice the dimension. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  have h1 : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = fun y => (2 : ℝ) • innerSL ℝ y := by
    funext y
    rw [(hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv]
    ext v
    simp
  have h2 : fderiv ℝ (fun y : E => (2 : ℝ) • innerSL ℝ y) x = (2 : ℝ) • innerSL ℝ :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.const_smul (2 : ℝ)).fderiv
  set b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_sum_fderiv_fderiv b, h1, h2]
  have hb : ∀ i, (innerSL ℝ (b i)) (b i) = 1 := fun i => by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
  simp [hb, mul_comm]

/-- The Laplacian vanishes outside the closed support. -/
theorem laplacian_eq_zero_of_notMem_tsupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {φ : E → F} {x : E} (hx : x ∉ tsupport φ) : Δ φ x = 0 := by
  rw [(laplacian_congr_nhds (notMem_tsupport_iff_eventuallyEq.mp hx)).eq_of_nhds]
  exact congrFun (laplacian_const (c := (0 : F))) x

theorem tsupport_laplacian_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : E → F) : tsupport (Δ φ) ⊆ tsupport φ :=
  closure_minimal (fun _ hx => by_contra fun h => hx (laplacian_eq_zero_of_notMem_tsupport h))
    (isClosed_tsupport φ)

theorem hasCompactSupport_laplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : E → F} (hφ : HasCompactSupport φ) : HasCompactSupport (Δ φ) :=
  hφ.mono' ((subset_tsupport _).trans (tsupport_laplacian_subset φ))

theorem continuous_laplacian {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (Δ f) := by
  rw [funext (laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E) f)]
  have h := (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  fun_prop

section Green

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- One integration by parts along a direction `v`, twice: for `f` of class `C²` and `φ` of class
`C²` with compact support, `∫ f ∂ᵥ∂ᵥφ = ∫ ∂ᵥ∂ᵥf φ`. -/
theorem integral_mul_fderiv_fderiv_eq {f φ : E → ℝ} (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (v : E) :
    ∫ x, f x * fderiv ℝ (fderiv ℝ φ) x v v ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x v v * φ x ∂μ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  -- directional derivatives
  set fv : E → ℝ := fun x => fderiv ℝ f x v
  set φv : E → ℝ := fun x => fderiv ℝ φ x v
  have hfv : ContDiff ℝ 1 fv := hf1.clm_apply contDiff_const
  have hφv : ContDiff ℝ 1 φv := hφ1.clm_apply contDiff_const
  have hfv' : ∀ x, fderiv ℝ fv x v = fderiv ℝ (fderiv ℝ f) x v v := fun x =>
    fderiv_fderiv_apply_eq ((hf1.differentiable one_ne_zero) x) v v
  have hφv' : ∀ x, fderiv ℝ φv x v = fderiv ℝ (fderiv ℝ φ) x v v := fun x =>
    fderiv_fderiv_apply_eq ((hφ1.differentiable one_ne_zero) x) v v
  have hφvc : HasCompactSupport φv := hφc.fderiv_apply ℝ v
  have hφvvc : HasCompactSupport fun x => fderiv ℝ φv x v := hφvc.fderiv_apply ℝ v
  have cf : Continuous f := hf.continuous
  have cfv : Continuous fv := hfv.continuous
  have cfvv : Continuous fun x => fderiv ℝ fv x v :=
    (hfv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cφ : Continuous φ := hφ.continuous
  have cφv : Continuous φv := hφv.continuous
  have cφvv : Continuous fun x => fderiv ℝ φv x v :=
    (hφv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have df : Differentiable ℝ f := hf.differentiable (by norm_num)
  have dfv : Differentiable ℝ fv := hfv.differentiable one_ne_zero
  have dφ : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have dφv : Differentiable ℝ φv := hφv.differentiable one_ne_zero
  -- first integration by parts: `∫ f ∂ᵥ(∂ᵥφ) = -∫ ∂ᵥf ∂ᵥφ`
  have I1 : ∫ x, f x * fderiv ℝ φv x v ∂μ = -∫ x, fderiv ℝ f x v * φv x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((cfv.mul cφv).integrable_of_hasCompactSupport hφvc.mul_left)
      ((cf.mul cφvv).integrable_of_hasCompactSupport hφvvc.mul_left)
      ((cf.mul cφv).integrable_of_hasCompactSupport hφvc.mul_left)
      (fun x _ => df x) (fun x _ => dφv x)
  -- second integration by parts: `∫ φ ∂ᵥ(∂ᵥf) = -∫ ∂ᵥφ ∂ᵥf`
  have I2 : ∫ x, φ x * fderiv ℝ fv x v ∂μ = -∫ x, fderiv ℝ φ x v * fv x ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((cφv.mul cfv).integrable_of_hasCompactSupport hφvc.mul_right)
      ((cφ.mul cfvv).integrable_of_hasCompactSupport hφc.mul_right)
      ((cφ.mul cfv).integrable_of_hasCompactSupport hφc.mul_right)
      (fun x _ => dφ x) (fun x _ => dfv x)
  simp_rw [← hφv', ← hfv']
  rw [I1]
  calc -∫ x, fderiv ℝ f x v * φv x ∂μ = -∫ x, fderiv ℝ φ x v * fv x ∂μ := by
        simp_rw [φv, fv, mul_comm]
    _ = ∫ x, φ x * fderiv ℝ fv x v ∂μ := I2.symm
    _ = ∫ x, fderiv ℝ fv x v * φ x ∂μ := by simp_rw [mul_comm]

/-- **Green's second identity.** For `f` of class `C²` and `φ` of class `C²` with compact support,
`∫ f Δφ = ∫ Δf φ`. -/
theorem integral_mul_laplacian_eq {f φ : E → ℝ} (hf : ContDiff ℝ 2 f) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ x, f x * Δ φ x ∂μ = ∫ x, Δ f x * φ x ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have cf2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have cφ2 : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ φ)) := (hφc.fderiv ℝ).fderiv ℝ
  simp_rw [laplacian_eq_sum_fderiv_fderiv b, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_mul_fderiv_fderiv_eq hf hφ hφc (b i)
  · intro i _
    exact ((cf2.clm_apply continuous_const).clm_apply continuous_const |>.mul
      hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  · intro i _
    refine (hf.continuous.mul ((cφ2.clm_apply continuous_const).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.mul_left ?_)
    exact hc2.mono' fun x hx => subset_tsupport _ fun h => hx (by simp [h])

end Green

end SandpileBall
