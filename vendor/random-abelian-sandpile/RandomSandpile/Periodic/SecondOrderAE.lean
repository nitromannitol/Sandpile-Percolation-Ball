/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/SecondOrderAE.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.WeakHessian
import RandomSandpile.Periodic.LebesguePointsL2
import SandpilePercolationBall.Continuum.SecondOrder


set_option maxSynthPendingDepth 3

/-!
# Almost-everywhere second-order expansions (Pegden and Smart, Proposition 2.4)

Let `d ≥ 2`, `κ > 0`, let `O ⊆ ℝ^d` be open and let `W` be of class `C¹` on `O` with
`-κ Δ W = g` weakly on `O`, where `g` is measurable and bounded almost everywhere on `O`.
Let `H` be the weak Hessian of `W` (`exists_hessian_limit`).

This file proves:

1. **Caccioppoli bound (`caccioppoli_le`)**: in a general finite-dimensional real inner product
   space `E` with an additive Haar measure `μ`, if `w` is `C¹` on an open set `O` containing
   `closedBall X₀ (2 ρ)` and solves `Δ w = f` weakly on `O` with `f` measurable and bounded almost
   everywhere on `O`, then
   `∫_{B_ρ(X₀)} ‖Dw‖² ≤ C (ρ⁻² ∫_{B_{2ρ}(X₀)} w² + ρ² ∫_{B_{2ρ}(X₀)} f²)`,
   for a constant `C` depending only on `E`.
2. **Hessian bound for quadratic approximants (`eventually_norm_hessian_sub_le`,
   `limsup_norm_hessian_sub_le`)**: at a point `X₀ ∈ O` that is a Lebesgue point of `g` and an `L²`
   Lebesgue point of `H`, for every `δ > 0` and every small `r > 0`, any harmonic quadratic `Q`
   satisfying `|W(X) - Q(X) + g(X₀) ‖X - X₀‖² / (2 n κ)| ≤ δ r²` on `B_r(X₀)` yields an
   approximant `T(X) = Q(X) - g(X₀) ‖X - X₀‖² / (2 n κ)` whose Hessian `A` satisfies
   `‖A - H(X₀)‖ ≤ C δ` (hence `limsup_{r→0⁺} ‖A_r - H(X₀)‖ ≤ C δ`), for a constant `C` depending
   only on `E`.
3. **Almost-everywhere second-order expansion (`second_order_expansion_of_lebesgue`,
   `ae_second_order_expansion_of_isL2LimitOn`, `exists_ae_second_order_expansion`)**: for almost
   every `X₀ ∈ O`,
   `W(X) = W(X₀) + DW(X₀)(X - X₀) + ½ H(X₀)(X - X₀, X - X₀) + o(‖X - X₀‖²)` as `X → X₀`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Module

namespace SandpileBall

/-! ### Part 1: Caccioppoli bound -/

section Caccioppoli

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration by parts in a direction `e` for the weighted gradient energy: for `v` of class
`C²` and `χ` of class `C¹` with compact support,
`∫ χ² (∂ₑv)² = ∫ (-χ² v ∂ₑ∂ₑv - 2 χ v ∂ₑχ ∂ₑv)`. -/
theorem integral_sq_mul_sq_fderiv_apply_eq {v χ : E → ℝ} (hv : ContDiff ℝ 2 v)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (e : E) :
    ∫ x, χ x ^ 2 * fderiv ℝ v x e ^ 2 ∂μ =
      ∫ x, (-χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e -
        2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e) ∂μ := by
  have hv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hG : ContDiff ℝ 1 fun x => fderiv ℝ v x e := hv1.clm_apply contDiff_const
  have hF : ContDiff ℝ 1 fun x => χ x * χ x * v x :=
    (hχ.mul hχ).mul (hv.of_le (by norm_num))
  have hFc : HasCompactSupport fun x => χ x * χ x * v x :=
    (hχc.mul_right).mul_right
  have hd1 : Differentiable ℝ (fderiv ℝ v) := hv1.differentiable one_ne_zero
  have hDG : ∀ x, fderiv ℝ (fun y => fderiv ℝ v y e) x e = fderiv ℝ (fderiv ℝ v) x e e :=
    fun x => fderiv_fderiv_apply_eq (hd1 x) e e
  have hDF : ∀ x, fderiv ℝ (fun y => χ y * χ y * v y) x e =
      2 * χ x * fderiv ℝ χ x e * v x + χ x ^ 2 * fderiv ℝ v x e := fun x => by
    have hdχ : DifferentiableAt ℝ χ x := hχ.differentiable one_ne_zero x
    have hdv : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
    have h1 := fderiv_fun_mul (hdχ.fun_mul hdχ) hdv
    have h2 := fderiv_fun_mul hdχ hdχ
    have h1e := congrArg (fun L : E →L[ℝ] ℝ => L e) h1
    have h2e := congrArg (fun L : E →L[ℝ] ℝ => L e) h2
    simp only [add_apply, smul_apply, smul_eq_mul] at h1e h2e
    rw [h1e, h2e]
    ring
  have hIBP := integral_mul_fderiv_apply_eq_neg (μ := μ) hF hG hFc e
  simp_rw [hDG, hDF] at hIBP
  have cχ : Continuous χ := hχ.continuous
  have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have cv : Continuous v := hv.continuous
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cv2 : Continuous (fderiv ℝ (fderiv ℝ v)) := hv1.continuous_fderiv one_ne_zero
  have hz : ∀ x ∉ tsupport χ, χ x = 0 ∧ fderiv ℝ χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hint : ∀ f : E → ℝ, Continuous f → (∀ x ∉ tsupport χ, f x = 0) → Integrable f μ :=
    fun f hf h => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hχc h)
  have J1 : Integrable (fun x => χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have J2 : Integrable (fun x => 2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have J3 : Integrable (fun x => χ x ^ 2 * fderiv ℝ v x e ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have hL : ∫ x, χ x * χ x * v x * fderiv ℝ (fderiv ℝ v) x e e ∂μ =
      ∫ x, χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  have hR : ∫ x, (2 * χ x * fderiv ℝ χ x e * v x + χ x ^ 2 * fderiv ℝ v x e) *
        fderiv ℝ v x e ∂μ =
      ∫ x, 2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e ∂μ +
        ∫ x, χ x ^ 2 * fderiv ℝ v x e ^ 2 ∂μ := by
    rw [← integral_add J2 J3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    ring
  rw [hL, hR] at hIBP
  have hneg : ∫ x, (-χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e -
        2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e) ∂μ =
      -(∫ x, χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e ∂μ) -
        ∫ x, 2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e ∂μ := by
    have hsub : ∫ x, (-χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e -
          2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e) ∂μ =
        ∫ x, -(χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e) ∂μ -
          ∫ x, 2 * χ x * v x * fderiv ℝ χ x e * fderiv ℝ v x e ∂μ := by
      have J1' : Integrable (fun x => -(χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x e e)) μ := J1.neg
      rw [← integral_sub J1' J2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [hsub, integral_neg]
  linarith

/-- **Weighted Caccioppoli inequality.** For `v` of class `C²`, `χ` of class `C¹` with compact
support, and `ρ > 0`:
`∫ χ² ‖Dv‖² ≤ 4 ∫ ‖Dχ‖² v² + ρ⁻² ∫ χ² v² + ρ² ∫ χ² (Δv)²`. -/
theorem integral_sq_mul_norm_fderiv_sq_le {v χ : E → ℝ} (hv : ContDiff ℝ 2 v)
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ x, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤
      4 * ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2 ∂μ +
        (∫ x, χ x ^ 2 * v x ^ 2 ∂μ) / ρ ^ 2 +
        ρ ^ 2 * ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ := by
  set b := stdOrthonormalBasis ℝ E
  have hv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have cχ : Continuous χ := hχ.continuous
  have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have cv : Continuous v := hv.continuous
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cv2 : Continuous (fderiv ℝ (fderiv ℝ v)) := hv1.continuous_fderiv one_ne_zero
  have cΔ : Continuous (Δ v) := continuous_laplacian hv
  have hz : ∀ x ∉ tsupport χ, χ x = 0 ∧ fderiv ℝ χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hint : ∀ f : E → ℝ, Continuous f → (∀ x ∉ tsupport χ, f x = 0) → Integrable f μ :=
    fun f hf h => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hχc h)
  have JL : ∀ i, Integrable (fun x => χ x ^ 2 * fderiv ℝ v x (b i) ^ 2) μ := fun i =>
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have JR : ∀ i, Integrable (fun x => -χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) -
      2 * χ x * v x * fderiv ℝ χ x (b i) * fderiv ℝ v x (b i)) μ := fun i =>
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have key : ∫ x, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 ∂μ =
      ∫ x, ∑ i, (-χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) -
        2 * χ x * v x * fderiv ℝ χ x (b i) * fderiv ℝ v x (b i)) ∂μ := by
    have h1 : ∀ x, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 = ∑ i, χ x ^ 2 * fderiv ℝ v x (b i) ^ 2 :=
      fun x => by rw [b.norm_dual, Finset.mul_sum]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => JL i, integral_finsetSum _ fun i _ => JR i]
    exact Finset.sum_congr rfl fun i _ => integral_sq_mul_sq_fderiv_apply_eq hv hχ hχc (b i)
  have hpt : ∀ x, ∑ i, (-χ x ^ 2 * v x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) -
        2 * χ x * v x * fderiv ℝ χ x (b i) * fderiv ℝ v x (b i)) ≤
      1 / 2 * (χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2) +
        2 * (‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2) +
        1 / (2 * ρ ^ 2) * (χ x ^ 2 * v x ^ 2) +
        1 / 2 * ρ ^ 2 * (χ x ^ 2 * Δ v x ^ 2) := by
    intro x
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← laplacian_eq_sum_fderiv_fderiv b]
    have hterm1 : -χ x ^ 2 * v x * Δ v x ≤
        1 / (2 * ρ ^ 2) * (χ x ^ 2 * v x ^ 2) + 1 / 2 * ρ ^ 2 * (χ x ^ 2 * Δ v x ^ 2) := by
      have hsq : 0 ≤ (ρ⁻¹ * v x + ρ * Δ v x) ^ 2 := sq_nonneg _
      have h1 : -v x * Δ v x ≤ 1 / (2 * ρ ^ 2) * v x ^ 2 + 1 / 2 * ρ ^ 2 * Δ v x ^ 2 := by
        have hρne : ρ ≠ 0 := hρ.ne'
        have h2 : (ρ⁻¹ * v x + ρ * Δ v x) ^ 2 =
            ρ⁻¹ ^ 2 * v x ^ 2 + 2 * v x * Δ v x + ρ ^ 2 * Δ v x ^ 2 := by
          field_simp
          ring
        have h3 : ρ⁻¹ ^ 2 = 2 * (1 / (2 * ρ ^ 2)) := by field_simp
        rw [h2, h3] at hsq
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg (χ x))
      linarith
    have hterm2 : -∑ i, 2 * χ x * v x * fderiv ℝ χ x (b i) * fderiv ℝ v x (b i) ≤
        1 / 2 * (χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2) + 2 * (‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2) := by
      rw [b.norm_dual, b.norm_dual, ← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum,
        Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (χ x * fderiv ℝ v x (b i) + 2 * v x * fderiv ℝ χ x (b i))]
    linarith
  have Jgrad : Integrable (fun x => χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have Jcut : Integrable (fun x => ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).2]
  have Jval : Integrable (fun x => χ x ^ 2 * v x ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have Jlap : Integrable (fun x => χ x ^ 2 * Δ v x ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have hmono := integral_mono (integrable_finsetSum _ fun i _ => JR i)
    ((((Jgrad.const_mul (1 / 2)).add (Jcut.const_mul 2)).add
      (Jval.const_mul (1 / (2 * ρ ^ 2)))).add (Jlap.const_mul (1 / 2 * ρ ^ 2))) hpt
  have hsplit : ∫ x, (1 / 2 * (χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2) +
        2 * (‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2) +
        1 / (2 * ρ ^ 2) * (χ x ^ 2 * v x ^ 2) +
        1 / 2 * ρ ^ 2 * (χ x ^ 2 * Δ v x ^ 2)) ∂μ =
      1 / 2 * ∫ x, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 ∂μ +
        2 * ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2 ∂μ +
        1 / (2 * ρ ^ 2) * ∫ x, χ x ^ 2 * v x ^ 2 ∂μ +
        1 / 2 * ρ ^ 2 * ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ := by
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    all_goals first
      | exact Jgrad.const_mul _ | exact Jcut.const_mul _ | exact Jval.const_mul _
      | exact Jlap.const_mul _ | exact (Jgrad.const_mul _).add (Jcut.const_mul _)
      | exact ((Jgrad.const_mul _).add (Jcut.const_mul _)).add (Jval.const_mul _)
  rw [← key] at hmono
  have hle := hmono.trans_eq hsplit
  have hdiv : 2 * (1 / (2 * ρ ^ 2) * ∫ x, χ x ^ 2 * v x ^ 2 ∂μ) =
      (∫ x, χ x ^ 2 * v x ^ 2 ∂μ) / ρ ^ 2 := by
    field_simp
  linarith

/-- **Caccioppoli inequality for `C²` functions.** There is a constant `C ≥ 0`, depending only on
`E`, such that for every `v` of class `C²`, `X₀ : E` and `ρ > 0`,
`∫_{B_ρ(X₀)} ‖Dv‖² ≤ C (ρ⁻² ∫_{B_{2ρ}(X₀)} v² + ρ² ∫_{B_{2ρ}(X₀)} (Δv)²)`. -/
theorem caccioppoli_smooth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v : E → ℝ} (X₀ : E) {ρ : ℝ}, 0 < ρ → ContDiff ℝ 2 v →
      ∫ x in ball X₀ ρ, ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤
        C * ((∫ x in ball X₀ (2 * ρ), v x ^ 2 ∂μ) / ρ ^ 2 +
          ρ ^ 2 * ∫ x in ball X₀ (2 * ρ), Δ v x ^ 2 ∂μ) := by
  obtain ⟨K, hK0, hK⟩ := exists_cutoff_norm_fderiv_le (E := E)
  refine ⟨4 * K ^ 2 + 1, by positivity, fun {v} X₀ {ρ} hρ hv => ?_⟩
  obtain ⟨χ, hχ, hχc, hχ01, hχ1, hχ0, hDχ⟩ := hK X₀ hρ
  have hW := integral_sq_mul_norm_fderiv_sq_le (μ := μ) hv (hχ.of_le (by simp)) hχc hρ
  have hv1 : ContDiff ℝ 1 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have cv : Continuous v := hv.continuous
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cχ : Continuous χ := hχ.continuous
  have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have cΔ : Continuous (Δ v) := continuous_laplacian hv
  have hion : ∀ f : E → ℝ, Continuous f → IntegrableOn f (ball X₀ (2 * ρ)) μ := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall X₀ (2 * ρ))).mono_set
      ball_subset_closedBall
  set I₁ := ∫ x in ball X₀ (2 * ρ), v x ^ 2 ∂μ
  set I₂ := ∫ x in ball X₀ (2 * ρ), Δ v x ^ 2 ∂μ
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  have hL : ∫ x in ball X₀ ρ, ‖fderiv ℝ v x‖ ^ 2 ∂μ ≤
      ∫ x, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 ∂μ := by
    have h1 : ∫ x in ball X₀ ρ, ‖fderiv ℝ v x‖ ^ 2 ∂μ =
        ∫ x in ball X₀ ρ, χ x ^ 2 * ‖fderiv ℝ v x‖ ^ 2 ∂μ :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by
        simp only [hχ1 x hx, one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral ((by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]))
      (ae_of_all _ fun _ => by positivity)
  have hR₁ : ∫ x, χ x ^ 2 * v x ^ 2 ∂μ ≤ I₁ := by
    have h1 : ∫ x in ball X₀ (2 * ρ), χ x ^ 2 * v x ^ 2 ∂μ = ∫ x, χ x ^ 2 * v x ^ 2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hχ0 x hx).1]
    rw [← h1]
    refine setIntegral_mono_on (hion _ (by fun_prop)) (hion _ (by fun_prop)) measurableSet_ball
      fun x _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 x).1 (hχ01 x).2)
  have hR₂ : ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ ≤ I₂ := by
    have h1 : ∫ x in ball X₀ (2 * ρ), χ x ^ 2 * Δ v x ^ 2 ∂μ = ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hχ0 x hx).1]
    rw [← h1]
    refine setIntegral_mono_on (hion _ (by fun_prop)) (hion _ (by fun_prop)) measurableSet_ball
      fun x _ => mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hχ01 x).1 (hχ01 x).2)
  have hR₃ : ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2 ∂μ ≤ K ^ 2 / ρ ^ 2 * I₁ := by
    have h1 : ∫ x in ball X₀ (2 * ρ), ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * v x ^ 2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hχ0 x hx).2]
    rw [← h1, ← integral_const_mul]
    refine setIntegral_mono_on (hion _ (by fun_prop)) (hion _ (by fun_prop)) measurableSet_ball
      fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDχ x) 2
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hdiv : (∫ x, χ x ^ 2 * v x ^ 2 ∂μ) / ρ ^ 2 ≤ I₁ / ρ ^ 2 :=
    div_le_div_of_nonneg_right hR₁ hρ2.le
  have hmul : ρ ^ 2 * ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ ≤ ρ ^ 2 * I₂ :=
    mul_le_mul_of_nonneg_left hR₂ hρ2.le
  have h1 : 4 * (K ^ 2 / ρ ^ 2 * I₁) + I₁ / ρ ^ 2 = (4 * K ^ 2 + 1) * (I₁ / ρ ^ 2) := by ring
  have h2 : ρ ^ 2 * I₂ ≤ (4 * K ^ 2 + 1) * (ρ ^ 2 * I₂) := by
    nlinarith [sq_nonneg K, mul_nonneg hρ2.le hI₂]
  linarith

/-- The `L²` norm of the mollifications of a continuous function with compact support converges
on every ball. -/
theorem tendsto_setIntegral_sq_mollify {w : E → ℝ} (hw : Continuous w) (hwc : HasCompactSupport w)
    (x : E) (r : ℝ) :
    Tendsto (fun δ => ∫ y in ball x r, mollify μ δ w y ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in ball x r, w y ^ 2 ∂μ)) := by
  have hli : LocallyIntegrable w μ := hw.locallyIntegrable
  have hfin : IsFiniteMeasure (μ.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hw.continuousOn
  have hpt : ∀ y, Tendsto (fun δ => mollify μ δ w y) (𝓝[>] 0) (𝓝 (w y)) := by
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_abs_mollify_sub_le_of_hasCompactSupport (μ := μ) hw hwc
      (half_pos hε)] with δ hδ
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hδ y) (half_lt_self hε)
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict (ball x r))
    (l := 𝓝[>] (0 : ℝ)) (F := fun δ y => mollify μ δ w y ^ 2) (f := fun y => w y ^ 2)
    (fun _ => (|B| + 1) ^ 2) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((contDiff_mollify (n := 0) hδ hli).continuous.pow 2).aestronglyMeasurable
  · filter_upwards [eventually_abs_mollify_sub_le_of_hasCompactSupport (μ := μ) hw hwc
      one_pos] with δ hδ
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |mollify μ δ w y| ≤ |B| + 1 := by
      have hwy : |w y| ≤ |B| := by
        simpa [Real.norm_eq_abs] using (hB y (ball_subset_closedBall hy)).trans (le_abs_self B)
      calc |mollify μ δ w y| = |(mollify μ δ w y - w y) + w y| := by ring_nf
        _ ≤ |mollify μ δ w y - w y| + |w y| := abs_add_le _ _
        _ ≤ 1 + |B| := add_le_add (hδ y) hwy
        _ = |B| + 1 := add_comm _ _
    calc mollify μ δ w y ^ 2 = |mollify μ δ w y| ^ 2 := (sq_abs _).symm
      _ ≤ (|B| + 1) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  · exact ae_of_all _ fun y => (hpt y).pow 2

/-- **Caccioppoli inequality for `C¹` weak solutions.** There is a constant `C ≥ 0`, depending only
on `E`, such that if `w` is `C¹` on an open set `O` containing `closedBall X₀ (2 ρ)`, `f` is
measurable and bounded almost everywhere on `O`, and `Δ w = f` weakly on `O`, then
`∫_{B_ρ(X₀)} ‖Dw‖² ≤ C (ρ⁻² ∫_{B_{2ρ}(X₀)} w² + ρ² ∫_{B_{2ρ}(X₀)} f²)`. -/
theorem caccioppoli_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {O : Set E} (_ : IsOpen O) {M : ℝ} (_ : 0 ≤ M)
      {w f : E → ℝ} (_ : ContDiffOn ℝ 1 w O) (_ : Measurable f)
      (_ : IsWeakLaplacianEqOn 1 w f O μ) (_ : ∀ᵐ x ∂μ, x ∈ O → |f x| ≤ M)
      {X₀ : E} {ρ : ℝ} (_ : 0 < ρ) (_ : closedBall X₀ (2 * ρ) ⊆ O),
      ∫ x in ball X₀ ρ, ‖fderiv ℝ w x‖ ^ 2 ∂μ ≤
        C * ((∫ x in ball X₀ (2 * ρ), w x ^ 2 ∂μ) / ρ ^ 2 +
          ρ ^ 2 * ∫ x in ball X₀ (2 * ρ), f x ^ 2 ∂μ) := by
  obtain ⟨C, hC0, hC⟩ := caccioppoli_smooth (μ := μ) (E := E)
  refine ⟨C, hC0, fun {O} hO {M} hM0 {w f} hw hf hweak hfM {X₀} {ρ} hρ hball => ?_⟩
  have hweak_neg : IsWeakLaplacianEqOn 1 w (fun X => -(-f X)) O μ := by
    simpa only [neg_neg] using hweak
  have hfM_neg : ∀ᵐ x ∂μ, x ∈ O → |-f x| ≤ M := by
    filter_upwards [hfM] with x hx hxo
    rw [abs_neg]
    exact hx hxo
  obtain ⟨η, hη, w', g', hw'1, hw'c, hg'm, hg'M, hweak', hw'eq, hg'eq⟩ :=
    exists_model hO (isCompact_closedBall X₀ (2 * ρ)) hball hM0 hw hf.neg hweak_neg hfM_neg
  have hli : LocallyIntegrable w' μ := hw'1.continuous.locallyIntegrable
  have hsub : ball X₀ ρ ⊆ closedBall X₀ (2 * ρ) := fun y hy =>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
  have hsub2 : ball X₀ (2 * ρ) ⊆ closedBall X₀ (2 * ρ) := ball_subset_closedBall
  -- convergence of the three integrals as `δ → 0⁺`
  have hL : Tendsto (fun δ => ∫ y in ball X₀ ρ, ‖fderiv ℝ (mollify μ δ w') y‖ ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in ball X₀ ρ, ‖fderiv ℝ w y‖ ^ 2 ∂μ)) := by
    have h1 := tendsto_setIntegral_sq_fderiv_mollify_sub (μ := μ) hw'1 hw'c
      (contDiff_const (c := (0 : ℝ))) X₀ ρ
    simp only [fderiv_const_apply, sub_zero] at h1
    have heq : ∫ y in ball X₀ ρ, ‖fderiv ℝ w' y‖ ^ 2 ∂μ =
        ∫ y in ball X₀ ρ, ‖fderiv ℝ w y‖ ^ 2 ∂μ := by
      refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
      have h : w' =ᶠ[𝓝 y] w := Filter.eventuallyEq_of_mem
        (isOpen_thickening.mem_nhds (self_subset_thickening hη _ (hsub hy)))
        fun z hz => hw'eq z (thickening_subset_cthickening η _ hz)
      simp only [h.fderiv_eq]
    rwa [heq] at h1
  have hR₁ : Tendsto (fun δ => ∫ y in ball X₀ (2 * ρ), mollify μ δ w' y ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in ball X₀ (2 * ρ), w y ^ 2 ∂μ)) := by
    have h1 := tendsto_setIntegral_sq_mollify (μ := μ) hw'1.continuous hw'c X₀ (2 * ρ)
    have heq : ∫ y in ball X₀ (2 * ρ), w' y ^ 2 ∂μ = ∫ y in ball X₀ (2 * ρ), w y ^ 2 ∂μ :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by
        rw [hw'eq y (self_subset_cthickening _ (hsub2 hy))]
    rwa [heq] at h1
  have hR₂ : Tendsto (fun δ => ∫ y in ball X₀ (2 * ρ), mollify μ δ g' y ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ y in ball X₀ (2 * ρ), f y ^ 2 ∂μ)) := by
    have h1 := tendsto_setIntegral_sq_mollify_div_add (μ := μ) (κ := 1) hg'm hg'M 0
      (S := ball X₀ (2 * ρ)) measure_ball_lt_top
    simp only [div_one, add_zero] at h1
    have heq : ∫ y in ball X₀ (2 * ρ), g' y ^ 2 ∂μ = ∫ y in ball X₀ (2 * ρ), f y ^ 2 ∂μ := by
      refine setIntegral_congr_ae measurableSet_ball ?_
      filter_upwards [hg'eq] with y hy hyb
      rw [hy (self_subset_thickening hη _ (hsub2 hyb)), Pi.neg_apply, neg_sq]
    rwa [heq] at h1
  have hR : Tendsto (fun δ => C * ((∫ y in ball X₀ (2 * ρ), mollify μ δ w' y ^ 2 ∂μ) / ρ ^ 2 +
        ρ ^ 2 * ∫ y in ball X₀ (2 * ρ), mollify μ δ g' y ^ 2 ∂μ)) (𝓝[>] 0)
      (𝓝 (C * ((∫ y in ball X₀ (2 * ρ), w y ^ 2 ∂μ) / ρ ^ 2 +
        ρ ^ 2 * ∫ y in ball X₀ (2 * ρ), f y ^ 2 ∂μ))) :=
    ((hR₁.div_const (ρ ^ 2)).add (hR₂.const_mul (ρ ^ 2))).const_mul C
  refine le_of_tendsto_of_tendsto hL hR ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hη)] with δ hδ hδη
  have h1 := hC X₀ hρ (contDiff_mollify hδ hli)
  have hΔ : ∫ y in ball X₀ (2 * ρ), Δ (mollify μ δ w') y ^ 2 ∂μ =
      ∫ y in ball X₀ (2 * ρ), mollify μ δ g' y ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hyU : closedBall y δ ⊆ thickening η (closedBall X₀ (2 * ρ)) := fun z hz =>
      mem_thickening_iff.2 ⟨y, hsub2 hy, lt_of_le_of_lt (mem_closedBall.1 hz) hδη⟩
    have hlap := hweak'.laplacian_mollify_eq hli hδ hyU
    rw [one_mul] at hlap
    rw [hlap, neg_sq]
  rwa [hΔ] at h1

end Caccioppoli

/-! ### Part 2: Hessian bound for quadratic approximants -/

section HessianApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `X ↦ ‖X - X₀‖²` is everywhere `2 • innerSL ℝ`. -/
theorem fderiv_fderiv_norm_sq_sub (X₀ y : E) :
    fderiv ℝ (fderiv ℝ fun X : E => ‖X - X₀‖ ^ 2) y = (2 : ℝ) • innerSL ℝ := by
  have h1 : fderiv ℝ (fun X : E => ‖X - X₀‖ ^ 2) = fun X => (2 : ℝ) • innerSL ℝ (X - X₀) := by
    funext X
    have hcomp : HasFDerivAt (fun Z : E => ‖Z - X₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (X - X₀)) X := by
      have hsq := (hasStrictFDerivAt_norm_sq (X - X₀)).hasFDerivAt
      have hsub : HasFDerivAt (fun Z : E => Z - X₀) (ContinuousLinearMap.id ℝ E) X :=
        (hasFDerivAt_id X).sub_const X₀
      refine (hsq.comp X hsub).congr_fderiv ?_
      ext v
      simp
    exact hcomp.fderiv
  rw [h1]
  have h2 : HasFDerivAt (fun X : E => (2 : ℝ) • innerSL ℝ (X - X₀))
      ((2 : ℝ) • (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) y := by
    have hsub : HasFDerivAt (fun X : E => X - X₀) (ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).sub_const X₀
    refine (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp y hsub).const_smul
      (2 : ℝ)).congr_fderiv ?_
    ext u v
    simp
  exact h2.fderiv

/-- Properties of the quadratic approximant `T X = Q X - g₀ ‖X - X₀‖² / (2 n κ)` (with
`n = finrank ℝ E ≥ 1`) when `Q` is a harmonic quadratic: `T` is `C³`, has constant second
differential `A` with trace `-g₀ / κ`, and expands around `X₀` as
`c + ℓ (X - X₀) + A (X - X₀) (X - X₀) / 2`. -/
theorem approxPoly_properties (hn : 1 ≤ finrank ℝ E) {κ : ℝ} (hκ : κ ≠ 0) {Q : E → ℝ}
    (hQ : IsHarmonicQuadratic Q) (g₀ : ℝ) (X₀ : E) :
    let T : E → ℝ := fun X => Q X - g₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)
    let A : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ T) X₀
    ContDiff ℝ 3 T ∧
      (∀ y, fderiv ℝ (fderiv ℝ T) y = A) ∧
      (∀ y, Δ T y = -g₀ / κ) ∧
      ∑ i, A (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) = -g₀ / κ ∧
      ∃ (c : ℝ) (ℓ : E →L[ℝ] ℝ),
        ∀ X, T X = c + ℓ (X - X₀) + A (X - X₀) (X - X₀) / 2 := by
  obtain ⟨hQh, c₀, ℓ₀, b, hb, hQeq⟩ := hQ
  set I : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ with hIdef
  set T : E → ℝ := fun X => Q X - g₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ) with hTdef
  set q : E → ℝ := fun X => g₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ) with hqdef
  have hQsm : ContDiff ℝ 3 Q := by
    rw [show Q = fun X => c₀ + ℓ₀ X + b X X / 2 from funext hQeq]
    exact (contDiff_const.add ℓ₀.contDiff).add ((b.contDiff.clm_apply contDiff_id).div_const 2)
  have hqsm : ContDiff ℝ 3 q :=
    (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))).div_const _
  have hTsm : ContDiff ℝ 3 T := hQsm.sub hqsm
  have hq_eq : q = fun X => (g₀ / (2 * finrank ℝ E * κ)) • ‖X - X₀‖ ^ 2 := by
    funext X
    simp only [hqdef, smul_eq_mul]
    ring
  have hqD2 : ∀ y, fderiv ℝ (fderiv ℝ q) y = (g₀ / (finrank ℝ E * κ)) • I := by
    intro y
    have hsm : ContDiff ℝ 2 (fun X : E => ‖X - X₀‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have h1 : fderiv ℝ q = fun X => (g₀ / (2 * finrank ℝ E * κ)) •
        fderiv ℝ (fun Z : E => ‖Z - X₀‖ ^ 2) X := by
      funext X
      rw [hq_eq]
      exact fderiv_fun_const_smul (hsm.differentiable (by norm_num) X) _
    rw [h1, fderiv_fun_const_smul ((hsm.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero y), fderiv_fderiv_norm_sq_sub, ← hIdef, smul_smul]
    congr 1
    field_simp
  have hTD2 : ∀ y, fderiv ℝ (fderiv ℝ T) y = b - (g₀ / (finrank ℝ E * κ)) • I := by
    intro y
    rw [hTdef, fderiv_fderiv_sub_of_contDiff hQsm hqsm y, fderiv_fderiv_quadratic hb hQeq y, hqD2 y]
  have hAeq : fderiv ℝ (fderiv ℝ T) X₀ = b - (g₀ / (finrank ℝ E * κ)) • I := hTD2 X₀
  set e := stdOrthonormalBasis ℝ E
  have htr : ∑ i, (b - (g₀ / (finrank ℝ E * κ)) • I) (e i) (e i) = -g₀ / κ := by
    have hb0 : ∑ i, b (e i) (e i) = 0 :=
      sum_eq_zero_of_harmonicOnNhd_quadratic hQh hb hQeq e
    have he1 : ∀ i, I (e i) (e i) = 1 := fun i => by
      rw [hIdef, innerSL_apply_apply, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
    have hn0 : (finrank ℝ E : ℝ) ≠ 0 := by
      have : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
      exact this.ne'
    simp only [sub_apply, smul_apply, smul_eq_mul, he1, mul_one, Finset.sum_sub_distrib, hb0,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_sub]
    field_simp
  refine ⟨hTsm, fun y => by rw [hTD2 y, hAeq], fun y => ?_, by rw [hAeq]; exact htr,
    Q X₀, ℓ₀ + b X₀, fun X => ?_⟩
  · rw [laplacian_eq_sum_fderiv_fderiv e, hTD2 y]
    exact htr
  · rw [hAeq]
    change Q X - g₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ) = _
    rw [hQeq X, hQeq X₀]
    have hX : X = X₀ + (X - X₀) := by abel
    have hb_exp : b X X = b X₀ X₀ + 2 * b X₀ (X - X₀) + b (X - X₀) (X - X₀) := by
      conv_lhs => rw [hX]
      simp only [map_add, add_apply, hb (X - X₀) X₀]
      ring
    have hℓ_exp : ℓ₀ X = ℓ₀ X₀ + ℓ₀ (X - X₀) := by
      conv_lhs => rw [hX]
      rw [map_add]
    have hinner : I (X - X₀) (X - X₀) = ‖X - X₀‖ ^ 2 := by
      rw [hIdef, innerSL_apply_apply, real_inner_self_eq_norm_sq]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, hinner]
    rw [hb_exp, hℓ_exp]
    ring

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Subtracting a `C²` function `T` with constant Laplacian `-g₀ / κ` from a weak solution of
`-κ Δ W = g` yields a weak solution of `Δ (W - T) = -(g - g₀) / κ`. -/
theorem IsWeakLaplacianEqOn.sub_contDiff_const_laplacian {O : Set E} {κ M : ℝ}
    (hκ : 0 < κ) {W g T : E → ℝ} (hW : ContinuousOn W O) (hg : Measurable g)
    (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (hM : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M)
    (hT : ContDiff ℝ 2 T) {g₀ : ℝ} (hΔT : ∀ X, Δ T X = -g₀ / κ) :
    IsWeakLaplacianEqOn 1 (fun X => W X - T X) (fun X => -(g X - g₀) / κ) O μ := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hWint : Integrable (fun X => W X * Δ φ X) μ :=
    integrable_mul_of_continuousOn hW hΔc hΔcs ((tsupport_laplacian_subset φ).trans hφO)
  have hTint : Integrable (fun X => T X * Δ φ X) μ :=
    (hT.continuous.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have hWweak := hweak φ hφ hφc hφO
  have hW1 : ∫ X, W X * Δ φ X ∂μ = ∫ X, (-g X / κ) * φ X ∂μ := by
    have h1 : κ * ∫ X, W X * Δ φ X ∂μ = ∫ X, -g X * φ X ∂μ := by
      rw [← integral_const_mul, ← hWweak]
      congr 1; funext X; ring
    have h2 : ∫ X, (-g X / κ) * φ X ∂μ = κ⁻¹ * ∫ X, -g X * φ X ∂μ := by
      rw [← integral_const_mul]
      congr 1; funext X; ring
    rw [h2, ← h1, inv_mul_cancel_left₀ hκ.ne']
  have hT1 : ∫ X, T X * Δ φ X ∂μ = ∫ X, (-g₀ / κ) * φ X ∂μ := by
    rw [integral_mul_laplacian_eq hT hφ2 hφc]
    congr 1; funext X; rw [hΔT X]
  have hgint : Integrable (fun X => (-g X / κ) * φ X) μ := by
    have hbd : Integrable (fun X => (M / κ) * |φ X|) μ :=
      (hφ.continuous.abs.integrable_of_hasCompactSupport hφc.abs).const_mul (M / κ)
    refine Integrable.mono' hbd
      (((hg.neg.div_const κ).mul hφ.continuous.measurable).aestronglyMeasurable) ?_
    filter_upwards [hM] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hκ]
    by_cases hφX : φ X = 0
    · simp [hφX]
    · have hXO : X ∈ O := hφO (subset_tsupport φ hφX)
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hX hXO) hκ.le) (abs_nonneg _)
  have hg₀int : Integrable (fun X => (-g₀ / κ) * φ X) μ :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  calc ∫ X, (W X - T X) * (1 * Δ φ X) ∂μ
      = ∫ X, (W X * Δ φ X - T X * Δ φ X) ∂μ := by congr 1; funext X; ring
    _ = (∫ X, W X * Δ φ X ∂μ) - ∫ X, T X * Δ φ X ∂μ := integral_sub hWint hTint
    _ = (∫ X, (-g X / κ) * φ X ∂μ) - ∫ X, (-g₀ / κ) * φ X ∂μ := by rw [hW1, hT1]
    _ = ∫ X, ((-g X / κ) * φ X - (-g₀ / κ) * φ X) ∂μ := (integral_sub hgint hg₀int).symm
    _ = ∫ X, -(g X - g₀) / κ * φ X ∂μ := by congr 1; funext X; ring

/-- Haar measure scaling between `ball X₀ (r / 4)` and `ball X₀ r`. -/
theorem measure_real_ball_div_four (X₀ : E) {r : ℝ} (hr : 0 < r) :
    μ.real (ball X₀ (r / 4)) = (1 / 4 : ℝ) ^ finrank ℝ E * μ.real (ball X₀ r) := by
  have h1 : μ (ball X₀ (r / 4)) = μ (closedBall X₀ (r / 4)) :=
    (measure_congr (closedBall_ae_eq_ball_of_addHaar X₀ (by positivity))).symm
  have h2 : μ (ball X₀ r) = μ (closedBall X₀ r) :=
    (measure_congr (closedBall_ae_eq_ball_of_addHaar X₀ hr)).symm
  have h3 := Measure.addHaar_closedBall_mul μ X₀ (r := 1 / 4) (by norm_num) (s := r) hr.le
  simp only [Measure.real, h1, h2]
  rw [show r / 4 = 1 / 4 * r by ring, h3, Measure.addHaar_closedBall_center μ X₀ r,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

omit [BorelSpace E] in
/-- Integrability and comparison between `‖H - A‖²` and `hsNormSq e (H - A)` on a ball. -/
theorem setIntegral_sq_norm_le_hsNormSq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} {X₀ : E} {ρ : ℝ}
    (hH : MemLp H 2 (μ.restrict (ball X₀ ρ))) (A : E →L[ℝ] E →L[ℝ] ℝ) :
    ∫ y in ball X₀ ρ, ‖H y - A‖ ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) ^ 2 * ∫ y in ball X₀ ρ, hsNormSq e (H y - A) ∂μ := by
  have hfin : IsFiniteMeasure (μ.restrict (ball X₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hAmem : MemLp (fun _ : E => A) 2 (μ.restrict (ball X₀ ρ)) := memLp_const A
  have hnorm_int : IntegrableOn (fun y => ‖H y - A‖ ^ 2) (ball X₀ ρ) μ :=
    integrable_sq_norm_sub hH hAmem
  have hhs_int : IntegrableOn (fun y => hsNormSq e (H y - A)) (ball X₀ ρ) μ := by
    refine Integrable.mono' (hnorm_int.const_mul ((Fintype.card ι : ℝ) ^ 2)) ?_ ?_
    · have hc : Continuous fun T : E →L[ℝ] E →L[ℝ] ℝ => hsNormSq e T := by
        unfold hsNormSq
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (((continuous_id.clm_apply continuous_const).clm_apply continuous_const).pow 2)
      exact hc.comp_aestronglyMeasurable (hH.sub hAmem).aestronglyMeasurable
    · refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hsNormSq_nonneg e _)]
      exact hsNormSq_le e (H y - A)
  rw [← integral_const_mul]
  exact integral_mono hnorm_int (hhs_int.const_mul _) fun y => opNorm_sq_le_hsNormSq e (H y - A)

/-- **One-scale `L²` Hessian estimate against a quadratic approximant.** There is `C₁ ≥ 0`,
depending only on `E`, such that if `W` is `C¹` on an open `O` with `-κ Δ W = g` weakly,
`closedBall X₀ r ⊆ O`, `Q` is a harmonic quadratic,
`T X = Q X - g X₀ ‖X - X₀‖² / (2 (finrank ℝ E) κ)` has Hessian `A = D²T(X₀)`, and
`|W - T| ≤ δ r²` on `ball X₀ r`, then
`⨍_{B_{r/4}(X₀)} ‖H - A‖² ≤ C₁ ((⨍_{B_r(X₀)} (g - g(X₀))²) / κ² + δ²)`. -/
theorem setAverage_sq_norm_hessian_sub_le (hn : 1 ≤ finrank ℝ E) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {O : Set E} (_ : IsOpen O) {κ M : ℝ} (_ : 0 < κ) (_ : 0 ≤ M)
      {W g : E → ℝ} (_ : ContDiffOn ℝ 1 W O) (_ : Measurable g)
      (_ : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (_ : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M)
      {H : E → E →L[ℝ] E →L[ℝ] ℝ}
      (_ : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
      {X₀ : E} {r δ : ℝ} (_ : 0 < r) (_ : 0 ≤ δ) (_ : closedBall X₀ r ⊆ O)
      {Q : E → ℝ} (_ : IsHarmonicQuadratic Q)
      (_ : ∀ X ∈ ball X₀ r, |W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)| ≤ δ * r ^ 2),
      ⨍ y in ball X₀ (r / 4),
          ‖H y - fderiv ℝ (fderiv ℝ fun X => Q X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ))
            X₀‖ ^ 2 ∂μ ≤
        C₁ * ((⨍ y in ball X₀ r, (g y - g X₀) ^ 2 ∂μ) / κ ^ 2 + δ ^ 2) := by
  obtain ⟨CH, hCH0, hCH⟩ :=
    hessian_limit_sub_quadratic_le (μ := μ) (ι := Fin (finrank ℝ E)) (E := E)
  obtain ⟨CC, hCC0, hCC⟩ := caccioppoli_le (μ := μ) (E := E)
  set n := finrank ℝ E
  set C₁ : ℝ := (n : ℝ) ^ 2 * 4 ^ n * CH * (1 + 64 * CC) with hC₁def
  refine ⟨C₁, by positivity, fun {O} hO {κ M} hκ hM0 {W g} hW hg hweak hM {H} hH {X₀} {r δ}
      hr hδ hball {Q} hQ happrox => ?_⟩
  set e := stdOrthonormalBasis ℝ E
  set T : E → ℝ := fun X => Q X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * n * κ) with hTdef
  set A : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ T) X₀ with hAdef
  obtain ⟨hT3, hTD2, hΔT, htrA, -⟩ := approxPoly_properties hn hκ.ne' hQ (g X₀) X₀
  -- Step 1: interior Hessian estimate at radius `r / 4`
  have hball2 : closedBall X₀ (2 * (r / 4)) ⊆ O :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hHess := hCH e hO hκ.ne' hM0 hW hg hweak hM hH (ρ := r / 4) (by positivity) hball2 hT3 hTD2
  have htr_simp : ∫ y in ball X₀ (2 * (r / 4)), (g y / κ + ∑ i, A (e i) (e i)) ^ 2 ∂μ =
      (∫ y in ball X₀ (r / 2), (g y - g X₀) ^ 2 ∂μ) / κ ^ 2 := by
    rw [show (2 * (r / 4) : ℝ) = r / 2 by ring, ← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
    rw [htrA]
    ring
  rw [htr_simp, show (2 * (r / 4) : ℝ) = r / 2 by ring] at hHess
  -- Step 2: Caccioppoli bound for `W - T` at radius `r / 2`
  have hWT_c1 : ContDiffOn ℝ 1 (fun X => W X - T X) O :=
    hW.sub (hT3.of_le (by norm_num)).contDiffOn
  have hf_meas : Measurable fun X => -(g X - g X₀) / κ :=
    ((hg.sub measurable_const).neg).div_const κ
  have hWT_weak : IsWeakLaplacianEqOn 1 (fun X => W X - T X) (fun X => -(g X - g X₀) / κ) O μ :=
    hweak.sub_contDiff_const_laplacian hκ hW.continuousOn hg hM (hT3.of_le (by norm_num)) hΔT
  have hf_bd : ∀ᵐ X ∂μ, X ∈ O → |-(g X - g X₀) / κ| ≤ (M + |g X₀|) / κ := by
    filter_upwards [hM] with X hX hXO
    rw [abs_div, abs_neg, abs_of_pos hκ]
    refine div_le_div_of_nonneg_right ?_ hκ.le
    exact (abs_sub _ _).trans (add_le_add (hX hXO) le_rfl)
  have hCacc := hCC hO (M := (M + |g X₀|) / κ) (by positivity) hWT_c1 hf_meas hWT_weak hf_bd
    (X₀ := X₀) (ρ := r / 2) (by positivity) (by rwa [show (2 * (r / 2) : ℝ) = r by ring])
  rw [show (2 * (r / 2) : ℝ) = r by ring] at hCacc
  have hgrad_eq : ∫ y in ball X₀ (r / 2), ‖fderiv ℝ (fun X => W X - T X) y‖ ^ 2 ∂μ =
      ∫ y in ball X₀ (r / 2), ‖fderiv ℝ W y - fderiv ℝ T y‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have hyO : y ∈ O := hball (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
    have hWd : DifferentiableAt ℝ W y :=
      (hW.contDiffAt (hO.mem_nhds hyO)).differentiableAt one_ne_zero
    have hTd : DifferentiableAt ℝ T y := hT3.differentiable (by norm_num) y
    rw [fderiv_fun_sub hWd hTd]
  rw [hgrad_eq] at hCacc
  have hg_sq_eq : ∫ y in ball X₀ r, (-(g y - g X₀) / κ) ^ 2 ∂μ =
      (∫ y in ball X₀ r, (g y - g X₀) ^ 2 ∂μ) / κ ^ 2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun y _ => ?_
    ring
  rw [hg_sq_eq] at hCacc
  -- Step 3: monotonicity of `∫ (g - g X₀)²` from `B_{r/2}` to `B_r`
  have hg_int : IntegrableOn (fun y => (g y - g X₀) ^ 2) (ball X₀ r) μ := by
    refine Measure.integrableOn_of_bounded (M := (M + |g X₀|) ^ 2) measure_ball_lt_top.ne
      (((hg.sub measurable_const).pow_const 2).aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hM] with y hy hyb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |g y - g X₀| ≤ M + |g X₀| :=
      (abs_sub _ _).trans (add_le_add (hy (hball (ball_subset_closedBall hyb))) le_rfl)
    calc (g y - g X₀) ^ 2 = |g y - g X₀| ^ 2 := (sq_abs _).symm
      _ ≤ (M + |g X₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hg_mono : ∫ y in ball X₀ (r / 2), (g y - g X₀) ^ 2 ∂μ ≤
      ∫ y in ball X₀ r, (g y - g X₀) ^ 2 ∂μ :=
    setIntegral_mono_set hg_int (ae_of_all _ fun _ => sq_nonneg _)
      (Eventually.of_forall (ball_subset_ball (by linarith)))
  -- Step 4: bound `∫_{B_r} (W - T)² ≤ δ² r⁴ |B_r|`
  have hWT_int : IntegrableOn (fun y => (W y - T y) ^ 2) (ball X₀ r) μ :=
    (((hWT_c1.continuousOn.mono hball).pow 2).integrableOn_compact (isCompact_closedBall X₀ r)
      |>.mono_set ball_subset_closedBall)
  have hWT_bound : ∫ y in ball X₀ r, (W y - T y) ^ 2 ∂μ ≤
      δ ^ 2 * r ^ 4 * μ.real (ball X₀ r) := by
    calc ∫ y in ball X₀ r, (W y - T y) ^ 2 ∂μ
        ≤ ∫ _y in ball X₀ r, δ ^ 2 * r ^ 4 ∂μ := by
          refine setIntegral_mono_on hWT_int (integrableOn_const measure_ball_lt_top.ne)
            measurableSet_ball fun y hy => ?_
          have h1 : |W y - T y| ≤ δ * r ^ 2 := by
            have := happrox y hy
            rwa [show W y - T y = W y - Q y + g X₀ * ‖y - X₀‖ ^ 2 / (2 * n * κ) by
              simp only [hTdef]; ring]
          calc (W y - T y) ^ 2 = |W y - T y| ^ 2 := (sq_abs _).symm
            _ ≤ (δ * r ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = δ ^ 2 * r ^ 4 := by ring
      _ = δ ^ 2 * r ^ 4 * μ.real (ball X₀ r) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  -- Step 5: combine into an integral bound on `hsNormSq e (H y - A)`
  set Ig := ∫ y in ball X₀ r, (g y - g X₀) ^ 2 ∂μ
  have hIg0 : 0 ≤ Ig := setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
  set V := μ.real (ball X₀ r)
  have hV0 : 0 < V := ENNReal.toReal_pos (measure_ball_pos μ X₀ hr).ne' measure_ball_lt_top.ne
  have hCacc_div : (∫ y in ball X₀ (r / 2), ‖fderiv ℝ W y - fderiv ℝ T y‖ ^ 2 ∂μ) / (r / 4) ^ 2 ≤
      64 * CC * δ ^ 2 * V + 4 * CC * (Ig / κ ^ 2) := by
    have hstep := div_le_div_of_nonneg_right hCacc (by positivity : (0 : ℝ) ≤ (r / 4) ^ 2)
    have hstep2 : CC * ((∫ y in ball X₀ r, (W y - T y) ^ 2 ∂μ) / (r / 2) ^ 2 +
          (r / 2) ^ 2 * (Ig / κ ^ 2)) / (r / 4) ^ 2 ≤
        CC * (δ ^ 2 * r ^ 4 * V / (r / 2) ^ 2 + (r / 2) ^ 2 * (Ig / κ ^ 2)) / (r / 4) ^ 2 := by
      gcongr
    have halg : CC * (δ ^ 2 * r ^ 4 * V / (r / 2) ^ 2 + (r / 2) ^ 2 * (Ig / κ ^ 2)) /
          (r / 4) ^ 2 = 64 * CC * δ ^ 2 * V + 4 * CC * (Ig / κ ^ 2) := by
      have hr0 : r ≠ 0 := hr.ne'
      field_simp
      ring
    linarith
  have hHS_int : ∫ y in ball X₀ (r / 4), hsNormSq e (H y - A) ∂μ ≤
      CH * ((1 + 64 * CC) * (Ig / κ ^ 2) + (1 + 64 * CC) * (δ ^ 2 * V)) := by
    have h1 : (∫ y in ball X₀ (r / 2), (g y - g X₀) ^ 2 ∂μ) / κ ^ 2 ≤ Ig / κ ^ 2 :=
      div_le_div_of_nonneg_right hg_mono (sq_nonneg κ)
    have h2 : (∫ y in ball X₀ (r / 2), (g y - g X₀) ^ 2 ∂μ) / κ ^ 2 +
        (∫ y in ball X₀ (r / 2), ‖fderiv ℝ W y - fderiv ℝ T y‖ ^ 2 ∂μ) / (r / 4) ^ 2 ≤
        (1 + 64 * CC) * (Ig / κ ^ 2) + (1 + 64 * CC) * (δ ^ 2 * V) := by
      have hIgκ : 0 ≤ Ig / κ ^ 2 := div_nonneg hIg0 (sq_nonneg κ)
      have hδV : 0 ≤ δ ^ 2 * V := by positivity
      nlinarith
    exact hHess.trans (mul_le_mul_of_nonneg_left h2 hCH0)
  -- Step 6: compare `‖H y - A‖²` with `hsNormSq e (H y - A)` and divide by `|B_{r/4}|`
  have hball4 : closedBall X₀ (r / 4) ⊆ O :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hHmem : MemLp H 2 (μ.restrict (ball X₀ (r / 4))) :=
    ((hH _ hball4 (isCompact_closedBall _ _)).mono ball_subset_closedBall).memLp
  have hnorm_le_hs : ∫ y in ball X₀ (r / 4), ‖H y - A‖ ^ 2 ∂μ ≤
      (n : ℝ) ^ 2 * ∫ y in ball X₀ (r / 4), hsNormSq e (H y - A) ∂μ := by
    simpa [Fintype.card_fin] using setIntegral_sq_norm_le_hsNormSq e hHmem A
  have hvol4 : μ.real (ball X₀ (r / 4)) = (1 / 4 : ℝ) ^ n * V :=
    measure_real_ball_div_four X₀ hr
  have hvol4_pos : 0 < μ.real (ball X₀ (r / 4)) := by
    rw [hvol4]; positivity
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hinv : (μ.real (ball X₀ (r / 4)))⁻¹ = 4 ^ n * V⁻¹ := by
    rw [hvol4, mul_inv, one_div, inv_pow, inv_inv]
  calc (μ.real (ball X₀ (r / 4)))⁻¹ * ∫ y in ball X₀ (r / 4), ‖H y - A‖ ^ 2 ∂μ
      ≤ (μ.real (ball X₀ (r / 4)))⁻¹ *
          ((n : ℝ) ^ 2 * (CH * ((1 + 64 * CC) * (Ig / κ ^ 2) + (1 + 64 * CC) * (δ ^ 2 * V)))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hvol4_pos.le)
        exact hnorm_le_hs.trans (mul_le_mul_of_nonneg_left hHS_int (by positivity))
    _ = C₁ * (V⁻¹ * Ig / κ ^ 2 + δ ^ 2) := by
        rw [hinv, hC₁def]
        have hVne : V ≠ 0 := hV0.ne'
        field_simp

/-- At a Lebesgue point `X₀ ∈ O` of a bounded measurable function `g`, the `L²` oscillation
`⨍_{B_r(X₀)} (g - g(X₀))²` also tends to `0` as `r → 0⁺`. -/
theorem tendsto_average_sq_sub_of_lebesgue {O : Set E} (hO : IsOpen O) {M : ℝ}
    {g : E → ℝ} (hg : Measurable g) (hM : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M) {X₀ : E}
    (hX₀ : X₀ ∈ O)
    (hleb : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀| ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r => ⨍ X in ball X₀ r, (g X - g X₀) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  refine squeeze_zero' ?_ ?_ (by simpa using hleb.const_mul (M + |g X₀|))
  · refine Eventually.of_forall fun r => ?_
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hsub : ball X₀ r ⊆ O := (ball_subset_ball hr.2.le).trans hr₀O
    have hint1 : IntegrableOn (fun X => |g X - g X₀|) (ball X₀ r) μ := by
      refine Measure.integrableOn_of_bounded (M := M + |g X₀|) measure_ball_lt_top.ne
        (continuous_abs.measurable.comp (hg.sub measurable_const)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_ball).2 ?_
      filter_upwards [hM] with X hX hXb
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hX (hsub hXb)) le_rfl)
    have hint2 : IntegrableOn (fun X => (g X - g X₀) ^ 2) (ball X₀ r) μ := by
      refine Measure.integrableOn_of_bounded (M := (M + |g X₀|) ^ 2) measure_ball_lt_top.ne
        ((hg.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_ball).2 ?_
      filter_upwards [hM] with X hX hXb
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : |g X - g X₀| ≤ M + |g X₀| :=
        (abs_sub _ _).trans (add_le_add (hX (hsub hXb)) le_rfl)
      calc (g X - g X₀) ^ 2 = |g X - g X₀| ^ 2 := (sq_abs _).symm
        _ ≤ (M + |g X₀|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, mul_comm (M + |g X₀|), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
    rw [← integral_const_mul]
    refine integral_mono_ae hint2 (hint1.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hM] with X hX hXb
    have h1 : |g X - g X₀| ≤ M + |g X₀| :=
      (abs_sub _ _).trans (add_le_add (hX (hsub hXb)) le_rfl)
    calc (g X - g X₀) ^ 2 = |g X - g X₀| * |g X - g X₀| := by rw [← sq, sq_abs]
      _ ≤ (M + |g X₀|) * |g X - g X₀| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- Triangle inequality in `L²` average on a ball: for any `A, B` and `H ∈ L²(ball X₀ ρ)`,
`‖A - B‖² ≤ 2 ⨍_{B_ρ(X₀)} ‖H - A‖² + 2 ⨍_{B_ρ(X₀)} ‖H - B‖²`. -/
theorem sq_norm_sub_le_two_setAverage {V : Type*} [NormedAddCommGroup V]
    {H : E → V} {X₀ : E} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : MemLp H 2 (μ.restrict (ball X₀ ρ))) (A B : V) :
    ‖A - B‖ ^ 2 ≤ 2 * (⨍ y in ball X₀ ρ, ‖H y - A‖ ^ 2 ∂μ) +
      2 * (⨍ y in ball X₀ ρ, ‖H y - B‖ ^ 2 ∂μ) := by
  have hfin : IsFiniteMeasure (μ.restrict (ball X₀ ρ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have iA : IntegrableOn (fun y => ‖H y - A‖ ^ 2) (ball X₀ ρ) μ :=
    integrable_sq_norm_sub hH (memLp_const A)
  have iB : IntegrableOn (fun y => ‖H y - B‖ ^ 2) (ball X₀ ρ) μ :=
    integrable_sq_norm_sub hH (memLp_const B)
  have hvol : 0 < μ.real (ball X₀ ρ) :=
    ENNReal.toReal_pos (measure_ball_pos μ X₀ hρ).ne' measure_ball_lt_top.ne
  have hint : ‖A - B‖ ^ 2 * μ.real (ball X₀ ρ) ≤
      2 * (∫ y in ball X₀ ρ, ‖H y - A‖ ^ 2 ∂μ) + 2 * (∫ y in ball X₀ ρ, ‖H y - B‖ ^ 2 ∂μ) := by
    calc ‖A - B‖ ^ 2 * μ.real (ball X₀ ρ)
        = ∫ _y in ball X₀ ρ, ‖A - B‖ ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in ball X₀ ρ, (2 * ‖H y - A‖ ^ 2 + 2 * ‖H y - B‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
            ((iA.const_mul 2).add (iB.const_mul 2)) measurableSet_ball fun y _ => ?_
          have h1 : ‖A - B‖ ≤ ‖H y - A‖ + ‖H y - B‖ := by
            calc ‖A - B‖ = ‖(H y - B) - (H y - A)‖ := by congr 1; abel
              _ ≤ ‖H y - B‖ + ‖H y - A‖ := norm_sub_le _ _
              _ = _ := add_comm _ _
          nlinarith [sq_nonneg (‖H y - A‖ - ‖H y - B‖), norm_nonneg (A - B)]
      _ = 2 * (∫ y in ball X₀ ρ, ‖H y - A‖ ^ 2 ∂μ) +
          2 * (∫ y in ball X₀ ρ, ‖H y - B‖ ^ 2 ∂μ) := by
          rw [integral_add (iA.const_mul 2) (iB.const_mul 2), integral_const_mul,
            integral_const_mul]
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hvol.le)
  have heq : (μ.real (ball X₀ ρ))⁻¹ * (‖A - B‖ ^ 2 * μ.real (ball X₀ ρ)) = ‖A - B‖ ^ 2 := by
    field_simp [hvol.ne']
  linarith

/-- **Hessian bound for quadratic approximants at Lebesgue points.** There is a constant `C ≥ 0`,
depending only on `E`, such that at any `X₀ ∈ O` that is a Lebesgue point of `g` and an `L²`
Lebesgue point of the weak Hessian `H`, for every `δ > 0`, eventually as `r → 0⁺`, any harmonic
quadratic `Q` satisfying `|W X - Q X + g X₀ ‖X - X₀‖² / (2 n κ)| ≤ δ r²` on `B_r(X₀)` produces an
approximant `T X = Q X - g X₀ ‖X - X₀‖² / (2 n κ)` whose Hessian `A = D²T(X₀)` satisfies
`‖A - H X₀‖ ≤ C δ`. -/
theorem eventually_norm_hessian_sub_le (hn : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {O : Set E} (_ : IsOpen O) {κ M : ℝ} (_ : 0 < κ) (_ : 0 ≤ M)
      {W g : E → ℝ} (_ : ContDiffOn ℝ 1 W O) (_ : Measurable g)
      (_ : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (_ : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M)
      {H : E → E →L[ℝ] E →L[ℝ] ℝ}
      (_ : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
      {X₀ : E} (_ : X₀ ∈ O)
      (_ : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀| ∂μ) (𝓝[>] 0) (𝓝 0))
      (_ : Tendsto (fun r => ⨍ X in ball X₀ r, ‖H X - H X₀‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
      {δ : ℝ} (_ : 0 < δ),
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Q : E → ℝ, IsHarmonicQuadratic Q →
        (∀ X ∈ ball X₀ r,
          |W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)| ≤ δ * r ^ 2) →
        ‖fderiv ℝ (fderiv ℝ fun X =>
          Q X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)) X₀ - H X₀‖ ≤ C * δ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := setAverage_sq_norm_hessian_sub_le (μ := μ) (E := E) hn
  refine ⟨Real.sqrt (2 * C₁ + 1), Real.sqrt_nonneg _,
    fun {O} hO {κ M} hκ hM0 {W g} hW hg hweak hM {H} hH {X₀} hX₀ hgleb hHleb {δ} hδ => ?_⟩
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  have hgsq : Tendsto (fun r => 2 * C₁ * ((⨍ y in ball X₀ r, (g y - g X₀) ^ 2 ∂μ) / κ ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_average_sq_sub_of_lebesgue hO hg hM hX₀ hgleb
    simpa using (h.div_const (κ ^ 2)).const_mul (2 * C₁)
  have hHdiv : Tendsto (fun r => 2 * (⨍ y in ball X₀ (r / 4), ‖H y - H X₀‖ ^ 2 ∂μ))
      (𝓝[>] 0) (𝓝 0) := by
    have h4 : Tendsto (fun r : ℝ => r / 4) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (continuous_id.div_const (4 : ℝ)).continuousAt (x := (0 : ℝ)).tendsto.mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact div_pos (mem_Ioi.1 hr) (by norm_num)
    simpa using (hHleb.comp h4).const_mul 2
  have hev1 := hgsq.eventually (gt_mem_nhds (show 0 < δ ^ 2 / 2 by positivity))
  have hev2 := hHdiv.eventually (gt_mem_nhds (show 0 < δ ^ 2 / 2 by positivity))
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀), hev1, hev2] with r hr h1 h2 Q hQ happrox
  have hball : closedBall X₀ r ⊆ O := fun y hy => hr₀O (by
    rw [mem_ball]; rw [mem_closedBall] at hy; linarith [hr.2])
  have hball4 : closedBall X₀ (r / 4) ⊆ O :=
    (closedBall_subset_closedBall (by linarith [hr.1])).trans hball
  have hHmem : MemLp H 2 (μ.restrict (ball X₀ (r / 4))) :=
    ((hH _ hball4 (isCompact_closedBall _ _)).mono ball_subset_closedBall).memLp
  set A := fderiv ℝ (fderiv ℝ fun X => Q X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)) X₀
  have htri := sq_norm_sub_le_two_setAverage (ρ := r / 4) (by linarith [hr.1]) hHmem A (H X₀)
  have hmain := hC₁ hO hκ hM0 hW hg hweak hM hH hr.1 hδ.le hball hQ happrox
  have hsq : ‖A - H X₀‖ ^ 2 ≤ (Real.sqrt (2 * C₁ + 1) * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith
  have hnn : 0 ≤ Real.sqrt (2 * C₁ + 1) * δ := by positivity
  nlinarith [norm_nonneg (A - H X₀)]

/-- **Limsup form of the Hessian bound.** For any family `Q r` of harmonic quadratics approximating
`W + g(X₀) ‖X - X₀‖² / (2 n κ)` to accuracy `δ r²` on `B_r(X₀)` for small `r`, the Hessians `A_r`
of `T_r = Q_r - g(X₀) ‖X - X₀‖² / (2 n κ)` satisfy `limsup_{r → 0⁺} ‖A_r - H X₀‖ ≤ C δ`. -/
theorem limsup_norm_hessian_sub_le (hn : 1 ≤ finrank ℝ E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {O : Set E} (_ : IsOpen O) {κ M : ℝ} (_ : 0 < κ) (_ : 0 ≤ M)
      {W g : E → ℝ} (_ : ContDiffOn ℝ 1 W O) (_ : Measurable g)
      (_ : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (_ : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M)
      {H : E → E →L[ℝ] E →L[ℝ] ℝ}
      (_ : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
      {X₀ : E} (_ : X₀ ∈ O)
      (_ : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀| ∂μ) (𝓝[>] 0) (𝓝 0))
      (_ : Tendsto (fun r => ⨍ X in ball X₀ r, ‖H X - H X₀‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0))
      {δ : ℝ} (_ : 0 < δ) (Q : ℝ → E → ℝ)
      (_ : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsHarmonicQuadratic (Q r) ∧
        ∀ X ∈ ball X₀ r,
          |W X - Q r X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)| ≤ δ * r ^ 2),
      Filter.limsup (fun r : ℝ =>
        ‖fderiv ℝ (fderiv ℝ fun X =>
          Q r X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * finrank ℝ E * κ)) X₀ - H X₀‖)
        (𝓝[>] (0 : ℝ)) ≤ C * δ := by
  obtain ⟨C, hC0, hC⟩ := eventually_norm_hessian_sub_le (μ := μ) (E := E) hn
  refine ⟨C, hC0, fun {O} hO {κ M} hκ hM0 {W g} hW hg hweak hM {H} hH {X₀} hX₀ hgleb hHleb
      {δ} hδ Q hQ => ?_⟩
  refine Filter.limsup_le_of_le ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le (𝓝[>] (0 : ℝ)) fun r => norm_nonneg _
  · filter_upwards [hC hO hκ hM0 hW hg hweak hM hH hX₀ hgleb hHleb hδ, hQ] with r hr ⟨hQr, hQr_b⟩
    exact hr (Q r) hQr hQr_b

end HessianApprox

/-! ### Part 3: Almost-everywhere second-order expansion -/

section AffineTelescoping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Telescoping affine approximations.** If `R : E → ℝ` is differentiable at `X₀` with derivative
`ℓ₀`, and on every ball `B_r(X₀)` (`0 < r < r₀`) there is an affine function `c + ℓ (· - X₀)`
within `ε₁ r²` of `R`, then `|R(X) - (R(X₀) + ℓ₀(X - X₀))| ≤ 28 ε₁ ‖X - X₀‖²` on `B_{r₀/2}(X₀)`. -/
theorem abs_sub_affine_le_of_forall_approx {R : E → ℝ} {X₀ : E} {ℓ₀ : E →L[ℝ] ℝ}
    (hR : HasFDerivAt R ℓ₀ X₀) {r₀ ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (happrox : ∀ r ∈ Ioo 0 r₀, ∃ (c : ℝ) (ℓ : E →L[ℝ] ℝ),
      ∀ X ∈ ball X₀ r, |R X - (c + ℓ (X - X₀))| ≤ ε₁ * r ^ 2)
    {X : E} (hX : X ∈ ball X₀ (r₀ / 2)) :
    |R X - (R X₀ + ℓ₀ (X - X₀))| ≤ 28 * ε₁ * ‖X - X₀‖ ^ 2 := by
  by_cases hXeq : X = X₀
  · subst hXeq
    simp
  have hnorm : 0 < ‖X - X₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hXeq)
  have hXlt : ‖X - X₀‖ < r₀ / 2 := by rwa [mem_ball, dist_eq_norm] at hX
  -- choose `c s` and `ℓ s` for all `s : ℝ`
  have happrox' : ∀ s : ℝ, ∃ (c : ℝ) (ℓ : E →L[ℝ] ℝ),
      s ∈ Ioo 0 r₀ → ∀ Y ∈ ball X₀ s, |R Y - (c + ℓ (Y - X₀))| ≤ ε₁ * s ^ 2 := by
    intro s
    by_cases hs : s ∈ Ioo 0 r₀
    · obtain ⟨c, ℓ, h⟩ := happrox s hs
      exact ⟨c, ℓ, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hs h).elim⟩
  choose c ℓ hcℓ using happrox'
  -- bound on `|R X₀ - c s|`
  have hc_bd : ∀ s ∈ Ioo 0 r₀, |R X₀ - c s| ≤ ε₁ * s ^ 2 := fun s hs => by
    have h := hcℓ s hs X₀ (mem_ball_self hs.1)
    simpa only [sub_self, map_zero, add_zero] using h
  -- one-step bound on `‖ℓ s - ℓ (s / 2)‖`
  have hstep : ∀ s ∈ Ioo 0 r₀, ‖ℓ s - ℓ (s / 2)‖ ≤ 5 * ε₁ * s := by
    intro s hs
    have hspos : 0 < s := hs.1
    have hs2 : s / 2 ∈ Ioo 0 r₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    by_cases hu : u = 0
    · subst hu; simp
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    set t : ℝ := s / (4 * ‖u‖) with htdef
    have ht : 0 < t := by positivity
    set v : E := t • u with hvdef
    have hv_norm : ‖v‖ = s / 4 := by
      rw [hvdef, norm_smul, Real.norm_eq_abs, abs_of_pos ht, htdef]
      field_simp
    have hp2 : X₀ + v ∈ ball X₀ (s / 2) := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv_norm]; linarith [hs.1]
    have hm2 : X₀ - v ∈ ball X₀ (s / 2) := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hv_norm]; linarith [hs.1]
    have hp1 : X₀ + v ∈ ball X₀ s := ball_subset_ball (by linarith [hs.1]) hp2
    have hm1 : X₀ - v ∈ ball X₀ s := ball_subset_ball (by linarith [hs.1]) hm2
    have h1 := hcℓ s hs (X₀ + v) hp1
    have h2 := hcℓ (s / 2) hs2 (X₀ + v) hp2
    have h3 := hcℓ s hs (X₀ - v) hm1
    have h4 := hcℓ (s / 2) hs2 (X₀ - v) hm2
    rw [add_sub_cancel_left] at h1 h2
    rw [sub_sub_cancel_left, map_neg] at h3 h4
    have hplus : |(c s - c (s / 2)) + (ℓ s - ℓ (s / 2)) v| ≤ 5 / 4 * ε₁ * s ^ 2 := by
      have heq : (c s - c (s / 2)) + (ℓ s - ℓ (s / 2)) v =
          (R (X₀ + v) - (c (s / 2) + ℓ (s / 2) v)) - (R (X₀ + v) - (c s + ℓ s v)) := by
        simp only [sub_apply]; ring
      rw [heq]
      calc _ ≤ |R (X₀ + v) - (c (s / 2) + ℓ (s / 2) v)| + |R (X₀ + v) - (c s + ℓ s v)| :=
            abs_sub _ _
        _ ≤ ε₁ * (s / 2) ^ 2 + ε₁ * s ^ 2 := add_le_add h2 h1
        _ = 5 / 4 * ε₁ * s ^ 2 := by ring
    have hminus : |(c s - c (s / 2)) - (ℓ s - ℓ (s / 2)) v| ≤ 5 / 4 * ε₁ * s ^ 2 := by
      have heq : (c s - c (s / 2)) - (ℓ s - ℓ (s / 2)) v =
          (R (X₀ - v) - (c (s / 2) + -ℓ (s / 2) v)) - (R (X₀ - v) - (c s + -ℓ s v)) := by
        simp only [sub_apply]; ring
      rw [heq]
      calc _ ≤ |R (X₀ - v) - (c (s / 2) + -ℓ (s / 2) v)| + |R (X₀ - v) - (c s + -ℓ s v)| :=
            abs_sub _ _
        _ ≤ ε₁ * (s / 2) ^ 2 + ε₁ * s ^ 2 := add_le_add h4 h3
        _ = 5 / 4 * ε₁ * s ^ 2 := by ring
    have hv_bd : |(ℓ s - ℓ (s / 2)) v| ≤ 5 / 4 * ε₁ * s ^ 2 := by
      have heq : 2 * (ℓ s - ℓ (s / 2)) v =
          ((c s - c (s / 2)) + (ℓ s - ℓ (s / 2)) v) -
          ((c s - c (s / 2)) - (ℓ s - ℓ (s / 2)) v) := by ring
      have h2v : 2 * |(ℓ s - ℓ (s / 2)) v| ≤ 5 / 2 * ε₁ * s ^ 2 := by
        calc 2 * |(ℓ s - ℓ (s / 2)) v| = |2 * (ℓ s - ℓ (s / 2)) v| := by
              rw [abs_mul, abs_two]
          _ ≤ |(c s - c (s / 2)) + (ℓ s - ℓ (s / 2)) v| +
              |(c s - c (s / 2)) - (ℓ s - ℓ (s / 2)) v| := by rw [heq]; exact abs_sub _ _
          _ ≤ 5 / 4 * ε₁ * s ^ 2 + 5 / 4 * ε₁ * s ^ 2 := add_le_add hplus hminus
          _ = 5 / 2 * ε₁ * s ^ 2 := by ring
      linarith
    rw [Real.norm_eq_abs]
    rw [hvdef, map_smul, smul_eq_mul, abs_mul, abs_of_pos ht, htdef] at hv_bd
    have hmul := mul_le_mul_of_nonneg_right hv_bd (show 0 ≤ 4 * ‖u‖ / s by positivity)
    have hL : s / (4 * ‖u‖) * |(ℓ s - ℓ (s / 2)) u| * (4 * ‖u‖ / s) = |(ℓ s - ℓ (s / 2)) u| := by
      have hs0 : s ≠ 0 := hs.1.ne'
      have hu0 : ‖u‖ ≠ 0 := hun.ne'
      field_simp
    have hR' : 5 / 4 * ε₁ * s ^ 2 * (4 * ‖u‖ / s) = 5 * ε₁ * s * ‖u‖ := by
      have hs0 : s ≠ 0 := hs.1.ne'
      field_simp
    linarith
  -- fix scale `r = 2 * ‖X - X₀‖`
  set r : ℝ := 2 * ‖X - X₀‖ with hrdef
  have hr_mem : r ∈ Ioo 0 r₀ := ⟨by positivity, by linarith⟩
  have hr_pow : ∀ n : ℕ, r / 2 ^ n ∈ Ioo 0 r₀ := fun n => by
    refine ⟨by positivity, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have : r / 2 ^ n ≤ r := div_le_self hr_mem.1.le h1
    linarith [hr_mem.2]
  -- geometric telescoping along `r / 2^n`
  have hteles : ∀ n : ℕ, ‖ℓ r - ℓ (r / 2 ^ n)‖ ≤ 10 * ε₁ * r * (1 - 1 / 2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hdiv : r / 2 ^ (n + 1) = (r / 2 ^ n) / 2 := by rw [pow_succ]; ring
      have h1 := hstep (r / 2 ^ n) (hr_pow n)
      calc ‖ℓ r - ℓ (r / 2 ^ (n + 1))‖
          = ‖(ℓ r - ℓ (r / 2 ^ n)) + (ℓ (r / 2 ^ n) - ℓ ((r / 2 ^ n) / 2))‖ := by
            rw [hdiv]; congr 1; abel
        _ ≤ ‖ℓ r - ℓ (r / 2 ^ n)‖ + ‖ℓ (r / 2 ^ n) - ℓ ((r / 2 ^ n) / 2)‖ := norm_add_le _ _
        _ ≤ 10 * ε₁ * r * (1 - 1 / 2 ^ n) + 5 * ε₁ * (r / 2 ^ n) := add_le_add ih h1
        _ = 10 * ε₁ * r * (1 - 1 / 2 ^ (n + 1)) := by rw [pow_succ]; ring
  have hteles' : ∀ n : ℕ, ‖ℓ r - ℓ (r / 2 ^ n)‖ ≤ 10 * ε₁ * r := fun n => by
    have h1 : 1 - 1 / (2 : ℝ) ^ n ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
      linarith
    exact (hteles n).trans (mul_le_of_le_one_right (by positivity) h1)
  -- identify the limit of `ℓ (r / 2^n) u` with `ℓ₀ u` for unit vectors `u`
  have hlim_unit : ∀ u : E, ‖u‖ = 1 →
      Tendsto (fun n : ℕ => ℓ (r / 2 ^ n) u) atTop (𝓝 (ℓ₀ u)) := by
    intro u hu
    set t : ℕ → ℝ := fun n => r / 2 ^ (n + 1) with htdef
    have ht_pos : ∀ n, 0 < t n := fun n => by positivity
    have ht_zero : Tendsto t atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (r / 2) * (1 / 2 : ℝ) ^ n) atTop (𝓝 ((r / 2) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (r / 2)
      rw [mul_zero] at h1
      refine h1.congr fun n => ?_
      simp only [htdef, pow_succ, one_div_pow]
      field_simp
    have ht_ne : Tendsto t atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
        (Eventually.of_forall fun n => (ht_pos n).ne')
    have hline : HasDerivAt (fun s : ℝ => R (X₀ + s • u)) (ℓ₀ u) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => X₀ + s • u) u (0 : ℝ) := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add X₀
      have hR0 : HasFDerivAt R ℓ₀ (X₀ + (0 : ℝ) • u) := by
        simpa only [zero_smul, add_zero] using hR
      exact hR0.comp_hasDerivAt (0 : ℝ) h1
    have hslope : Tendsto (fun n => (R (X₀ + t n • u) - R X₀) / t n) atTop (𝓝 (ℓ₀ u)) := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 hline).comp ht_ne
      refine h1.congr fun n => ?_
      simp [Function.comp_apply, slope_def_field]
    have hdiff : Tendsto (fun n => ℓ (r / 2 ^ n) u - (R (X₀ + t n • u) - R X₀) / t n)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => 8 * ε₁ * t n) (fun n => ?_)
        (by simpa using ht_zero.const_mul (8 * ε₁))
      rw [Real.norm_eq_abs]
      set s := r / 2 ^ n
      have hs : s ∈ Ioo 0 r₀ := hr_pow n
      have hts : t n = s / 2 := by simp only [t, s, pow_succ]; ring
      have hmem : X₀ + t n • u ∈ ball X₀ s := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (ht_pos n), hu, mul_one, hts]
        linarith [hs.1]
      have h1 := hcℓ s hs (X₀ + t n • u) hmem
      have h2 := hc_bd s hs
      rw [add_sub_cancel_left, map_smul, smul_eq_mul] at h1
      have h3 : |t n * ℓ s u - (R (X₀ + t n • u) - R X₀)| ≤ 2 * ε₁ * s ^ 2 := by
        have heq : t n * ℓ s u - (R (X₀ + t n • u) - R X₀) =
            (R X₀ - c s) - (R (X₀ + t n • u) - (c s + t n * ℓ s u)) := by ring
        rw [heq]
        calc _ ≤ |R X₀ - c s| + |R (X₀ + t n • u) - (c s + t n * ℓ s u)| := abs_sub _ _
          _ ≤ ε₁ * s ^ 2 + ε₁ * s ^ 2 := add_le_add h2 h1
          _ = 2 * ε₁ * s ^ 2 := by ring
      have hdiv : |ℓ s u - (R (X₀ + t n • u) - R X₀) / t n| =
          |t n * ℓ s u - (R (X₀ + t n • u) - R X₀)| / t n := by
        have heq : ℓ s u - (R (X₀ + t n • u) - R X₀) / t n =
            (t n * ℓ s u - (R (X₀ + t n • u) - R X₀)) / t n := by
          field_simp [(ht_pos n).ne']
        rw [heq, abs_div, abs_of_pos (ht_pos n)]
      rw [hdiv]
      calc _ ≤ (2 * ε₁ * s ^ 2) / t n := div_le_div_of_nonneg_right h3 (ht_pos n).le
        _ = 8 * ε₁ * t n := by rw [hts]; field_simp [hs.1.ne']; ring
    have hadd := hdiff.add hslope
    rw [zero_add] at hadd
    exact hadd.congr fun n => by ring
  -- deduce `|(ℓ r - ℓ₀) (X - X₀)| ≤ 10 * ε₁ * r * ‖X - X₀‖`
  have hgrad_bd : |(ℓ r - ℓ₀) (X - X₀)| ≤ 10 * ε₁ * r * ‖X - X₀‖ := by
    set u : E := ‖X - X₀‖⁻¹ • (X - X₀) with hudef
    have hu : ‖u‖ = 1 := by
      rw [hudef, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']
    have hunit : |ℓ r u - ℓ₀ u| ≤ 10 * ε₁ * r := by
      have hlim : Tendsto (fun n => |ℓ r u - ℓ (r / 2 ^ n) u|) atTop (𝓝 |ℓ r u - ℓ₀ u|) :=
        ((tendsto_const_nhds.sub (hlim_unit u hu)).abs)
      refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
      calc |ℓ r u - ℓ (r / 2 ^ n) u| = ‖(ℓ r - ℓ (r / 2 ^ n)) u‖ := by
            rw [sub_apply, Real.norm_eq_abs]
        _ ≤ ‖ℓ r - ℓ (r / 2 ^ n)‖ * ‖u‖ := (ℓ r - ℓ (r / 2 ^ n)).le_opNorm u
        _ ≤ 10 * ε₁ * r * 1 := by rw [hu]; exact mul_le_mul_of_nonneg_right (hteles' n) zero_le_one
        _ = 10 * ε₁ * r := mul_one _
    have hscale : X - X₀ = ‖X - X₀‖ • u := by
      rw [hudef, smul_smul, mul_inv_cancel₀ hnorm.ne', one_smul]
    conv_lhs => rw [hscale]
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hnorm, sub_apply]
    have := mul_le_mul_of_nonneg_left hunit hnorm.le
    linarith
  -- final triangle inequality at `X ∈ ball X₀ r`
  have hXr : X ∈ ball X₀ r := by
    rw [mem_ball, dist_eq_norm, hrdef]; linarith
  have h1 := hcℓ r hr_mem X hXr
  have h2 := hc_bd r hr_mem
  have hsplit : R X - (R X₀ + ℓ₀ (X - X₀)) =
      (R X - (c r + ℓ r (X - X₀))) + (c r - R X₀) + (ℓ r - ℓ₀) (X - X₀) := by
    simp only [sub_apply]; ring
  rw [hsplit]
  calc |(R X - (c r + ℓ r (X - X₀))) + (c r - R X₀) + (ℓ r - ℓ₀) (X - X₀)|
      ≤ |(R X - (c r + ℓ r (X - X₀))) + (c r - R X₀)| + |(ℓ r - ℓ₀) (X - X₀)| := abs_add_le _ _
    _ ≤ |R X - (c r + ℓ r (X - X₀))| + |c r - R X₀| + |(ℓ r - ℓ₀) (X - X₀)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ε₁ * r ^ 2 + ε₁ * r ^ 2 + 10 * ε₁ * r * ‖X - X₀‖ := by
        rw [abs_sub_comm (c r) (R X₀)]
        exact add_le_add (add_le_add h1 h2) hgrad_bd
    _ = 28 * ε₁ * ‖X - X₀‖ ^ 2 := by rw [hrdef]; ring

/-- The quadratic map `X ↦ B (X - X₀) (X - X₀) / 2` has Fréchet derivative `0` at `X₀`. -/
theorem hasFDerivAt_bilinear_sub_self (B : E →L[ℝ] E →L[ℝ] ℝ) (X₀ : E) :
    HasFDerivAt (fun X => B (X - X₀) (X - X₀) / 2) (0 : E →L[ℝ] ℝ) X₀ := by
  have hsub : HasFDerivAt (fun X : E => X - X₀) (ContinuousLinearMap.id ℝ E) X₀ :=
    (hasFDerivAt_id X₀).sub_const X₀
  have h1 := ((B.hasFDerivAt.comp X₀ hsub).clm_apply hsub).mul_const (2⁻¹ : ℝ)
  simp_rw [← div_eq_mul_inv] at h1
  refine h1.congr_fderiv ?_
  ext v
  simp

end AffineTelescoping

section LebesgueOpen

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Almost every point of an open set `O` is an `L¹` Lebesgue point of a measurable function `g`
bounded almost everywhere on `O`. -/
theorem ae_tendsto_average_norm_sub_ball_of_boundedOn {O : Set E} (hO : IsOpen O) {M : ℝ}
    (hM0 : 0 ≤ M) {g : E → ℝ} (hg : Measurable g) (hM : ∀ᵐ X ∂μ, X ∈ O → |g X| ≤ M) :
    ∀ᵐ X₀ ∂μ, X₀ ∈ O → Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀| ∂μ) (𝓝[>] 0) (𝓝 0) := by
  set g₀ : E → ℝ := O.indicator g with hg₀def
  have hli : LocallyIntegrable g₀ μ := by
    intro x
    refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
    refine Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne
      (hg.indicator hO.measurableSet).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae hM] with y hy
    rw [Real.norm_eq_abs, hg₀def]
    by_cases hyO : y ∈ O
    · rw [indicator_of_mem hyO]; exact hy hyO
    · rw [indicator_of_notMem hyO, abs_zero]; exact hM0
  filter_upwards [ae_tendsto_average_norm_sub_ball hli] with X₀ hX₀ hX₀O
  obtain ⟨r₀, hr₀, hr₀O⟩ := Metric.isOpen_iff.1 hO X₀ hX₀O
  refine hX₀.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  have hsub : ball X₀ r ⊆ O := (ball_subset_ball hr.2.le).trans hr₀O
  rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_ball fun X hX => ?_
  simp only [hg₀def, Real.norm_eq_abs, indicator_of_mem (hsub hX), indicator_of_mem hX₀O]

/-- Almost every point of an open set `O` is an `L²` Lebesgue point of a function `H` that belongs
to `L²(K)` on every compact `K ⊆ O`. -/
theorem ae_tendsto_average_sq_norm_sub_ball_of_isOpen {F : Type*} [NormedAddCommGroup F]
    [TopologicalSpace.SeparableSpace F] {O : Set E} (hO : IsOpen O) {H : E → F}
    (hH : ∀ K, K ⊆ O → IsCompact K → MemLp H 2 (μ.restrict K)) :
    ∀ᵐ X₀ ∂μ, X₀ ∈ O →
      Tendsto (fun r => ⨍ X in ball X₀ r, ‖H X - H X₀‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hpt : ∀ z ∈ O, ∃ r > 0, closedBall z r ⊆ O := by
    intro z hz
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO z hz
    exact ⟨ε / 2, half_pos hε, fun y hy => hεO (lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith))⟩
  choose! r hr hrO using hpt
  obtain ⟨t, htO, htc, htcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z => ball z (r z)) (s := O) fun z hz =>
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr z hz))
  have hball : ∀ z ∈ t, ∀ᵐ X₀ ∂μ, X₀ ∈ ball z (r z) →
      Tendsto (fun ρ => ⨍ X in ball X₀ ρ, ‖H X - H X₀‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
    intro z hz
    set B := ball z (r z) with hBdef
    set HB : E → F := B.indicator H with hHBdef
    have hmem : MemLp H 2 (μ.restrict B) :=
      (hH (closedBall z (r z)) (hrO z (htO hz)) (isCompact_closedBall _ _)).mono_measure
        (Measure.restrict_mono ball_subset_closedBall le_rfl)
    have hHBm : AEStronglyMeasurable HB μ :=
      (aestronglyMeasurable_indicator_iff measurableSet_ball).2 hmem.aestronglyMeasurable
    have hHBint : Integrable (fun x => ‖HB x‖ ^ 2) μ := by
      have h1 : Integrable (fun x => ‖H x‖ ^ 2) (μ.restrict B) := by
        simpa [Real.rpow_two] using hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have h2 : Integrable (B.indicator fun x => ‖H x‖ ^ 2) μ :=
        (integrable_indicator_iff measurableSet_ball).2 h1
      refine h2.congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ B
      · simp [hHBdef, indicator_of_mem hx]
      · simp [hHBdef, indicator_of_notMem hx]
    filter_upwards [ae_tendsto_average_sq_norm_sub_ball hHBm hHBint.locallyIntegrable]
      with X₀ hX₀ hX₀B
    obtain ⟨ρ₀, hρ₀, hρ₀B⟩ := Metric.isOpen_iff.1 isOpen_ball X₀ hX₀B
    refine hX₀.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
    have hsub : ball X₀ ρ ⊆ B := (ball_subset_ball hρ.2.le).trans hρ₀B
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_ball fun X hX => ?_
    simp only [hHBdef, indicator_of_mem (hsub hX), indicator_of_mem hX₀B]
  have hall : ∀ᵐ X₀ ∂μ, ∀ z ∈ t, X₀ ∈ ball z (r z) →
      Tendsto (fun ρ => ⨍ X in ball X₀ ρ, ‖H X - H X₀‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
    (ae_ball_iff htc).2 hball
  filter_upwards [hall] with X₀ hX₀ hX₀O
  obtain ⟨z, hzt, hX₀B⟩ := Set.mem_iUnion₂.1 (htcover hX₀O)
  exact hX₀ z hzt hX₀B

end LebesgueOpen

section SecondOrderExpansion

variable {d : ℕ}

/-- **Pointwise second-order expansion at Lebesgue points.** Let `d ≥ 2`, `κ > 0`, let `O ⊆ Space d`
be open, and let `W` be `C¹` on `O` with `-κ Δ W = g` weakly on `O`, where `g` is measurable and
bounded almost everywhere on `O`. Let `H` be the weak Hessian of `W`. If `X₀ ∈ O` is an `L¹`
Lebesgue point of `g` and an `L²` Lebesgue point of `H`, then
`W X = W X₀ + DW X₀ (X - X₀) + ½ H X₀ (X - X₀) (X - X₀) + o(‖X - X₀‖²)` as `X → X₀`. -/
theorem second_order_expansion_of_lebesgue {O : Set (Space d)} (hd : 2 ≤ d) {κ M : ℝ}
    (hκ : 0 < κ) (hO : IsOpen O) (hM0 : 0 ≤ M) {W g : Space d → ℝ} (hW : ContDiffOn ℝ 1 W O)
    (hg : Measurable g) (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O)
    (hM : ∀ᵐ X, X ∈ O → |g X| ≤ M) {H : Space d → Space d →L[ℝ] Space d →L[ℝ] ℝ}
    (hH : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn volume (fun δ => hessMollify volume δ W) K H)
    {X₀ : Space d} (hX₀ : X₀ ∈ O)
    (hgleb : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀|) (𝓝[>] 0) (𝓝 0))
    (hHleb : Tendsto (fun r => ⨍ X in ball X₀ r, ‖H X - H X₀‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    (fun X => W X - (W X₀ + fderiv ℝ W X₀ (X - X₀) + H X₀ (X - X₀) (X - X₀) / 2))
      =o[𝓝 X₀] (fun X => ‖X - X₀‖ ^ 2) := by
  have hn : 1 ≤ finrank ℝ (Space d) := by rw [finrank_euclideanSpace_fin]; omega
  obtain ⟨C, hC0, hC⟩ := eventually_norm_hessian_sub_le (μ := volume) (E := Space d) hn
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  set δ : ℝ := ε / (28 * (1 + C / 2)) with hδdef
  have hδ : 0 < δ := by positivity
  set ε₁ : ℝ := (1 + C / 2) * δ with hε₁def
  have hε₁ : 0 ≤ ε₁ := by positivity
  have h28 : 28 * ε₁ = ε := by
    rw [hε₁def, hδdef]
    have hpos : (28 * (1 + C / 2) : ℝ) ≠ 0 := by positivity
    field_simp
  have happroxQ := exists_harmonic_quadratic_approx hd hκ hO hweak hW.continuousOn
    hg.aestronglyMeasurable hM hX₀ hgleb δ hδ
  have hhess := hC hO hκ hM0 hW hg hweak hM hH hX₀ hgleb hHleb hδ
  rw [finrank_euclideanSpace_fin] at hhess
  obtain ⟨r₀, hr₀, hr₀sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (happroxQ.and hhess)
  set R : Space d → ℝ := fun X => W X - H X₀ (X - X₀) (X - X₀) / 2 with hRdef
  have hR_deriv : HasFDerivAt R (fderiv ℝ W X₀) X₀ := by
    have hWd : HasFDerivAt W (fderiv ℝ W X₀) X₀ :=
      ((hW.contDiffAt (hO.mem_nhds hX₀)).differentiableAt one_ne_zero).hasFDerivAt
    simpa only [sub_zero] using hWd.fun_sub (hasFDerivAt_bilinear_sub_self (H X₀) X₀)
  have hR_approx : ∀ r ∈ Ioo 0 r₀, ∃ (c : ℝ) (ℓ : Space d →L[ℝ] ℝ),
      ∀ X ∈ ball X₀ r, |R X - (c + ℓ (X - X₀))| ≤ ε₁ * r ^ 2 := by
    intro r hr
    obtain ⟨⟨Q, hQ, hQb⟩, hQA⟩ := hr₀sub hr
    have hAnorm := hQA Q hQ hQb
    obtain ⟨-, -, -, -, c, ℓ, hTeq⟩ := approxPoly_properties hn hκ.ne' hQ (g X₀) X₀
    rw [finrank_euclideanSpace_fin] at hTeq
    set T : Space d → ℝ := fun X => Q X - g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)
    set A : Space d →L[ℝ] Space d →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ T) X₀
    refine ⟨c, ℓ, fun X hX => ?_⟩
    have hXr : ‖X - X₀‖ < r := by rwa [mem_ball, dist_eq_norm] at hX
    have h1 : |W X - T X| ≤ δ * r ^ 2 := by
      have := hQb X hX
      rwa [show W X - T X = W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ) by simp only [T]; ring]
    have h2 : |(A - H X₀) (X - X₀) (X - X₀) / 2| ≤ C / 2 * δ * r ^ 2 := by
      rw [abs_div, abs_two]
      have hbil : |(A - H X₀) (X - X₀) (X - X₀)| ≤ ‖A - H X₀‖ * ‖X - X₀‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        calc ‖(A - H X₀) (X - X₀) (X - X₀)‖
            ≤ ‖(A - H X₀) (X - X₀)‖ * ‖X - X₀‖ := ((A - H X₀) (X - X₀)).le_opNorm _
          _ ≤ ‖A - H X₀‖ * ‖X - X₀‖ * ‖X - X₀‖ :=
              mul_le_mul_of_nonneg_right ((A - H X₀).le_opNorm _) (norm_nonneg _)
          _ = ‖A - H X₀‖ * ‖X - X₀‖ ^ 2 := by ring
      have hsq : ‖X - X₀‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hXr.le 2
      have h3 : |(A - H X₀) (X - X₀) (X - X₀)| ≤ C * δ * r ^ 2 :=
        hbil.trans (mul_le_mul hAnorm hsq (sq_nonneg _) (by positivity))
      linarith
    have heq : R X - (c + ℓ (X - X₀)) = (W X - T X) + (A - H X₀) (X - X₀) (X - X₀) / 2 := by
      simp only [hRdef, sub_apply]
      have hTX := hTeq X
      change T X = c + ℓ (X - X₀) + A (X - X₀) (X - X₀) / 2 at hTX
      linarith
    rw [heq]
    calc |(W X - T X) + (A - H X₀) (X - X₀) (X - X₀) / 2|
        ≤ |W X - T X| + |(A - H X₀) (X - X₀) (X - X₀) / 2| := abs_add_le _ _
      _ ≤ δ * r ^ 2 + C / 2 * δ * r ^ 2 := add_le_add h1 h2
      _ = ε₁ * r ^ 2 := by rw [hε₁def]; ring
  filter_upwards [ball_mem_nhds X₀ (half_pos hr₀)] with X hX
  have hbd := abs_sub_affine_le_of_forall_approx hR_deriv hε₁ hR_approx hX
  rw [h28] at hbd
  have hRX₀ : R X₀ = W X₀ := by simp [hRdef]
  have hdiff : W X - (W X₀ + fderiv ℝ W X₀ (X - X₀) + H X₀ (X - X₀) (X - X₀) / 2) =
      R X - (R X₀ + fderiv ℝ W X₀ (X - X₀)) := by
    rw [hRX₀, hRdef]; ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X - X₀‖)]
  exact hbd

/-- **Almost-everywhere second-order expansion (Pegden and Smart, Proposition 2.4).** Let `d ≥ 2`,
`κ > 0`, let `O ⊆ Space d` be open, and let `W` be `C¹` on `O` with `-κ Δ W = g` weakly on `O`,
where `g` is measurable and bounded almost everywhere on `O`. If `H` is the weak Hessian of `W`,
then for almost every `X₀ ∈ O`,
`W X = W X₀ + DW X₀ (X - X₀) + ½ H X₀ (X - X₀) (X - X₀) + o(‖X - X₀‖²)` as `X → X₀`. -/
theorem ae_second_order_expansion_of_isL2LimitOn {O : Set (Space d)} (hd : 2 ≤ d) {κ M : ℝ}
    (hκ : 0 < κ) (hO : IsOpen O) (hM0 : 0 ≤ M) {W g : Space d → ℝ} (hW : ContDiffOn ℝ 1 W O)
    (hg : Measurable g) (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O)
    (hM : ∀ᵐ X, X ∈ O → |g X| ≤ M) {H : Space d → Space d →L[ℝ] Space d →L[ℝ] ℝ}
    (hH : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn volume (fun δ => hessMollify volume δ W) K H) :
    ∀ᵐ X₀, X₀ ∈ O →
      (fun X => W X - (W X₀ + fderiv ℝ W X₀ (X - X₀) + H X₀ (X - X₀) (X - X₀) / 2))
        =o[𝓝 X₀] (fun X => ‖X - X₀‖ ^ 2) := by
  have hg_ae := ae_tendsto_average_norm_sub_ball_of_boundedOn hO hM0 hg hM
  have hH_ae := ae_tendsto_average_sq_norm_sub_ball_of_isOpen hO fun K hKO hKc =>
    (hH K hKO hKc).memLp
  filter_upwards [hg_ae, hH_ae] with X₀ hgleb hHleb hX₀
  exact second_order_expansion_of_lebesgue hd hκ hO hM0 hW hg hweak hM hH hX₀
    (hgleb hX₀) (hHleb hX₀)

/-- Explicit `ε`–neighborhood form of `ae_second_order_expansion_of_isL2LimitOn`. -/
theorem ae_second_order_expansion_explicit_of_isL2LimitOn {O : Set (Space d)} (hd : 2 ≤ d)
    {κ M : ℝ} (hκ : 0 < κ) (hO : IsOpen O) (hM0 : 0 ≤ M) {W g : Space d → ℝ}
    (hW : ContDiffOn ℝ 1 W O) (hg : Measurable g)
    (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hM : ∀ᵐ X, X ∈ O → |g X| ≤ M)
    {H : Space d → Space d →L[ℝ] Space d →L[ℝ] ℝ}
    (hH : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn volume (fun δ => hessMollify volume δ W) K H) :
    ∀ᵐ X₀, X₀ ∈ O → ∀ ε > 0, ∀ᶠ X in 𝓝 X₀,
      |W X - (W X₀ + fderiv ℝ W X₀ (X - X₀) + H X₀ (X - X₀) (X - X₀) / 2)| ≤
        ε * ‖X - X₀‖ ^ 2 := by
  filter_upwards [ae_second_order_expansion_of_isL2LimitOn hd hκ hO hM0 hW hg hweak hM hH]
    with X₀ hX₀ hX₀O ε hε
  filter_upwards [Asymptotics.isLittleO_iff.1 (hX₀ hX₀O) hε] with X hX
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖X - X₀‖)] using hX

/-- **Existence of the weak Hessian with almost-everywhere second-order expansion (Pegden and Smart,
Proposition 2.4).** Combines `exists_hessian_limit` with
`ae_second_order_expansion_of_isL2LimitOn`. -/
theorem exists_ae_second_order_expansion {O : Set (Space d)} (hd : 2 ≤ d) {κ M : ℝ}
    (hκ : 0 < κ) (hO : IsOpen O) (hM0 : 0 ≤ M) {W g : Space d → ℝ} (hW : ContDiffOn ℝ 1 W O)
    (hg : Measurable g) (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O)
    (hM : ∀ᵐ X, X ∈ O → |g X| ≤ M) :
    ∃ H : Space d → Space d →L[ℝ] Space d →L[ℝ] ℝ,
      AEStronglyMeasurable H volume ∧ (∀ y, y ∉ O → H y = 0) ∧
      (∀ K, K ⊆ O → IsCompact K → IsL2LimitOn volume (fun δ => hessMollify volume δ W) K H) ∧
      ∀ᵐ X₀, X₀ ∈ O →
        (fun X => W X - (W X₀ + fderiv ℝ W X₀ (X - X₀) + H X₀ (X - X₀) (X - X₀) / 2))
          =o[𝓝 X₀] (fun X => ‖X - X₀‖ ^ 2) := by
  obtain ⟨H, hHm, hH0, hHL2⟩ := exists_hessian_limit hO hκ.ne' hM0 hW hg hweak hM
  exact ⟨H, hHm, hH0, hHL2,
    ae_second_order_expansion_of_isL2LimitOn hd hκ hO hM0 hW hg hweak hM hHL2⟩

end SecondOrderExpansion

end SandpileBall
