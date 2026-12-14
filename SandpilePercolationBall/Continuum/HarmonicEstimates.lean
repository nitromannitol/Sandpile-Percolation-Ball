import SandpilePercolationBall.Continuum.MeanValueBounds
import SandpilePercolationBall.Continuum.Weyl
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Interior derivative estimates for harmonic functions

Let `E` be a finite-dimensional real inner product space of dimension `n`. Harmonicity is expressed
with Mathlib's `HarmonicOnNhd` (`C²` with vanishing Laplacian near every point); continuous weakly
harmonic functions (`IsWeakHarmonicOn`) are covered through Weyl's lemma.

## Main results

* `HarmonicAt.contDiffAt`, `HarmonicOnNhd.contDiffOn_enat`, `HarmonicOnNhd.contDiff`: harmonic
  functions are smooth.
* `HarmonicOnNhd.norm_iteratedFDeriv_le`: **interior derivative estimates**. If `W` is harmonic on
  `ball x r` and `|W| ≤ B` there, then `‖D^k W(x)‖ ≤ C(n, k) B / rᵏ`, where
  `C(n, k) = harmonicDerivConst n k` only depends on `n` and `k`.
* `HarmonicOnNhd.norm_fderiv_le`, `HarmonicOnNhd.abs_sub_le`: the gradient estimate
  `‖DW(x)‖ ≤ C(n, 1) B / r` and the Lipschitz estimate
  `|W(y) - W(y')| ≤ 2 C(n, 1) B ‖y - y'‖ / r` on `ball x (r / 2)`.
* `IsWeakHarmonicOn.norm_iteratedFDeriv_le`, `IsWeakHarmonicOn.abs_sub_le`: the same estimates for
  continuous weakly harmonic functions.
* `harmonicOnNhd_of_laplacian_eq_zero`, `HarmonicOnNhd.laplacian_eq_zero`,
  `HarmonicOnNhd.isWeakHarmonicOn_univ`: bridges between the hypothesis forms.

## Proof

By the mean value property, near `x` the function `W` equals `V ⋆ ρ_{r/2}`, where `V` is the
restriction of `W` to `closedBall x (3 r / 4)` and `ρ_δ` is the radial mollifier
(`HarmonicOnNhd.eventuallyEq_mollify`). Derivatives fall on the kernel,
`D^k (V ⋆ g)(x)(m) = ∫ V(t) D^k g(x - t)(m) dt` (`iteratedFDeriv_convolution_mul_apply`), so
`‖D^k W(x)‖ ≤ B ‖D^k ρ_{r/2}‖_{L¹}`. By scaling, `‖D^k ρ_δ‖_{L¹} ≤ δ⁻ᵏ ‖D^k ρ_1‖_{L¹}`, and for
the volume of `E` the quantity `‖D^k ρ_1‖_{L¹}` equals its value `mollifierDerivNorm n k` on
`ℝⁿ = EuclideanSpace ℝ (Fin n)`, since an orthonormal basis gives a measure preserving isometry
`E ≃ ℝⁿ` (`integral_norm_iteratedFDeriv_mollifier_volume`).
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function Module
open scoped Convolution

namespace SandpileBall

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Iterated derivatives fall on the smooth kernel of a convolution:
`D^k (V ⋆ g)(x)(m) = ∫ V(t) D^k g(x - t)(m) dt`. -/
theorem iteratedFDeriv_convolution_mul_apply {V g : E → ℝ} (hV : LocallyIntegrable V μ)
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (k : ℕ) (x : E)
    (m : Fin k → E) :
    iteratedFDeriv ℝ k (V ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) x m =
      (V ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] fun t => iteratedFDeriv ℝ k g t m) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hlt : ((k : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := by
      exact_mod_cast ENat.natCast_lt_top k
    have hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (V ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) :=
      hgc.contDiff_convolution_right _ hV hg
    have hgk : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        fun t => iteratedFDeriv ℝ k g t (Fin.tail m) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) ℝ (Fin.tail m)).contDiff.comp
        (hg.iteratedFDeriv_right (by simp))
    have hgkc : HasCompactSupport fun t => iteratedFDeriv ℝ k g t (Fin.tail m) :=
      (hgc.iteratedFDeriv (𝕜 := ℝ) k).mono' fun t ht =>
        subset_tsupport _ fun h => ht (by simp [h])
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
      (hF.differentiable_iteratedFDeriv hlt x), funext fun y => ih y (Fin.tail m),
      fderiv_convolution_mul_apply hV hgkc (hgk.of_le (by simp))]
    congr 1
    funext t
    rw [fderiv_continuousMultilinear_apply_const_apply
      (hg.differentiable_iteratedFDeriv hlt t), ← iteratedFDeriv_succ_apply_left]

/-- If `|V| ≤ B`, then `‖D^k (V ⋆ g)(x)‖ ≤ B ‖D^k g‖_{L¹}`. -/
theorem norm_iteratedFDeriv_convolution_mul_le {V g : E → ℝ} (hV : LocallyIntegrable V μ)
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) {B : ℝ}
    (hB : ∀ t, |V t| ≤ B) (k : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ k (V ⋆[ContinuousLinearMap.mul ℝ ℝ, μ] g) x‖ ≤
      B * ∫ t, ‖iteratedFDeriv ℝ k g t‖ ∂μ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have hint : Integrable (fun t => ‖iteratedFDeriv ℝ k g t‖) μ :=
    (hg.continuous_iteratedFDeriv (by simp)).norm.integrable_of_hasCompactSupport
      (hgc.iteratedFDeriv k).norm
  refine ContinuousMultilinearMap.opNorm_le_bound
    (mul_nonneg hB0 (integral_nonneg fun _ => norm_nonneg _)) fun m => ?_
  rw [iteratedFDeriv_convolution_mul_apply hV hgc hg, convolution_def]
  calc ‖∫ t, ContinuousLinearMap.mul ℝ ℝ (V t) (iteratedFDeriv ℝ k g (x - t) m) ∂μ‖
      ≤ ∫ t, B * ‖iteratedFDeriv ℝ k g (x - t)‖ * ∏ i, ‖m i‖ ∂μ := by
        refine norm_integral_le_of_norm_le (((hint.comp_sub_left x).const_mul B).mul_const _)
          (Eventually.of_forall fun t => ?_)
        rw [ContinuousLinearMap.mul_apply', norm_mul, mul_assoc, Real.norm_eq_abs]
        exact mul_le_mul (hB t) ((iteratedFDeriv ℝ k g (x - t)).le_opNorm m) (norm_nonneg _) hB0
    _ = B * (∫ t, ‖iteratedFDeriv ℝ k g t‖ ∂μ) * ∏ i, ‖m i‖ := by
        rw [integral_mul_const, integral_const_mul,
          integral_sub_left_eq_self (fun t => ‖iteratedFDeriv ℝ k g t‖) μ x]

end Convolution

/-! ### Scaling of the mollifier -/

section Scaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The mollifier at scale `δ` is a rescaling of the mollifier at scale `1`:
`ρ_δ(y) = δ⁻ⁿ ρ_1(δ⁻¹ y)`. -/
theorem mollifier_eq_inv_pow_mul {δ : ℝ} (hδ : 0 < δ) (y : E) :
    mollifier μ δ y = (δ ^ finrank ℝ E)⁻¹ * mollifier μ 1 (δ⁻¹ • y) := by
  rw [mollifier, mollifier, integral_bumpProfile_norm_sq_eq hδ, mul_inv, mul_assoc]
  congr 2
  simp only [bumpProfile, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hδ, one_pow, div_one]
  congr 1
  rw [inv_mul_eq_div, div_pow]

/-- Pointwise bound for the derivatives of a rescaled mollifier:
`‖D^k ρ_δ(y)‖ ≤ δ⁻ⁿ δ⁻ᵏ ‖D^k ρ_1(δ⁻¹ y)‖`. -/
theorem norm_iteratedFDeriv_mollifier_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) (y : E) :
    ‖iteratedFDeriv ℝ k (mollifier μ δ) y‖ ≤
      (δ ^ finrank ℝ E)⁻¹ * (δ⁻¹ ^ k * ‖iteratedFDeriv ℝ k (mollifier μ 1) (δ⁻¹ • y)‖) := by
  set L : E →L[ℝ] E := δ⁻¹ • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ δ⁻¹ := by
    refine (norm_smul_le δ⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ)]
    exact mul_le_of_le_one_right (inv_nonneg.2 hδ.le) ContinuousLinearMap.norm_id_le
  have hfun : mollifier μ δ = fun y => (δ ^ finrank ℝ E)⁻¹ • (mollifier μ 1 ∘ L) y :=
    funext fun y => mollifier_eq_inv_pow_mul hδ y
  have hρ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifier μ 1 : E → ℝ) := contDiff_mollifier 1
  have hρ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifier μ 1 ∘ L) := hρ1.comp L.contDiff
  rw [hfun, iteratedFDeriv_const_smul_apply' (i := k) (hρ.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_pos (by positivity), L.iteratedFDeriv_comp_right hρ1 y (by simp)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hL k) (norm_nonneg _)

/-- `‖D^k ρ_δ‖_{L¹} ≤ δ⁻ᵏ ‖D^k ρ_1‖_{L¹}`. -/
theorem integral_norm_iteratedFDeriv_mollifier_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ δ) y‖ ∂μ ≤
      (δ ^ k)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖ ∂μ := by
  have hρ1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (mollifier μ 1 : E → ℝ) := contDiff_mollifier 1
  have hint : Integrable (fun y => ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖) μ :=
    (hρ1.continuous_iteratedFDeriv (m := k) (by simp)).norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_mollifier (μ := μ) one_pos).iteratedFDeriv (𝕜 := ℝ) k).norm
  calc ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ δ) y‖ ∂μ
      ≤ ∫ y, (δ ^ finrank ℝ E)⁻¹ *
          (δ⁻¹ ^ k * ‖iteratedFDeriv ℝ k (mollifier μ 1) (δ⁻¹ • y)‖) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (((hint.comp_smul (inv_ne_zero hδ.ne')).const_mul _).const_mul _)
          (Eventually.of_forall (norm_iteratedFDeriv_mollifier_le hδ k))
    _ = (δ ^ k)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖ ∂μ := by
        rw [integral_const_mul, integral_const_mul,
          Measure.integral_comp_inv_smul_of_nonneg μ
            (fun y => ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖) hδ.le, smul_eq_mul, inv_pow]
        field_simp

end Scaling

/-! ### The constants -/

/-- The `L¹` norm `∫ ‖D^k ρ_1‖` of the `k`-th derivative of the mollifier at scale `1` on `ℝⁿ`. -/
noncomputable def mollifierDerivNorm (n k : ℕ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ k (mollifier volume 1) y‖

/-- The constant `C(n, k) = 2ᵏ ∫ ‖D^k ρ_1‖` of the interior estimate
`‖D^k W(x)‖ ≤ C(n, k) B / rᵏ` for harmonic functions on `ℝⁿ`. -/
noncomputable def harmonicDerivConst (n k : ℕ) : ℝ :=
  2 ^ k * mollifierDerivNorm n k

theorem mollifierDerivNorm_nonneg (n k : ℕ) : 0 ≤ mollifierDerivNorm n k :=
  integral_nonneg fun _ => norm_nonneg _

theorem harmonicDerivConst_nonneg (n k : ℕ) : 0 ≤ harmonicDerivConst n k :=
  mul_nonneg (by positivity) (mollifierDerivNorm_nonneg n k)

section Transport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The mollifier of `E` (for the volume) is the mollifier of `ℝⁿ` read in an orthonormal basis. -/
theorem mollifier_volume_eq_comp (δ : ℝ) :
    (mollifier volume δ : E → ℝ) =
      mollifier volume δ ∘ (stdOrthonormalBasis ℝ E).repr := by
  set e := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving e volume volume := (stdOrthonormalBasis ℝ E).measurePreserving_repr
  have hint : ∫ z : E, bumpProfile δ (‖z‖ ^ 2) =
      ∫ w : EuclideanSpace ℝ (Fin (finrank ℝ E)), bumpProfile δ (‖w‖ ^ 2) := by
    rw [← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
    simp
  funext y
  simp [mollifier, hint, e]

/-- In the volume of `E`, `∫ ‖D^k ρ_1‖` only depends on the dimension of `E`. -/
theorem integral_norm_iteratedFDeriv_mollifier_volume (k : ℕ) :
    ∫ y : E, ‖iteratedFDeriv ℝ k (mollifier volume 1) y‖ = mollifierDerivNorm (finrank ℝ E) k := by
  set e := (stdOrthonormalBasis ℝ E).repr
  have hmp : MeasurePreserving e volume volume := (stdOrthonormalBasis ℝ E).measurePreserving_repr
  rw [mollifierDerivNorm, ← hmp.integral_comp e.toHomeomorph.measurableEmbedding,
    mollifier_volume_eq_comp]
  simp_rw [LinearIsometryEquiv.norm_iteratedFDeriv_comp_right]
  rfl

end Transport

/-! ### Harmonic functions agree locally with their mollifications -/

section Localization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The restriction to `closedBall x (3 r / 4)` of a function harmonic on `ball x r` is
integrable. -/
theorem HarmonicOnNhd.integrable_indicator {W : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) :
    Integrable ((closedBall x (3 * r / 4)).indicator W) μ :=
  ((hW.continuousOn.mono (closedBall_subset_ball (by linarith))).integrableOn_compact
    (isCompact_closedBall _ _)).integrable_indicator measurableSet_closedBall

/-- On `ball x (r / 4)`, a function harmonic on `ball x r` agrees with the mollification at scale
`r / 2` of its restriction to `closedBall x (3 r / 4)`. -/
theorem HarmonicOnNhd.eqOn_mollify {W : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) :
    EqOn W (mollify μ (r / 2) ((closedBall x (3 * r / 4)).indicator W)) (ball x (r / 4)) := by
  have hδ : 0 < r / 2 := by positivity
  intro y hy
  rw [mem_ball] at hy
  have h1 : mollify μ (r / 2) W y = W y :=
    mollify_eq_of_laplacian_eq_zero isOpen_ball hδ (closedBall_subset_ball' (by linarith))
      hW.contDiffOn fun z hz => (hW z hz).2.eq_of_nhds
  rw [← h1, mollify_eq_integral_add, mollify_eq_integral_add]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : ‖z‖ < r / 2
  · have hmem : y + z ∈ closedBall x (3 * r / 4) := by
      rw [mem_closedBall]
      calc dist (y + z) x ≤ dist (y + z) y + dist y x := dist_triangle _ _ _
        _ = ‖z‖ + dist y x := by rw [dist_eq_norm, add_sub_cancel_left]
        _ ≤ 3 * r / 4 := by linarith
    simp only [indicator_of_mem hmem]
  · rw [mollifier_eq_zero hδ (not_lt.1 hz), mul_zero, mul_zero]

/-- Near the center of a ball on which it is harmonic, `W` agrees with the mollification at scale
`r / 2` of its restriction to `closedBall x (3 r / 4)`. -/
theorem HarmonicOnNhd.eventuallyEq_mollify {W : E → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) :
    W =ᶠ[𝓝 x] mollify μ (r / 2) ((closedBall x (3 * r / 4)).indicator W) :=
  eventuallyEq_of_mem (ball_mem_nhds x (by positivity)) (HarmonicOnNhd.eqOn_mollify hr hW)

/-- **Interior derivative estimate**, with the constant written as an integral:
`‖D^k W(x)‖ ≤ B (r / 2)⁻ᵏ ∫ ‖D^k ρ_1‖ dμ` if `W` is harmonic on `ball x r` with `|W| ≤ B`. -/
theorem HarmonicOnNhd.norm_iteratedFDeriv_le_integral {W : E → ℝ} {x : E} {r B : ℝ}
    (hr : 0 < r) (hW : HarmonicOnNhd W (ball x r)) (hB : ∀ y ∈ ball x r, |W y| ≤ B) (k : ℕ) :
    ‖iteratedFDeriv ℝ k W x‖ ≤
      B * ((r / 2) ^ k)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖ ∂μ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (mem_ball_self hr))
  have hVB : ∀ t, |(closedBall x (3 * r / 4)).indicator W t| ≤ B := by
    intro t
    by_cases ht : t ∈ closedBall x (3 * r / 4)
    · rw [indicator_of_mem ht]
      exact hB t (closedBall_subset_ball (by linarith) ht)
    · rw [indicator_of_notMem ht, abs_zero]
      exact hB0
  rw [((HarmonicOnNhd.eventuallyEq_mollify (μ := μ) hr hW).iteratedFDeriv ℝ k).eq_of_nhds,
    mollify]
  calc _ ≤ B * ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ (r / 2)) y‖ ∂μ :=
        norm_iteratedFDeriv_convolution_mul_le
          (HarmonicOnNhd.integrable_indicator hr hW).locallyIntegrable
          (hasCompactSupport_mollifier (by positivity)) (contDiff_mollifier _) hVB k x
    _ ≤ B * (((r / 2) ^ k)⁻¹ * ∫ y, ‖iteratedFDeriv ℝ k (mollifier μ 1) y‖ ∂μ) :=
        mul_le_mul_of_nonneg_left (integral_norm_iteratedFDeriv_mollifier_le (by positivity) k)
          hB0
    _ = _ := by ring

end Localization

/-! ### Interior estimates -/

section Estimates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : E → ℝ}

/-- A harmonic function is smooth. -/
theorem HarmonicAt.contDiffAt {x : E} (h : HarmonicAt W x) {n : ℕ∞} : ContDiffAt ℝ n W x := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt W) x h
  have hW : HarmonicOnNhd W (ball x r) := fun y hy => hball hy
  exact (contDiff_mollify (by positivity) (HarmonicOnNhd.integrable_indicator (μ := volume) hr
    hW).locallyIntegrable).contDiffAt.congr_of_eventuallyEq
    (HarmonicOnNhd.eventuallyEq_mollify hr hW)

/-- A function harmonic on a set is smooth there. -/
theorem HarmonicOnNhd.contDiffOn_enat {s : Set E} (h : HarmonicOnNhd W s) {n : ℕ∞} :
    ContDiffOn ℝ n W s :=
  fun x hx => (HarmonicAt.contDiffAt (h x hx)).contDiffWithinAt

/-- A function harmonic on the whole space is smooth. -/
theorem HarmonicOnNhd.contDiff (h : HarmonicOnNhd W univ) {n : ℕ∞} : ContDiff ℝ n W :=
  contDiff_iff_contDiffAt.2 fun x => HarmonicAt.contDiffAt (h x (mem_univ x))

/-- The Laplacian of a harmonic function vanishes. -/
theorem HarmonicOnNhd.laplacian_eq_zero {s : Set E} (h : HarmonicOnNhd W s) {x : E}
    (hx : x ∈ s) : Δ W x = 0 :=
  (h x hx).2.eq_of_nhds

/-- A `C²` function with vanishing Laplacian on an open set is harmonic there. -/
theorem harmonicOnNhd_of_laplacian_eq_zero {U : Set E} (hU : IsOpen U) (hW : ContDiffOn ℝ 2 W U)
    (hΔ : ∀ y ∈ U, Δ W y = 0) : HarmonicOnNhd W U :=
  fun _ hy => ⟨hW.contDiffAt (hU.mem_nhds hy), eventually_of_mem (hU.mem_nhds hy) hΔ⟩

/-- **Interior derivative estimates.** If `W` is harmonic on `ball x r` and `|W| ≤ B` there, then
`‖D^k W(x)‖ ≤ C(n, k) B / rᵏ`, where `C(n, k) = harmonicDerivConst n k` only depends on the
dimension `n` of `E` and on `k`. -/
theorem HarmonicOnNhd.norm_iteratedFDeriv_le {x : E} {r B : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) (hB : ∀ y ∈ ball x r, |W y| ≤ B) (k : ℕ) :
    ‖iteratedFDeriv ℝ k W x‖ ≤ harmonicDerivConst (finrank ℝ E) k * B / r ^ k := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  refine (HarmonicOnNhd.norm_iteratedFDeriv_le_integral (μ := volume) hr hW hB k).trans_eq ?_
  rw [integral_norm_iteratedFDeriv_mollifier_volume, harmonicDerivConst, div_pow, inv_div]
  ring

/-- **Gradient estimate.** If `W` is harmonic on `ball x r` and `|W| ≤ B` there, then
`‖DW(x)‖ ≤ C(n, 1) B / r`. -/
theorem HarmonicOnNhd.norm_fderiv_le {x : E} {r B : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) (hB : ∀ y ∈ ball x r, |W y| ≤ B) :
    ‖fderiv ℝ W x‖ ≤ harmonicDerivConst (finrank ℝ E) 1 * B / r := by
  simpa [norm_iteratedFDeriv_one] using HarmonicOnNhd.norm_iteratedFDeriv_le hr hW hB 1

/-- **Interior Lipschitz estimate.** If `W` is harmonic on `ball x r` and `|W| ≤ B` there, then
`|W(y) - W(y')| ≤ 2 C(n, 1) B ‖y - y'‖ / r` for `y, y' ∈ ball x (r / 2)`. -/
theorem HarmonicOnNhd.abs_sub_le {x : E} {r B : ℝ} (hr : 0 < r)
    (hW : HarmonicOnNhd W (ball x r)) (hB : ∀ y ∈ ball x r, |W y| ≤ B) {y y' : E}
    (hy : y ∈ ball x (r / 2)) (hy' : y' ∈ ball x (r / 2)) :
    |W y - W y'| ≤ 2 * harmonicDerivConst (finrank ℝ E) 1 * B * ‖y - y'‖ / r := by
  have hsub : ∀ z ∈ ball x (r / 2), ball z (r / 2) ⊆ ball x r := fun z hz =>
    ball_subset_ball' (by rw [mem_ball] at hz; linarith)
  have hbound : ∀ z ∈ ball x (r / 2),
      ‖fderiv ℝ W z‖ ≤ 2 * harmonicDerivConst (finrank ℝ E) 1 * B / r := fun z hz => by
    refine (HarmonicOnNhd.norm_fderiv_le (by positivity) (hW.mono (hsub z hz))
      fun w hw => hB w (hsub z hz hw)).trans_eq ?_
    field_simp
  have h := (convex_ball x (r / 2)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (HarmonicAt.contDiffAt (n := 1)
      (hW z (ball_subset_ball (by linarith) hz))).differentiableAt one_ne_zero) hbound hy' hy
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end Estimates

/-! ### Weakly harmonic functions -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {W : E → ℝ}

/-- A function harmonic on the whole space is weakly harmonic on the whole space. -/
theorem HarmonicOnNhd.isWeakHarmonicOn_univ (h : HarmonicOnNhd W univ) :
    IsWeakHarmonicOn W univ μ := by
  intro φ hφ hφc _
  rw [integral_mul_laplacian_eq (contDiffOn_univ.1 h.contDiffOn) (hφ.of_le (by simp)) hφc]
  simp [HarmonicOnNhd.laplacian_eq_zero h (mem_univ _)]

/-- **Interior derivative estimates** for continuous weakly harmonic functions. -/
theorem IsWeakHarmonicOn.norm_iteratedFDeriv_le {x : E} {r B : ℝ} (hr : 0 < r)
    (hc : ContinuousOn W (ball x r)) (hW : IsWeakHarmonicOn W (ball x r) μ)
    (hB : ∀ y ∈ ball x r, |W y| ≤ B) (k : ℕ) :
    ‖iteratedFDeriv ℝ k W x‖ ≤ harmonicDerivConst (finrank ℝ E) k * B / r ^ k :=
  HarmonicOnNhd.norm_iteratedFDeriv_le hr (hW.harmonicOnNhd isOpen_ball hc) hB k

/-- **Interior Lipschitz estimate** for continuous weakly harmonic functions. -/
theorem IsWeakHarmonicOn.abs_sub_le {x : E} {r B : ℝ} (hr : 0 < r)
    (hc : ContinuousOn W (ball x r)) (hW : IsWeakHarmonicOn W (ball x r) μ)
    (hB : ∀ y ∈ ball x r, |W y| ≤ B) {y y' : E} (hy : y ∈ ball x (r / 2))
    (hy' : y' ∈ ball x (r / 2)) :
    |W y - W y'| ≤ 2 * harmonicDerivConst (finrank ℝ E) 1 * B * ‖y - y'‖ / r :=
  HarmonicOnNhd.abs_sub_le hr (hW.harmonicOnNhd isOpen_ball hc) hB hy hy'

end Weak

end SandpileBall
