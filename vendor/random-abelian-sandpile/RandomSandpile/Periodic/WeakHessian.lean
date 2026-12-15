/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/WeakHessian.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import SandpilePercolationBall.Continuum.HessianL2Mollify
import SandpilePercolationBall.Continuum.CellLemmaApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Algebra.Order.Chebyshev


set_option maxSynthPendingDepth 3

/-!
# The weak Hessian of a function with bounded Laplacian

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `W` be a `C¹` function on an open set `O` with `κ Δ W = -g` in the sense of distributions,
where `κ ≠ 0` and `g` is measurable and bounded almost everywhere on `O`.

Write `W_δ` for the mollification of `W` at scale `δ`. The main results are:

* `exists_hessian_limit`: there is one almost everywhere strongly measurable
  `H : E → E →L[ℝ] E →L[ℝ] ℝ`, vanishing off `O`, such that for every compact `K ⊆ O` the Hessians
  `D²W_δ` converge to `H` in `L²(K)` as `δ → 0` (see `IsL2LimitOn`); `IsL2LimitOn.tendsto_ball`
  gives the form on balls `B_ρ(X₀)` with `closedBall X₀ ρ ⊆ O`;
* `integral_mul_fderiv_fderiv_eq_of_isL2LimitOn`: `H` is the weak Hessian of `W`, that is
  `∫ W ∂ᵤ∂ᵥφ = ∫ H(u, v) φ` for every smooth test function `φ` with compact support in `O`;
* `hessian_limit_sub_quadratic_le`: the interior `L²` estimate of `interior_hessian_L2_le` holds
  for `H - D²Q`, for every `Q` of class `C³` with constant second differential.

The proof localizes `W` to a function of class `C¹` with compact support and truncates `g`
(`exists_model`). It shows that `D²W_δ - D²W_δ'` is Cauchy in `L²` on balls by applying the
interior estimate to `W_δ - W_δ'` (`hessian_sub_L2_le`), using that `g_δ → g` in `L²`
(`tendsto_setIntegral_sq_mollify_sub`) and `DW_δ → DW` uniformly
(`eventually_norm_fderiv_mollify_sub_le`). The limits on different balls agree almost everywhere
(`IsL2LimitOn.ae_eq`) and are glued along a countable cover. Convergence of the mollifications
almost everywhere is Lebesgue differentiation (`ae_tendsto_mollify`).
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Module
open scoped Convolution ENNReal

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable_bumpProfile {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun z : E => bumpProfile δ (‖z‖ ^ 2)) μ := by
  have h := (integrable_mollifier (μ := μ) hδ).const_mul (∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ)
  refine h.congr (Eventually.of_forall fun z => ?_)
  have hI := (integral_bumpProfile_pos μ hδ).ne'
  simp only [mollifier]
  field_simp

/-- The mollifier is bounded by a constant multiple of the reciprocal of the volume of the ball
of radius `δ`. -/
theorem exists_mollifier_le_div_measure :
    ∃ K : ℝ, 0 < K ∧ ∀ {δ : ℝ}, 0 < δ → ∀ y : E,
      mollifier μ δ y ≤ K / μ.real (closedBall (0 : E) δ) := by
  set s₀ := Real.smoothTransition (3 / 4) with hs₀
  have hs₀pos : 0 < s₀ := Real.smoothTransition.pos_of_pos (by norm_num)
  set m : ℝ := (1 / 2) ^ finrank ℝ E with hm
  have hmpos : 0 < m := by positivity
  refine ⟨1 / (s₀ * m), by positivity, fun {δ} hδ y => ?_⟩
  set I := ∫ z, bumpProfile δ (‖z‖ ^ 2) ∂μ with hI
  have hIpos : 0 < I := integral_bumpProfile_pos μ hδ
  have hvol : μ.real (closedBall (0 : E) (δ / 2)) = m * μ.real (closedBall (0 : E) δ) := by
    have h := Measure.addHaar_closedBall_mul μ (0 : E) (r := 1 / 2) (by norm_num) (s := δ) hδ.le
    simp only [Measure.real]
    rw [show δ / 2 = 1 / 2 * δ by ring, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hlow : s₀ * μ.real (closedBall (0 : E) (δ / 2)) ≤ I := by
    calc s₀ * μ.real (closedBall (0 : E) (δ / 2)) = ∫ z in closedBall (0 : E) (δ / 2), s₀ ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ z in closedBall (0 : E) (δ / 2), bumpProfile δ (‖z‖ ^ 2) ∂μ := by
          refine setIntegral_mono_on (integrableOn_const (by simp [measure_closedBall_lt_top.ne]))
            (integrable_bumpProfile hδ).integrableOn measurableSet_closedBall fun z hz => ?_
          rw [mem_closedBall_zero_iff] at hz
          rw [hs₀]
          unfold bumpProfile
          refine Real.smoothTransition.monotone ?_
          have : ‖z‖ ^ 2 / δ ^ 2 ≤ 1 / 4 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg z]
          linarith
      _ ≤ I := setIntegral_le_integral (integrable_bumpProfile hδ)
          (Eventually.of_forall fun z => bumpProfile_nonneg _ _)
  have hIge : s₀ * m * μ.real (closedBall (0 : E) δ) ≤ I := by
    rw [hvol] at hlow; linarith
  have hvolpos : 0 < μ.real (closedBall (0 : E) δ) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ hδ).ne' measure_closedBall_lt_top.ne
  simp only [mollifier]
  have hb : bumpProfile δ (‖y‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
  calc I⁻¹ * bumpProfile δ (‖y‖ ^ 2) ≤ I⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hIpos.le)
    _ = I⁻¹ := mul_one _
    _ ≤ (s₀ * m * μ.real (closedBall (0 : E) δ))⁻¹ :=
        inv_anti₀ (by positivity) hIge
    _ = 1 / (s₀ * m) / μ.real (closedBall (0 : E) δ) := by
        field_simp


omit [BorelSpace E] in
theorem locallyIntegrable_of_abs_le {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    LocallyIntegrable g μ := by
  intro x
  refine ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩
  exact Measure.integrableOn_of_bounded (M := M) measure_closedBall_lt_top.ne
    hg.aestronglyMeasurable (ae_of_all _ fun y => by simpa using hM y)

theorem abs_mollify_le {δ : ℝ} (hδ : 0 < δ) {g : E → ℝ} (hg : LocallyIntegrable g μ) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) (x : E) : |mollify μ δ g x| ≤ M := by
  have h := abs_mollify_sub_mollify_le hδ hg (locallyIntegrable_const (μ := μ) (0 : ℝ)) (x := x)
    (ε := M) (fun t _ => by simpa using hM (x - t))
  rwa [mollify_const hδ, sub_zero] at h

/-- The mollifications of a bounded measurable function converge to it in `L²` on every set of
finite measure. -/
theorem tendsto_setIntegral_sq_mollify_sub {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {S : Set E} (hS : μ S < ⊤) :
    Tendsto (fun δ => ∫ x in S, (mollify μ δ g x - g x) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hli := locallyIntegrable_of_abs_le (μ := μ) hg hM
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict S) (l := 𝓝[>] (0 : ℝ))
    (F := fun δ x => (mollify μ δ g x - g x) ^ 2) (f := fun _ => (0 : ℝ))
    (fun _ => (2 * M) ^ 2) ?_ ?_ (integrable_const _) ?_
  · simpa using h
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (((contDiff_mollify (n := 0) hδ hli).continuous.measurable.sub hg).pow_const
      2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_mollify_le hδ hli hM x
    have h2 := hM x
    have : |mollify μ δ g x - g x| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
    calc (mollify μ δ g x - g x) ^ 2 = |mollify μ δ g x - g x| ^ 2 := (sq_abs _).symm
      _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_tendsto_mollify hli] with x hx
    have := ((hx.sub_const (g x)).pow 2)
    simpa using this


/-- For a `C¹` function with compact support, the derivative falls on the function in a
mollification. -/
theorem fderiv_mollify_apply_of_hasCompactSupport {δ : ℝ} {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hc : HasCompactSupport W) (y v : E) :
    fderiv ℝ (mollify μ δ W) y v = mollify μ δ (fun t => fderiv ℝ W t v) y := by
  have hli : LocallyIntegrable (mollifier μ δ : E → ℝ) μ :=
    (continuous_mollifier δ).locallyIntegrable
  have h := hc.hasFDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hW hli y
  rw [mollify, h.fderiv, convolution_def, mollify, convolution_def,
    ContinuousLinearMap.integral_apply]
  · rfl
  · exact (hc.fderiv ℝ).convolutionExists_left _ (hW.continuous_fderiv one_ne_zero) hli y


/-- The gradients of the mollifications of a `C¹` function with compact support converge
uniformly. -/
theorem eventually_norm_fderiv_mollify_sub_le {W : E → ℝ} (hW : ContDiff ℝ 1 W)
    (hc : HasCompactSupport W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ W y‖ ≤ ε := by
  have hDc : Continuous (fderiv ℝ W) := hW.continuous_fderiv one_ne_zero
  have hu : UniformContinuous (fderiv ℝ W) :=
    (hc.fderiv ℝ).uniformContinuous_of_continuous hDc
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ y
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
  rw [sub_apply, fderiv_mollify_apply_of_hasCompactSupport hW hc]
  have hli : LocallyIntegrable (fun t => fderiv ℝ W t v) μ :=
    ((hDc.clm_apply continuous_const)).locallyIntegrable
  have := abs_mollify_sub_le hδ.1 hli (x := y) (ε := ε * ‖v‖) fun t ht => by
    rw [mem_closedBall_zero_iff] at ht
    have hd : dist (y - t) y < η := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact lt_of_le_of_lt ht hδ.2
    have := hηu hd
    rw [dist_eq_norm] at this
    calc |fderiv ℝ W (y - t) v - fderiv ℝ W y v|
        = ‖(fderiv ℝ W (y - t) - fderiv ℝ W y) v‖ := by
          rw [sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ W (y - t) - fderiv ℝ W y‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right this.le (norm_nonneg _)
  rw [← Real.norm_eq_abs] at this
  exact this


omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Transfer of a weak equation to a function that agrees with `W` on `U`, and a function that
agrees almost everywhere with `g` on `U`. -/
theorem IsWeakLaplacianEqOn.congr_of_subset {κ : ℝ} {W W' g g' : E → ℝ} {U O : Set E}
    (hUO : U ⊆ O) (h : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ)
    (hW : ∀ y ∈ U, W' y = W y) (hg : ∀ᵐ x ∂μ, x ∈ U → g' x = g x) :
    IsWeakLaplacianEqOn κ W' (fun X => -g' X) U μ := by
  intro φ hφ hc hsupp
  have h1 := h φ hφ hc (hsupp.trans hUO)
  refine Eq.trans (Eq.trans ?_ h1) ?_
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport φ
    · simp only [hW x (hsupp hx)]
    · simp [laplacian_eq_zero_of_notMem_tsupport hx]
  · refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    by_cases hxs : x ∈ tsupport φ
    · simp only [hx (hsupp hxs)]
    · simp [image_eq_zero_of_notMem_tsupport hxs]


omit [MeasurableSpace E] [BorelSpace E] in
/-- Localization: a `C¹` function on an open set `O` agrees, on a neighbourhood of a compact
`K ⊆ O`, with a `C¹` function with compact support on the whole space. -/
theorem exists_contDiff_hasCompactSupport_eqOn {O K : Set E} (hO : IsOpen O) (hK : IsCompact K)
    (hKO : K ⊆ O) {W : E → ℝ} (hW : ContDiffOn ℝ 1 W O) :
    ∃ η : ℝ, 0 < η ∧ cthickening (2 * η) K ⊆ O ∧ ∃ W' : E → ℝ, ContDiff ℝ 1 W' ∧
      HasCompactSupport W' ∧ ∀ y ∈ cthickening η K, W' y = W y := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
  have hηδ : δ / 2 < δ := by linarith
  have ht : cthickening (δ / 2) K ⊆ thickening δ K := cthickening_subset_thickening' hδ hηδ K
  obtain ⟨f, hf, -, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := δ) (E := K)) isClosed_cthickening ht
  have hts : tsupport f ⊆ cthickening δ K := by
    rw [tsupport, hfs]; exact closure_thickening_subset_cthickening _ _
  have hfc : HasCompactSupport f :=
    (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport f) hts
  refine ⟨δ / 2, by positivity, by rwa [mul_div_cancel₀ _ two_ne_zero], fun y => f y * W y,
    ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact (hf.contDiffAt).mul (hW.contDiffAt (hO.mem_nhds hy))
    · have hy' : y ∉ tsupport f := fun h => hy (hsub (hts h))
      have : (fun y => f y * W y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hy'] with z hz
        simp [image_eq_zero_of_notMem_tsupport hz]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · exact hfc.mul_right
  · intro y hy
    simp [(hf1 y).1 hy]

section HilbertSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The squared Hilbert–Schmidt norm of a bilinear form, computed in an orthonormal basis. -/
noncomputable def hsNormSq (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E →L[ℝ] ℝ) : ℝ :=
  ∑ i, ∑ j, T (b i) (b j) ^ 2

theorem hsNormSq_nonneg (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E →L[ℝ] ℝ) :
    0 ≤ hsNormSq b T :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hsNormSq_le (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E →L[ℝ] ℝ) :
    hsNormSq b T ≤ (Fintype.card ι) ^ 2 * ‖T‖ ^ 2 := by
  have h : ∀ i j, T (b i) (b j) ^ 2 ≤ ‖T‖ ^ 2 := fun i j => by
    have h1 : ‖T (b i) (b j)‖ ≤ ‖T (b i)‖ * ‖b j‖ := (T (b i)).le_opNorm _
    have h2 : ‖T (b i)‖ ≤ ‖T‖ * ‖b i‖ := T.le_opNorm _
    rw [b.orthonormal.1 i] at h2
    rw [b.orthonormal.1 j] at h1
    have h3 : |T (b i) (b j)| ≤ ‖T‖ := by
      rw [← Real.norm_eq_abs]; linarith
    calc T (b i) (b j) ^ 2 = |T (b i) (b j)| ^ 2 := (sq_abs _).symm
      _ ≤ ‖T‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  calc hsNormSq b T ≤ ∑ _i : ι, ∑ _j : ι, ‖T‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j
    _ = (Fintype.card ι) ^ 2 * ‖T‖ ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]; ring

theorem opNorm_sq_le_hsNormSq (b : OrthonormalBasis ι ℝ E) (T : E →L[ℝ] E →L[ℝ] ℝ) :
    ‖T‖ ^ 2 ≤ (Fintype.card ι) ^ 2 * hsNormSq b T := by
  set A := ∑ i, ∑ j, |T (b i) (b j)| with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hT : ‖T‖ ≤ A := by
    refine ContinuousLinearMap.opNorm_le_bound _ hA0 fun u => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h1 : ∀ (S : E →L[ℝ] ℝ) (w : E), S w = ∑ j, inner ℝ (b j) w * S (b j) := by
      intro S w
      conv_lhs => rw [← b.sum_repr' w]
      simp
    have key : T u v = ∑ i, ∑ j, inner ℝ (b i) u * inner ℝ (b j) v * T (b i) (b j) := by
      have h2 : T u v = ∑ i, inner ℝ (b i) u * T (b i) v := by
        conv_lhs => rw [← b.sum_repr' u]
        simp
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h1 (T (b i)) v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [Real.norm_eq_abs, key]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, inner ℝ (b i) u * inner ℝ (b j) v * T (b i) (b j)|
        ≤ ∑ i, ∑ j, ‖u‖ * ‖v‖ * |T (b i) (b j)| := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |inner ℝ (b i) u| ≤ ‖u‖ := by
            simpa [b.orthonormal.1 i] using abs_real_inner_le_norm (b i) u
          have h2 : |inner ℝ (b j) v| ≤ ‖v‖ := by
            simpa [b.orthonormal.1 j] using abs_real_inner_le_norm (b j) v
          exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _))
            (abs_nonneg _)
      _ = A * ‖u‖ * ‖v‖ := by
          simp only [hA, ← Finset.mul_sum]; ring
  have hsq : A ^ 2 ≤ (Fintype.card ι) ^ 2 * hsNormSq b T := by
    have h1 : ∀ i, (∑ j, |T (b i) (b j)|) ^ 2 ≤ Fintype.card ι * ∑ j, T (b i) (b j) ^ 2 := by
      intro i
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
        (f := fun j => |T (b i) (b j)|)
      simpa [sq_abs, Finset.card_univ] using this
    have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i => ∑ j, |T (b i) (b j)|)
    calc A ^ 2 ≤ Fintype.card ι * ∑ i, (∑ j, |T (b i) (b j)|) ^ 2 := by
          simpa [Finset.card_univ] using h2
      _ ≤ Fintype.card ι * ∑ i, (Fintype.card ι * ∑ j, T (b i) (b j) ^ 2) := by
          gcongr with i hi; exact h1 i
      _ = (Fintype.card ι) ^ 2 * hsNormSq b T := by
          simp only [hsNormSq, ← Finset.mul_sum]; ring
  calc ‖T‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hT 2
    _ ≤ _ := hsq

end HilbertSchmidt


section Hessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The Hessian `D²(W_δ)(y)` of the mollification of `W`. -/
noncomputable def hessMollify (μ : Measure E) (δ : ℝ) (W : E → ℝ) (y : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (mollify μ δ W)) y

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem fderiv_fderiv_sub_of_contDiff {a a' : E → ℝ} (ha : ContDiff ℝ 3 a) (ha' : ContDiff ℝ 3 a')
    (y : E) :
    fderiv ℝ (fderiv ℝ (fun z => a z - a' z)) y =
      fderiv ℝ (fderiv ℝ a) y - fderiv ℝ (fderiv ℝ a') y := by
  have h1 : fderiv ℝ (fun z => a z - a' z) = fun z => fderiv ℝ a z - fderiv ℝ a' z := by
    funext z
    exact fderiv_fun_sub (ha.differentiable (by norm_num) z) (ha'.differentiable (by norm_num) z)
  have h2 : ∀ {f : E → ℝ}, ContDiff ℝ 3 f → DifferentiableAt ℝ (fderiv ℝ f) y := fun hf =>
    ((hf.fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) y
  rw [h1]
  exact fderiv_fun_sub (h2 ha) (h2 ha')

/-- **Cauchy estimate for the Hessians of mollifications.** -/
theorem hessian_sub_L2_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OrthonormalBasis ι ℝ E) {κ δ δ' r : ℝ} {W g : E → ℝ} {U : Set E}
      (x : E), IsWeakLaplacianEqOn κ W (fun X => -g X) U μ → LocallyIntegrable W μ → κ ≠ 0 →
      0 < δ → 0 < δ' → 0 < r →
      (∀ y ∈ ball x (2 * r), closedBall y δ ⊆ U ∧ closedBall y δ' ⊆ U) →
      ∫ y in ball x r, hsNormSq b (hessMollify μ δ W y - hessMollify μ δ' W y) ∂μ ≤
        C * ((∫ y in ball x (2 * r), (mollify μ δ g y - mollify μ δ' g y) ^ 2 ∂μ) / κ ^ 2 +
          (∫ y in ball x (2 * r),
            ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ (mollify μ δ' W) y‖ ^ 2 ∂μ) / r ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := interior_hessian_L2_le (μ := μ) (ι := ι) (E := E)
  refine ⟨C, hC0, fun b κ δ δ' r W g U x hweak hW hκ hδ hδ' hr hU => ?_⟩
  have ha : ContDiff ℝ 3 (mollify μ δ W) := contDiff_mollify hδ hW
  have ha' : ContDiff ℝ 3 (mollify μ δ' W) := contDiff_mollify hδ' hW
  have hv : ContDiff ℝ 3 (fun z => mollify μ δ W z - mollify μ δ' W z) := ha.sub ha'
  have h := hC b 0 x hr hv
  have hfd : ∀ z, fderiv ℝ (fun z => mollify μ δ W z - mollify μ δ' W z) z =
      fderiv ℝ (mollify μ δ W) z - fderiv ℝ (mollify μ δ' W) z := fun z =>
    fderiv_fun_sub (ha.differentiable (by norm_num) z) (ha'.differentiable (by norm_num) z)
  have hL : ∫ y in ball x r, hsNormSq b (hessMollify μ δ W y - hessMollify μ δ' W y) ∂μ =
      ∫ y in ball x r, ∑ i, ∑ j,
        fderiv ℝ (fderiv ℝ (fun z => mollify μ δ W z - mollify μ δ' W z)) y (b i) (b j) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [fderiv_fderiv_sub_of_contDiff ha ha' y]
    rfl
  have hΔ : ∫ y in ball x (2 * r), Laplacian.laplacian
      (fun z => mollify μ δ W z - mollify μ δ' W z) y ^ 2 ∂μ =
      (∫ y in ball x (2 * r), (mollify μ δ g y - mollify μ δ' g y) ^ 2 ∂μ) / κ ^ 2 := by
    rw [← integral_div]
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have h1 := hweak.laplacian_mollify_eq hW hδ (hU y hy).1
    have h2 := hweak.laplacian_mollify_eq hW hδ' (hU y hy).2
    have h3 : Laplacian.laplacian (fun z => mollify μ δ W z - mollify μ δ' W z) y =
        Δ (mollify μ δ W) y - Δ (mollify μ δ' W) y := by
      rw [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E),
        fderiv_fderiv_sub_of_contDiff ha ha' y,
        laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E),
        laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E), ← Finset.sum_sub_distrib]
      rfl
    rw [eq_div_iff (pow_ne_zero 2 hκ), h3]
    have : κ * (Δ (mollify μ δ W) y - Δ (mollify μ δ' W) y) =
        -(mollify μ δ g y - mollify μ δ' g y) := by
      rw [mul_sub, h1, h2]; ring
    calc (Δ (mollify μ δ W) y - Δ (mollify μ δ' W) y) ^ 2 * κ ^ 2
        = (κ * (Δ (mollify μ δ W) y - Δ (mollify μ δ' W) y)) ^ 2 := by ring
      _ = _ := by rw [this, neg_sq]
  rw [hL]
  simp only [hfd, sub_zero] at h
  rw [hΔ] at h
  exact h

end Hessian


section LpLimit

variable {α V : Type*} [MeasurableSpace α] {ν : Measure α} [NormedAddCommGroup V]

theorem lp_two_norm_sq (f : Lp V 2 ν) : ‖f‖ ^ 2 = ∫ y, ‖f y‖ ^ 2 ∂ν := by
  have hf := Lp.memLp f
  rw [Lp.norm_def, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ => by positivity)]
  norm_num

variable [CompleteSpace V]

/-- **Completeness of `L²`, in the form used for the Hessians.** Let `F δ` be a family of
functions in `L²(ν)` for `0 < δ < δ₁` which is Cauchy in `L²` as `δ → 0⁺`. Then there is
`H ∈ L²(ν)` with `∫ ‖F δ - H‖² → 0`. -/
theorem exists_memLp_tendsto_integral_norm_sq {F : ℝ → α → V} {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hF : ∀ δ ∈ Ioo 0 δ₁, MemLp (F δ) 2 ν)
    (hcauchy : ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ δ' ∈ Ioo 0 δ₀,
      ∫ y, ‖F δ y - F δ' y‖ ^ 2 ∂ν ≤ ε) :
    ∃ H : α → V, MemLp H 2 ν ∧
      Tendsto (fun δ => ∫ y, ‖F δ y - H y‖ ^ 2 ∂ν) (𝓝[>] 0) (𝓝 0) := by
  have hint : ∀ {f : α → V}, MemLp f 2 ν → Integrable (fun y => ‖f y‖ ^ 2) ν := fun {f} hf => by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hsq : ∀ (a b c : V), ‖a - c‖ ^ 2 ≤ 2 * ‖a - b‖ ^ 2 + 2 * ‖b - c‖ ^ 2 := fun a b c => by
    have := norm_sub_le_norm_sub_add_norm_sub a b c
    nlinarith [sq_nonneg (‖a - b‖ - ‖b - c‖), norm_nonneg (a - c)]
  set δs : ℕ → ℝ := fun k => δ₁ / (k + 2) with hδs
  have hδs_mem : ∀ k, δs k ∈ Ioo 0 δ₁ := fun k => ⟨by positivity, by
    rw [hδs]; dsimp only
    rw [div_lt_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩
  set G : ℕ → Lp V 2 ν := fun k => (hF _ (hδs_mem k)).toLp (F (δs k)) with hG
  have hGdiff : ∀ (L' : Lp V 2 ν) k, ‖G k - L'‖ ^ 2 = ∫ y, ‖F (δs k) y - L' y‖ ^ 2 ∂ν := by
    intro L' k
    rw [lp_two_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (G k) L', (hF _ (hδs_mem k)).coeFn_toLp] with y h1 h2
    rw [h1, Pi.sub_apply, h2]
  have hδs_tendsto : Tendsto δs atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => δ₁ * (((k : ℝ) + 2))⁻¹) atTop (𝓝 (δ₁ * 0)) :=
      (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)).const_mul δ₁
    simpa [hδs, div_eq_mul_inv] using this
  have hcs : CauchySeq G := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀, hc⟩ := hcauchy (ε ^ 2 / 2) (by positivity)
    obtain ⟨N, hN⟩ := (hδs_tendsto.eventually (Iio_mem_nhds hδ₀)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm' := hN m hm
    have hn' := hN n hn
    have h1 : ‖G m - G n‖ ^ 2 ≤ ε ^ 2 / 2 := by
      rw [lp_two_norm_sq]
      calc ∫ y, ‖(G m - G n) y‖ ^ 2 ∂ν = ∫ y, ‖F (δs m) y - F (δs n) y‖ ^ 2 ∂ν := by
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (G m) (G n), (hF _ (hδs_mem m)).coeFn_toLp,
              (hF _ (hδs_mem n)).coeFn_toLp] with y h1 h2 h3
            rw [h1, Pi.sub_apply, h2, h3]
        _ ≤ ε ^ 2 / 2 := hc _ ⟨(hδs_mem m).1, hm'⟩ _ ⟨(hδs_mem n).1, hn'⟩
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [sq_nonneg ε])
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have hLt : Tendsto (fun k => ∫ y, ‖F (δs k) y - L y‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    have := ((tendsto_iff_norm_sub_tendsto_zero.1 hL).pow 2)
    simp only [zero_pow two_ne_zero] at this
    simpa [hGdiff] using this
  refine ⟨L, Lp.memLp L, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hc⟩ := hcauchy (ε / 8) (by positivity)
  obtain ⟨k, hk1, hk2⟩ := ((hδs_tendsto.eventually (Iio_mem_nhds hδ₀)).and
    (hLt.eventually (Iio_mem_nhds (show (0 : ℝ) < ε / 8 by positivity)))).exists
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδpos hδd => ?_⟩
  rw [mem_Ioi] at hδpos
  rw [Real.dist_eq, sub_zero] at hδd ⊢
  have hδ' : δ < δ₀ ∧ δ < δ₁ := by
    rw [abs_of_pos hδpos] at hδd
    exact lt_min_iff.1 hδd
  have hFδ : MemLp (F δ) 2 ν := hF δ ⟨hδpos, hδ'.2⟩
  have hFk : MemLp (F (δs k)) 2 ν := hF _ (hδs_mem k)
  have hnn : 0 ≤ ∫ y, ‖F δ y - L y‖ ^ 2 ∂ν := integral_nonneg fun _ => by positivity
  rw [abs_of_nonneg hnn]
  have i1 : Integrable (fun y => 2 * ‖F δ y - F (δs k) y‖ ^ 2) ν := by
    simpa using (hint (hFδ.sub hFk)).const_mul 2
  have i2 : Integrable (fun y => 2 * ‖F (δs k) y - L y‖ ^ 2) ν := by
    simpa using (hint (hFk.sub (Lp.memLp L))).const_mul 2
  calc ∫ y, ‖F δ y - L y‖ ^ 2 ∂ν
      ≤ ∫ y, (2 * ‖F δ y - F (δs k) y‖ ^ 2 + 2 * ‖F (δs k) y - L y‖ ^ 2) ∂ν :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          (i1.add i2)
          (ae_of_all _ fun y => hsq _ _ _)
    _ = 2 * ∫ y, ‖F δ y - F (δs k) y‖ ^ 2 ∂ν + 2 * ∫ y, ‖F (δs k) y - L y‖ ^ 2 ∂ν := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
    _ < ε := by
        have h1 := hc δ ⟨hδpos, hδ'.1⟩ (δs k) ⟨(hδs_mem k).1, hk1⟩
        have h2 : ∫ y, ‖F (δs k) y - L y‖ ^ 2 ∂ν < ε / 8 := hk2
        linarith

end LpLimit


section Ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mollify_congr_of_eqOn {δ : ℝ} (hδ : 0 < δ) {f f' : E → ℝ} {z : E}
    (h : ∀ t ∈ closedBall z δ, f t = f' t) : mollify μ δ f z = mollify μ δ f' z := by
  rw [mollify_apply, mollify_apply]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  by_cases ht : t ∈ closedBall z δ
  · rw [h t ht]
  · rw [mem_closedBall, not_le, dist_comm, dist_eq_norm] at ht
    rw [mollifier_eq_zero hδ ht.le, mul_zero, mul_zero]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem eqOn_hessMollify_of_eqOn {δ : ℝ} {f f' : E → ℝ} {S : Set E} (hS : IsOpen S)
    (h : ∀ z ∈ S, mollify μ δ f z = mollify μ δ f' z) {y : E} (hy : y ∈ S) :
    fderiv ℝ (mollify μ δ f) y = fderiv ℝ (mollify μ δ f') y ∧
      hessMollify μ δ f y = hessMollify μ δ f' y := by
  have h1 : mollify μ δ f =ᶠ[𝓝 y] mollify μ δ f' :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hy) h
  have h2 : fderiv ℝ (mollify μ δ f) =ᶠ[𝓝 y] fderiv ℝ (mollify μ δ f') := by
    filter_upwards [hS.mem_nhds hy] with z hz
    exact (Filter.eventuallyEq_of_mem (hS.mem_nhds hz) h).fderiv_eq
  exact ⟨h1.fderiv_eq, h2.fderiv_eq⟩


/-- Elementary arithmetic for the Cauchy estimate. -/
theorem exists_small_bound {c κ r V ε : ℝ} (hc : 0 ≤ c) (hκ : κ ≠ 0) (hr : 0 < r) (hV : 0 ≤ V)
    (hε : 0 < ε) :
    ∃ θ > 0, ∃ ε₁ > 0, ∀ A B : ℝ, A ≤ 4 * θ → B ≤ V * (2 * ε₁) ^ 2 →
      c * (A / κ ^ 2 + B / r ^ 2) ≤ ε := by
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨ε * κ ^ 2 / (8 * (c + 1)), by positivity,
    min 1 (r ^ 2 * ε / (8 * (c * V + 1))), by positivity, fun A B hA hB => ?_⟩
  set ε₁ := min 1 (r ^ 2 * ε / (8 * (c * V + 1))) with hε₁
  have h1 : ε₁ ≤ 1 := min_le_left _ _
  have h2 : ε₁ ≤ r ^ 2 * ε / (8 * (c * V + 1)) := min_le_right _ _
  have h0 : 0 < ε₁ := by positivity
  have hcV : 0 < c * V + 1 := by positivity
  have hc1 : 0 < c + 1 := by positivity
  have hA' : c * (A / κ ^ 2) ≤ ε / 2 := by
    have : A / κ ^ 2 ≤ ε / (2 * (c + 1)) := by
      rw [div_le_iff₀ hκ2]
      calc A ≤ 4 * (ε * κ ^ 2 / (8 * (c + 1))) := hA
        _ = ε / (2 * (c + 1)) * κ ^ 2 := by field_simp; ring
    calc c * (A / κ ^ 2) ≤ c * (ε / (2 * (c + 1))) := mul_le_mul_of_nonneg_left this hc
      _ ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  have hB' : c * (B / r ^ 2) ≤ ε / 2 := by
    have hsq : ε₁ ^ 2 ≤ ε₁ := by nlinarith
    have : B / r ^ 2 ≤ 4 * V * ε₁ / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ hr2.le
      calc B ≤ V * (2 * ε₁) ^ 2 := hB
        _ = 4 * V * ε₁ ^ 2 := by ring
        _ ≤ 4 * V * ε₁ := by gcongr
    have h3 : 4 * V * ε₁ / r ^ 2 ≤ 4 * V * (ε / (8 * (c * V + 1))) := by
      rw [div_le_iff₀ hr2]
      calc 4 * V * ε₁ ≤ 4 * V * (r ^ 2 * ε / (8 * (c * V + 1))) := by gcongr
        _ = 4 * V * (ε / (8 * (c * V + 1))) * r ^ 2 := by ring
    calc c * (B / r ^ 2) ≤ c * (4 * V * (ε / (8 * (c * V + 1)))) :=
          mul_le_mul_of_nonneg_left (this.trans h3) hc
      _ = ε / 2 * (c * V / (c * V + 1)) := by field_simp; ring
      _ ≤ ε / 2 := by
        have : c * V / (c * V + 1) ≤ 1 := by
          rw [div_le_one hcV]; linarith
        nlinarith
  calc c * (A / κ ^ 2 + B / r ^ 2) = c * (A / κ ^ 2) + c * (B / r ^ 2) := by ring
    _ ≤ ε := by linarith


omit [μ.IsAddHaarMeasure] in
/-- A model for the data near a compact set `K ⊆ O`: a `C¹` function with compact support and a
bounded measurable function which satisfy the weak equation on a neighbourhood of `K` and agree
with `W` and `g` there. -/
theorem exists_model {O K : Set E} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {κ M : ℝ} {W g : E → ℝ} (hM0 : 0 ≤ M) (hW : ContDiffOn ℝ 1 W O) (hg : Measurable g)
    (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (hM : ∀ᵐ x ∂μ, x ∈ O → |g x| ≤ M) :
    ∃ η : ℝ, 0 < η ∧ ∃ W' g' : E → ℝ, ContDiff ℝ 1 W' ∧ HasCompactSupport W' ∧ Measurable g' ∧
      (∀ x, |g' x| ≤ M) ∧ IsWeakLaplacianEqOn κ W' (fun X => -g' X) (thickening η K) μ ∧
      (∀ y ∈ cthickening η K, W' y = W y) ∧ (∀ᵐ x ∂μ, x ∈ thickening η K → g' x = g x) := by
  obtain ⟨η, hη, hsub, W', hW'1, hW'c, hW'eq⟩ :=
    exists_contDiff_hasCompactSupport_eqOn hO hK hKO hW
  have hUO : thickening η K ⊆ O := fun y hy => hsub
    (cthickening_mono (by linarith) K (thickening_subset_cthickening η K hy))
  refine ⟨η, hη, W', (thickening η K).indicator fun x => max (-M) (min M (g x)), hW'1, hW'c,
    (measurable_const.max (measurable_const.min hg)).indicator isOpen_thickening.measurableSet,
    fun x => ?_, ?_, hW'eq, ?_⟩
  · by_cases hx : x ∈ thickening η K
    · rw [indicator_of_mem hx, abs_le]
      constructor
      · exact le_max_left _ _
      · exact max_le (by linarith) (min_le_left _ _)
    · rw [indicator_of_notMem hx]; simpa using hM0
  · refine hweak.congr_of_subset hUO (fun y hy => hW'eq y (thickening_subset_cthickening η K hy)) ?_
    filter_upwards [hM] with x hx hxU
    rw [indicator_of_mem hxU]
    have := hx (hUO hxU)
    rw [abs_le] at this
    rw [min_eq_right this.2, max_eq_right this.1]
  · filter_upwards [hM] with x hx hxU
    rw [indicator_of_mem hxU]
    have := hx (hUO hxU)
    rw [abs_le] at this
    rw [min_eq_right this.2, max_eq_right this.1]


theorem integrableOn_ball_of_continuous {f : E → ℝ} (hf : Continuous f) (x : E) (r : ℝ) :
    IntegrableOn f (ball x r) μ :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall

theorem integrableOn_sq_mollify_sub {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {δ : ℝ} (hδ : 0 < δ) (x : E) (r : ℝ) :
    IntegrableOn (fun y => (mollify μ δ g y - g y) ^ 2) (ball x r) μ := by
  have hli := locallyIntegrable_of_abs_le (μ := μ) hg hM
  refine Measure.integrableOn_of_bounded (M := (2 * M) ^ 2) measure_ball_lt_top.ne
    ((((contDiff_mollify (n := 0) hδ hli).continuous.measurable.sub hg).pow_const
      2).aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  have h1 := abs_mollify_le hδ hli hM y
  have h2 := hM y
  have : |mollify μ δ g y - g y| ≤ 2 * M := (abs_sub _ _).trans (by linarith)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (mollify μ δ g y - g y) ^ 2 = |mollify μ δ g y - g y| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2

omit [μ.IsAddHaarMeasure] in
theorem continuous_hessMollify {δ : ℝ} (hδ : 0 < δ) {W : E → ℝ} (hW : LocallyIntegrable W μ) :
    Continuous (hessMollify μ δ W) := by
  have ha : ContDiff ℝ 2 (mollify μ δ W) := contDiff_mollify hδ hW
  exact (ha.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_hsNormSq_sub {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {T T' : E → E →L[ℝ] E →L[ℝ] ℝ} (hT : Continuous T) (hT' : Continuous T') :
    Continuous fun y => hsNormSq b (T y - T' y) := by
  unfold hsNormSq
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  simp only [sub_apply]
  exact ((((hT.clm_apply continuous_const).clm_apply continuous_const).sub
    ((hT'.clm_apply continuous_const).clm_apply continuous_const))).pow 2

/-- **Cauchy property of the Hessians of the mollifications of the model.** -/
theorem exists_hessian_cauchy {κ M η r : ℝ} {W g : E → ℝ} {U : Set E} {x : E} (hκ : κ ≠ 0)
    (hr : 0 < r) (hW1 : ContDiff ℝ 1 W) (hWc : HasCompactSupport W) (hgm : Measurable g)
    (hgM : ∀ y, |g y| ≤ M) (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) U μ)
    (hU : ∀ y ∈ ball x (2 * r), ∀ δ, 0 < δ → δ < η → closedBall y δ ⊆ U) (hη : 0 < η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u > 0, ∀ δ ∈ Ioo 0 u, ∀ δ' ∈ Ioo 0 u,
      ∫ y in ball x r, ‖hessMollify μ δ W y - hessMollify μ δ' W y‖ ^ 2 ∂μ ≤ ε := by
  have hli : LocallyIntegrable W μ := hW1.continuous.locallyIntegrable
  set b := stdOrthonormalBasis ℝ E
  obtain ⟨C, hC0, hC⟩ := hessian_sub_L2_le (μ := μ) (ι := Fin (finrank ℝ E))
  set c : ℝ := ((Fintype.card (Fin (finrank ℝ E)) : ℝ)) ^ 2 * C with hcdef
  have hc : 0 ≤ c := by positivity
  set V := μ.real (ball x (2 * r)) with hVdef
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  obtain ⟨θ, hθ, ε₁, hε₁, hsmall⟩ := exists_small_bound hc hκ hr hV hε
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < η ∧
      ∫ y in ball x (2 * r), (mollify μ δ g y - g y) ^ 2 ∂μ < θ := by
    have h := tendsto_setIntegral_sq_mollify_sub (μ := μ) hgm hgM (S := ball x (2 * r))
      measure_ball_lt_top
    exact ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds).and
      ((tendsto_order.1 h).2 θ hθ)
  have e2 := eventually_norm_fderiv_mollify_sub_le (μ := μ) hW1 hWc hε₁
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (e1.and e2)
  refine ⟨u, hu, fun δ hδ δ' hδ' => ?_⟩
  obtain ⟨⟨hδη, hδg⟩, hδD⟩ := hsub hδ
  obtain ⟨⟨hδ'η, hδ'g⟩, hδ'D⟩ := hsub hδ'
  have hF := continuous_hessMollify hδ.1 hli
  have hF' := continuous_hessMollify hδ'.1 hli
  have key := hC b x hweak hli hκ hδ.1 hδ'.1 hr
    (fun y hy => ⟨hU y hy δ hδ.1 hδη, hU y hy δ' hδ'.1 hδ'η⟩)
  have hA : ∫ y in ball x (2 * r), (mollify μ δ g y - mollify μ δ' g y) ^ 2 ∂μ ≤ 4 * θ := by
    have i1 := integrableOn_sq_mollify_sub (μ := μ) hgm hgM hδ.1 x (2 * r)
    have i2 := integrableOn_sq_mollify_sub (μ := μ) hgm hgM hδ'.1 x (2 * r)
    calc ∫ y in ball x (2 * r), (mollify μ δ g y - mollify μ δ' g y) ^ 2 ∂μ
        ≤ ∫ y in ball x (2 * r), (2 * (mollify μ δ g y - g y) ^ 2 +
            2 * (mollify μ δ' g y - g y) ^ 2) ∂μ :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
            ((i1.const_mul 2).add (i2.const_mul 2))
            (ae_of_all _ fun y => by nlinarith [sq_nonneg (mollify μ δ g y - g y +
              (mollify μ δ' g y - g y))])
      _ = 2 * ∫ y in ball x (2 * r), (mollify μ δ g y - g y) ^ 2 ∂μ +
          2 * ∫ y in ball x (2 * r), (mollify μ δ' g y - g y) ^ 2 ∂μ := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul,
            integral_const_mul]
      _ ≤ 4 * θ := by linarith
  have hB : ∫ y in ball x (2 * r), ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ (mollify μ δ' W) y‖ ^ 2 ∂μ
      ≤ V * (2 * ε₁) ^ 2 := by
    have hfin : IsFiniteMeasure (μ.restrict (ball x (2 * r))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    calc ∫ y in ball x (2 * r), ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ (mollify μ δ' W) y‖ ^ 2 ∂μ
        ≤ ∫ y in ball x (2 * r), (2 * ε₁) ^ 2 ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
            (integrable_const _) (ae_of_all _ fun y => ?_)
          have h1 := hδD y
          have h2 := hδ'D y
          have : ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ (mollify μ δ' W) y‖ ≤ 2 * ε₁ := by
            calc _ = ‖(fderiv ℝ (mollify μ δ W) y - fderiv ℝ W y) -
                  (fderiv ℝ (mollify μ δ' W) y - fderiv ℝ W y)‖ := by congr 1; abel
              _ ≤ _ := (norm_sub_le _ _).trans (by linarith)
          exact pow_le_pow_left₀ (norm_nonneg _) this 2
      _ = V * (2 * ε₁) ^ 2 := by rw [setIntegral_const, smul_eq_mul]
  calc ∫ y in ball x r, ‖hessMollify μ δ W y - hessMollify μ δ' W y‖ ^ 2 ∂μ
      ≤ ∫ y in ball x r, ((Fintype.card (Fin (finrank ℝ E)) : ℝ) ^ 2 *
          hsNormSq b (hessMollify μ δ W y - hessMollify μ δ' W y)) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          ((integrableOn_ball_of_continuous (continuous_hsNormSq_sub b hF hF') x r).const_mul _)
          (ae_of_all _ fun y => opNorm_sq_le_hsNormSq b _)
    _ = ((Fintype.card (Fin (finrank ℝ E)) : ℝ) ^ 2) *
          ∫ y in ball x r, hsNormSq b (hessMollify μ δ W y - hessMollify μ δ' W y) ∂μ := by
        rw [integral_const_mul]
    _ ≤ ((Fintype.card (Fin (finrank ℝ E)) : ℝ) ^ 2) * (C * _) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = c * _ := by rw [hcdef]; ring
    _ ≤ ε := hsmall _ _ hA hB


theorem memLp_hessMollify_restrict_ball {δ : ℝ} (hδ : 0 < δ) {W : E → ℝ}
    (hW : LocallyIntegrable W μ) (x : E) (r : ℝ) :
    MemLp (hessMollify μ δ W) 2 (μ.restrict (ball x r)) := by
  have hfin : IsFiniteMeasure (μ.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hc := continuous_hessMollify hδ hW
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (f := hessMollify μ δ W) hc.continuousOn
  refine MemLp.of_bound (f := hessMollify μ δ W) hc.aestronglyMeasurable B ?_
  exact (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy =>
    hB y (ball_subset_closedBall hy))

/-- **The Hessians of the mollifications converge in `L²` on a ball.** If `κ Δ W = -g` weakly
on `O` with `W` of class `C¹` and `g` bounded, and `closedBall x (2r) ⊆ O`, then the Hessians of
the mollifications `W_δ` converge in `L²(B_r(x))` as `δ → 0⁺`. -/
theorem exists_hessian_tendsto_ball {O : Set E} (hO : IsOpen O) {κ M : ℝ} (hκ : κ ≠ 0)
    {W g : E → ℝ} (hM0 : 0 ≤ M) (hW : ContDiffOn ℝ 1 W O) (hg : Measurable g)
    (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (hM : ∀ᵐ x ∂μ, x ∈ O → |g x| ≤ M)
    {x : E} {r : ℝ} (hr : 0 < r) (hxO : closedBall x (2 * r) ⊆ O) :
    ∃ H : E → E →L[ℝ] E →L[ℝ] ℝ, MemLp H 2 (μ.restrict (ball x r)) ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), MemLp (hessMollify μ δ W) 2 (μ.restrict (ball x r))) ∧
      Tendsto (fun δ => ∫ y in ball x r, ‖hessMollify μ δ W y - H y‖ ^ 2 ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨η, hη, W', g', hW'1, hW'c, hg'm, hg'M, hweak', hW'eq, -⟩ :=
    exists_model hO (isCompact_closedBall x (2 * r)) hxO hM0 hW hg hweak hM
  have hli : LocallyIntegrable W' μ := hW'1.continuous.locallyIntegrable
  have hball : ∀ z ∈ closedBall x (2 * r), ∀ δ, δ < η → closedBall z δ ⊆
      thickening η (closedBall x (2 * r)) := fun z hz δ hδη t ht =>
    mem_thickening_iff.2 ⟨z, hz, lt_of_le_of_lt (mem_closedBall.1 ht) hδη⟩
  have hU : ∀ y ∈ ball x (2 * r), ∀ δ, 0 < δ → δ < η → closedBall y δ ⊆
      thickening η (closedBall x (2 * r)) := fun y hy δ _ hδη =>
    hball y (ball_subset_closedBall hy) δ hδη
  have hid : ∀ δ, 0 < δ → δ < η → ∀ y ∈ ball x (2 * r),
      hessMollify μ δ W y = hessMollify μ δ W' y := by
    intro δ hδ hδη y hy
    refine (eqOn_hessMollify_of_eqOn (f := W) (f' := W') isOpen_ball (fun z hz =>
      mollify_congr_of_eqOn hδ fun t ht => ?_) hy).2
    exact (hW'eq t (thickening_subset_cthickening _ _
      (hball z (ball_subset_closedBall hz) δ hδη ht))).symm
  obtain ⟨H, hHmem, hHt⟩ := exists_memLp_tendsto_integral_norm_sq
    (ν := μ.restrict (ball x r)) (F := fun δ y => hessMollify μ δ W' y) hη
    (fun δ hδ => memLp_hessMollify_restrict_ball hδ.1 hli x r)
    (fun ε hε => by
      obtain ⟨u, hu, h⟩ := exists_hessian_cauchy (x := x) (η := η) hκ hr hW'1 hW'c hg'm hg'M
        hweak' hU hη hε
      exact ⟨u, hu, h⟩)
  have hae : ∀ δ, 0 < δ → δ < η → ∀ᵐ y ∂(μ.restrict (ball x r)),
      hessMollify μ δ W y = hessMollify μ δ W' y := fun δ hδ hδη =>
    (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy =>
      hid δ hδ hδη y (ball_subset_ball (by linarith) hy))
  refine ⟨H, hHmem, ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hη)] with δ hδ hδη
    exact MemLp.ae_eq (Filter.EventuallyEq.symm (hae δ hδ hδη))
      (memLp_hessMollify_restrict_ball hδ hli x r)
  · refine hHt.congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hη)] with δ hδ hδη
    refine integral_congr_ae ?_
    filter_upwards [hae δ hδ hδη] with y hy
    rw [hy]


end Ball


section L2Limit

variable {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V] {μ : Measure α}

/-- `H` is the limit in `L²(S)` of the family `F δ` as `δ → 0⁺`. -/
structure IsL2LimitOn (μ : Measure α) (F : ℝ → α → V) (S : Set α) (H : α → V) : Prop where
  eventually_memLp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), MemLp (F δ) 2 (μ.restrict S)
  memLp : MemLp H 2 (μ.restrict S)
  tendsto : Tendsto (fun δ => ∫ y in S, ‖F δ y - H y‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)

variable {F : ℝ → α → V} {S S' : Set α} {H H' : α → V}

theorem integrable_sq_norm_sub {ν : Measure α} {f g : α → V} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun y => ‖f y - g y‖ ^ 2) ν := by
  have := (hf.sub hg)
  simpa [Real.rpow_two] using this.integrable_norm_rpow (by norm_num) (by norm_num)

theorem memLp_two_of_integrable_sq {ν : Measure α} {f : α → V} (hm : AEStronglyMeasurable f ν)
    (hi : Integrable (fun y => ‖f y‖ ^ 2) ν) : MemLp f 2 ν := by
  refine (memLp_norm_rpow_iff (p := 2) (q := 2) hm (by norm_num) (by norm_num)).1 ?_
  have h2 : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
  rw [h2]
  simpa [Real.rpow_two] using memLp_one_iff_integrable.2 hi

theorem IsL2LimitOn.mono (h : IsL2LimitOn μ F S H) (hS : S' ⊆ S) : IsL2LimitOn μ F S' H := by
  refine ⟨h.eventually_memLp.mono fun δ hδ => hδ.mono_measure (Measure.restrict_mono hS le_rfl),
    h.memLp.mono_measure (Measure.restrict_mono hS le_rfl), ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun δ => integral_nonneg fun _ => by positivity) ?_
    h.tendsto
  filter_upwards [h.eventually_memLp] with δ hδ
  exact integral_mono_measure (Measure.restrict_mono hS le_rfl) (ae_of_all _ fun _ => by positivity)
    (integrable_sq_norm_sub hδ h.memLp)

theorem IsL2LimitOn.congr_ae (h : IsL2LimitOn μ F S H) (hH : H =ᵐ[μ.restrict S] H') :
    IsL2LimitOn μ F S H' := by
  refine ⟨h.eventually_memLp, h.memLp.ae_eq hH, h.tendsto.congr fun δ => ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [hH] with y hy
  rw [hy]

theorem isL2LimitOn_empty : IsL2LimitOn μ F ∅ H := by
  refine ⟨Eventually.of_forall fun _ => ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

theorem IsL2LimitOn.union (h : IsL2LimitOn μ F S H) (h' : IsL2LimitOn μ F S' H) :
    IsL2LimitOn μ F (S ∪ S') H := by
  have hle : μ.restrict (S ∪ S') ≤ μ.restrict S + μ.restrict S' := Measure.restrict_union_le S S'
  have hint : ∀ {f : α → V}, MemLp f 2 (μ.restrict S) → MemLp f 2 (μ.restrict S') →
      Integrable (fun y => ‖f y‖ ^ 2) (μ.restrict S + μ.restrict S') := fun {f} hf hf' => by
    have h1 : Integrable (fun y => ‖f y‖ ^ 2) (μ.restrict S) := by
      simpa [Real.rpow_two] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
    have h2 : Integrable (fun y => ‖f y‖ ^ 2) (μ.restrict S') := by
      simpa [Real.rpow_two] using hf'.integrable_norm_rpow (by norm_num) (by norm_num)
    exact h1.add_measure h2
  have memsum : ∀ {f : α → V}, MemLp f 2 (μ.restrict S) → MemLp f 2 (μ.restrict S') →
      MemLp f 2 (μ.restrict (S ∪ S')) := fun {f} hf hf' => by
    have hmeas : AEStronglyMeasurable f (μ.restrict S + μ.restrict S') :=
      hf.aestronglyMeasurable.add_measure hf'.aestronglyMeasurable
    exact (memLp_two_of_integrable_sq hmeas (hint hf hf')).mono_measure hle
  refine ⟨(h.eventually_memLp.and h'.eventually_memLp).mono fun δ hδ => memsum hδ.1 hδ.2,
    memsum h.memLp h'.memLp, ?_⟩
  have hsum := h.tendsto.add h'.tendsto
  rw [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun δ => integral_nonneg fun _ => by positivity) ?_
    hsum
  filter_upwards [h.eventually_memLp, h'.eventually_memLp] with δ hδ hδ'
  have hi1 := integrable_sq_norm_sub hδ h.memLp
  have hi2 := integrable_sq_norm_sub hδ' h'.memLp
  have : Integrable (fun y => ‖F δ y - H y‖ ^ 2) (μ.restrict S + μ.restrict S') :=
    hi1.add_measure hi2
  calc ∫ y in S ∪ S', ‖F δ y - H y‖ ^ 2 ∂μ
      ≤ ∫ y, ‖F δ y - H y‖ ^ 2 ∂(μ.restrict S + μ.restrict S') :=
        integral_mono_measure hle (ae_of_all _ fun _ => by positivity) this
    _ = _ := integral_add_measure hi1 hi2

theorem IsL2LimitOn.biUnion {ι : Type*} (s : Finset ι) {B : ι → Set α}
    (h : ∀ i ∈ s, IsL2LimitOn μ F (B i) H) : IsL2LimitOn μ F (⋃ i ∈ s, B i) H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isL2LimitOn_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem IsL2LimitOn.ae_eq (h : IsL2LimitOn μ F S H) (h' : IsL2LimitOn μ F S H') :
    H =ᵐ[μ.restrict S] H' := by
  have hint := integrable_sq_norm_sub h.memLp h'.memLp
  have hsum := (h.tendsto.const_mul 2).add (h'.tendsto.const_mul 2)
  rw [mul_zero, add_zero] at hsum
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ y in S, ‖H y - H' y‖ ^ 2 ∂μ ≤
      2 * ∫ y in S, ‖F δ y - H y‖ ^ 2 ∂μ + 2 * ∫ y in S, ‖F δ y - H' y‖ ^ 2 ∂μ := by
    filter_upwards [h.eventually_memLp] with δ hδ
    have i1 := integrable_sq_norm_sub hδ h.memLp
    have i2 := integrable_sq_norm_sub hδ h'.memLp
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
      ((i1.const_mul 2).add (i2.const_mul 2)) (ae_of_all _ fun y => ?_)
    have h1 : ‖H y - H' y‖ ≤ ‖F δ y - H y‖ + ‖F δ y - H' y‖ := by
      calc ‖H y - H' y‖ = ‖(F δ y - H' y) - (F δ y - H y)‖ := by congr 1; abel
        _ ≤ ‖F δ y - H' y‖ + ‖F δ y - H y‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    nlinarith [sq_nonneg (‖F δ y - H y‖ - ‖F δ y - H' y‖), norm_nonneg (H y - H' y)]
  have hle := ge_of_tendsto hsum hev
  have h0 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hint).1
    (le_antisymm hle (integral_nonneg fun _ => by positivity))
  filter_upwards [h0] with y hy
  have : ‖H y - H' y‖ ^ 2 = 0 := hy
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

end L2Limit


section Glue

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **The weak Hessian.** If `κ Δ W = -g` weakly on an open set `O`, with `κ ≠ 0`, `W` of class
`C¹` on `O` and `g` measurable and bounded almost everywhere on `O`, then the Hessians of the
mollifications `W_δ` converge in `L²(K)` as `δ → 0⁺`, for every compact `K ⊆ O`, to a single
almost everywhere strongly measurable function `H`. -/
theorem exists_hessian_limit {O : Set E} (hO : IsOpen O) {κ M : ℝ} (hκ : κ ≠ 0) {W g : E → ℝ}
    (hM0 : 0 ≤ M) (hW : ContDiffOn ℝ 1 W O) (hg : Measurable g)
    (hweak : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (hM : ∀ᵐ x ∂μ, x ∈ O → |g x| ≤ M) :
    ∃ H : E → E →L[ℝ] E →L[ℝ] ℝ, AEStronglyMeasurable H μ ∧ (∀ y, y ∉ O → H y = 0) ∧
      ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H := by
  classical
  have hpt : ∀ z ∈ O, ∃ r > 0, closedBall z (2 * r) ⊆ O ∧
      ∃ H : E → E →L[ℝ] E →L[ℝ] ℝ, IsL2LimitOn μ (fun δ => hessMollify μ δ W) (ball z r) H := by
    intro z hz
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO z hz
    have hr : 0 < ε / 4 := by positivity
    have hcb : closedBall z (2 * (ε / 4)) ⊆ O := fun y hy => hεO (by
      rw [mem_ball]; rw [mem_closedBall] at hy; linarith)
    obtain ⟨H, hmem, hev, ht⟩ := exists_hessian_tendsto_ball hO hκ hM0 hW hg hweak hM hr hcb
    exact ⟨ε / 4, hr, hcb, H, ⟨hev, hmem, ht⟩⟩
  choose! r hr hrO H hH using hpt
  obtain ⟨t, htO, htc, htcover⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun z => ball z (r z)) (s := O) (fun z hz => by
      exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z (hr z hz)))
  rcases O.eq_empty_or_nonempty with hOe | hOne
  · refine ⟨0, aestronglyMeasurable_const, fun _ _ => rfl, fun K hK hKc => ?_⟩
    rw [hOe] at hK
    rw [subset_empty_iff.1 hK]
    exact isL2LimitOn_empty
  obtain ⟨z₀, hz₀⟩ := hOne
  obtain ⟨e, he⟩ := htc.exists_eq_range (by
    obtain ⟨z, hz, -⟩ := Set.mem_iUnion₂.1 (htcover hz₀)
    exact ⟨z, hz⟩)
  have heO : ∀ n, e n ∈ O := fun n => htO (he ▸ mem_range_self n)
  set B : ℕ → Set E := fun n => ball (e n) (r (e n)) with hB
  have hBO : ∀ n, B n ⊆ O := fun n => ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith [hr _ (heO n)])).trans (hrO _ (heO n)))
  have hcov : O ⊆ ⋃ n, B n := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.1 (htcover hy)
    rw [he] at hz
    obtain ⟨n, rfl⟩ := hz
    exact Set.mem_iUnion.2 ⟨n, hyz⟩
  have hHn : ∀ n, IsL2LimitOn μ (fun δ => hessMollify μ δ W) (B n) (H (e n)) :=
    fun n => hH _ (heO n)
  have huniq : ∀ m n, H (e m) =ᵐ[μ.restrict (B m ∩ B n)] H (e n) := fun m n =>
    ((hHn m).mono inter_subset_left).ae_eq ((hHn n).mono inter_subset_right)
  set G : E → E →L[ℝ] E →L[ℝ] ℝ := fun y =>
    if h : ∃ n, y ∈ B n then H (e (Nat.find h)) y else 0 with hG
  have hglue : ∀ n, G =ᵐ[μ.restrict (B n)] H (e n) := by
    intro n
    have hall : ∀ᵐ y ∂μ, ∀ m, y ∈ B m ∩ B n → H (e m) y = H (e n) y := by
      rw [ae_all_iff]
      intro m
      exact (ae_restrict_iff' ((isOpen_ball.inter isOpen_ball).measurableSet)).1 (huniq m n)
    refine (ae_restrict_iff' measurableSet_ball).2 ?_
    filter_upwards [hall] with y hy hyn
    have hex : ∃ m, y ∈ B m := ⟨n, hyn⟩
    have hGy : G y = H (e (Nat.find hex)) y := by simp [hG, hex]
    rw [hGy]
    exact hy _ ⟨Nat.find_spec hex, hyn⟩
  have hGn : ∀ n, IsL2LimitOn μ (fun δ => hessMollify μ δ W) (B n) G :=
    fun n => (hHn n).congr_ae (hglue n).symm
  have hΩ : IsOpen (⋃ n, B n) := isOpen_iUnion fun n => isOpen_ball
  refine ⟨G, ?_, fun y hy => ?_, fun K hKO hKc => ?_⟩
  · have h1 : AEStronglyMeasurable G (μ.restrict (⋃ n, B n)) :=
      aestronglyMeasurable_iUnion_iff.2 fun n => (hGn n).memLp.aestronglyMeasurable
    have h2 : AEStronglyMeasurable G (μ.restrict (⋃ n, B n)ᶜ) :=
      (aestronglyMeasurable_const (b := (0 : E →L[ℝ] E →L[ℝ] ℝ))).congr
        ((ae_restrict_iff' hΩ.measurableSet.compl).2 (ae_of_all _ fun y hy => by
          have hex : ¬ ∃ n, y ∈ B n := by simpa using hy
          change (0 : E →L[ℝ] E →L[ℝ] ℝ) = G y
          simp [hG, hex]))
    have := h1.add_measure h2
    rwa [Measure.restrict_add_restrict_compl hΩ.measurableSet] at this
  · have hex : ¬ ∃ n, y ∈ B n := fun ⟨n, hn⟩ => hy (hBO n hn)
    simp [hG, hex]
  · obtain ⟨s, hs⟩ := hKc.elim_finite_subcover B (fun n => isOpen_ball) (hKO.trans hcov)
    exact (IsL2LimitOn.biUnion s fun i _ => hGn i).mono hs

end Glue

section Ball2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The convergence of the Hessians on balls: for a ball `B_ρ(X₀)` with `closedBall X₀ ρ ⊆ O`,
`∫_{B_ρ(X₀)} ‖D²W_δ - H‖² → 0`. -/
theorem IsL2LimitOn.tendsto_ball {O : Set E} {W : E → ℝ} {H : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
    {X₀ : E} {ρ : ℝ} (hρ : closedBall X₀ ρ ⊆ O) :
    Tendsto (fun δ => ∫ y in ball X₀ ρ, ‖hessMollify μ δ W y - H y‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) :=
  ((hH _ hρ (isCompact_closedBall X₀ ρ)).mono ball_subset_closedBall).tendsto

end Ball2


section Pairing

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

/-- If `ψ δ → 0` in `L²` and `g ∈ L²`, then `∫ ψ δ g → 0`. -/
theorem tendsto_integral_mul_zero {l : Filter ℝ} {ψ : ℝ → α → ℝ} {g : α → ℝ}
    (hψ : ∀ᶠ δ in l, MemLp (ψ δ) 2 ν) (hg : MemLp g 2 ν)
    (h0 : Tendsto (fun δ => ∫ y, ψ δ y ^ 2 ∂ν) l (𝓝 0)) :
    Tendsto (fun δ => ∫ y, ψ δ y * g y ∂ν) l (𝓝 0) := by
  have hgi : Integrable (fun y => g y ^ 2) ν := by
    simpa [Real.rpow_two] using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  have hψi : ∀ {f : α → ℝ}, MemLp f 2 ν → Integrable (fun y => f y ^ 2) ν := fun {f} hf => by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set G := ∫ y, g y ^ 2 ∂ν with hG
  have hG0 : 0 ≤ G := integral_nonneg fun _ => sq_nonneg _
  set t : ℝ := (G + 1) / ε with ht
  have htpos : 0 < t := by positivity
  have hsmall : t⁻¹ * G < ε := by
    rw [ht, inv_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 := (tendsto_order.1 (h0.const_mul (t / 2))).2 (ε / 2) (by rw [mul_zero]; positivity)
  filter_upwards [h1, hψ] with δ hδ hψδ
  rw [Real.dist_eq, sub_zero]
  have hi := hψi hψδ
  have hamgm : ∀ a b : ℝ, |a * b| ≤ t / 2 * a ^ 2 + t⁻¹ / 2 * b ^ 2 := by
    intro a b
    have h : t * a ^ 2 + t⁻¹ * b ^ 2 - 2 * |a * b| = t⁻¹ * (t * |a| - |b|) ^ 2 := by
      rw [abs_mul]
      have : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
      have : b ^ 2 = |b| ^ 2 := (sq_abs b).symm
      field_simp
      rw [‹a ^ 2 = |a| ^ 2›, ‹b ^ 2 = |b| ^ 2›]
      ring
    have : 0 ≤ t⁻¹ * (t * |a| - |b|) ^ 2 := by positivity
    linarith
  have hbd : Integrable (fun y => t / 2 * ψ δ y ^ 2 + t⁻¹ / 2 * g y ^ 2) ν :=
    (hi.const_mul (t / 2)).add (hgi.const_mul (t⁻¹ / 2))
  have hprod : Integrable (fun y => ψ δ y * g y) ν := by
    refine Integrable.mono' hbd (hψδ.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs]
    exact hamgm _ _
  calc |∫ y, ψ δ y * g y ∂ν| ≤ ∫ y, |ψ δ y * g y| ∂ν := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) fun y => ψ δ y * g y
    _ ≤ ∫ y, (t / 2 * ψ δ y ^ 2 + t⁻¹ / 2 * g y ^ 2) ∂ν :=
        integral_mono hprod.abs hbd fun y => hamgm _ _
    _ = t / 2 * ∫ y, ψ δ y ^ 2 ∂ν + t⁻¹ / 2 * G := by
        rw [integral_add (hi.const_mul _) (hgi.const_mul _), integral_const_mul, integral_const_mul]
    _ < ε := by linarith

theorem integrable_mul_of_memLp_two {f g : α → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    Integrable (fun y => f y * g y) ν := by
  have hi : ∀ {f : α → ℝ}, MemLp f 2 ν → Integrable (fun y => f y ^ 2) ν := fun {f} hf => by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  refine Integrable.mono' (((hi hf).const_mul (1 / 2)).add ((hi hg).const_mul (1 / 2)))
    (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|f y| - |g y|), sq_abs (f y), sq_abs (g y), abs_nonneg (f y),
    abs_nonneg (g y)]

theorem memLp_comp_of_bound {V : Type*} [NormedAddCommGroup V] {f : α → V}
    (hf : MemLp f 2 ν) {B : V → ℝ} (hBc : Continuous B) {c : ℝ} (hB : ∀ T, ‖B T‖ ≤ c * ‖T‖) :
    MemLp (fun y => B (f y)) 2 ν :=
  hf.of_le_mul (c := c) (hBc.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun y => hB (f y))

section Apply

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {K : Set α}
  {F : ℝ → α → E →L[ℝ] E →L[ℝ] ℝ} {H : α → E →L[ℝ] E →L[ℝ] ℝ}

theorem IsL2LimitOn.memLp_apply (hK : IsL2LimitOn μ F K H) (u v : E) :
    MemLp (fun y => H y u v) 2 (μ.restrict K) :=
  memLp_comp_of_bound (V := E →L[ℝ] E →L[ℝ] ℝ) (B := fun T => T u v) hK.memLp
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const) (c := ‖u‖ * ‖v‖)
    (fun T => by
      calc ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
        _ ≤ ‖T‖ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
        _ = ‖u‖ * ‖v‖ * ‖T‖ := by ring)

theorem IsL2LimitOn.eventually_memLp_apply (hK : IsL2LimitOn μ F K H) (u v : E) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), MemLp (fun y => F δ y u v) 2 (μ.restrict K) := by
  filter_upwards [hK.eventually_memLp] with δ hδ
  exact memLp_comp_of_bound (V := E →L[ℝ] E →L[ℝ] ℝ) (B := fun T => T u v) hδ
    ((continuous_id.clm_apply continuous_const).clm_apply continuous_const) (c := ‖u‖ * ‖v‖)
    (fun T => by
      calc ‖T u v‖ ≤ ‖T u‖ * ‖v‖ := (T u).le_opNorm v
        _ ≤ ‖T‖ * ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm u) (norm_nonneg _)
        _ = ‖u‖ * ‖v‖ * ‖T‖ := by ring)

end Apply

end Pairing


section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The mollifications of a continuous function with compact support converge uniformly. -/
theorem eventually_abs_mollify_sub_le_of_hasCompactSupport {W : E → ℝ} (hW : Continuous W)
    (hc : HasCompactSupport W) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y, |mollify μ δ W y - W y| ≤ ε := by
  have hu : UniformContinuous W := hc.uniformContinuous_of_continuous hW
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  filter_upwards [Ioo_mem_nhdsGT hη] with δ hδ y
  refine abs_mollify_sub_le hδ.1 hW.locallyIntegrable fun t ht => ?_
  rw [mem_closedBall_zero_iff] at ht
  have := hηu (a := y - t) (b := y) (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact lt_of_le_of_lt ht hδ.2)
  rw [Real.dist_eq] at this
  exact this.le

/-- Two integrations by parts in the directions `u` and `v`. -/
theorem integral_mul_fderiv_fderiv_apply_eq {f φ : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (u v : E) :
    ∫ x, f x * fderiv ℝ (fderiv ℝ φ) x u v ∂μ = ∫ x, fderiv ℝ (fderiv ℝ f) x u v * φ x ∂μ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hφv : ContDiff ℝ 1 fun x => fderiv ℝ φ x v := hφ1.clm_apply contDiff_const
  have hfu : ContDiff ℝ 1 fun x => fderiv ℝ f x u := hf1.clm_apply contDiff_const
  have hφvc : HasCompactSupport fun x => fderiv ℝ φ x v := hφc.fderiv_apply ℝ v
  have e1 : ∀ x, fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fderiv ℝ φ) x u v := fun x =>
    fderiv_fderiv_apply_eq ((hφ1.differentiable one_ne_zero) x) v u
  have e2 : ∀ x, fderiv ℝ (fun y => fderiv ℝ f y u) x v = fderiv ℝ (fderiv ℝ f) x v u := fun x =>
    fderiv_fderiv_apply_eq ((hf1.differentiable one_ne_zero) x) u v
  have e3 : ∀ x, fderiv ℝ (fderiv ℝ f) x v u = fderiv ℝ (fderiv ℝ f) x u v := fun x =>
    (ContDiffAt.isSymmSndFDerivAt hf.contDiffAt (by simp) v u)
  have I1 := integral_mul_fderiv_apply_eq_neg (μ := μ) hφv (hf.of_le (by norm_num)) hφvc u
  have I2 := integral_mul_fderiv_apply_eq_neg (μ := μ) (hφ.of_le (by norm_num)) hfu hφc v
  simp_rw [e1, e2, e3] at I1 I2
  calc ∫ x, f x * fderiv ℝ (fderiv ℝ φ) x u v ∂μ
      = ∫ x, fderiv ℝ (fderiv ℝ φ) x u v * f x ∂μ := by simp_rw [mul_comm]
    _ = -∫ x, fderiv ℝ φ x v * fderiv ℝ f x u ∂μ := by linarith
    _ = ∫ x, φ x * fderiv ℝ (fderiv ℝ f) x u v ∂μ := by linarith
    _ = ∫ x, fderiv ℝ (fderiv ℝ f) x u v * φ x ∂μ := by simp_rw [mul_comm]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasCompactSupport_fderiv_fderiv_apply {φ : E → ℝ} (hφc : HasCompactSupport φ) (u v : E) :
    HasCompactSupport fun y => fderiv ℝ (fderiv ℝ φ) y u v := by
  have h := (hφc.fderiv ℝ).fderiv ℝ
  refine h.mono' ?_
  intro y hy
  refine subset_tsupport _ ?_
  intro h0
  apply hy
  simp [h0]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem tendsto_setIntegral_apply_mul {K : Set E} {F : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} (hK : IsL2LimitOn μ F K H) {φ : E → ℝ}
    (hφ : MemLp φ 2 (μ.restrict K)) (u v : E) :
    Tendsto (fun δ => ∫ y in K, F δ y u v * φ y ∂μ) (𝓝[>] 0) (𝓝 (∫ y in K, H y u v * φ y ∂μ)) := by
  have hHmem : MemLp (fun y => H y u v) 2 (μ.restrict K) := hK.memLp_apply u v
  have hψ0 : Tendsto (fun δ => ∫ y, ((F δ y u v - H y u v) * φ y) ∂(μ.restrict K))
      (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_integral_mul_zero (ψ := fun δ y => F δ y u v - H y u v) (g := φ) ?_ hφ ?_
    · filter_upwards [hK.eventually_memLp_apply u v] with δ hδ
      exact hδ.sub hHmem
    · refine squeeze_zero' (Eventually.of_forall fun δ => integral_nonneg fun _ => sq_nonneg _)
        ?_ (by simpa using hK.tendsto.const_mul (‖u‖ ^ 2 * ‖v‖ ^ 2))
      filter_upwards [hK.eventually_memLp] with δ hδ
      have hi := integrable_sq_norm_sub hδ hK.memLp
      calc ∫ y, (F δ y u v - H y u v) ^ 2 ∂(μ.restrict K)
          ≤ ∫ y, ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖F δ y - H y‖ ^ 2 ∂(μ.restrict K) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
              (hi.const_mul _) (ae_of_all _ fun y => ?_)
            have h1 : |(F δ y - H y) u v| ≤ ‖F δ y - H y‖ * ‖u‖ * ‖v‖ := by
              rw [← Real.norm_eq_abs]
              calc _ ≤ ‖(F δ y - H y) u‖ * ‖v‖ := ((F δ y - H y) u).le_opNorm v
                _ ≤ ‖F δ y - H y‖ * ‖u‖ * ‖v‖ :=
                    mul_le_mul_of_nonneg_right ((F δ y - H y).le_opNorm u) (norm_nonneg _)
            rw [sub_apply, sub_apply] at h1
            calc (F δ y u v - H y u v) ^ 2 = |F δ y u v - H y u v| ^ 2 := (sq_abs _).symm
              _ ≤ (‖F δ y - H y‖ * ‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
              _ = _ := by ring
        _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ∫ y, ‖F δ y - H y‖ ^ 2 ∂(μ.restrict K) := by
            rw [integral_const_mul]
  have hdiff : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ y, ((F δ y u v - H y u v) * φ y) ∂(μ.restrict K) =
      (∫ y in K, F δ y u v * φ y ∂μ) - ∫ y in K, H y u v * φ y ∂μ := by
    filter_upwards [hK.eventually_memLp_apply u v] with δ hδ
    have i1 : Integrable (fun y => F δ y u v * φ y) (μ.restrict K) :=
      integrable_mul_of_memLp_two hδ hφ
    have i2 : Integrable (fun y => H y u v * φ y) (μ.restrict K) :=
      integrable_mul_of_memLp_two hHmem hφ
    simp only [sub_mul]
    rw [integral_sub i1 i2]
  exact (tendsto_sub_nhds_zero_iff.1 (hψ0.congr' hdiff))

theorem tendsto_integral_mollify_mul {W : E → ℝ} (hW1 : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    {D : E → ℝ} (hD : Continuous D) (hDc : HasCompactSupport D) :
    Tendsto (fun δ => ∫ y, mollify μ δ W y * D y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, W y * D y ∂μ)) := by
  have hli : LocallyIntegrable W μ := hW1.continuous.locallyIntegrable
  rw [Metric.tendsto_nhds]
  intro ε hε
  set c := ∫ y, |D y| ∂μ with hc
  have hc0 : 0 ≤ c := integral_nonneg fun _ => abs_nonneg _
  have hint : Integrable (fun y => |D y|) μ :=
    (hD.abs).integrable_of_hasCompactSupport hDc.abs
  filter_upwards [eventually_abs_mollify_sub_le_of_hasCompactSupport (μ := μ) hW1.continuous hWc
    (show 0 < ε / (c + 1) by positivity), self_mem_nhdsWithin] with δ hδ hδpos
  have hint1 : Integrable (fun y => mollify μ δ W y * D y) μ :=
    ((contDiff_mollify (n := 0) hδpos hli).continuous.mul hD).integrable_of_hasCompactSupport
      hDc.mul_left
  have hint2 : Integrable (fun y => W y * D y) μ :=
    (hW1.continuous.mul hD).integrable_of_hasCompactSupport hDc.mul_left
  rw [Real.dist_eq, ← integral_sub hint1 hint2]
  calc |∫ y, (mollify μ δ W y * D y - W y * D y) ∂μ|
      ≤ ∫ y, ε / (c + 1) * |D y| ∂μ := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ fun y => ?_)
        rw [← sub_mul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hδ y) (abs_nonneg _)
    _ = ε / (c + 1) * c := by rw [integral_const_mul]
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem eventually_integral_hessMollify_eq {W W' : E → ℝ} {K : Set E} (hKc : IsCompact K)
    {η : ℝ} (hη : 0 < η) (hW'eq : ∀ y ∈ cthickening η K, W' y = W y) {φ : E → ℝ}
    (hφ0 : ∀ y, y ∉ K → φ y = 0) (u v : E) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ y, hessMollify μ δ W' y u v * φ y ∂μ =
      ∫ y in K, hessMollify μ δ W y u v * φ y ∂μ := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds
    (half_pos hη))] with δ hδ hδη
  have hS : IsOpen (thickening (η / 2) K) := isOpen_thickening
  have hmol : ∀ z ∈ thickening (η / 2) K, mollify μ δ W z = mollify μ δ W' z := by
    intro z hz
    refine mollify_congr_of_eqOn hδ fun t ht => (hW'eq t ?_).symm
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
    exact thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨w, hw, by
      calc dist t w ≤ dist t z + dist z w := dist_triangle _ _ _
        _ < η := by rw [mem_closedBall] at ht; linarith [dist_comm t z]⟩)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun y hy => by
    simp [hφ0 y hy])]
  refine setIntegral_congr_fun hKc.isClosed.measurableSet fun y hy => ?_
  have := (eqOn_hessMollify_of_eqOn hS hmol (self_subset_thickening (half_pos hη) K hy)).2
  simp only [this]

/-- **The weak Hessian.** If `H` is the `L²_loc(O)` limit of the Hessians of the mollifications of
a `C¹` function `W` on `O`, then `∫ W ∂ᵤ∂ᵥφ = ∫ H(u, v) φ` for every test function `φ` supported
in `O`. -/
theorem integral_mul_fderiv_fderiv_eq_of_isL2LimitOn {O : Set E} (hO : IsOpen O) {W : E → ℝ}
    (hW : ContDiffOn ℝ 1 W O) {H : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
    {φ : E → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφO : tsupport φ ⊆ O) (u v : E) :
    ∫ y, W y * fderiv ℝ (fderiv ℝ φ) y u v ∂μ = ∫ y, H y u v * φ y ∂μ := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  obtain ⟨η, hη, hsub, W', hW'1, hW'c, hW'eq⟩ :=
    exists_contDiff_hasCompactSupport_eqOn hO hφc hφO hW
  have hli : LocallyIntegrable W' μ := hW'1.continuous.locallyIntegrable
  have hD2c := hasCompactSupport_fderiv_fderiv_apply hφc u v
  have hD2 : Continuous fun y => fderiv ℝ (fderiv ℝ φ) y u v :=
    (((hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).clm_apply continuous_const
  have hzero : ∀ y, y ∉ tsupport φ → fderiv ℝ (fderiv ℝ φ) y u v = 0 := fun y hy => by
    have h1 : y ∉ tsupport (fderiv ℝ φ) := fun h => hy (tsupport_fderiv_subset ℝ h)
    rw [fderiv_of_notMem_tsupport ℝ h1]; rfl
  have hL : ∫ y, W y * fderiv ℝ (fderiv ℝ φ) y u v ∂μ =
      ∫ y, W' y * fderiv ℝ (fderiv ℝ φ) y u v ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    by_cases hy : y ∈ tsupport φ
    · rw [hW'eq y (self_subset_cthickening _ hy)]
    · simp [hzero y hy]
  rw [hL]
  have hA := tendsto_integral_mollify_mul (μ := μ) hW'1 hW'c hD2 hD2c
  have hφmem : MemLp φ 2 (μ.restrict (tsupport φ)) := by
    have : IsFiniteMeasure (μ.restrict (tsupport φ)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hφc.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    exact MemLp.of_bound hφ.continuous.aestronglyMeasurable B (ae_of_all _ hB)
  have hB := tendsto_setIntegral_apply_mul (hH _ hφO hφc) hφmem u v
  have hIH : ∫ y, H y u v * φ y ∂μ = ∫ y in tsupport φ, H y u v * φ y ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp [image_eq_zero_of_notMem_tsupport hy]).symm
  rw [hIH]
  have hB' := hB.congr' ((eventually_integral_hessMollify_eq (μ := μ) hφc hη hW'eq
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) u v).mono fun δ h => h.symm)
  have hC : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ y, mollify μ δ W' y * fderiv ℝ (fderiv ℝ φ) y u v ∂μ =
      ∫ y, hessMollify μ δ W' y u v * φ y ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact integral_mul_fderiv_fderiv_apply_eq (contDiff_mollify hδ hli) hφ2 hφc u v
  exact tendsto_nhds_unique_of_eventuallyEq hA hB' hC

end Weak

section Estimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Interior estimate for the mollifications, against a quadratic polynomial.** -/
theorem hessian_sub_quadratic_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OrthonormalBasis ι ℝ E) {κ δ r : ℝ} {W g : E → ℝ} {U : Set E}
      (x : E), IsWeakLaplacianEqOn κ W (fun X => -g X) U μ → LocallyIntegrable W μ → κ ≠ 0 →
      0 < δ → 0 < r → (∀ y ∈ ball x (2 * r), closedBall y δ ⊆ U) →
      ∀ {Q : E → ℝ} {S : E →L[ℝ] E →L[ℝ] ℝ}, ContDiff ℝ 3 Q → (∀ y, fderiv ℝ (fderiv ℝ Q) y = S) →
      ∫ y in ball x r, hsNormSq b (hessMollify μ δ W y - S) ∂μ ≤
        C * ((∫ y in ball x (2 * r), (mollify μ δ g y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ) +
          (∫ y in ball x (2 * r),
            ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ Q y‖ ^ 2 ∂μ) / r ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := interior_hessian_L2_le (μ := μ) (ι := ι) (E := E)
  refine ⟨C, hC0, fun b κ δ r W g U x hweak hW hκ hδ hr hU Q S hQ hS => ?_⟩
  have ha : ContDiff ℝ 3 (mollify μ δ W) := contDiff_mollify hδ hW
  have hv : ContDiff ℝ 3 (fun z => mollify μ δ W z - Q z) := ha.sub hQ
  have h := hC b 0 x hr hv
  have hfd : ∀ z, fderiv ℝ (fun z => mollify μ δ W z - Q z) z =
      fderiv ℝ (mollify μ δ W) z - fderiv ℝ Q z := fun z =>
    fderiv_fun_sub (ha.differentiable (by norm_num) z) (hQ.differentiable (by norm_num) z)
  have hL : ∫ y in ball x r, hsNormSq b (hessMollify μ δ W y - S) ∂μ =
      ∫ y in ball x r, ∑ i, ∑ j,
        fderiv ℝ (fderiv ℝ (fun z => mollify μ δ W z - Q z)) y (b i) (b j) ^ 2 ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    beta_reduce
    rw [fderiv_fderiv_sub_of_contDiff ha hQ y, hS y]
    rfl
  have hΔ : ∫ y in ball x (2 * r), Laplacian.laplacian
      (fun z => mollify μ δ W z - Q z) y ^ 2 ∂μ =
      ∫ y in ball x (2 * r), (mollify μ δ g y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have h1 := hweak.laplacian_mollify_eq hW hδ (hU y hy)
    have h3 : Laplacian.laplacian (fun z => mollify μ δ W z - Q z) y =
        Δ (mollify μ δ W) y - ∑ i, S (b i) (b i) := by
      rw [laplacian_eq_sum_fderiv_fderiv b, fderiv_fderiv_sub_of_contDiff ha hQ y,
        laplacian_eq_sum_fderiv_fderiv b, ← Finset.sum_sub_distrib]
      simp only [hS y]
      rfl
    have h4 : Δ (mollify μ δ W) y = -(mollify μ δ g y / κ) := by
      field_simp
      linarith
    rw [h3, h4]
    ring
  rw [hL]
  simp only [hfd, sub_zero] at h
  rw [hΔ] at h
  exact h


theorem tendsto_setIntegral_sq_mollify_div_add {g : E → ℝ} (hg : Measurable g) {M : ℝ}
    (hM : ∀ x, |g x| ≤ M) {κ : ℝ} (t : ℝ) {S : Set E} (hS : μ S < ⊤) :
    Tendsto (fun δ => ∫ x in S, (mollify μ δ g x / κ + t) ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x in S, (g x / κ + t) ^ 2 ∂μ)) := by
  have hli := locallyIntegrable_of_abs_le (μ := μ) hg hM
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hS⟩
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict S) (l := 𝓝[>] (0 : ℝ))
    (F := fun δ x => (mollify μ δ g x / κ + t) ^ 2) (f := fun x => (g x / κ + t) ^ 2)
    (fun _ => (M / |κ| + |t|) ^ 2) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((((contDiff_mollify (n := 0) hδ hli).continuous.div_const κ).add_const t).pow
      2).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := abs_mollify_le hδ hli hM x
    have h2 : |mollify μ δ g x / κ + t| ≤ M / |κ| + |t| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_div]
      exact div_le_div_of_nonneg_right h1 (abs_nonneg _)
    calc (mollify μ δ g x / κ + t) ^ 2 = |mollify μ δ g x / κ + t| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) h2 2
  · refine ae_restrict_of_ae ?_
    filter_upwards [ae_tendsto_mollify hli] with x hx
    exact (((hx.div_const κ).add_const t).pow 2)


theorem tendsto_setIntegral_sq_fderiv_mollify_sub {W Q : E → ℝ} (hW1 : ContDiff ℝ 1 W)
    (hWc : HasCompactSupport W) (hQ : ContDiff ℝ 1 Q) (x : E) (r : ℝ) :
    Tendsto (fun δ => ∫ y in ball x r, ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ Q y‖ ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ y in ball x r, ‖fderiv ℝ W y - fderiv ℝ Q y‖ ^ 2 ∂μ)) := by
  have hli : LocallyIntegrable W μ := hW1.continuous.locallyIntegrable
  have hfin : IsFiniteMeasure (μ.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hDc : Continuous fun y => fderiv ℝ W y - fderiv ℝ Q y :=
    (hW1.continuous_fderiv one_ne_zero).sub (hQ.continuous_fderiv one_ne_zero)
  obtain ⟨B, hB⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn
    (f := fun y => fderiv ℝ W y - fderiv ℝ Q y) hDc.continuousOn
  have hpt : ∀ y, Tendsto (fun δ => fderiv ℝ (mollify μ δ W) y) (𝓝[>] 0) (𝓝 (fderiv ℝ W y)) := by
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [eventually_norm_fderiv_mollify_sub_le (μ := μ) hW1 hWc (half_pos hε)] with
      δ hδ
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hδ y) (half_lt_self hε)
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ.restrict (ball x r))
    (l := 𝓝[>] (0 : ℝ))
    (F := fun δ y => ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ Q y‖ ^ 2)
    (f := fun y => ‖fderiv ℝ W y - fderiv ℝ Q y‖ ^ 2) (fun _ => (|B| + 1) ^ 2) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hc : Continuous (fderiv ℝ (mollify μ δ W)) :=
      (contDiff_mollify (n := 1) hδ hli).continuous_fderiv one_ne_zero
    exact ((hc.sub (hQ.continuous_fderiv one_ne_zero)).norm.pow 2).aestronglyMeasurable
  · filter_upwards [eventually_norm_fderiv_mollify_sub_le (μ := μ) hW1 hWc one_pos] with δ hδ
    refine (ae_restrict_iff' measurableSet_ball).2 (ae_of_all _ fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : ‖fderiv ℝ (mollify μ δ W) y - fderiv ℝ Q y‖ ≤ |B| + 1 := by
      calc _ = ‖(fderiv ℝ (mollify μ δ W) y - fderiv ℝ W y) +
            (fderiv ℝ W y - fderiv ℝ Q y)‖ := by congr 1; abel
        _ ≤ 1 + |B| := (norm_add_le _ _).trans (add_le_add (hδ y)
            ((hB y (ball_subset_closedBall hy)).trans (le_abs_self B)))
        _ = |B| + 1 := add_comm _ _
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  · refine ae_of_all _ fun y => ?_
    exact (((hpt y).sub_const (fderiv ℝ Q y)).norm).pow 2


omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem IsL2LimitOn.tendsto_integral_sq_apply_sub {K : Set E} {F : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {H : E → E →L[ℝ] E →L[ℝ] ℝ} (hK : IsL2LimitOn μ F K H) (u v : E) :
    Tendsto (fun δ => ∫ y in K, (F δ y u v - H y u v) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun δ => integral_nonneg fun _ => sq_nonneg _)
    ?_ (by simpa using hK.tendsto.const_mul (‖u‖ ^ 2 * ‖v‖ ^ 2))
  filter_upwards [hK.eventually_memLp] with δ hδ
  have hi := integrable_sq_norm_sub hδ hK.memLp
  calc ∫ y, (F δ y u v - H y u v) ^ 2 ∂(μ.restrict K)
      ≤ ∫ y, ‖u‖ ^ 2 * ‖v‖ ^ 2 * ‖F δ y - H y‖ ^ 2 ∂(μ.restrict K) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
          (hi.const_mul _) (ae_of_all _ fun y => ?_)
        have h1 : |(F δ y - H y) u v| ≤ ‖F δ y - H y‖ * ‖u‖ * ‖v‖ := by
          rw [← Real.norm_eq_abs]
          calc _ ≤ ‖(F δ y - H y) u‖ * ‖v‖ := ((F δ y - H y) u).le_opNorm v
            _ ≤ ‖F δ y - H y‖ * ‖u‖ * ‖v‖ :=
                mul_le_mul_of_nonneg_right ((F δ y - H y).le_opNorm u) (norm_nonneg _)
        rw [sub_apply, sub_apply] at h1
        calc (F δ y u v - H y u v) ^ 2 = |F δ y u v - H y u v| ^ 2 := (sq_abs _).symm
          _ ≤ (‖F δ y - H y‖ * ‖u‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          _ = _ := by ring
    _ = ‖u‖ ^ 2 * ‖v‖ ^ 2 * ∫ y, ‖F δ y - H y‖ ^ 2 ∂(μ.restrict K) := by
        rw [integral_const_mul]

theorem sq_sub_le_add_mul (a b s θ : ℝ) (hθ : 0 < θ) :
    (b - s) ^ 2 ≤ (1 + θ) * (a - s) ^ 2 + (1 + θ⁻¹) * (a - b) ^ 2 := by
  rw [← sub_nonneg]
  have : (1 + θ) * (a - s) ^ 2 + (1 + θ⁻¹) * (a - b) ^ 2 - (b - s) ^ 2 =
      θ⁻¹ * (θ * (a - s) + (a - b)) ^ 2 := by
    field_simp
    ring
  rw [this]
  positivity

theorem le_of_forall_pos_mul_le {X Y : ℝ} (hY : 0 ≤ Y) (h : ∀ θ : ℝ, 0 < θ → X ≤ (1 + θ) * Y) :
    X ≤ Y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := h (ε / (Y + 1)) (by positivity)
  calc X ≤ (1 + ε / (Y + 1)) * Y := this
    _ = Y + ε * (Y / (Y + 1)) := by ring
    _ ≤ Y + ε := by
        have : Y / (Y + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith


theorem integrable_sq_sub_of_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun y => (f y - g y) ^ 2) ν := by
  simpa [Real.norm_eq_abs, sq_abs] using integrable_sq_norm_sub hf hg

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem setIntegral_hsNormSq_sub_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {B : Set E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} (S : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ i j, Integrable (fun y => (G y (b i) (b j) - S (b i) (b j)) ^ 2) (μ.restrict B)) :
    ∫ y in B, hsNormSq b (G y - S) ∂μ =
      ∑ i, ∑ j, ∫ y in B, (G y (b i) (b j) - S (b i) (b j)) ^ 2 ∂μ := by
  unfold hsNormSq
  simp only [sub_apply]
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => h i j]
  · exact integrable_finsetSum _ fun j _ => h i j

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- Comparison of the Hilbert–Schmidt `L²` norms of `H - S` and `F - S`, in terms of that of
`F - H`. -/
theorem setIntegral_hsNormSq_sub_le {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) {B : Set E}
    (hBfin : μ B < ⊤) {F H : E → E →L[ℝ] E →L[ℝ] ℝ} (S : E →L[ℝ] E →L[ℝ] ℝ)
    (hF : ∀ i j, MemLp (fun y => F y (b i) (b j)) 2 (μ.restrict B))
    (hH : ∀ i j, MemLp (fun y => H y (b i) (b j)) 2 (μ.restrict B)) {θ : ℝ} (hθ : 0 < θ) :
    ∫ y in B, hsNormSq b (H y - S) ∂μ ≤
      (1 + θ) * ∫ y in B, hsNormSq b (F y - S) ∂μ +
        (1 + θ⁻¹) * ∑ i, ∑ j, ∫ y in B, (F y (b i) (b j) - H y (b i) (b j)) ^ 2 ∂μ := by
  have hS : ∀ i j, MemLp (fun _ : E => S (b i) (b j)) 2 (μ.restrict B) := fun i j => by
    have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa using hBfin⟩
    exact memLp_const _
  have iF : ∀ i j, Integrable (fun y => (F y (b i) (b j) - S (b i) (b j)) ^ 2) (μ.restrict B) :=
    fun i j => integrable_sq_sub_of_memLp (hF i j) (hS i j)
  have iH : ∀ i j, Integrable (fun y => (H y (b i) (b j) - S (b i) (b j)) ^ 2) (μ.restrict B) :=
    fun i j => integrable_sq_sub_of_memLp (hH i j) (hS i j)
  have iFH : ∀ i j, Integrable (fun y => (F y (b i) (b j) - H y (b i) (b j)) ^ 2)
      (μ.restrict B) := fun i j => integrable_sq_sub_of_memLp (hF i j) (hH i j)
  rw [setIntegral_hsNormSq_sub_eq b S iH, setIntegral_hsNormSq_sub_eq b S iF, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((iF i j).const_mul _)
    ((iFH i j).const_mul _)]
  exact integral_mono (iH i j) (((iF i j).const_mul _).add ((iFH i j).const_mul _))
    fun y => sq_sub_le_add_mul _ _ _ _ hθ

end Estimate

section Final

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem eventually_hessMollify_ball_eq {W W' : E → ℝ} {K : Set E} {η : ℝ} (hη : 0 < η)
    (hW'eq : ∀ y ∈ cthickening η K, W' y = W y) {s : Set E} (hs : s ⊆ K) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ s, hessMollify μ δ W' y = hessMollify μ δ W y := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds
    (half_pos hη))] with δ hδ hδη y hy
  have hmol : ∀ z ∈ thickening (η / 2) K, mollify μ δ W' z = mollify μ δ W z := by
    intro z hz
    refine mollify_congr_of_eqOn hδ fun t ht => hW'eq t ?_
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.1 hz
    exact thickening_subset_cthickening _ _ (mem_thickening_iff.2 ⟨w, hw, by
      calc dist t w ≤ dist t z + dist z w := dist_triangle _ _ _
        _ < η := by rw [mem_closedBall] at ht; linarith [dist_comm t z]⟩)
  exact (eqOn_hessMollify_of_eqOn isOpen_thickening hmol
    (self_subset_thickening (half_pos hη) K (hs hy))).2


/-- **Interior `L²` estimate for the weak Hessian.** There is a constant `C`, the constant of
`interior_hessian_L2_le`, depending only on `E`, such that the following holds. Let `κ Δ W = -g`
weakly on `O`, with `W` of class `C¹` on `O`, `κ ≠ 0` and `g` measurable and bounded almost
everywhere on `O`, and let `H` be the weak Hessian of `W` (the limit in `L²_loc(O)` of the Hessians
of the mollifications). Let `Q` be a function of class `C³` whose second differential is the
constant bilinear form `S` (for instance a quadratic polynomial, with `∑ᵢ S(bᵢ, bᵢ) = Δ Q`), and
let `B_{2ρ}(X₀) ⊆ O`. Then
`∫_{B_ρ(X₀)} ∑ᵢⱼ (H(bᵢ, bⱼ) - S(bᵢ, bⱼ))² ≤
  C (∫_{B_{2ρ}(X₀)} (g / κ + ∑ᵢ S(bᵢ, bᵢ))² + ρ⁻² ∫_{B_{2ρ}(X₀)} ‖DW - DQ‖²)`. -/
theorem hessian_limit_sub_quadratic_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OrthonormalBasis ι ℝ E) {O : Set E} (_ : IsOpen O) {κ M : ℝ}
      (_ : κ ≠ 0) {W g : E → ℝ} (_ : 0 ≤ M) (_ : ContDiffOn ℝ 1 W O) (_ : Measurable g)
      (_ : IsWeakLaplacianEqOn κ W (fun X => -g X) O μ) (_ : ∀ᵐ x ∂μ, x ∈ O → |g x| ≤ M)
      {H : E → E →L[ℝ] E →L[ℝ] ℝ}
      (_ : ∀ K, K ⊆ O → IsCompact K → IsL2LimitOn μ (fun δ => hessMollify μ δ W) K H)
      {X₀ : E} {ρ : ℝ} (_ : 0 < ρ) (_ : closedBall X₀ (2 * ρ) ⊆ O)
      {Q : E → ℝ} {S : E →L[ℝ] E →L[ℝ] ℝ} (_ : ContDiff ℝ 3 Q)
      (_ : ∀ y, fderiv ℝ (fderiv ℝ Q) y = S),
      ∫ y in ball X₀ ρ, hsNormSq b (H y - S) ∂μ ≤
        C * ((∫ y in ball X₀ (2 * ρ), (g y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ) +
          (∫ y in ball X₀ (2 * ρ), ‖fderiv ℝ W y - fderiv ℝ Q y‖ ^ 2 ∂μ) / ρ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := hessian_sub_quadratic_le (μ := μ) (ι := ι) (E := E)
  refine ⟨C, hC0, fun b O hO κ M hκ W g hM0 hW hg hweak hM H hH X₀ ρ hρ hball Q S hQ hS => ?_⟩
  obtain ⟨η, hη, W', g', hW'1, hW'c, hg'm, hg'M, hweak', hW'eq, hg'eq⟩ :=
    exists_model hO (isCompact_closedBall X₀ (2 * ρ)) hball hM0 hW hg hweak hM
  have hli : LocallyIntegrable W' μ := hW'1.continuous.locallyIntegrable
  have hfin2 : μ (ball X₀ (2 * ρ)) < ⊤ := measure_ball_lt_top
  have hfin1 : μ (ball X₀ ρ) < ⊤ := measure_ball_lt_top
  have hsub : ball X₀ ρ ⊆ closedBall X₀ (2 * ρ) := fun y hy =>
    closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hy)
  have hsub2 : ball X₀ (2 * ρ) ⊆ closedBall X₀ (2 * ρ) := ball_subset_closedBall
  have hA := tendsto_setIntegral_sq_mollify_div_add (μ := μ) (κ := κ) hg'm hg'M
    (∑ i, S (b i) (b i)) hfin2
  have hB := tendsto_setIntegral_sq_fderiv_mollify_sub (μ := μ) hW'1 hW'c
    (hQ.of_le (by norm_num)) X₀ (2 * ρ)
  have hAeq : ∫ y in ball X₀ (2 * ρ), (g' y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ =
      ∫ y in ball X₀ (2 * ρ), (g y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [hg'eq] with x hx hxb
    rw [hx (self_subset_thickening hη _ (hsub2 hxb))]
  have hBeq : ∫ y in ball X₀ (2 * ρ), ‖fderiv ℝ W' y - fderiv ℝ Q y‖ ^ 2 ∂μ =
      ∫ y in ball X₀ (2 * ρ), ‖fderiv ℝ W y - fderiv ℝ Q y‖ ^ 2 ∂μ := by
    refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
    have h : W' =ᶠ[𝓝 y] W := Filter.eventuallyEq_of_mem
      (isOpen_thickening.mem_nhds (self_subset_thickening hη _ (hsub2 hy)))
      fun z hz => hW'eq z (thickening_subset_cthickening η _ hz)
    simp only [h.fderiv_eq]
  rw [hAeq] at hA
  rw [hBeq] at hB
  have hKb : IsL2LimitOn μ (fun δ => hessMollify μ δ W) (ball X₀ ρ) H :=
    (hH (closedBall X₀ ρ) (fun y hy => hball (closedBall_subset_closedBall (by linarith) hy))
      (isCompact_closedBall _ _)).mono ball_subset_closedBall
  have hest : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∫ y in ball X₀ ρ, hsNormSq b (hessMollify μ δ W y - S) ∂μ ≤
        C * ((∫ y in ball X₀ (2 * ρ),
            (mollify μ δ g' y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ) +
          (∫ y in ball X₀ (2 * ρ),
            ‖fderiv ℝ (mollify μ δ W') y - fderiv ℝ Q y‖ ^ 2 ∂μ) / ρ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hη),
      eventually_hessMollify_ball_eq (μ := μ) hη hW'eq hsub] with δ hδ hδη hHess
    have h1 := hC b X₀ hweak' hli hκ hδ hρ (fun y hy z hz =>
      mem_thickening_iff.2 ⟨y, hsub2 hy, lt_of_le_of_lt (mem_closedBall.1 hz) hδη⟩) hQ hS
    have heq : ∫ y in ball X₀ ρ, hsNormSq b (hessMollify μ δ W y - S) ∂μ =
        ∫ y in ball X₀ ρ, hsNormSq b (hessMollify μ δ W' y - S) ∂μ :=
      setIntegral_congr_fun measurableSet_ball fun y hy => by simp only [hHess y hy]
    rw [heq]
    exact h1
  have hFmem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j,
      MemLp (fun y => hessMollify μ δ W y (b i) (b j)) 2 (μ.restrict (ball X₀ ρ)) := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    exact hKb.eventually_memLp_apply (b i) (b j)
  have hErr : Tendsto (fun δ => ∑ i, ∑ j, ∫ y in ball X₀ ρ,
      (hessMollify μ δ W y (b i) (b j) - H y (b i) (b j)) ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ
      fun j _ => hKb.tendsto_integral_sq_apply_sub (b i) (b j)
    simpa using this
  set A := ∫ y in ball X₀ (2 * ρ), (g y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ with hAdef
  set B := ∫ y in ball X₀ (2 * ρ), ‖fderiv ℝ W y - fderiv ℝ Q y‖ ^ 2 ∂μ with hBdef
  have hA0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  refine le_of_forall_pos_mul_le (by positivity) fun θ hθ => ?_
  have hlim : Tendsto (fun δ => (1 + θ) * (C * ((∫ y in ball X₀ (2 * ρ),
            (mollify μ δ g' y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ) +
          (∫ y in ball X₀ (2 * ρ),
            ‖fderiv ℝ (mollify μ δ W') y - fderiv ℝ Q y‖ ^ 2 ∂μ) / ρ ^ 2)) +
        (1 + θ⁻¹) * ∑ i, ∑ j, ∫ y in ball X₀ ρ,
          (hessMollify μ δ W y (b i) (b j) - H y (b i) (b j)) ^ 2 ∂μ) (𝓝[>] 0)
      (𝓝 ((1 + θ) * (C * (A + B / ρ ^ 2)) + (1 + θ⁻¹) * 0)) :=
    (((hA.add (hB.div_const _)).const_mul C).const_mul (1 + θ)).add (hErr.const_mul _)
  have hle : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∫ y in ball X₀ ρ, hsNormSq b (H y - S) ∂μ ≤
      (1 + θ) * (C * ((∫ y in ball X₀ (2 * ρ),
            (mollify μ δ g' y / κ + ∑ i, S (b i) (b i)) ^ 2 ∂μ) +
          (∫ y in ball X₀ (2 * ρ),
            ‖fderiv ℝ (mollify μ δ W') y - fderiv ℝ Q y‖ ^ 2 ∂μ) / ρ ^ 2)) +
        (1 + θ⁻¹) * ∑ i, ∑ j, ∫ y in ball X₀ ρ,
          (hessMollify μ δ W y (b i) (b j) - H y (b i) (b j)) ^ 2 ∂μ := by
    filter_upwards [hest, hFmem] with δ h1 h2
    refine (setIntegral_hsNormSq_sub_le b hfin1 S h2 (fun i j => hKb.memLp_apply _ _) hθ).trans
      (add_le_add ?_ le_rfl)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  simpa using ge_of_tendsto hlim hle

end Final

end SandpileBall
