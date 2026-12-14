import SandpilePercolationBall.Continuum.BallPotentialLiouville
import SandpilePercolationBall.Continuum.HarmonicEstimates
import SandpilePercolationBall.Continuum.NewtonPotential
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Cutting off a harmonic polynomial

Let `P` be a harmonic function on `ℝ^d` (in the applications, a harmonic polynomial) and let
`χ₀` be a smooth cutoff, equal to `1` on the closed ball `B_2` and to `0` outside the open ball
`B_3`. The function `χ₀ P` is smooth with compact support and agrees with `P` on `B_2`. Its
source `F = -a Δ(χ₀ P)` vanishes on `B_2`, where `χ₀ P = P` is harmonic, and outside `B_3`, and
the Newtonian potential of `F` recovers `χ₀ P`. Moreover `F` and its Lipschitz constant are
bounded by `C(d, a) sup_{B_4} |P|`.

## Main definitions

* `SandpileBall.polynomialCutoff`: the smooth cutoff `χ₀`.
* `SandpileBall.cutoffSource`: the source `F = -a Δ(χ₀ P)`.

## Main results

* `SandpileBall.cutoffSource_eq_zero_of_norm_lt`,
  `SandpileBall.cutoffSource_eq_zero_of_three_lt_norm`: `F` vanishes on the open ball `B_2` and
  outside the closed ball `B_3`.
* `SandpileBall.integral_cutoffSource`: `∫ F = 0`.
* `SandpileBall.newtonPotential_cutoffSource`: `Γ ⋆ F = χ₀ P`.
* `SandpileBall.newtonPotential_cutoffSource_of_norm_le`: `Γ ⋆ F = P` on `B_2`.
* `SandpileBall.exists_abs_cutoffSource_le`: `|F| ≤ C B` and `Lip F ≤ C B` whenever `P` is
  harmonic with `|P| ≤ B` on `B_4`, with `C` depending only on `d` and `a`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {P : Space d → ℝ}

/-! ### The cutoff -/

/-- The smooth cutoff `χ₀` on `ℝ^d`, equal to `1` on the closed ball of radius `2` and to `0`
outside the open ball of radius `3`. -/
noncomputable def polynomialCutoff (d : ℕ) : Space d → ℝ :=
  ((⟨2, 3, by norm_num, by norm_num⟩ : ContDiffBump (0 : Space d)) : Space d → ℝ)

/-- The source `F = -a Δ(χ₀ P)` attached to a function `P` on `ℝ^d`. -/
noncomputable def cutoffSource (d : ℕ) (a : ℝ) (P : Space d → ℝ) : Space d → ℝ :=
  fun Y => -(a * Δ (fun X => polynomialCutoff d X * P X) Y)

/-- The cutoff equals `1` on the closed ball of radius `2`. -/
theorem polynomialCutoff_eq_one {X : Space d} (hX : ‖X‖ ≤ 2) : polynomialCutoff d X = 1 :=
  ContDiffBump.one_of_mem_closedBall _ (mem_closedBall_zero_iff.2 hX)

/-- The cutoff vanishes outside the open ball of radius `3`. -/
theorem polynomialCutoff_eq_zero {X : Space d} (hX : 3 ≤ ‖X‖) : polynomialCutoff d X = 0 :=
  ContDiffBump.zero_of_le_dist _ (by rwa [dist_zero_right])

/-- The cutoff is smooth. Note that the smoothness exponent is finite or `∞`, but not `ω`: a
nonzero function with compact support on `ℝ^d`, `d ≥ 1`, is not analytic. -/
theorem contDiff_polynomialCutoff {n : ℕ∞} : ContDiff ℝ n (polynomialCutoff d) :=
  ContDiffBump.contDiff _

/-- The closed support of the cutoff is the closed ball of radius `3`. -/
theorem tsupport_polynomialCutoff : tsupport (polynomialCutoff d) = closedBall 0 3 :=
  ContDiffBump.tsupport_eq _

/-- The cutoff has compact support. -/
theorem hasCompactSupport_polynomialCutoff : HasCompactSupport (polynomialCutoff d) :=
  ContDiffBump.hasCompactSupport _

/-- The cutoff equals `1` near every point of the open ball of radius `2`. -/
theorem polynomialCutoff_eventuallyEq_one {Y : Space d} (hY : ‖Y‖ < 2) :
    polynomialCutoff d =ᶠ[𝓝 Y] 1 :=
  ContDiffBump.eventuallyEq_one_of_mem_ball _ (mem_ball_zero_iff.2 hY)

/-- The derivatives of the cutoff are bounded. -/
theorem exists_norm_iteratedFDeriv_polynomialCutoff_le (d : ℕ) :
    ∃ M : ℕ → ℝ, ∀ i Y, ‖iteratedFDeriv ℝ i (polynomialCutoff d) Y‖ ≤ M i := by
  have h : ∀ i : ℕ, ∃ C, ∀ Y, ‖iteratedFDeriv ℝ i (polynomialCutoff d) Y‖ ≤ C := fun i =>
    ((contDiff_polynomialCutoff (n := ⊤)).continuous_iteratedFDeriv (m := i)
      (WithTop.coe_le_coe.mpr le_top)).bounded_above_of_compact_support
      (hasCompactSupport_polynomialCutoff.iteratedFDeriv i)
  choose M hM using h
  exact ⟨M, hM⟩

/-! ### The cut-off function `χ₀ P` -/

/-- The closed support of `χ₀ P` lies in the closed ball of radius `3`. -/
theorem tsupport_polynomialCutoff_mul_subset :
    tsupport (fun X => polynomialCutoff d X * P X) ⊆ closedBall 0 3 :=
  tsupport_mul_subset_left.trans tsupport_polynomialCutoff.subset

/-- `χ₀ P` has compact support. -/
theorem hasCompactSupport_polynomialCutoff_mul :
    HasCompactSupport (fun X => polynomialCutoff d X * P X) :=
  hasCompactSupport_polynomialCutoff.mul_right

/-- `χ₀ P` is of class `C²` when `P` is. -/
theorem contDiff_polynomialCutoff_mul (hP : ContDiff ℝ 2 P) :
    ContDiff ℝ 2 (fun X => polynomialCutoff d X * P X) :=
  contDiff_polynomialCutoff.mul hP

/-- The Laplacian of `χ₀ P` vanishes outside the closed ball of radius `3`. -/
theorem laplacian_polynomialCutoff_mul_eq_zero {Y : Space d} (hY : 3 < ‖Y‖) :
    Δ (fun X => polynomialCutoff d X * P X) Y = 0 :=
  laplacian_eq_zero_of_notMem_tsupport fun h =>
    (mem_closedBall_zero_iff.1 (tsupport_polynomialCutoff_mul_subset h)).not_gt hY

/-! ### Support and regularity of the source -/

/-- The source vanishes on the open ball of radius `2`, where `χ₀ P = P` is harmonic. -/
theorem cutoffSource_eq_zero_of_norm_lt (hΔP : ∀ X, Δ P X = 0) {Y : Space d} (hY : ‖Y‖ < 2) :
    cutoffSource d a P Y = 0 := by
  have h : (fun X => polynomialCutoff d X * P X) =ᶠ[𝓝 Y] P := by
    filter_upwards [polynomialCutoff_eventuallyEq_one hY] with X hX
    rw [hX, Pi.one_apply, one_mul]
  simp only [cutoffSource, (laplacian_congr_nhds h).eq_of_nhds, hΔP Y, mul_zero, neg_zero]

/-- The source vanishes outside the closed ball of radius `3`. -/
theorem cutoffSource_eq_zero_of_three_lt_norm {Y : Space d} (hY : 3 < ‖Y‖) :
    cutoffSource d a P Y = 0 := by
  simp only [cutoffSource, laplacian_polynomialCutoff_mul_eq_zero hY, mul_zero, neg_zero]

/-- The source is continuous. -/
theorem continuous_cutoffSource (hP : ContDiff ℝ 2 P) : Continuous (cutoffSource d a P) :=
  (continuous_const.mul (continuous_laplacian (contDiff_polynomialCutoff_mul hP))).neg

/-- The source has compact support. -/
theorem hasCompactSupport_cutoffSource : HasCompactSupport (cutoffSource d a P) :=
  HasCompactSupport.intro (isCompact_closedBall 0 3) fun Y hY =>
    cutoffSource_eq_zero_of_three_lt_norm (by simpa using hY)

/-! ### The Newtonian potential of the source -/

/-- The source has zero mean. -/
theorem integral_cutoffSource (hP : ContDiff ℝ 2 P) : ∫ Y, cutoffSource d a P Y = 0 := by
  set u : Space d → ℝ := fun X => polynomialCutoff d X * P X
  let ψ : ContDiffBump (0 : Space d) := ⟨4, 5, by norm_num, by norm_num⟩
  have h1 : ∀ Y, cutoffSource d a P Y = -a * (Δ u Y * ψ Y) := by
    intro Y
    rcases le_or_gt ‖Y‖ 3 with hY | hY
    · rw [ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (by linarith)), mul_one]
      simp only [cutoffSource, u, neg_mul]
    · rw [cutoffSource_eq_zero_of_three_lt_norm hY, laplacian_polynomialCutoff_mul_eq_zero hY,
        zero_mul, mul_zero]
  have h2 : ∀ X, u X * Δ (⇑ψ) X = 0 := by
    intro X
    rcases lt_or_ge ‖X‖ 4 with hX | hX
    · have h : Δ (⇑ψ) X = Δ (fun _ : Space d => (1 : ℝ)) X :=
        (laplacian_congr_nhds (ψ.eventuallyEq_one_of_mem_ball (mem_ball_zero_iff.2 hX))).eq_of_nhds
      rw [h, laplacian_const, Pi.zero_apply, mul_zero]
    · simp only [u, polynomialCutoff_eq_zero (show (3 : ℝ) ≤ ‖X‖ by linarith), zero_mul]
  have h3 : ∫ X, u X * Δ (⇑ψ) X = 0 := by simp only [h2, integral_zero]
  simp_rw [h1]
  rw [integral_const_mul, ← integral_mul_laplacian_eq (f := u) (contDiff_polynomialCutoff_mul hP)
    ψ.contDiff ψ.hasCompactSupport, h3, mul_zero]

/-- **Newtonian potential of the source**: `Γ ⋆ F = χ₀ P` on `ℝ^d`. -/
theorem newtonPotential_cutoffSource (hd : 2 ≤ d) (ha : 0 < a) (hP : ContDiff ℝ 2 P) :
    newtonPotential d a (cutoffSource d a P) = fun X => polynomialCutoff d X * P X := by
  set u : Space d → ℝ := fun X => polynomialCutoff d X * P X
  have hu : ContDiff ℝ 2 u := contDiff_polynomialCutoff_mul hP
  have hFc : Continuous (cutoffSource d a P) := continuous_cutoffSource hP
  have hFm : Measurable (cutoffSource d a P) := hFc.measurable
  have hFs : HasCompactSupport (cutoffSource d a P) := hasCompactSupport_cutoffSource
  have hFb : ∃ C, ∀ Y, |cutoffSource d a P Y| ≤ C := by
    obtain ⟨C, hC⟩ := hFc.bounded_above_of_compact_support hFs
    exact ⟨C, fun Y => by simpa [Real.norm_eq_abs] using hC Y⟩
  set N := newtonPotential d a (cutoffSource d a P)
  have hN : Continuous N := continuous_newtonPotential hd ha hFm hFb hFs
  have hW : IsWeakHarmonicOn (fun X => N X - u X) univ := by
    intro φ hφ hφc _
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hΔφc : Continuous (Δ φ) := continuous_laplacian hφ2
    have hΔφs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
    have hweak := integral_newtonPotential_mul_laplacian hd ha hFm hFb hFs hφ hφc
    have hgreen := integral_mul_laplacian_eq (μ := volume) hu hφ2 hφc
    have e1 : ∫ X, N X * (a * Δ φ X) = a * ∫ X, N X * Δ φ X := by
      rw [← integral_const_mul]
      congr 1
      ext X
      ring
    have e2 : ∫ X, cutoffSource d a P X * φ X = -(a * ∫ X, Δ u X * φ X) := by
      rw [← integral_const_mul, ← integral_neg]
      congr 1
      ext X
      simp only [cutoffSource, u]
      ring
    have key : ∫ X, N X * Δ φ X = ∫ X, u X * Δ φ X := by
      refine mul_left_cancel₀ ha.ne' ?_
      rw [← e1, hweak, e2, hgreen, neg_neg]
    have i1 : Integrable (fun X => N X * Δ φ X) :=
      (hN.mul hΔφc).integrable_of_hasCompactSupport hΔφs.mul_left
    have i2 : Integrable (fun X => u X * Δ φ X) :=
      (hu.continuous.mul hΔφc).integrable_of_hasCompactSupport hΔφs.mul_left
    simp_rw [sub_mul]
    rw [integral_sub i1 i2, key, sub_self]
  have hlim : Tendsto (fun X => N X - u X) (cocompact (Space d)) (𝓝 0) := by
    have h1 := tendsto_newtonPotential_sub hd ha hFm hFb hFs
    rw [integral_cutoffSource hP] at h1
    simp only [zero_mul, sub_zero] at h1
    simpa using h1.sub hasCompactSupport_polynomialCutoff_mul.is_zero_at_infty
  have h0 := IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact_space (by omega)
    (hN.sub hu.continuous) hW hlim
  funext X
  exact sub_eq_zero.1 (congrFun h0 X)

/-- **Newtonian potential of the source on `B_2`**: `Γ ⋆ F = P` on the closed ball of
radius `2`. -/
theorem newtonPotential_cutoffSource_of_norm_le (hd : 2 ≤ d) (ha : 0 < a) (hP : ContDiff ℝ 2 P)
    {X : Space d} (hX : ‖X‖ ≤ 2) : newtonPotential d a (cutoffSource d a P) X = P X := by
  simp only [newtonPotential_cutoffSource hd ha hP, polynomialCutoff_eq_one hX, one_mul]

/-! ### Bounds on the source -/

/-- The Laplacian along the standard basis of `ℝ^d`. -/
theorem laplacian_eq_sum_basisFun (f : Space d → ℝ) (Y : Space d) :
    Δ f Y = ∑ i, iteratedFDeriv ℝ 2 f Y
      ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i] :=
  congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin d) ℝ)) Y

/-- The trace of a bilinear form on `ℝ^d` is bounded by `d` times its norm. -/
theorem abs_sum_basisFun_le (T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Space d) ℝ) :
    |∑ i, T ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i]| ≤
      d * ‖T‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ i, |T ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i]|
      ≤ ‖T‖ := fun i => by
    have := T.le_opNorm ![EuclideanSpace.basisFun (Fin d) ℝ i, EuclideanSpace.basisFun (Fin d) ℝ i]
    simpa [Fin.prod_univ_two, (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i] using this
  calc _ ≤ ∑ _i : Fin d, ‖T‖ := Finset.sum_le_sum fun i _ => h i
    _ = d * ‖T‖ := by simp

/-- The Laplacian is bounded by `d` times the norm of the Hessian. -/
theorem abs_laplacian_le (f : Space d → ℝ) (Y : Space d) :
    |Δ f Y| ≤ d * ‖iteratedFDeriv ℝ 2 f Y‖ := by
  rw [laplacian_eq_sum_basisFun]
  exact abs_sum_basisFun_le _

/-- The increments of the Laplacian are bounded by `d` times those of the Hessian. -/
theorem abs_laplacian_sub_le (f : Space d → ℝ) (Y Y' : Space d) :
    |Δ f Y - Δ f Y'| ≤ d * ‖iteratedFDeriv ℝ 2 f Y - iteratedFDeriv ℝ 2 f Y'‖ := by
  rw [laplacian_eq_sum_basisFun, laplacian_eq_sum_basisFun, ← Finset.sum_sub_distrib]
  simp only [← sub_apply]
  exact abs_sum_basisFun_le _

/-- **Derivative bounds for `χ₀ P`.** If `P` is harmonic on `ℝ^d` with `|P| ≤ B` on `B_4`, and
`M i` bounds the `i`-th derivative of the cutoff, then the `k`-th derivative of `χ₀ P` is bounded
by `∑_{i ≤ k} (k choose i) M i C(d, k - i) B`, with `C(d, j) = harmonicDerivConst d j`. -/
theorem norm_iteratedFDeriv_polynomialCutoff_mul_le {M : ℕ → ℝ}
    (hM : ∀ i Y, ‖iteratedFDeriv ℝ i (polynomialCutoff d) Y‖ ≤ M i) {B : ℝ}
    (hP : HarmonicOnNhd P univ) (hB : ∀ X ∈ closedBall (0 : Space d) 4, |P X| ≤ B) (k : ℕ)
    (Y : Space d) :
    ‖iteratedFDeriv ℝ k (fun X => polynomialCutoff d X * P X) Y‖ ≤
      (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * harmonicDerivConst d (k - i)) * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  have hterm : ∀ i j, ‖iteratedFDeriv ℝ i (polynomialCutoff d) Y‖ * ‖iteratedFDeriv ℝ j P Y‖ ≤
      M i * (harmonicDerivConst d j * B) := by
    intro i j
    rcases le_or_gt ‖Y‖ 3 with hY | hY
    · have hball : ball Y 1 ⊆ closedBall (0 : Space d) 4 := fun y hy => by
        rw [mem_closedBall_zero_iff]
        rw [mem_ball, dist_eq_norm] at hy
        linarith [norm_sub_norm_le y Y]
      have hPj : ‖iteratedFDeriv ℝ j P Y‖ ≤ harmonicDerivConst d j * B := by
        have := HarmonicOnNhd.norm_iteratedFDeriv_le one_pos (fun y _ => hP y (mem_univ y))
          (fun y hy => hB y (hball hy)) j
        simpa [finrank_euclideanSpace_fin] using this
      exact mul_le_mul (hM i Y) hPj (norm_nonneg _) ((norm_nonneg _).trans (hM i Y))
    · have h0 : iteratedFDeriv ℝ i (polynomialCutoff d) Y = 0 := by
        refine Function.notMem_support.1 fun h => ?_
        have := tsupport_polynomialCutoff ▸ support_iteratedFDeriv_subset i h
        rw [mem_closedBall_zero_iff] at this
        linarith
      rw [h0, norm_zero, zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (hM i Y))
        (mul_nonneg (harmonicDerivConst_nonneg _ _) hB0)
  refine (norm_iteratedFDeriv_mul_le (contDiff_polynomialCutoff (n := ⊤))
    (HarmonicOnNhd.contDiff hP) Y (WithTop.coe_le_coe.mpr le_top)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := mul_le_mul_of_nonneg_left (hterm i (k - i)) (Nat.cast_nonneg (k.choose i) : (0 : ℝ) ≤ _)
  calc _ = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (polynomialCutoff d) Y‖ *
        ‖iteratedFDeriv ℝ (k - i) P Y‖) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **Bounds on the source.** There is a constant `C`, depending only on `d` and `a`, such that
for every harmonic `P` with `|P| ≤ B` on `B_4`, the source `F = -a Δ(χ₀ P)` satisfies
`|F| ≤ C B` and `|F(Y) - F(Y')| ≤ C B ‖Y - Y'‖`. -/
theorem exists_abs_cutoffSource_le (d : ℕ) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Space d → ℝ) (B : ℝ), ContDiff ℝ 2 P → (∀ X, Δ P X = 0) →
      (∀ X ∈ closedBall (0 : Space d) 4, |P X| ≤ B) →
      (∀ Y, |cutoffSource d a P Y| ≤ C * B) ∧
        ∀ Y Y', |cutoffSource d a P Y - cutoffSource d a P Y'| ≤ C * B * ‖Y - Y'‖ := by
  obtain ⟨M, hM⟩ := exists_norm_iteratedFDeriv_polynomialCutoff_le d
  have hM0 : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hM i 0)
  set K : ℕ → ℝ := fun k =>
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * harmonicDerivConst d (k - i)
  have hK : ∀ k, 0 ≤ K k := fun k => Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM0 i)) (harmonicDerivConst_nonneg _ _)
  have hA : 0 ≤ |a| * d := mul_nonneg (abs_nonneg a) (Nat.cast_nonneg d)
  refine ⟨|a| * d * (K 2 + K 3), mul_nonneg hA (add_nonneg (hK 2) (hK 3)),
    fun P B hP hΔP hB => ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (mem_closedBall_self (by norm_num)))
  set u : Space d → ℝ := fun X => polynomialCutoff d X * P X
  have hPh : HarmonicOnNhd P univ :=
    harmonicOnNhd_of_laplacian_eq_zero isOpen_univ hP.contDiffOn fun y _ => hΔP y
  have hus : ContDiff ℝ 3 u := contDiff_polynomialCutoff.mul (HarmonicOnNhd.contDiff hPh (n := 3))
  have hD : ∀ k Y, ‖iteratedFDeriv ℝ k u Y‖ ≤ K k * B := fun k Y =>
    norm_iteratedFDeriv_polynomialCutoff_mul_le hM hPh hB k Y
  have hF : ∀ Y, cutoffSource d a P Y = -(a * Δ u Y) := fun Y => rfl
  have hLip : ∀ Y Y', ‖iteratedFDeriv ℝ 2 u Y - iteratedFDeriv ℝ 2 u Y'‖ ≤
      K 3 * B * ‖Y - Y'‖ := by
    intro Y Y'
    have hdiff : Differentiable ℝ (iteratedFDeriv ℝ 2 u) :=
      hus.differentiable_iteratedFDeriv (m := 2) (by norm_num)
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hdiff x)
      (fun x _ => by rw [norm_fderiv_iteratedFDeriv]; exact hD 3 x) (mem_univ Y') (mem_univ Y)
  constructor
  · intro Y
    rw [hF, abs_neg, abs_mul]
    calc |a| * |Δ u Y| ≤ |a| * (d * ‖iteratedFDeriv ℝ 2 u Y‖) :=
          mul_le_mul_of_nonneg_left (abs_laplacian_le u Y) (abs_nonneg a)
      _ ≤ |a| * (d * (K 2 * B)) := by gcongr; exact hD 2 Y
      _ = |a| * d * K 2 * B := by ring
      _ ≤ |a| * d * K 2 * B + |a| * d * K 3 * B :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg hA (hK 3)) hB0)
      _ = |a| * d * (K 2 + K 3) * B := by ring
  · intro Y Y'
    rw [hF, hF, neg_sub_neg, ← mul_sub, abs_mul, abs_sub_comm]
    calc |a| * |Δ u Y - Δ u Y'| ≤
          |a| * (d * ‖iteratedFDeriv ℝ 2 u Y - iteratedFDeriv ℝ 2 u Y'‖) :=
          mul_le_mul_of_nonneg_left (abs_laplacian_sub_le u Y Y') (abs_nonneg a)
      _ ≤ |a| * (d * (K 3 * B * ‖Y - Y'‖)) := by gcongr; exact hLip Y Y'
      _ = |a| * d * K 3 * B * ‖Y - Y'‖ := by ring
      _ ≤ |a| * d * K 3 * B * ‖Y - Y'‖ + |a| * d * K 2 * B * ‖Y - Y'‖ :=
          le_add_of_nonneg_right
            (mul_nonneg (mul_nonneg (mul_nonneg hA (hK 2)) hB0) (norm_nonneg _))
      _ = |a| * d * (K 2 + K 3) * B * ‖Y - Y'‖ := by ring

end SandpileBall
