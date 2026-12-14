import SandpilePercolationBall.Continuum.HarmonicEstimatesTaylor

/-!
# Taylor polynomials of harmonic functions are harmonic

Let `E` be a finite-dimensional real inner product space and let `W : E → ℝ` be harmonic near
`x₀`. Then every Taylor polynomial `T_j W = taylorPoly W x₀ j` of `W` at `x₀` is harmonic on the
whole space (`HarmonicAt.harmonicOnNhd_taylorPoly`, `HarmonicAt.laplacian_taylorPoly_eq_zero`).

## Proof

The argument does not use the symmetry of iterated derivatives. Let `W̃` be a smooth function
equal to `W` near `x₀` (a mollification of `W`), let `φ` be a test function and set
`F(t) = ∫ W̃(x₀ + t (X - x₀)) Δφ(X) dX`. Since `Δ[X ↦ f(a + t X)] = t² (Δf)(a + t X)`
(`laplacian_comp_add_smul`), Green's identity shows `F(t) = 0` for `t` near `0`. Differentiating
under the integral (`iteratedDeriv_integral_comp_add_smul_mul`),
`0 = F⁽ᵏ⁾(0) = ∫ D^k W(x₀)(X - x₀, …, X - x₀) Δφ(X) dX`. Hence `T_j W` is weakly harmonic on the
whole space, and harmonic by Weyl's lemma.
-/

open MeasureTheory InnerProductSpace Laplacian Set Filter Topology Metric Function Module

namespace SandpileBall

/-! ### The Laplacian of a function composed with a dilation -/

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of `X ↦ f(a + c X)` is `c² (Δf)(a + c X)`. -/
theorem laplacian_comp_add_smul {f : E → ℝ} (hf : ContDiff ℝ 2 f) (a : E) (c : ℝ) (X : E) :
    Δ (fun X => f (a + c • X)) X = c ^ 2 * Δ f (a + c • X) := by
  set b := stdOrthonormalBasis ℝ E
  set L : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E
  have hf' : ContDiff ℝ 2 fun Z => f (a + Z) := hf.comp (contDiff_const.add contDiff_id)
  have hcomp : (fun X => f (a + c • X)) = (fun Z => f (a + Z)) ∘ L := by
    funext X
    simp [L]
  rw [hcomp, laplacian_eq_iteratedFDeriv_orthonormalBasis _ b,
    laplacian_eq_iteratedFDeriv_orthonormalBasis f b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L.iteratedFDeriv_comp_right hf' X (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have h : (fun j => L (![b i, b i] j)) = fun j => c • ![b i, b i] j := by
    funext j
    simp [L]
  rw [h, ContinuousMultilinearMap.map_smul_univ]
  simp [L, sq]

end Dilation

/-! ### Differentiation under the integral sign -/

section Parametric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {f ψ : E → ℝ}

/-- The derivative in `t` of `∫ D^k f(x₀ + t (X - x₀))(X - x₀, …) ψ(X) dX` is
`∫ D^{k+1} f(x₀ + t (X - x₀))(X - x₀, …) ψ(X) dX`, for smooth `f` and continuous `ψ` with
compact support. -/
theorem hasDerivAt_integral_iteratedFDeriv_mul (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (x₀ : E) (k : ℕ) (t₀ : ℝ) :
    HasDerivAt
      (fun t => ∫ X, iteratedFDeriv ℝ k f (x₀ + t • (X - x₀)) (fun _ => X - x₀) * ψ X ∂μ)
      (∫ X, iteratedFDeriv ℝ (k + 1) f (x₀ + t₀ • (X - x₀)) (fun _ => X - x₀) * ψ X ∂μ) t₀ := by
  have hc : ∀ m : ℕ, Continuous fun p : ℝ × E =>
      iteratedFDeriv ℝ m f (x₀ + p.1 • (p.2 - x₀)) (fun _ => p.2 - x₀) := by
    intro m
    have := hf.continuous_iteratedFDeriv (m := m) (by simp)
    fun_prop
  have hcF : ∀ (m : ℕ) (t : ℝ), Continuous fun X =>
      iteratedFDeriv ℝ m f (x₀ + t • (X - x₀)) (fun _ => X - x₀) * ψ X :=
    fun m t => ((hc m).comp (continuous_const.prodMk continuous_id)).mul hψ
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ 1).prod hψc).exists_bound_of_continuousOn
    (hc (k + 1)).continuousOn
  have hderiv : ∀ (X : E) (t : ℝ), HasDerivAt
      (fun t => iteratedFDeriv ℝ k f (x₀ + t • (X - x₀)) (fun _ => X - x₀) * ψ X)
      (iteratedFDeriv ℝ (k + 1) f (x₀ + t • (X - x₀)) (fun _ => X - x₀) * ψ X) t := by
    intro X t
    have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t : ℝ => f (x₀ + t • (X - x₀)) :=
      hf.comp (by fun_prop)
    have hm : ∀ m ≤ k + 1, ∀ t : ℝ, iteratedDeriv m (fun t : ℝ => f (x₀ + t • (X - x₀))) t =
        iteratedFDeriv ℝ m f (x₀ + t • (X - x₀)) (fun _ => X - x₀) := fun m hm t =>
      iteratedDeriv_comp_add_smul (m := k + 1) isOpen_univ (hf.of_le (by simp)).contDiffOn
        (mem_univ _) hm
    have h1 := ((hg.differentiable_iteratedDeriv k
      (by exact_mod_cast ENat.natCast_lt_top k)) t).hasDerivAt
    rw [← iteratedDeriv_succ, hm (k + 1) le_rfl] at h1
    have h2 : HasDerivAt (fun t => iteratedFDeriv ℝ k f (x₀ + t • (X - x₀)) (fun _ => X - x₀))
        (iteratedFDeriv ℝ (k + 1) f (x₀ + t • (X - x₀)) (fun _ => X - x₀)) t := by
      rw [show (fun t => iteratedFDeriv ℝ k f (x₀ + t • (X - x₀)) (fun _ => X - x₀)) =
        iteratedDeriv k (fun t : ℝ => f (x₀ + t • (X - x₀))) from
          funext fun t => (hm k (Nat.le_succ k) t).symm]
      exact h1
    exact h2.mul_const (ψ X)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun X => M * ‖ψ X‖)
    (ball_mem_nhds t₀ one_pos) (Eventually.of_forall fun t => (hcF k t).aestronglyMeasurable)
    ((hcF k t₀).integrable_of_hasCompactSupport hψc.mul_left)
    (hcF (k + 1) t₀).aestronglyMeasurable (Eventually.of_forall fun X t ht => ?_)
    ((continuous_const.mul hψ.norm).integrable_of_hasCompactSupport hψc.norm.mul_left)
    (Eventually.of_forall fun X t _ => hderiv X t)).2
  rw [norm_mul]
  by_cases hX : X ∈ tsupport ψ
  · exact mul_le_mul_of_nonneg_right (hM (t, X) ⟨ball_subset_closedBall ht, hX⟩) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hX]

/-- The iterated derivatives of `t ↦ ∫ f(x₀ + t (X - x₀)) ψ(X) dX`, for smooth `f` and continuous
`ψ` with compact support. -/
theorem iteratedDeriv_integral_comp_add_smul_mul (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (x₀ : E) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ => ∫ X, f (x₀ + t • (X - x₀)) * ψ X ∂μ) =
      fun t => ∫ X, iteratedFDeriv ℝ k f (x₀ + t • (X - x₀)) (fun _ => X - x₀) * ψ X ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    exact (hasDerivAt_integral_iteratedFDeriv_mul hf hψ hψc x₀ k t).deriv

end Parametric

/-! ### Harmonicity of Taylor polynomials -/

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : E → ℝ}

/-- If `W` is harmonic on `ball x₀ s`, then the homogeneous polynomial
`X ↦ D^k W(x₀)(X - x₀, …, X - x₀)` is weakly harmonic on the whole space. -/
theorem HarmonicOnNhd.integral_iteratedFDeriv_mul_laplacian_eq_zero [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {x₀ : E} {s : ℝ} (hs : 0 < s)
    (hW : HarmonicOnNhd W (ball x₀ s)) (k : ℕ) {φ : E → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, iteratedFDeriv ℝ k W x₀ (fun _ => X - x₀) * Δ φ X ∂μ = 0 := by
  set W' := mollify μ (s / 2) ((closedBall x₀ (3 * s / 4)).indicator W)
  have hW' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W' :=
    contDiff_mollify (by positivity) (HarmonicOnNhd.integrable_indicator hs hW).locallyIntegrable
  have heq : EqOn W W' (ball x₀ (s / 4)) := HarmonicOnNhd.eqOn_mollify hs hW
  have hΔ : ∀ z ∈ ball x₀ (s / 4), Δ W' z = 0 := fun z hz => by
    rw [← (laplacian_congr_nhds (eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) heq)).eq_of_nhds]
    exact HarmonicOnNhd.laplacian_eq_zero hW (ball_subset_ball (by linarith) hz)
  have hk : iteratedFDeriv ℝ k W x₀ = iteratedFDeriv ℝ k W' x₀ :=
    ((eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self (by positivity))) heq).iteratedFDeriv
      ℝ k).eq_of_nhds
  have hψ : Continuous (Δ φ) := continuous_laplacian (hφ.of_le (by simp))
  have hψc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  obtain ⟨R, hR⟩ := hφc.isCompact.isBounded.subset_closedBall x₀
  set R' := max R 0 + 1
  have hR' : 0 < R' := by positivity
  have hF : (fun t : ℝ => ∫ X, W' (x₀ + t • (X - x₀)) * Δ φ X ∂μ) =ᶠ[𝓝 0] 0 := by
    filter_upwards [ball_mem_nhds (0 : ℝ) (by positivity : 0 < s / (4 * R'))] with t ht
    rw [mem_ball, dist_zero_right, Real.norm_eq_abs, lt_div_iff₀ (by positivity)] at ht
    have hfun : (fun X => W' (x₀ + t • (X - x₀))) = fun X => W' ((x₀ - t • x₀) + t • X) := by
      funext X
      rw [smul_sub]
      congr 1
      abel
    have hf2 : ContDiff ℝ 2 fun X => W' ((x₀ - t • x₀) + t • X) :=
      (hW'.of_le (by simp)).comp (by fun_prop)
    rw [Pi.zero_apply, show (∫ X, W' (x₀ + t • (X - x₀)) * Δ φ X ∂μ) =
      ∫ X, (fun X => W' (x₀ + t • (X - x₀))) X * Δ φ X ∂μ from rfl, hfun,
      integral_mul_laplacian_eq hf2 (hφ.of_le (by simp)) hφc]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun X => ?_)
    by_cases hX : X ∈ tsupport φ
    · have hXR : ‖X - x₀‖ ≤ R' := by
        have := hR hX
        rw [mem_closedBall, dist_eq_norm] at this
        linarith [le_max_left R 0]
      have hmem : x₀ - t • x₀ + t • X ∈ ball x₀ (s / 4) := by
        rw [mem_ball, dist_eq_norm, show x₀ - t • x₀ + t • X - x₀ = t • (X - x₀) by
          rw [smul_sub]; abel, norm_smul, Real.norm_eq_abs]
        calc |t| * ‖X - x₀‖ ≤ |t| * R' := mul_le_mul_of_nonneg_left hXR (abs_nonneg t)
          _ < s / 4 := by linarith
      dsimp only
      rw [laplacian_comp_add_smul (hW'.of_le (by simp)), hΔ _ hmem, mul_zero, zero_mul,
        Pi.zero_apply]
    · simp [image_eq_zero_of_notMem_tsupport hX]
  have h0 := congrFun (iteratedDeriv_integral_comp_add_smul_mul (μ := μ) hW' hψ hψc x₀ k) 0
  rw [iteratedDeriv_eq_iteratedFDeriv, (hF.iteratedFDeriv ℝ k).eq_of_nhds] at h0
  simpa [hk] using h0.symm

/-- **Taylor polynomials of harmonic functions are harmonic.** If `W` is harmonic near `x₀`, then
its Taylor polynomial `T_j W = taylorPoly W x₀ j` is harmonic on the whole space. -/
theorem HarmonicAt.harmonicOnNhd_taylorPoly {x₀ : E} (hW : HarmonicAt W x₀) (j : ℕ) :
    HarmonicOnNhd (taylorPoly W x₀ j) univ := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.1 (isOpen_setOfPred_harmonicAt W) x₀ hW
  have hWs : HarmonicOnNhd W (ball x₀ s) := fun y hy => hball hy
  have hcont : ∀ k, Continuous fun X => iteratedFDeriv ℝ k W x₀ (fun _ => X - x₀) := fun k =>
    (iteratedFDeriv ℝ k W x₀).coe_continuous.comp (continuous_pi fun _ => by fun_prop)
  have hT : Continuous (taylorPoly W x₀ j) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (hcont k)
  refine IsWeakHarmonicOn.harmonicOnNhd (μ := volume) isOpen_univ hT.continuousOn ?_
  intro φ hφ hφc _
  simp only [taylorPoly, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_eq_zero fun k _ => ?_
    simp_rw [mul_assoc]
    rw [integral_const_mul,
      HarmonicOnNhd.integral_iteratedFDeriv_mul_laplacian_eq_zero hs hWs k hφ hφc, mul_zero]
  · intro k _
    exact ((continuous_const.mul (hcont k)).mul (continuous_laplacian (hφ.of_le (by simp)))
      ).integrable_of_hasCompactSupport (hasCompactSupport_laplacian hφc).mul_left

/-- **Taylor polynomials of harmonic functions are harmonic.** If `W` is harmonic near `x₀`, then
`Δ (T_j W) = 0` everywhere, where `T_j W = taylorPoly W x₀ j`. -/
theorem HarmonicAt.laplacian_taylorPoly_eq_zero {x₀ : E} (hW : HarmonicAt W x₀) (j : ℕ)
    (X : E) : Δ (taylorPoly W x₀ j) X = 0 :=
  HarmonicOnNhd.laplacian_eq_zero (HarmonicAt.harmonicOnNhd_taylorPoly hW j) (mem_univ X)

/-- **Taylor polynomials of weakly harmonic functions are harmonic.** If `W` is continuous and
weakly harmonic on an open set `O ∋ x₀`, then `taylorPoly W x₀ j` is harmonic on the whole
space. -/
theorem IsWeakHarmonicOn.harmonicOnNhd_taylorPoly [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {O : Set E} (hO : IsOpen O) (hc : ContinuousOn W O)
    (hW : IsWeakHarmonicOn W O μ) {x₀ : E} (hx₀ : x₀ ∈ O) (j : ℕ) :
    HarmonicOnNhd (taylorPoly W x₀ j) univ :=
  HarmonicAt.harmonicOnNhd_taylorPoly (hW.harmonicOnNhd hO hc x₀ hx₀) j

end Harmonic

end SandpileBall
