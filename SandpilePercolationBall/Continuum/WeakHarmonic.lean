import SandpilePercolationBall.Continuum.MeanValue

/-!
# Weakly harmonic and weakly subharmonic functions

Let `E` be a finite-dimensional real inner product space with a measure `μ` (by default the volume)
and let `O ⊆ E`. Test functions are smooth functions `φ` with compact support and
`tsupport φ ⊆ O`, as in `IsWeakPoissonSolution`.

* `IsWeakSubharmonicOn W O μ`: `0 ≤ ∫ W Δφ dμ` for every nonnegative test function `φ`.
* `IsWeakHarmonicOn W O μ`: `∫ W Δφ dμ = 0` for every test function `φ`.

The main result of this file is the **weak sub-mean value property**
(`IsWeakSubharmonicOn.le_mollify`): if `W` is locally integrable, continuous on
`closedBall z (3 R)` and weakly subharmonic there, then `W(z) ≤ (W ⋆ ρ_R)(z)` for the radial
mollifier `ρ_R`. For a weakly harmonic `W` this is an equality (`IsWeakHarmonicOn.eq_mollify`).

The proof mollifies at a smaller scale `δ`: `W_δ = W ⋆ ρ_δ` is smooth with
`Δ W_δ(w) = ∫ W Δ[ρ_δ(w - ·)] ≥ 0`, so `W_δ(z) ≤ (W_δ ⋆ ρ_R)(z)` by the classical sub-mean value
property, and `W_δ → W` uniformly near `z` as `δ → 0`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- `W` is weakly subharmonic on `O`, i.e. `Δ W ≥ 0` in the sense of distributions on `O`:
`0 ≤ ∫ W Δφ dμ` for every smooth `φ ≥ 0` with compact support in `O`. -/
def IsWeakSubharmonicOn (W : E → ℝ) (O : Set E) (μ : Measure E := by volume_tac) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    (∀ X, 0 ≤ φ X) → 0 ≤ ∫ X, W X * Δ φ X ∂μ

/-- `W` is weakly harmonic on `O`, i.e. `Δ W = 0` in the sense of distributions on `O`:
`∫ W Δφ dμ = 0` for every smooth `φ` with compact support in `O`. -/
def IsWeakHarmonicOn (W : E → ℝ) (O : Set E) (μ : Measure E := by volume_tac) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ X, W X * Δ φ X ∂μ = 0

variable {μ : Measure E} {W : E → ℝ} {O O' K : Set E}

theorem IsWeakSubharmonicOn.mono (h : IsWeakSubharmonicOn W O μ) (hO : O' ⊆ O) :
    IsWeakSubharmonicOn W O' μ :=
  fun φ hφ hφc hφO hφ0 => h φ hφ hφc (hφO.trans hO) hφ0

theorem IsWeakHarmonicOn.mono (h : IsWeakHarmonicOn W O μ) (hO : O' ⊆ O) :
    IsWeakHarmonicOn W O' μ :=
  fun φ hφ hφc hφO => h φ hφ hφc (hφO.trans hO)

theorem IsWeakHarmonicOn.isWeakSubharmonicOn (h : IsWeakHarmonicOn W O μ) :
    IsWeakSubharmonicOn W O μ :=
  fun φ hφ hφc hφO _ => (h φ hφ hφc hφO).ge

theorem IsWeakHarmonicOn.neg (h : IsWeakHarmonicOn W O μ) : IsWeakHarmonicOn (-W) O μ := by
  intro φ hφ hφc hφO
  simp [neg_mul, integral_neg, h φ hφ hφc hφO]

/-- Integrals against test functions supported in `O' ⊆ K` only see the values on `K`. -/
theorem integral_indicator_mul_laplacian {φ : E → ℝ} (hφK : tsupport φ ⊆ K) :
    ∫ X, K.indicator W X * Δ φ X ∂μ = ∫ X, W X * Δ φ X ∂μ := by
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  by_cases hX : X ∈ K
  · simp [indicator_of_mem hX]
  · simp [laplacian_eq_zero_of_notMem_tsupport fun h => hX (hφK h)]

theorem IsWeakSubharmonicOn.indicator (h : IsWeakSubharmonicOn W O μ) (hK : O' ⊆ K)
    (hO : O' ⊆ O) : IsWeakSubharmonicOn (K.indicator W) O' μ := by
  intro φ hφ hφc hφO hφ0
  rw [integral_indicator_mul_laplacian (hφO.trans hK)]
  exact h φ hφ hφc (hφO.trans hO) hφ0

theorem IsWeakHarmonicOn.indicator (h : IsWeakHarmonicOn W O μ) (hK : O' ⊆ K)
    (hO : O' ⊆ O) : IsWeakHarmonicOn (K.indicator W) O' μ := by
  intro φ hφ hφc hφO
  rw [integral_indicator_mul_laplacian (hφO.trans hK)]
  exact h φ hφ hφc (hφO.trans hO)

variable [BorelSpace E] [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A function continuous on `O` is integrable against a continuous function with compact support
in `O`. -/
theorem integrable_mul_of_continuousOn (hW : ContinuousOn W O) {ψ : E → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    Integrable (fun X => W X * ψ X) μ := by
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero
    (((hW.mono hψO).mul hψ.continuousOn).integrableOn_compact hψc) fun X hX => ?_
  simp [image_eq_zero_of_notMem_tsupport hX]

/-! ### The Laplacian of a mollification -/

/-- The mollification of a weakly subharmonic function is subharmonic. -/
theorem laplacian_mollify_nonneg {δ : ℝ} (hδ : 0 < δ) (hW : LocallyIntegrable W μ) {x : E}
    (h : IsWeakSubharmonicOn W (closedBall x δ) μ) : 0 ≤ Δ (mollify μ δ W) x := by
  rw [laplacian_mollify hδ hW]
  exact h _ (contDiff_mollifier_comp_sub δ x) (hasCompactSupport_mollifier_comp_sub hδ x)
    (tsupport_mollifier_comp_sub_subset hδ x) fun s => mollifier_nonneg δ _

/-- The mollification of a weakly harmonic function is harmonic. -/
theorem laplacian_mollify_eq_zero {δ : ℝ} (hδ : 0 < δ) (hW : LocallyIntegrable W μ) {x : E}
    (h : IsWeakHarmonicOn W (closedBall x δ) μ) : Δ (mollify μ δ W) x = 0 := by
  rw [laplacian_mollify hδ hW]
  exact h _ (contDiff_mollifier_comp_sub δ x) (hasCompactSupport_mollifier_comp_sub hδ x)
    (tsupport_mollifier_comp_sub_subset hδ x)

/-! ### The weak (sub-)mean value property -/

/-- **Weak sub-mean value property.** A locally integrable function that is continuous and weakly
subharmonic on `closedBall z (3 R)` lies below its mollification at scale `R` at the point `z`. -/
theorem IsWeakSubharmonicOn.le_mollify {z : E} {R : ℝ} (hR : 0 < R)
    (hW : LocallyIntegrable W μ) (hc : ContinuousOn W (closedBall z (3 * R)))
    (h : IsWeakSubharmonicOn W (closedBall z (3 * R)) μ) : W z ≤ mollify μ R W z := by
  have hUC := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall z (3 * R)).uniformContinuousOn_of_continuous hc)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ρ, hρ, hρW⟩ := hUC (ε / 2) (by positivity)
  set δ := min (ρ / 2) R
  have hδ : 0 < δ := lt_min (by positivity) hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  -- `W_δ` is uniformly within `ε / 2` of `W` on `closedBall z (2 R)`
  have happrox : ∀ w ∈ closedBall z (2 * R), |mollify μ δ W w - W w| ≤ ε / 2 := by
    intro w hw
    rw [mem_closedBall] at hw
    refine abs_mollify_sub_le hδ hW fun t ht => ?_
    rw [mem_closedBall_zero_iff] at ht
    have hwK : w ∈ closedBall z (3 * R) := by rw [mem_closedBall]; linarith
    have hdist : dist (w - t) w = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    have hwtK : w - t ∈ closedBall z (3 * R) := by
      rw [mem_closedBall]
      linarith [dist_triangle (w - t) w z]
    have h1 := hρW (w - t) hwtK w hwK (by rw [hdist]; linarith)
    rw [Real.dist_eq] at h1
    exact h1.le
  -- `W_δ` is smooth and subharmonic on `ball z (2 R)`
  have hWδ : ContDiff ℝ 2 (mollify μ δ W) := contDiff_mollify hδ hW
  have hΔ : ∀ w ∈ ball z (2 * R), 0 ≤ Δ (mollify μ δ W) w := fun w hw =>
    laplacian_mollify_nonneg hδ hW (h.mono (closedBall_subset_closedBall' (by
      rw [mem_ball] at hw
      linarith)))
  have hsub : mollify μ δ W z ≤ mollify μ R (mollify μ δ W) z :=
    le_mollify_of_laplacian_nonneg isOpen_ball hR (closedBall_subset_ball (by linarith))
      hWδ.contDiffOn hΔ
  have h1 := abs_le.1 (happrox z (mem_closedBall_self (by positivity)))
  have h2 := abs_le.1 (abs_mollify_sub_mollify_le hR hWδ.continuous.locallyIntegrable hW
    (x := z) fun t ht => happrox (z - t) (by
      rw [mem_closedBall_zero_iff] at ht
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith))
  linarith [h1.1, h2.2]

/-- **Weak mean value property.** A locally integrable function that is continuous and weakly
harmonic on `closedBall z (3 R)` equals its mollification at scale `R` at the point `z`. -/
theorem IsWeakHarmonicOn.eq_mollify {z : E} {R : ℝ} (hR : 0 < R)
    (hW : LocallyIntegrable W μ) (hc : ContinuousOn W (closedBall z (3 * R)))
    (h : IsWeakHarmonicOn W (closedBall z (3 * R)) μ) : W z = mollify μ R W z := by
  have h1 := h.isWeakSubharmonicOn.le_mollify hR hW hc
  have h2 := h.neg.isWeakSubharmonicOn.le_mollify hR hW.neg hc.neg
  rw [mollify_neg] at h2
  simp only [Pi.neg_apply, neg_le_neg_iff] at h2
  exact le_antisymm h1 h2

end SandpileBall
