import SandpilePercolationBall.Continuum.IdentificationGrowth

/-!
# Weak solutions are closed under weak forcing limits

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
`O ⊆ E`. If `a Δ W_k = -f_k` weakly on `O`, the `W_k` are continuous on `O` and converge to `W`
uniformly on compact subsets of `O`, and the densities `f_k` converge weakly to `f` on `O`
(`∫ φ f_k → ∫ φ f` for continuous `φ` with compact support in `O`), then `a Δ W = -f` weakly on `O`
(`IsWeakLaplacianEqOn.of_tendsto`). Both sides of the weak equation pass to the limit: the left
side since `|∫ (W_k - W) a Δφ| ≤ ε ∫ |a Δφ|` once `|W_k - W| ≤ ε` on the support of `φ`.

In other words, the set of pairs `(W, f)` solving the weak equation is closed for the topology of
locally uniform convergence of `W` and weak convergence of `f dX`.
-/

open MeasureTheory Laplacian Set Filter Topology Metric

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If `W_k → W` uniformly on the compact support of a continuous `ψ` with compact support in `O`,
and the `W_k` and `W` are continuous on `O`, then `∫ W_k ψ → ∫ W ψ`. -/
theorem tendsto_integral_mul_of_tendsto {W : E → ℝ} {Wk : ℕ → E → ℝ} {O : Set E}
    (hWk : ∀ᶠ k in atTop, ContinuousOn (Wk k) O) (hW : ContinuousOn W O)
    (hlim : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ X ∈ K, |Wk k X - W X| ≤ ε)
    {ψ : E → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (hψO : tsupport ψ ⊆ O) :
    Tendsto (fun k => ∫ X, Wk k X * ψ X ∂μ) atTop (𝓝 (∫ X, W X * ψ X ∂μ)) := by
  have hiW : Integrable (fun X => W X * ψ X) μ :=
    integrable_mul_of_continuousOn hW hψ hψc hψO
  have hiψ : Integrable (fun X => |ψ X|) μ := (hψ.integrable_of_hasCompactSupport hψc).abs
  set I : ℝ := ∫ X, |ψ X| ∂μ with hI_def
  have hI : 0 ≤ I := integral_nonneg fun X => abs_nonneg _
  rw [Metric.tendsto_atTop']
  refine fun ε hε => ?_
  have hε' : 0 < ε / (2 * (I + 1)) := by positivity
  obtain ⟨k₀, hk₀⟩ := (hWk.and (hlim _ hψc.isCompact hψO _ hε')).exists_forall_of_atTop
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨hcont, hclose⟩ := hk₀ k hk.le
  have hik : Integrable (fun X => Wk k X * ψ X) μ :=
    integrable_mul_of_continuousOn hcont hψ hψc hψO
  rw [Real.dist_eq, ← integral_sub hik hiW]
  have hbound : ∀ X, ‖Wk k X * ψ X - W X * ψ X‖ ≤ ε / (2 * (I + 1)) * |ψ X| := fun X => by
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    by_cases hX : X ∈ tsupport ψ
    · exact mul_le_mul_of_nonneg_right (hclose X hX) (abs_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hX, abs_zero, mul_zero, mul_zero]
  have h₁ := norm_integral_le_of_norm_le (hiψ.const_mul (ε / (2 * (I + 1))))
    (Eventually.of_forall hbound)
  rw [integral_const_mul, Real.norm_eq_abs] at h₁
  have h₂ : ε / (2 * (I + 1)) * I < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h₃ : 0 ≤ ε * I := mul_nonneg hε.le hI
    have h₄ : ε * (2 * (I + 1)) = 2 * (ε * I) + 2 * ε := by ring
    linarith
  linarith

/-- **Weak solutions are closed under weak forcing limits.** If `a Δ W_k = -f_k` weakly on `O`,
the `W_k` are continuous on `O` and converge to `W` uniformly on compact subsets of `O`, `W` is
continuous on `O`, and `∫ φ f_k → ∫ φ f` for every continuous `φ` with compact support in `O`,
then `a Δ W = -f` weakly on `O`. -/
theorem IsWeakLaplacianEqOn.of_tendsto {a : ℝ} {W f : E → ℝ} {Wk fk : ℕ → E → ℝ} {O : Set E}
    (h : ∀ᶠ k in atTop,
      IsWeakLaplacianEqOn a (Wk k) (fun X => -fk k X) O μ ∧ ContinuousOn (Wk k) O)
    (hW : ContinuousOn W O)
    (hlim : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ X ∈ K, |Wk k X - W X| ≤ ε)
    (hf : ∀ φ : E → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Tendsto (fun k => ∫ X, φ X * fk k X ∂μ) atTop (𝓝 (∫ X, φ X * f X ∂μ))) :
    IsWeakLaplacianEqOn a W (fun X => -f X) O μ := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hψ : Continuous fun X => a * Δ φ X := continuous_const.mul (continuous_laplacian hφ2)
  have hψc : HasCompactSupport fun X => a * Δ φ X := (hasCompactSupport_laplacian hφc).mul_left
  have hψO : tsupport (fun X => a * Δ φ X) ⊆ O :=
    (tsupport_mul_subset_right).trans ((tsupport_laplacian_subset φ).trans hφO)
  have hL := tendsto_integral_mul_of_tendsto (μ := μ) (h.mono fun k hk => hk.2) hW hlim hψ hψc
    hψO
  have hR : Tendsto (fun k => ∫ X, -fk k X * φ X ∂μ) atTop (𝓝 (∫ X, -f X * φ X ∂μ)) := by
    have e : ∀ g : E → ℝ, ∫ X, -g X * φ X ∂μ = -∫ X, φ X * g X ∂μ := fun g => by
      rw [← integral_neg]
      congr 1
      funext X
      ring
    simp only [e]
    exact (hf φ hφ.continuous hφc hφO).neg
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [h] with k hk
  exact (hk.1 φ hφ hφc hφO).symm

end SandpileBall
