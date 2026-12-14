import SandpilePercolationBall.Walk.LocalLimitRiemann
import SandpilePercolationBall.Walk.Diffusivity

/-!
# From the local limit theorem to the central limit theorem

Let `V ⊆ ℤ^d` have Riemann sums with density `θ > 0` (`HasRiemannSums V θ`), and let
`q : ℝ → ℤ^d → ℝ` be a kernel (`IsLocalLimitKernel V θ σ δ q`): for `t ≥ 0`, `q_t ≥ 0`,
`∑_x q_t(x) = 1` and `q_t = 0` off `V`, and the local limit bound of Dario and Gu
(arXiv:1909.10439v4, Theorem 1) holds at the origin: for some `C, T`, all `x ∈ V`, `t ≥ max 1 T`
and `|x| ≤ t`,
`|q_t(x) - θ⁻¹ p̄(t, x)| ≤ C t^{-d/2-(1/2-δ)} exp(-|x|²/(Ct))`, with `δ < 1/2`.
Then the characteristic function of `q_t` at the scale `√t` converges to that of the Gaussian:
`∑_x q_t(x) exp(i ⟪ξ, x⟫ / √t) → exp(-σ|ξ|²/2)`
(`IsLocalLimitKernel.tendsto_tsum_mul_scaledPlaneWave`).

The proof is deterministic. Fix `ε > 0` and a cutoff `ψ = radialBump 0 n (n + 1)` with
`∫ p̄(1, ·) ψ ≥ 1 - ε` and `|∫ p̄(1, ·) ψ e^{i⟪ξ, ·⟫} - e^{-σ|ξ|²/2}| ≤ ε`. By
`Walk/LocalLimitRiemann.lean`, `∑_x q_t(x) ψ(x/√t) → ∫ p̄(1, ·) ψ` and
`∑_x q_t(x) ψ(x/√t) e^{i⟪ξ, x⟫/√t} → ∫ p̄(1, ·) ψ e^{i⟪ξ, ·⟫}`. The rest of the sum is bounded by
the mass `∑_x q_t(x) (1 - ψ(x/√t)) = 1 - ∑_x q_t(x) ψ(x/√t)`, which is eventually at most `2ε`.

When the heat semigroup of the walk at the origin is given by `q`, this is exactly the property
`IsHomogenizedDiffusivity` with `κ = σ/2` (`IsLocalLimitKernel.tendsto_heatSemigroup`,
`isHomogenizedDiffusivity_of_isLocalLimitKernel`).

## Main statements

* `IsLocalLimitKernel`: the hypotheses on the kernel.
* `IsLocalLimitKernel.tendsto_tsum_mul_scaledPlaneWave`: the characteristic function converges.
* `IsLocalLimitKernel.tendsto_heatSemigroup`: the same for the heat semigroup, when it is given
  by the kernel on bounded functions.
* `isHomogenizedDiffusivity_of_isLocalLimitKernel`: if almost surely, when the origin is in the
  infinite cluster, the heat semigroup at the origin is given by a kernel satisfying the local
  limit theorem, then `σ/2` is the homogenized diffusivity.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The scaled plane wave is the plane wave at the rescaled site: `e^{i⟪ξ, x⟫/√t}` is
`planeWave ξ (x / √t)`. -/
lemma scaledPlaneWave_eq_planeWave (ξ : Space d) (t : ℝ) (x : Site d) :
    scaledPlaneWave ξ t x = planeWave ξ ((Real.sqrt t)⁻¹ • toEuclidean x) := by
  rw [scaledPlaneWave, planeWave, inner_smul_right, inv_mul_eq_div]

lemma norm_scaledPlaneWave (ξ : Space d) (t : ℝ) (x : Site d) : ‖scaledPlaneWave ξ t x‖ = 1 := by
  rw [scaledPlaneWave_eq_planeWave, norm_planeWave]

/-- **A kernel satisfying the local limit theorem on `V`.** For `t ≥ 0`, `q_t` is a probability
on `ℤ^d` carried by `V`. For some `C` and `T`, all `x ∈ V`, `t ≥ max 1 T` and `|x| ≤ t`,
`|q_t(x) - θ⁻¹ p̄(t, x)| ≤ C t^{-d/2-(1/2-δ)} exp(-|x|²/(Ct))`, where
`p̄(t, z) = (2πσt)^{-d/2} exp(-|z|²/(2σt))` (Dario and Gu, arXiv:1909.10439v4, Theorem 1, at
`y = 0`). -/
structure IsLocalLimitKernel (V : Set (Site d)) (θ σ δ : ℝ) (q : ℝ → Site d → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ q t x
  hasSum : ∀ t, 0 ≤ t → HasSum (q t) 1
  eq_zero : ∀ t, 0 ≤ t → ∀ x, x ∉ V → q t x = 0
  bound : ∃ C T : ℝ, ∀ x ∈ V, ∀ t : ℝ, 1 ≤ t → T ≤ t → ‖toEuclidean x‖ ≤ t →
    |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| ≤
      C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) * Real.exp (-(‖toEuclidean x‖ ^ 2 / (C * t)))

namespace IsLocalLimitKernel

variable {V : Set (Site d)} {θ σ δ : ℝ} {q : ℝ → Site d → ℝ}

/-- The local limit bound without the Gaussian factor. -/
lemma exists_abs_sub_le (hq : IsLocalLimitKernel V θ σ δ q) :
    ∃ C T : ℝ, ∀ x ∈ V, ∀ t, T ≤ t → ‖toEuclidean x‖ ≤ t →
      |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| ≤
        C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) := by
  obtain ⟨C, T, hb⟩ := hq.bound
  refine ⟨|C|, max 1 T, fun x hx t ht hxt => ?_⟩
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have h := hb x hx t ht1 ((le_max_right _ _).trans ht) hxt
  have hpow : 0 ≤ t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) := Real.rpow_nonneg (by linarith) _
  refine h.trans ?_
  rcases le_or_gt 0 C with hC | hC
  · have he : Real.exp (-(‖toEuclidean x‖ ^ 2 / (C * t))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (sq_nonneg _) (mul_nonneg hC (by linarith))
    rw [abs_of_nonneg hC]
    calc C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) * Real.exp (-(‖toEuclidean x‖ ^ 2 / (C * t)))
        ≤ C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) * 1 := by gcongr
      _ = C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) := mul_one _
  · have h1 : C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) *
        Real.exp (-(‖toEuclidean x‖ ^ 2 / (C * t))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hC.le hpow)
        (Real.exp_pos _).le
    exact h1.trans (mul_nonneg (abs_nonneg C) hpow)

/-- The part of the sum outside the cutoff is bounded by the mass outside the cutoff. -/
lemma norm_tsum_sub_le (hq : IsLocalLimitKernel V θ σ δ q) {t : ℝ} (ht : 0 ≤ t)
    {ψ : Space d → ℝ} (hψ0 : ∀ z, 0 ≤ ψ z) (hψ1 : ∀ z, ψ z ≤ 1) (w : Space d → ℂ)
    (hw : ∀ z, ‖w z‖ ≤ 1) :
    ‖∑' x, (q t x : ℂ) * w ((Real.sqrt t)⁻¹ • toEuclidean x) -
        ∑' x, (q t x : ℂ) * ((ψ ((Real.sqrt t)⁻¹ • toEuclidean x) : ℂ) *
          w ((Real.sqrt t)⁻¹ • toEuclidean x))‖ ≤
      1 - ∑' x, q t x * ψ ((Real.sqrt t)⁻¹ • toEuclidean x) := by
  set s := Real.sqrt t
  have hs := (hq.hasSum t ht).summable
  have hn := hq.nonneg t ht
  have hs1 : Summable fun x => (q t x : ℂ) * w (s⁻¹ • toEuclidean x) :=
    hs.of_norm_bounded fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn x)]
      exact mul_le_of_le_one_right (hn x) (hw _)
  have hs2 : Summable fun x => (q t x : ℂ) * ((ψ (s⁻¹ • toEuclidean x) : ℂ) *
      w (s⁻¹ • toEuclidean x)) :=
    hs.of_norm_bounded fun x => by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hn x),
        Real.norm_of_nonneg (hψ0 _)]
      exact mul_le_of_le_one_right (hn x)
        ((mul_le_mul (hψ1 _) (hw _) (norm_nonneg _) zero_le_one).trans (one_mul 1).le)
  have hs3 : Summable fun x => q t x * ψ (s⁻¹ • toEuclidean x) :=
    Summable.of_nonneg_of_le (fun x => mul_nonneg (hn x) (hψ0 _))
      (fun x => mul_le_of_le_one_right (hn x) (hψ1 _)) hs
  have hs4 : Summable fun x => q t x - q t x * ψ (s⁻¹ • toEuclidean x) := hs.sub hs3
  have hpt : ∀ x, ‖(q t x : ℂ) * w (s⁻¹ • toEuclidean x) - (q t x : ℂ) *
      ((ψ (s⁻¹ • toEuclidean x) : ℂ) * w (s⁻¹ • toEuclidean x))‖ ≤
        q t x - q t x * ψ (s⁻¹ • toEuclidean x) := fun x => by
    have he : (q t x : ℂ) * w (s⁻¹ • toEuclidean x) - (q t x : ℂ) *
        ((ψ (s⁻¹ • toEuclidean x) : ℂ) * w (s⁻¹ • toEuclidean x)) =
          ((q t x * (1 - ψ (s⁻¹ • toEuclidean x)) : ℝ) : ℂ) * w (s⁻¹ • toEuclidean x) := by
      push_cast
      ring
    rw [he, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (hn x) (sub_nonneg.2 (hψ1 _))), mul_sub, mul_one]
    exact mul_le_of_le_one_right (sub_nonneg.2 (mul_le_of_le_one_right (hn x) (hψ1 _))) (hw _)
  have hs5 := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hs4
  rw [← hs1.tsum_sub hs2, ← (hq.hasSum t ht).tsum_eq, ← hs.tsum_sub hs3]
  exact (norm_tsum_le_tsum_norm hs5).trans (hs5.tsum_le_tsum hpt hs4)

/-- **The local limit theorem gives the central limit theorem.** If `V` has Riemann sums with
density `θ > 0` and `q` satisfies the local limit theorem on `V` with Gaussian `p̄` of
parameter `σ > 0` and `δ < 1/2`, then for every `ξ`,
`∑_x q_t(x) exp(i ⟪ξ, x⟫ / √t) → exp(-σ|ξ|²/2)` as `t → ∞`. -/
theorem tendsto_tsum_mul_scaledPlaneWave (hq : IsLocalLimitKernel V θ σ δ q) (hθ : 0 < θ)
    (hσ : 0 < σ) (hδ : δ < 1 / 2) (hV : HasRiemannSums V θ) (ξ : Space d) :
    Tendsto (fun t : ℝ => ∑' x, (q t x : ℂ) * scaledPlaneWave ξ t x) atTop
      (𝓝 (Complex.exp (-(σ / 2 * ‖ξ‖ ^ 2 : ℝ)))) := by
  obtain ⟨C, T, hb⟩ := hq.exists_abs_sub_le
  have hη : 0 < 1 / 2 - δ := by linarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨n, hn1, hn2⟩ := (((Metric.tendsto_nhds.1
    (tendsto_integral_gaussianKernel_mul_radialBump (d := d) hσ)) _ hε4).and
    ((Metric.tendsto_nhds.1
      (tendsto_integral_gaussianKernel_mul_radialBump_mul_planeWave hσ ξ)) _ hε4)).exists
  set ψ : Space d → ℝ := radialBump 0 n (n + 1) with hψ_def
  have hψc : Continuous ψ := continuous_radialBump _ _ _
  have hψs : HasCompactSupport ψ := hasCompactSupport_radialBump _ (by linarith)
  have hA := tendsto_tsum_mul_of_abs_sub_gaussianKernel_le hθ.ne' hσ hη hV hq.eq_zero hb hψc hψs
  have hB := tendsto_tsum_ofReal_mul_of_abs_sub_gaussianKernel_le hθ.ne' hσ hη hV hq.eq_zero hb
    (φ := fun z => (ψ z : ℂ) * planeWave ξ z)
    ((Complex.continuous_ofReal.comp hψc).mul (continuous_planeWave ξ))
    (hψs.comp_left Complex.ofReal_zero).mul_right
  filter_upwards [Metric.tendsto_nhds.1 hA _ hε4, Metric.tendsto_nhds.1 hB _ hε4,
    eventually_ge_atTop 0] with t hAt hBt ht
  have hout := hq.norm_tsum_sub_le (ψ := ψ) ht (fun z => radialBump_nonneg _ _ _ z)
    (fun z => radialBump_le_one _ _ _ z) (planeWave ξ) (fun z => (norm_planeWave ξ z).le)
  simp only [scaledPlaneWave_eq_planeWave]
  rw [Real.dist_eq, abs_sub_lt_iff] at hAt hn1
  rw [dist_eq_norm] at hBt hn2 ⊢
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (∑' x, (q t x : ℂ) * planeWave ξ ((Real.sqrt t)⁻¹ • toEuclidean x))
    (∑' x, (q t x : ℂ) * ((ψ ((Real.sqrt t)⁻¹ • toEuclidean x) : ℂ) *
      planeWave ξ ((Real.sqrt t)⁻¹ • toEuclidean x)))
    (Complex.exp (-(σ / 2 * ‖ξ‖ ^ 2 : ℝ)))
  have htri' := norm_sub_le_norm_sub_add_norm_sub
    (∑' x, (q t x : ℂ) * ((ψ ((Real.sqrt t)⁻¹ • toEuclidean x) : ℂ) *
      planeWave ξ ((Real.sqrt t)⁻¹ • toEuclidean x)))
    (∫ z, (gaussianKernel σ 1 z : ℂ) * ((ψ z : ℂ) * planeWave ξ z))
    (Complex.exp (-(σ / 2 * ‖ξ‖ ^ 2 : ℝ)))
  linarith

/-- **The local limit theorem gives the central limit theorem for the walk.** If moreover the
heat semigroup at the origin is given by `q` on bounded functions,
`exp(-tL) f (0) = ∑_x q_t(x) f(x)`, then `exp(-tL) e_{ξ/√t} (0) → exp(-σ|ξ|²/2)`. -/
theorem tendsto_heatSemigroup (hq : IsLocalLimitKernel V θ σ δ q) (hθ : 0 < θ) (hσ : 0 < σ)
    (hδ : δ < 1 / 2) (hV : HasRiemannSums V θ) {ω : Config d}
    (hsemi : ∀ t, 0 ≤ t → ∀ f : Site d → ℂ, (∃ B, ∀ x, ‖f x‖ ≤ B) →
      heatSemigroup ω t f 0 = ∑' x, (q t x : ℂ) * f x) (ξ : Space d) :
    Tendsto (fun t : ℝ => heatSemigroup ω t (scaledPlaneWave ξ t) 0) atTop
      (𝓝 (Complex.exp (-(σ / 2 * ‖ξ‖ ^ 2 : ℝ)))) := by
  refine (hq.tendsto_tsum_mul_scaledPlaneWave hθ hσ hδ hV ξ).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hsemi t ht _ ⟨1, fun x => (norm_scaledPlaneWave ξ t x).le⟩).symm

end IsLocalLimitKernel

/-- **The homogenized diffusivity from the local limit theorem.** Under the density tail, if
`θ(p) > 0` and almost surely, when the origin is in the infinite cluster, the heat semigroup at
the origin is given on bounded functions by a kernel satisfying the local limit theorem on the
infinite cluster with density `θ(p)` and Gaussian parameter `σ > 0`, then `σ/2` is the
homogenized diffusivity. -/
theorem isHomogenizedDiffusivity_of_isLocalLimitKernel {p : unitInterval}
    (hdens : DensityTail d p) (hθ : 0 < percolationProbability d p) {σ δ : ℝ} (hσ : 0 < σ)
    (hδ : δ < 1 / 2) (q : Config d → ℝ → Site d → ℝ)
    (hq : ∀ᵐ ω ∂(percolation d p), (0 : Site d) ∈ infiniteCluster ω →
      IsLocalLimitKernel (infiniteCluster ω) (percolationProbability d p) σ δ (q ω) ∧
        ∀ t, 0 ≤ t → ∀ f : Site d → ℂ, (∃ B, ∀ x, ‖f x‖ ≤ B) →
          heatSemigroup ω t f 0 = ∑' x, (q ω t x : ℂ) * f x) :
    IsHomogenizedDiffusivity d p (σ / 2) := by
  refine ⟨half_pos hσ, ?_⟩
  filter_upwards [hq, ae_hasRiemannSums hdens] with ω hω hR h0 ξ
  obtain ⟨hk, hs⟩ := hω h0
  exact hk.tendsto_heatSemigroup hθ hσ hδ hR hs ξ

end SandpileBall
