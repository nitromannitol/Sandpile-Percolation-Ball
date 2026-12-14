import SandpilePercolationBall.Lifts.ForcingLimitGreen
import SandpilePercolationBall.Lifts.ForcingLimitHarmonic
import SandpilePercolationBall.Continuum.IdentificationGrowth

/-!
# Weak limits of the Laplacians of rescaled functions

Let `V` be the infinite cluster, `R_k → ∞`, `O ⊆ ℝ^d` open and `v_k` functions on `V`. Suppose that

1. `v_k(x) / R_k² → W(x / R_k)` uniformly for `x / R_k` in compact subsets of `O`, for a function
   `W` continuous on `O`;
2. `Δ v_k` is bounded for `x / R_k` in compact subsets of `O`;
3. the measures `-R_k^{-d} ∑_{x ∈ V} Δ v_k(x) δ_{x / R_k}` converge weakly to `f dX` on `O`, where
   `f` is measurable and locally bounded.

If the Green function satisfies (2.4), the minimal scales are below every positive power of `R_k`
and the rescaled cluster is dense, then `a ΔW = -f` weakly on `O`
(`isWeakLaplacianEqOn_of_tendsto_scaled`). With `a = θ κ` this reads `-κ ΔW = f / θ`.
`isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput` assumes `HasGreenInput` and `HasDensityInput`
instead, and `IsGoodEnvironment.isWeakLaplacianEqOn_of_tendsto` assumes `IsGoodEnvironment`.

For a smooth cutoff `ψ` supported in `O` and equal to one near the support of a test function, the
proof splits `v_k = P_k + h_k`, where `P_k = -∑_y g_{R_k}(·, y) Δ v_k(y) ψ(y / R_k)`. The rescaled
`P_k` converge to the Newtonian potential of `ψ f`, and the limit of `h_k / R_k²` is harmonic where
`ψ = 1`.
-/

open MeasureTheory Filter Topology Metric Function Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Weak limits of the Laplacians.** Let `d ≥ 2` and `a > 0`, and let the normalized Green
function satisfy (2.4) beyond minimal scales `T` which are below every positive power of `R_k` on
balls of radius `K R_k`. Suppose that the rescaled cluster `R_k⁻¹ V` is dense. Let `O` be open, `W`
continuous on `O` and `f` measurable and bounded on compact subsets of `O`. Suppose that
`v_k(x) / R_k² → W(x / R_k)` and that `Δ v_k` is bounded, uniformly for `x / R_k` in a compact
subset of `O`, and that the measures `-R_k^{-d} ∑_{x ∈ V} Δ v_k(x) δ_{x / R_k}` converge weakly to
`f dX` on `O`. Then `a ΔW = -f` weakly on `O`. -/
theorem isWeakLaplacianEqOn_of_tendsto_scaled (hd : 2 ≤ d) {a C : ℝ} (ha : 0 < a)
    {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hT : ∀ K μ : ℝ, 0 < μ → ∀ᶠ k in atTop, ∀ y : Site d, ‖toEuclidean y‖ ≤ K * R k →
      T y ≤ R k ^ μ)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖(R k)⁻¹ • toEuclidean x - Y‖ < δ)
    {O : Set (Space d)} (hO : IsOpen O) {W : Space d → ℝ} (hW : ContinuousOn W O)
    {f : Space d → ℝ} (hf : Measurable f)
    (hfb : ∀ K, IsCompact K → K ⊆ O → ∃ Cf, ∀ X ∈ K, |f X| ≤ Cf)
    {v : ℕ → Site d → ℝ}
    (hconv : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |v k x / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ O → ∃ M, ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K → |laplacian ω (v k) x| ≤ M)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Tendsto (fun k => (R k)⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω,
          laplacian ω (v k) x * φ ((R k)⁻¹ • toEuclidean x))
        atTop (𝓝 (∫ X, φ X * f X))) :
    IsWeakLaplacianEqOn a W (fun X => -f X) O := by
  intro φ hφ hφc hφO
  -- the cut-off
  obtain ⟨ψ, U, hU, hKU, hψ, hψc, hψO, hψ01, hψ1⟩ :=
    exists_contDiff_cutoff_of_isCompact hφc.isCompact hO hφO
  have hψcont : Continuous ψ := hψ.continuous
  have hUO : U ⊆ O := fun X hX =>
    hψO (subset_tsupport ψ (by rw [mem_support, hψ1 X hX]; exact one_ne_zero))
  obtain ⟨Kb, hKb⟩ := hψc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := hbound (tsupport ψ) hψc.isCompact hψO
  set M : ℝ := max M₀ 0 with hM_def
  have hM : 0 ≤ M := le_max_right _ _
  have hMev : ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ tsupport ψ → |laplacian ω (v k) x| ≤ M :=
    hM₀.mono fun k hk x hx hxK => (hk x hx hxK).trans (le_max_left _ _)
  -- the cut-off density
  obtain ⟨Cf, hCf⟩ := hfb (tsupport ψ) hψc.isCompact hψO
  set σ : Space d → ℝ := fun X => ψ X * f X with hσ_def
  have hσ : Measurable σ := hψcont.measurable.mul hf
  have hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ := ⟨max Cf 0, fun Y => by
    by_cases hY : Y ∈ tsupport ψ
    · change |ψ Y * f Y| ≤ max Cf 0
      rw [abs_mul, abs_of_nonneg (hψ01 Y).1]
      calc ψ Y * |f Y| ≤ 1 * max Cf 0 :=
            mul_le_mul (hψ01 Y).2 ((hCf Y hY).trans (le_max_left _ _)) (abs_nonneg _)
              zero_le_one
        _ = max Cf 0 := one_mul _
    · change |ψ Y * f Y| ≤ max Cf 0
      rw [image_eq_zero_of_notMem_tsupport hY, zero_mul, abs_zero]
      exact le_max_right _ _⟩
  have hσc : HasCompactSupport σ := hψc.mul_right
  have hNc : Continuous (newtonPotential d a σ) := continuous_newtonPotential hd ha hσ hσb hσc
  -- the Green potentials of `-Δ v_k` times the cut-off converge to the Newtonian potential
  have hqweak : ∀ φ' : Space d → ℝ, Continuous φ' → HasCompactSupport φ' →
      Tendsto (fun k => (R k)⁻¹ ^ d *
          ∑ᶠ y, cutForcing ω M (R k) ψ (v k) y * φ' ((R k)⁻¹ • toEuclidean y))
        atTop (𝓝 (∫ Y, φ' Y * σ Y)) := fun φ' hφ' _ =>
    tendsto_cutForcing hψcont hψc hψO hR hMev hweak hφ'
  set P : ℕ → Site d → ℝ := fun k x =>
    ∑ᶠ y, shiftedGreen d a (R k) g x y * cutForcing ω M (R k) ψ (v k) y with hP_def
  -- the harmonic remainder
  set h : ℕ → Site d → ℝ := fun k x => v k x - P k x with hh_def
  set H : Space d → ℝ := fun X => W X - newtonPotential d a σ X with hH_def
  have hHc : ContinuousOn H U := (hW.mono hUO).sub hNc.continuousOn
  have hharm : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ K → laplacian ω (h k) x = 0 := by
    intro K _ hK
    filter_upwards [hMev, hR.eventually_gt_atTop 0] with k hk hRk x hx hxK
    have hS : ∀ y, cutForcing ω M (R k) ψ (v k) y ≠ 0 →
        y ∈ clusterBall ω 0 (Kb * R k + 1) := fun y hy => by
      obtain ⟨hyV, hyn⟩ := norm_le_of_cutForcing_ne_zero hKb hy
      rw [mem_clusterBall, toEuclidean_zero, dist_zero_right]
      exact ⟨hyV, by linarith⟩
    have hLP : laplacian ω (P k) x = cutForcing ω M (R k) ψ (v k) x :=
      laplacian_finsum_shiftedGreen_mul hg (coe_clusterBall_subset 0 _) hS (R k) hx
    have hψx : ψ ((R k)⁻¹ • toEuclidean x) = 1 := hψ1 _ (hK hxK)
    have hsupp : (R k)⁻¹ • toEuclidean x ∈ tsupport ψ :=
      subset_tsupport ψ (by rw [mem_support, hψx]; exact one_ne_zero)
    rw [hh_def, laplacian_sub_apply, hLP, cutForcing_of_le hRk hx (hk x hx hsupp), hψx, mul_one,
      sub_self]
  have hconvH : ∀ K, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |h k x / R k ^ 2 - H ((R k)⁻¹ • toEuclidean x)| < ε := by
    intro K hKc hK ε hε
    obtain ⟨K', hK'⟩ := hKc.isBounded.subset_closedBall 0
    filter_upwards [hconv K hKc (hK.trans hUO) (ε / 2) (half_pos hε),
      eventually_abs_finsum_shiftedGreen_cutForcing_sub_le hd ha hg hasym hR hT hM hψ01 hKb hσ
        hσb hσc hqweak K' (by positivity : 0 < ε / 4),
      hR.eventually_gt_atTop 0] with k h₁ h₂ hRk x hx hxK
    have hxn : ‖toEuclidean x‖ ≤ K' * R k := by
      have h₃ := mem_closedBall_zero_iff.1 (hK' hxK)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRk, inv_mul_le_iff₀ hRk] at h₃
      linarith
    have e₁ := h₁ x hx hxK
    have e₂ := h₂ x hx hxn
    have e : h k x / R k ^ 2 - H ((R k)⁻¹ • toEuclidean x) =
        (v k x / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)) -
          ((R k)⁻¹ ^ 2 * P k x - newtonPotential d a σ ((R k)⁻¹ • toEuclidean x)) := by
      simp only [hh_def, hH_def]
      field_simp
      ring
    rw [e]
    calc _ ≤ |v k x / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| +
          |(R k)⁻¹ ^ 2 * P k x - newtonPotential d a σ ((R k)⁻¹ • toEuclidean x)| :=
          abs_sub _ _
      _ < ε := by linarith
  have hHharm : HarmonicOnNhd H U :=
    harmonicOnNhd_of_tendsto_scaled hd ha hg hasym hR hT hdense hU hHc hharm hconvH
  -- the weak equation
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔ : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔc : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hiH : Integrable fun X => H X * Δ φ X :=
    integrable_mul_of_continuousOn hHc hΔ hΔc ((tsupport_laplacian_subset φ).trans hKU)
  have hiN : Integrable fun X => newtonPotential d a σ X * (a * Δ φ X) :=
    (hNc.mul (continuous_const.mul hΔ)).integrable_of_hasCompactSupport
      (hΔc.mul_left.mul_left)
  have h₁ : ∫ X, H X * Δ φ X = 0 :=
    HarmonicOnNhd.isWeakHarmonicOn hU hHharm φ hφ hφc hKU
  have h₂ := integral_newtonPotential_mul_laplacian hd ha hσ hσb hσc hφ hφc
  have h₃ : ∫ X, σ X * φ X = ∫ X, f X * φ X := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    by_cases hX : φ X = 0
    · simp only [hX, mul_zero]
    · simp only [hσ_def, hψ1 X (hKU (subset_tsupport φ hX)), one_mul]
  have hsplit : ∫ X, W X * (a * Δ φ X) =
      a * (∫ X, H X * Δ φ X) + ∫ X, newtonPotential d a σ X * (a * Δ φ X) := by
    rw [← integral_const_mul, ← integral_add (hiH.const_mul a) hiN]
    congr 1
    funext X
    simp only [hH_def]
    ring
  have hneg : ∫ X, -f X * φ X = -∫ X, f X * φ X := by
    rw [← integral_neg]
    congr 1
    funext X
    ring
  rw [hsplit, h₁, h₂, h₃, hneg, mul_zero, zero_add]

/-- **Weak limits under `HasGreenInput` and `HasDensityInput`.** If `HasGreenInput` holds with
`a > 0` and `HasDensityInput` with `θ > 0`, then scaled limits `W` of functions `v_k` with bounded
Laplacians converging weakly to `f dX` on `O` satisfy `a ΔW = -f` weakly on `O`. See
`isWeakLaplacianEqOn_of_tendsto_scaled`. -/
theorem isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) {ω : Config d} (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {W : Space d → ℝ} (hW : ContinuousOn W O)
    {f : Space d → ℝ} (hf : Measurable f)
    (hfb : ∀ K, IsCompact K → K ⊆ O → ∃ Cf, ∀ X ∈ K, |f X| ≤ Cf)
    {v : ℕ → Site d → ℝ}
    (hconv : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |v k x / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ O → ∃ M, ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K → |laplacian ω (v k) x| ≤ M)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Tendsto (fun k => (R k)⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω,
          laplacian ω (v k) x * φ ((R k)⁻¹ • toEuclidean x))
        atTop (𝓝 (∫ X, φ X * f X))) :
    IsWeakLaplacianEqOn a W (fun X => -f X) O := by
  obtain ⟨C, C₁, -, -, T, -, hTg, ⟨g, hg⟩, hasym⟩ := hgreen
  exact isWeakLaplacianEqOn_of_tendsto_scaled hd ha hg (hasym g hg) hR
    (fun K μ hμ => eventually_threshold_le_rpow_of_tendsto hTg hR K hμ)
    (fun K δ hδ => hdens.eventually_exists_mem_ball hθ hR K hδ) hO hW hf hfb hconv hbound hweak

/-- **Weak limits under `IsGoodEnvironment`.** With `κ > 0` and `θ = θ(p) > 0`, scaled limits `W`
of functions `v_k` with bounded Laplacians whose measures `-R_k^{-d} ∑_{x ∈ V} Δ v_k(x) δ_{x / R_k}`
converge weakly to `f dX` on `O` satisfy `θ κ ΔW = -f` weakly on `O`. -/
theorem IsGoodEnvironment.isWeakLaplacianEqOn_of_tendsto (hd : 2 ≤ d) {p : unitInterval}
    {κ lam : ℝ} (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {W : Space d → ℝ} (hW : ContinuousOn W O)
    {f : Space d → ℝ} (hf : Measurable f)
    (hfb : ∀ K, IsCompact K → K ⊆ O → ∃ Cf, ∀ X ∈ K, |f X| ≤ Cf)
    {v : ℕ → Site d → ℝ}
    (hconv : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |v k x / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| < ε)
    (hbound : ∀ K, IsCompact K → K ⊆ O → ∃ M, ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K → |laplacian ω (v k) x| ≤ M)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Tendsto (fun k => (R k)⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω,
          laplacian ω (v k) x * φ ((R k)⁻¹ • toEuclidean x))
        atTop (𝓝 (∫ X, φ X * f X))) :
    IsWeakLaplacianEqOn (homogenizedConductivity d p κ) W (fun X => -f X) O :=
  isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput hd (mul_pos hθ hκ) hθ hω.green hω.density hR
    hO hW hf hfb hconv hbound hweak

/-- Dividing a weak equation by `θ`: if `θ κ ΔW = σ` weakly on `O` and `θ ≠ 0`, then
`κ ΔW = σ / θ` weakly on `O`. With `σ = -f` this is `-κ ΔW = f / θ`. -/
theorem IsWeakLaplacianEqOn.div_const {θ κ : ℝ} {W σ : Space d → ℝ} {O : Set (Space d)}
    (h : IsWeakLaplacianEqOn (θ * κ) W σ O) (hθ : θ ≠ 0) :
    IsWeakLaplacianEqOn κ W (fun X => σ X / θ) O := by
  intro φ hφ hφc hφO
  have e := h φ hφ hφc hφO
  calc ∫ X, W X * (κ * Δ φ X) = θ⁻¹ * ∫ X, W X * (θ * κ * Δ φ X) := by
        rw [← integral_const_mul]
        congr 1
        funext X
        field_simp
    _ = ∫ X, σ X / θ * φ X := by
        rw [e, ← integral_const_mul]
        congr 1
        funext X
        ring

end SandpileBall
