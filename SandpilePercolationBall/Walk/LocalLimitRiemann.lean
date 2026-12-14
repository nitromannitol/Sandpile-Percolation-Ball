import SandpilePercolationBall.Walk.LocalLimitGaussian
import SandpilePercolationBall.Percolation.Density
import SandpilePercolationBall.Continuum.LatticeCompactnessCount

/-!
# Riemann sums over the infinite cluster

A set of sites `V` has Riemann sums with density `θ` (`HasRiemannSums V θ`) if
`s^{-d} ∑_{x ∈ V} φ(x / s) → θ ∫ φ` as `s → ∞` for every continuous compactly supported `φ`.
Under the density tail, almost every configuration has this property for the infinite cluster
and `θ = θ(p)` (`ae_hasRiemannSums`).

The second part is deterministic. Let `q : ℝ → ℤ^d → ℝ` vanish off `V` and be close to the
rescaled Gaussian on `V`: `|q_t(x) - θ⁻¹ p̄(t, x)| ≤ C t^{-d/2-η}` for `|x| ≤ t` and `t ≥ T`, with
`η > 0`. Then for every continuous compactly supported `φ`,
`∑_x q_t(x) φ(x / √t) → ∫ p̄(1, z) φ(z) dz` as `t → ∞`.
Indeed, write `s = √t`. Since `p̄(t, x) = s^{-d} p̄(1, x / s)`, the sum with `q_t` replaced by
`θ⁻¹ p̄(t, ·)` is `θ⁻¹ s^{-d} ∑_{x ∈ V} (p̄(1, ·) φ)(x / s) → ∫ p̄(1, ·) φ`. For `t` large, the
sites with `φ(x / s) ≠ 0` satisfy `|x| ≤ R s ≤ t`, so the replacement costs at most
`C t^{-η} s^{-d} ∑_{x ∈ V} |φ|(x / s) → 0 · θ ∫ |φ| = 0`.

## Main statements

* `HasRiemannSums`: the convergence of the rescaled sums over `V` to `θ` times the integral.
* `ae_hasRiemannSums`: under the density tail, almost surely the infinite cluster has Riemann
  sums with density `θ(p)`.
* `tendsto_tsum_mul_of_abs_sub_gaussianKernel_le`: the convergence above for real `φ`.
* `tendsto_tsum_ofReal_mul_of_abs_sub_gaussianKernel_le`: the same for complex `φ`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Riemann sums over the infinite cluster -/

/-- **Riemann sums over `V` with density `θ`**: for every continuous compactly supported `φ`
on `ℝ^d`, `s^{-d} ∑_{x ∈ V} φ(x / s) → θ ∫ φ` as `s → ∞`. -/
def HasRiemannSums (V : Set (Site d)) (θ : ℝ) : Prop :=
  ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun s : ℝ => s ^ (-(d : ℝ)) * ∑ᶠ x ∈ V, φ (s⁻¹ • toEuclidean x)) atTop
      (𝓝 (θ * ∫ X, φ X))

/-- Convergence of the densities in triadic cubes gives Riemann sums. -/
theorem HasTriadicDensity.hasRiemannSums {V : Set (Site d)} {θ : ℝ}
    (hV : HasTriadicDensity V θ) : HasRiemannSums V θ := by
  intro φ hφ hφs
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hV.eventually_abs_finsum_sub_integral_le hφ hφs 0 (half_pos hε)] with s hs
  have h := hs 0 (by rw [norm_zero, zero_mul])
  simp only [sub_zero] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)

/-- **Riemann sums over the infinite cluster.** Under the density tail, almost surely the
infinite cluster has Riemann sums with density `θ(p)`. -/
theorem ae_hasRiemannSums {p : unitInterval} (hdens : DensityTail d p) :
    ∀ᵐ ω ∂(percolation d p), HasRiemannSums (infiniteCluster ω) (percolationProbability d p) := by
  filter_upwards [ae_hasTriadicDensity hdens] with ω hω
  exact hω.hasRiemannSums

/-! ### Finiteness of the rescaled supports -/

/-- A compactly supported function vanishes outside a ball. -/
lemma exists_norm_le_of_hasCompactSupport {E : Type*} [Zero E] {φ : Space d → E}
    (hφ : HasCompactSupport φ) : ∃ R : ℝ, 0 < R ∧ ∀ z, φ z ≠ 0 → ‖z‖ ≤ R := by
  obtain ⟨R, hR⟩ := hφ.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 1, by positivity, fun z hz => ?_⟩
  have h := hR (subset_tsupport φ hz)
  rw [Metric.mem_closedBall, dist_zero_right] at h
  exact h.trans (le_max_left _ _)

/-- For `φ` compactly supported and `s ≠ 0`, only finitely many sites `x` have
`φ(x / s) ≠ 0`. -/
lemma finite_support_comp_smul_toEuclidean {E : Type*} [Zero E] {φ : Space d → E}
    (hφ : HasCompactSupport φ) {s : ℝ} (hs : s ≠ 0) :
    (Function.support fun x : Site d => φ (s⁻¹ • toEuclidean x)).Finite := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_hasCompactSupport hφ
  refine (finite_setOf_dist_toEuclidean_le 0 (R * |s|)).subset fun x hx => ?_
  have h := hR _ hx
  rw [norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ (abs_pos.2 hs), mul_comm] at h
  rw [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
  exact h

private lemma support_indicator_subset_support (V : Set (Site d)) (f : Site d → ℝ) :
    Function.support (V.indicator f) ⊆ Function.support f := by
  rw [Set.support_indicator]
  exact Set.inter_subset_right

/-- A finite sum over `V` as a sum of the indicator over all sites. -/
lemma tsum_indicator_eq_finsum_mem (V : Set (Site d)) {f : Site d → ℝ}
    (hf : (Function.support f).Finite) : ∑' x, V.indicator f x = ∑ᶠ x ∈ V, f x := by
  rw [tsum_eq_finsum (hf.subset (support_indicator_subset_support V f)), finsum_mem_def]

/-! ### Riemann sums of a kernel close to the Gaussian -/

section Kernel

variable {V : Set (Site d)} {θ σ C T η : ℝ} {q : ℝ → Site d → ℝ}

/-- The pointwise comparison behind `tendsto_tsum_mul_of_abs_sub_gaussianKernel_le`, at a time
`t ≥ max (max T 1) R²`, where `R` bounds the support of `φ`. -/
lemma abs_mul_sub_indicator_le (hσ : 0 < σ)
    (hq : ∀ t, 0 ≤ t → ∀ x, x ∉ V → q t x = 0)
    (hbound : ∀ x ∈ V, ∀ t, T ≤ t → ‖toEuclidean x‖ ≤ t →
      |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| ≤ C * t ^ (-((d : ℝ) / 2) - η))
    {φ : Space d → ℝ} {R : ℝ} (hR : ∀ z, φ z ≠ 0 → ‖z‖ ≤ R) {t : ℝ}
    (ht : max (max T 1) (R ^ 2) ≤ t) (x : Site d) :
    |q t x * φ ((Real.sqrt t)⁻¹ • toEuclidean x) - θ⁻¹ * (Real.sqrt t ^ (-(d : ℝ)) *
        V.indicator (fun y => gaussianKernel σ 1 ((Real.sqrt t)⁻¹ • toEuclidean y) *
          φ ((Real.sqrt t)⁻¹ • toEuclidean y)) x)| ≤
      |C| * t ^ (-η) * (Real.sqrt t ^ (-(d : ℝ)) *
        V.indicator (fun y => |φ ((Real.sqrt t)⁻¹ • toEuclidean y)|) x) := by
  have hT : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hR2 : R ^ 2 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  by_cases hx : x ∈ V
  swap
  · simp [Set.indicator_of_notMem hx, hq t ht0.le x hx]
  simp only [Set.indicator_of_mem hx]
  set z := (Real.sqrt t)⁻¹ • toEuclidean x with hz_def
  by_cases hφ : φ z = 0
  · simp [hφ]
  have hxt : ‖toEuclidean x‖ ≤ t := by
    have h := hR z hφ
    rw [hz_def, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at h
    have hRs : R ≤ Real.sqrt t := (le_abs_self R).trans (Real.abs_le_sqrt hR2)
    calc ‖toEuclidean x‖ ≤ Real.sqrt t * R := h
      _ ≤ Real.sqrt t * Real.sqrt t := by gcongr
      _ = t := Real.mul_self_sqrt ht0.le
  have hb := hbound x hx t hT hxt
  have hgt := gaussianKernel_eq_sqrt_rpow_mul hσ ht0 (toEuclidean x)
  have hrp : t ^ (-((d : ℝ) / 2) - η) = Real.sqrt t ^ (-(d : ℝ)) * t ^ (-η) := by
    rw [sub_eq_add_neg, Real.rpow_add ht0, sqrt_rpow_neg_natCast ht0.le]
  have key : q t x * φ z - θ⁻¹ * (Real.sqrt t ^ (-(d : ℝ)) * (gaussianKernel σ 1 z * φ z)) =
      (q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)) * φ z := by
    rw [hgt]
    ring
  rw [key, abs_mul]
  calc |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| * |φ z|
      ≤ C * t ^ (-((d : ℝ) / 2) - η) * |φ z| := by gcongr
    _ ≤ |C| * t ^ (-((d : ℝ) / 2) - η) * |φ z| := by gcongr; exact le_abs_self C
    _ = |C| * t ^ (-η) * (Real.sqrt t ^ (-(d : ℝ)) * |φ z|) := by rw [hrp]; ring

/-- **Riemann sums of a kernel close to the Gaussian.** Let `V` have Riemann sums with density
`θ ≠ 0`, and let `q_t` vanish off `V` and satisfy `|q_t(x) - θ⁻¹ p̄(t, x)| ≤ C t^{-d/2-η}` for
`x ∈ V`, `|x| ≤ t` and `t ≥ T`, with `η > 0`. Then for every continuous compactly supported
`φ`, `∑_x q_t(x) φ(x / √t) → ∫ p̄(1, z) φ(z) dz` as `t → ∞`. -/
theorem tendsto_tsum_mul_of_abs_sub_gaussianKernel_le (hθ : θ ≠ 0) (hσ : 0 < σ) (hη : 0 < η)
    (hV : HasRiemannSums V θ) (hq : ∀ t, 0 ≤ t → ∀ x, x ∉ V → q t x = 0)
    (hbound : ∀ x ∈ V, ∀ t, T ≤ t → ‖toEuclidean x‖ ≤ t →
      |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| ≤ C * t ^ (-((d : ℝ) / 2) - η))
    {φ : Space d → ℝ} (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∑' x, q t x * φ ((Real.sqrt t)⁻¹ • toEuclidean x)) atTop
      (𝓝 (∫ z, gaussianKernel σ 1 z * φ z)) := by
  obtain ⟨R, -, hR⟩ := exists_norm_le_of_hasCompactSupport hφs
  have hgφ := (hV _ ((continuous_gaussianKernel σ 1).mul hφ) hφs.mul_left).comp
    Real.tendsto_sqrt_atTop
  have habs := (hV _ hφ.abs hφs.abs).comp Real.tendsto_sqrt_atTop
  -- the main term
  have hM := hgφ.const_mul θ⁻¹
  rw [← mul_assoc, inv_mul_cancel₀ hθ, one_mul] at hM
  -- the error term
  have hE := ((tendsto_rpow_neg_atTop hη).const_mul |C|).mul habs
  rw [mul_zero, zero_mul] at hE
  -- the comparison
  have hle : ∀ᶠ t : ℝ in atTop,
      ‖∑' x, q t x * φ ((Real.sqrt t)⁻¹ • toEuclidean x) -
          θ⁻¹ * (Real.sqrt t ^ (-(d : ℝ)) * ∑ᶠ x ∈ V,
            gaussianKernel σ 1 ((Real.sqrt t)⁻¹ • toEuclidean x) *
              φ ((Real.sqrt t)⁻¹ • toEuclidean x))‖ ≤
        |C| * t ^ (-η) * (Real.sqrt t ^ (-(d : ℝ)) *
          ∑ᶠ x ∈ V, |φ ((Real.sqrt t)⁻¹ • toEuclidean x)|) := by
    filter_upwards [eventually_ge_atTop (max (max T 1) (R ^ 2))] with t ht
    have ht0 : 0 < t := by
      have := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
      linarith
    have hs0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
    set s := Real.sqrt t
    have hfin := finite_support_comp_smul_toEuclidean hφs hs0
    have hfinG : (Function.support fun y : Site d =>
        gaussianKernel σ 1 (s⁻¹ • toEuclidean y) * φ (s⁻¹ • toEuclidean y)).Finite :=
      hfin.subset (Function.support_mul_subset_right _ _)
    have hfinA : (Function.support fun y : Site d => |φ (s⁻¹ • toEuclidean y)|).Finite :=
      hfin.subset fun x hx => abs_ne_zero.1 hx
    rw [← tsum_indicator_eq_finsum_mem V hfinG, ← tsum_indicator_eq_finsum_mem V hfinA,
      ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    have hsa : Summable fun x => q t x * φ (s⁻¹ • toEuclidean x) :=
      summable_of_hasFiniteSupport (hfin.subset (Function.support_mul_subset_right _ _))
    have hsb : Summable fun x => θ⁻¹ * (s ^ (-(d : ℝ)) * V.indicator
        (fun y => gaussianKernel σ 1 (s⁻¹ • toEuclidean y) * φ (s⁻¹ • toEuclidean y)) x) :=
      summable_of_hasFiniteSupport ((hfinG.subset (support_indicator_subset_support V _)).subset
        ((Function.support_mul_subset_right _ _).trans
          (Function.support_mul_subset_right _ _)))
    have hsc : Summable fun x => |C| * t ^ (-η) * (s ^ (-(d : ℝ)) * V.indicator
        (fun y => |φ (s⁻¹ • toEuclidean y)|) x) :=
      summable_of_hasFiniteSupport ((hfinA.subset (support_indicator_subset_support V _)).subset
        ((Function.support_mul_subset_right _ _).trans
          (Function.support_mul_subset_right _ _)))
    rw [← hsa.tsum_sub hsb]
    refine (norm_tsum_le_tsum_norm (hsa.sub hsb).norm).trans ?_
    exact (hsa.sub hsb).norm.tsum_le_tsum
      (fun x => abs_mul_sub_indicator_le hσ hq hbound hR ht x) hsc
  have hdiff := squeeze_zero_norm' hle hE
  have h := hdiff.add hM
  rw [zero_add] at h
  exact h.congr fun t => sub_add_cancel _ _

/-- **Riemann sums of a kernel close to the Gaussian, complex version.** Under the assumptions
of `tendsto_tsum_mul_of_abs_sub_gaussianKernel_le`, for every continuous compactly supported
`φ : ℝ^d → ℂ`, `∑_x q_t(x) φ(x / √t) → ∫ p̄(1, z) φ(z) dz` as `t → ∞`. -/
theorem tendsto_tsum_ofReal_mul_of_abs_sub_gaussianKernel_le (hθ : θ ≠ 0) (hσ : 0 < σ)
    (hη : 0 < η) (hV : HasRiemannSums V θ) (hq : ∀ t, 0 ≤ t → ∀ x, x ∉ V → q t x = 0)
    (hbound : ∀ x ∈ V, ∀ t, T ≤ t → ‖toEuclidean x‖ ≤ t →
      |q t x - θ⁻¹ * gaussianKernel σ t (toEuclidean x)| ≤ C * t ^ (-((d : ℝ) / 2) - η))
    {φ : Space d → ℂ} (hφ : Continuous φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun t : ℝ => ∑' x, (q t x : ℂ) * φ ((Real.sqrt t)⁻¹ • toEuclidean x)) atTop
      (𝓝 (∫ z, (gaussianKernel σ 1 z : ℂ) * φ z)) := by
  have hre := tendsto_tsum_mul_of_abs_sub_gaussianKernel_le hθ hσ hη hV hq hbound
    (Complex.continuous_re.comp hφ) (hφs.comp_left Complex.zero_re)
  have him := tendsto_tsum_mul_of_abs_sub_gaussianKernel_le hθ hσ hη hV hq hbound
    (Complex.continuous_im.comp hφ) (hφs.comp_left Complex.zero_im)
  have hint : Integrable fun z => (gaussianKernel σ 1 z : ℂ) * φ z :=
    ((Complex.continuous_ofReal.comp (continuous_gaussianKernel σ 1)).mul
      hφ).integrable_of_hasCompactSupport hφs.mul_left
  have hre' : ∫ z, gaussianKernel σ 1 z * (φ z).re =
      (∫ z, (gaussianKernel σ 1 z : ℂ) * φ z).re := by
    rw [← RCLike.re_to_complex, ← integral_re hint]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have him' : ∫ z, gaussianKernel σ 1 z * (φ z).im =
      (∫ z, (gaussianKernel σ 1 z : ℂ) * φ z).im := by
    rw [← RCLike.im_to_complex, ← integral_im hint]
    simp only [RCLike.im_to_complex, Complex.im_ofReal_mul]
  have h := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  simp only [Function.comp_apply] at h
  rw [hre', him', Complex.re_add_im] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hsum : Summable fun x => (q t x : ℂ) * φ ((Real.sqrt t)⁻¹ • toEuclidean x) :=
    summable_of_hasFiniteSupport ((finite_support_comp_smul_toEuclidean hφs
      (Real.sqrt_pos.2 ht).ne').subset (Function.support_mul_subset_right _ _))
  conv_rhs => rw [← Complex.re_add_im (∑' x, _)]
  rw [Complex.re_tsum hsum, Complex.im_tsum hsum]
  simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul]

end Kernel

end SandpileBall
