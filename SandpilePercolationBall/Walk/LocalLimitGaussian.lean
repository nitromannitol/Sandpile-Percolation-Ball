import SandpilePercolationBall.Percolation.RiemannSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# The Gaussian kernel of `ℝ^d`

The Gaussian kernel `p̄(t, z) = (2πσt)^{-d/2} exp(-|z|²/(2σt))` is the density at time `t` of
Brownian motion with covariance `σ t I` started at `0`. This file collects the facts about it
used to pass from a local limit theorem for a lattice kernel to the central limit theorem.

## Main statements

* `integral_gaussianKernel`: `∫ p̄(t, z) dz = 1`.
* `integral_gaussianKernel_mul_planeWave`: `∫ p̄(t, z) e^{i⟪ξ, z⟫} dz = e^{-σt|ξ|²/2}`.
* `gaussianKernel_eq_rpow_mul`: the scaling `p̄(t, x) = t^{-d/2} p̄(1, x / √t)`.
* `tendsto_integral_gaussianKernel_mul_radialBump`,
  `tendsto_integral_gaussianKernel_mul_radialBump_mul_planeWave`: the integrals of `p̄(1, ·)` and
  of `p̄(1, ·) e^{i⟪ξ, ·⟫}` against the cutoffs `radialBump 0 n (n + 1)` converge to the full
  integrals. Equivalently, the mass of `p̄(1, ·)` outside large balls tends to `0`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The kernel -/

/-- The Gaussian kernel `p̄(t, z) = (2πσt)^{-d/2} exp(-|z|²/(2σt))` of `ℝ^d`: the density at
time `t` of Brownian motion with covariance `σ t I` started at `0`. -/
noncomputable def gaussianKernel (σ t : ℝ) (z : Space d) : ℝ :=
  (2 * Real.pi * σ * t) ^ (-((d : ℝ) / 2)) * Real.exp (-(‖z‖ ^ 2 / (2 * σ * t)))

lemma gaussianKernel_nonneg {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) (z : Space d) :
    0 ≤ gaussianKernel σ t z :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

lemma continuous_gaussianKernel (σ t : ℝ) : Continuous (gaussianKernel (d := d) σ t) := by
  unfold gaussianKernel
  fun_prop

/-- `(√t)^{-d} = t^{-d/2}`. -/
lemma sqrt_rpow_neg_natCast {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    Real.sqrt t ^ (-(n : ℝ)) = t ^ (-((n : ℝ) / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht]
  ring_nf

/-- **Scaling of the Gaussian kernel**: `p̄(t, x) = t^{-d/2} p̄(1, x / √t)` for `t > 0`. -/
theorem gaussianKernel_eq_rpow_mul {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    gaussianKernel σ t x =
      t ^ (-((d : ℝ) / 2)) * gaussianKernel σ 1 ((Real.sqrt t)⁻¹ • x) := by
  have hn : ‖(Real.sqrt t)⁻¹ • x‖ ^ 2 = ‖x‖ ^ 2 / t := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg t)), mul_pow, inv_pow,
      Real.sq_sqrt ht.le, inv_mul_eq_div]
  have he : ‖x‖ ^ 2 / (2 * σ * t) = ‖x‖ ^ 2 / t / (2 * σ) := by
    field_simp
  unfold gaussianKernel
  simp only [hn, mul_one]
  rw [Real.mul_rpow (x := 2 * Real.pi * σ) (y := t) (by positivity) ht.le, he]
  ring

/-- `p̄(t, x) = (√t)^{-d} p̄(1, x / √t)` for `t > 0`. -/
theorem gaussianKernel_eq_sqrt_rpow_mul {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) (x : Space d) :
    gaussianKernel σ t x =
      Real.sqrt t ^ (-(d : ℝ)) * gaussianKernel σ 1 ((Real.sqrt t)⁻¹ • x) := by
  rw [gaussianKernel_eq_rpow_mul hσ ht, sqrt_rpow_neg_natCast ht.le]

/-- **The Gaussian kernel is a probability density**: `∫ p̄(t, z) dz = 1`. -/
theorem integral_gaussianKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    ∫ z : Space d, gaussianKernel σ t z = 1 := by
  have hb : 0 < (2 * σ * t)⁻¹ := by positivity
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Space d) hb
  rw [finrank_euclideanSpace_fin, div_inv_eq_mul] at h
  have he : (fun z : Space d => Real.exp (-(‖z‖ ^ 2 / (2 * σ * t)))) =
      fun z => Real.exp (-(2 * σ * t)⁻¹ * ‖z‖ ^ 2) := by
    funext z
    congr 1
    ring
  simp only [gaussianKernel]
  rw [integral_const_mul, he, h, show 2 * Real.pi * σ * t = Real.pi * (2 * σ * t) by ring,
    Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity)]

lemma integrable_gaussianKernel {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t) :
    Integrable (gaussianKernel (d := d) σ t) :=
  Integrable.of_integral_ne_zero (by rw [integral_gaussianKernel hσ ht]; exact one_ne_zero)

/-! ### Plane waves and the characteristic function -/

/-- The plane wave `z ↦ exp(i ⟪ξ, z⟫)` on `ℝ^d`. -/
noncomputable def planeWave (ξ z : Space d) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ ξ z : ℝ) : ℂ))

lemma norm_planeWave (ξ z : Space d) : ‖planeWave ξ z‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

lemma continuous_planeWave (ξ : Space d) : Continuous (planeWave ξ) := by
  unfold planeWave
  fun_prop

/-- **Characteristic function of the Gaussian kernel**:
`∫ p̄(t, z) e^{i⟪ξ, z⟫} dz = e^{-σt|ξ|²/2}`. -/
theorem integral_gaussianKernel_mul_planeWave {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (ξ : Space d) :
    ∫ z, (gaussianKernel σ t z : ℂ) * planeWave ξ z =
      Complex.exp (-(σ * t / 2 * ‖ξ‖ ^ 2 : ℝ)) := by
  set b : ℂ := (((2 * σ * t)⁻¹ : ℝ) : ℂ) with hb_def
  have hb : 0 < b.re := by
    rw [hb_def, Complex.ofReal_re]
    positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hb Complex.I ξ
  have hfun : (fun z : Space d => (gaussianKernel σ t z : ℂ) * planeWave ξ z) =
      fun z => (((2 * Real.pi * σ * t) ^ (-((d : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-b * (‖z‖ : ℂ) ^ 2 + Complex.I * (inner ℝ ξ z : ℂ)) := by
    funext z
    simp only [gaussianKernel, planeWave, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add]
    congr 2
    rw [hb_def]
    push_cast
    ring
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hσ.ne'
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  have hpb : (Real.pi : ℂ) / b = ((2 * Real.pi * σ * t : ℝ) : ℂ) := by
    rw [hb_def, ← Complex.ofReal_div, div_inv_eq_mul]
    congr 1
    ring
  have hexp : Complex.I ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * b) = -((σ * t / 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.I_sq, hb_def]
    push_cast
    field_simp
    ring
  have hpow : ((Fintype.card (Fin d) : ℂ) / 2) = (((d : ℝ) / 2 : ℝ) : ℂ) := by
    rw [Fintype.card_fin]
    push_cast
    rfl
  rw [hfun, integral_const_mul, h, hpb, hexp, hpow,
    ← Complex.ofReal_cpow (by positivity), ← mul_assoc, ← Complex.ofReal_mul,
    Real.rpow_neg (by positivity), inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-! ### Mass outside large balls -/

/-- Integrals against the cutoffs `radialBump 0 n (n + 1)` converge to the full integral. -/
theorem tendsto_integral_radialBump_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space d → E} (hF : Integrable F) :
    Tendsto (fun n : ℕ => ∫ z, radialBump 0 n (n + 1) z • F z) atTop (𝓝 (∫ z, F z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
    (fun n => (continuous_radialBump _ _ _).aestronglyMeasurable.smul hF.aestronglyMeasurable)
    hF.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
  · rw [norm_smul, Real.norm_of_nonneg (radialBump_nonneg _ _ _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (radialBump_le_one _ _ _ _)
  · obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hz : dist z 0 ≤ (n : ℝ) := by
      rw [dist_zero_right]
      exact hN.trans (by exact_mod_cast hn)
    rw [radialBump_eq_one (by linarith) hz, one_smul]

/-- `∫ p̄(1, z) ψ_n(z) dz → 1` for the cutoffs `ψ_n = radialBump 0 n (n + 1)`. -/
theorem tendsto_integral_gaussianKernel_mul_radialBump {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun n : ℕ => ∫ z : Space d, gaussianKernel σ 1 z * radialBump 0 n (n + 1) z)
      atTop (𝓝 1) := by
  have h := tendsto_integral_radialBump_smul (integrable_gaussianKernel (d := d) hσ one_pos)
  rw [integral_gaussianKernel hσ one_pos] at h
  refine h.congr fun n => ?_
  congr 1
  funext z
  rw [smul_eq_mul, mul_comm]

/-- `∫ p̄(1, z) ψ_n(z) e^{i⟪ξ, z⟫} dz → e^{-σ|ξ|²/2}` for the cutoffs
`ψ_n = radialBump 0 n (n + 1)`. -/
theorem tendsto_integral_gaussianKernel_mul_radialBump_mul_planeWave {σ : ℝ} (hσ : 0 < σ)
    (ξ : Space d) :
    Tendsto (fun n : ℕ => ∫ z, (gaussianKernel σ 1 z : ℂ) *
        ((radialBump 0 n (n + 1) z : ℂ) * planeWave ξ z)) atTop
      (𝓝 (Complex.exp (-(σ / 2 * ‖ξ‖ ^ 2 : ℝ)))) := by
  have hint := integral_gaussianKernel_mul_planeWave (d := d) hσ one_pos ξ
  rw [mul_one] at hint
  have hF : Integrable fun z : Space d => (gaussianKernel σ 1 z : ℂ) * planeWave ξ z :=
    Integrable.of_integral_ne_zero (by rw [hint]; exact Complex.exp_ne_zero _)
  have h := tendsto_integral_radialBump_smul hF
  rw [hint] at h
  refine h.congr fun n => ?_
  congr 1
  funext z
  rw [Complex.real_smul]
  ring

end SandpileBall
