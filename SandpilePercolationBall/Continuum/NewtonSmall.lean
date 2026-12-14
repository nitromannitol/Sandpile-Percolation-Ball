import SandpilePercolationBall.Continuum.NewtonC1
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Newtonian potentials of small charges

Let `d ≥ 2`, `a > 0`, and let `h` be a measurable density on `ℝ^d` with `|h| ≤ M`,
`supp h ⊆ B̄_ρ(X₀)` and small total mass `∫ |h| ≤ ε M |B_ρ|`, `0 < ε ≤ 1`. Then the Newtonian
potential `N = newtonPotential d a h` satisfies:

* `osc_newtonPotential_le`: `|N(X) - N(X')| ≤ (4 / a) M ρ² ω_d(ε)` for `X, X' ∈ B_ρ(X₀)`, where
  `ω_d(ε) = smallChargeModulus d ε` is `ε^{2/d}` for `d ≥ 3` and `ε (1 + log (1/ε))` for `d = 2`;
* `norm_fderiv_newtonPotential_le`: `|∇N| ≤ (2 / a) M ρ ε^{1/d}` everywhere;
* `lipschitz_newtonPotential_le`: `|N(X) - N(X')| ≤ (2 / a) M ρ ε^{1/d} |X - X'|` for all `X, X'`.

The modulus satisfies `ω_d(ε) → 0` as `ε → 0⁺` (`tendsto_smallChargeModulus`).

## Proof

Split the kernel at the radius `s = ε^{1/d} ρ`, for which `M |B_s| = ε M |B_ρ|`. A radially
nonincreasing kernel `k ≥ 0` satisfies
`k(|X - Y|) |h(Y)| ≤ M k(|X - Y|) 1_{|X - Y| < s} + k(s) |h(Y)|`,
so `∫ k(|X - Y|) |h(Y)| dY ≤ M ∫_{B_s} k + k(s) ∫ |h|`. The ball integrals
`∫_{B_s} |z|^{-n} dz = d ω_d s^{d-n} / (d - n)` (`integral_ball_inv_norm_pow`) are computed in
polar coordinates. For the gradient, `k(r) = r^{1-d} / (d ω_d a)` gives `|∇N| ≤ 2 M s / a`. For
`d ≥ 3`, `k = Γ` gives `|N| ≤ M s² / a`. For `d = 2`, the kernel `Γ(r) - Γ(2ρ) = log(2ρ/r)/(2πa)`
is nonnegative on the relevant range and bounded by `Γ(s) - Γ(2ρ) + s / (2π a r)` for `r < s`,
which gives `|N(X) - Γ(2ρ) ∫ h| ≤ M s² (2 + log (2ρ/s)) / (2a)` on `B_ρ(X₀)`.
-/

open MeasureTheory Real Set Filter Topology Metric Module InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Radial integrals over balls -/

private lemma nontrivial_space (hd : 1 ≤ d) : Nontrivial (Space d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- The volume of a ball of `ℝ^d`: `|B_ρ(X)| = ω_d ρ^d`. -/
theorem volume_real_ball_space (hd : 1 ≤ d) (X : Space d) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    volume.real (ball X ρ) = unitBallVolume d * ρ ^ d := by
  have := nontrivial_space hd
  rw [measureReal_def, Measure.addHaar_ball volume X hρ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), unitBallVolume, mul_comm]

/-- The function `z ↦ |z|^{-n}` is integrable on balls of `ℝ^d` when `n < d`. -/
theorem integrableOn_ball_inv_norm_pow {n : ℕ} (hn : n < d) (s : ℝ) :
    IntegrableOn (fun z : Space d => (‖z‖ ^ n)⁻¹) (ball 0 s) := by
  have := nontrivial_space (d := d) (by omega)
  refine (integrableOn_fun_norm_addHaar volume (f := fun r : ℝ => (r ^ n)⁻¹)).2 ?_
  rw [finrank_euclideanSpace_fin]
  refine (((continuous_pow (d - 1 - n)).integrableOn_Icc (a := 0) (b := s)).mono_set
    Ioo_subset_Icc_self).congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy : 0 < y := hy.1
  change y ^ (d - 1 - n) = y ^ (d - 1) • (y ^ n)⁻¹
  rw [smul_eq_mul, pow_sub₀ y hy.ne' (show n ≤ d - 1 by omega)]

/-- `∫_{B_s} |z|^{-n} dz = d ω_d s^{d-n} / (d - n)` for `n < d`. -/
theorem integral_ball_inv_norm_pow {n : ℕ} (hn : n < d) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z in ball (0 : Space d) s, (‖z‖ ^ n)⁻¹ =
      d * unitBallVolume d * (s ^ (d - n) / ((d - n : ℕ) : ℝ)) := by
  have := nontrivial_space (d := d) (by omega)
  have h1 : ∫ z in ball (0 : Space d) s, (‖z‖ ^ n)⁻¹ =
      ∫ z : Space d, (Iio s).indicator (fun r : ℝ => (r ^ n)⁻¹) ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1
    funext z
    simp only [indicator, mem_ball_zero_iff, mem_Iio]
  have h2 : ∫ y in Ioi (0 : ℝ), y ^ (d - 1) • (Iio s).indicator (fun r : ℝ => (r ^ n)⁻¹) y =
      ∫ y in (0 : ℝ)..s, y ^ (d - 1 - n) := by
    rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo, ← Ioi_inter_Iio,
      ← setIntegral_indicator measurableSet_Iio]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    have hy : 0 < y := hy
    by_cases hys : y < s
    · simp only [indicator, mem_Iio, hys, ↓reduceIte, smul_eq_mul]
      rw [pow_sub₀ y hy.ne' (show n ≤ d - 1 by omega)]
    · simp [indicator, hys]
  have hcast : ((d - 1 - n : ℕ) : ℝ) + 1 = ((d - n : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d - 1 - n + 1 = d - n)
  rw [h1, integral_fun_norm_addHaar volume, finrank_euclideanSpace_fin, h2, integral_pow,
    show d - 1 - n + 1 = d - n by omega, zero_pow (by omega), sub_zero, hcast, nsmul_eq_mul,
    smul_eq_mul, mul_assoc]
  rfl

/-- Translating a kernel supported in a ball: `∫ 1_{B_s}(X - Y) f(X - Y) dY = ∫_{B_s} f`. -/
theorem integral_indicator_ball_sub (f : Space d → ℝ) (s : ℝ) (X : Space d) :
    ∫ Y, (ball (0 : Space d) s).indicator f (X - Y) = ∫ z in ball (0 : Space d) s, f z := by
  rw [integral_sub_left_eq_self ((ball (0 : Space d) s).indicator f) volume X,
    integral_indicator measurableSet_ball]

/-- Integration of a pointwise bound `|f| ≤ M g + c |h|`. -/
theorem norm_integral_le_of_norm_le_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Space d → F} {g h : Space d → ℝ} {M c : ℝ} (hg : Integrable g) (hh : Integrable h)
    (hb : ∀ᵐ Y, ‖f Y‖ ≤ M * g Y + c * |h Y|) :
    ‖∫ Y, f Y‖ ≤ M * (∫ Y, g Y) + c * ∫ Y, |h Y| := by
  have hi : Integrable fun Y => M * g Y + c * |h Y| := (hg.const_mul M).add (hh.abs.const_mul c)
  refine (norm_integral_le_of_norm_le hi hb).trans_eq ?_
  rw [integral_add (hg.const_mul M) (hh.abs.const_mul c), integral_const_mul, integral_const_mul]

/-! ### The gradient bound -/

/-- Algebraic core of `norm_integral_smul_gradFundamentalSolution_le`. -/
private lemma grad_mass_aux {M s ω a : ℝ} {d : ℕ} (hd : 1 ≤ d) (hM : 0 ≤ M) (hs : 0 < s)
    (hω : 0 < ω) (ha : 0 < a) :
    ((d : ℝ) * ω * a * s ^ (d - 1))⁻¹ * (M * ω * s ^ d) ≤ M * s / a := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 n
  rw [Nat.add_sub_cancel, show ((((n + 1 : ℕ) : ℝ)) * ω * a * s ^ n)⁻¹ * (M * ω * s ^ (n + 1)) =
    M * s / (((n + 1 : ℕ) : ℝ) * a) by rw [pow_succ]; field_simp]
  exact div_le_div_of_nonneg_left (by positivity) ha (le_mul_of_one_le_left ha.le hn)

/-- **Gradient bound for small charges**: if `|h| ≤ M` and `∫ |h| ≤ M ω_d s^d`, then
`|∫ ∇Γ(X - Y) h(Y) dY| ≤ 2 M s / a`. -/
theorem norm_integral_smul_gradFundamentalSolution_le (hd : 2 ≤ d) (ha : 0 < a)
    {h : Space d → ℝ} (hhi : Integrable h) {M s : ℝ} (hs : 0 < s) (hM : ∀ Y, |h Y| ≤ M)
    (hmass : ∫ Y, |h Y| ≤ M * unitBallVolume d * s ^ d) (X : Space d) :
    ‖∫ Y, h Y • gradFundamentalSolution d a (X - Y)‖ ≤ 2 * M * s / a := by
  have hω := unitBallVolume_pos d
  have hc := natCast_mul_unitBallVolume_mul_pos (by omega : 1 ≤ d) ha
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set c := (d : ℝ) * unitBallVolume d * a with hcdef
  set k : Space d → ℝ := fun z => c⁻¹ * (‖z‖ ^ (d - 1))⁻¹
  set g : Space d → ℝ := fun Y => (ball (0 : Space d) s).indicator k (X - Y)
  have hg : Integrable g :=
    (IntegrableOn.integrable_indicator
      ((integrableOn_ball_inv_norm_pow (n := d - 1) (by omega) s).const_mul c⁻¹)
      measurableSet_ball).comp_sub_left X
  have hgint : ∫ Y, g Y = s / a := by
    rw [integral_indicator_ball_sub, integral_const_mul,
      integral_ball_inv_norm_pow (by omega) hs.le, show d - (d - 1) = 1 by omega, pow_one,
      Nat.cast_one, div_one, hcdef]
    field_simp
  set c' := (c * s ^ (d - 1))⁻¹
  have hb : ∀ Y, ‖h Y • gradFundamentalSolution d a (X - Y)‖ ≤ M * g Y + c' * |h Y| := by
    intro Y
    rw [norm_smul, norm_gradFundamentalSolution hd ha, Real.norm_eq_abs]
    have hg0 : 0 ≤ g Y := indicator_nonneg (fun z _ => by positivity) _
    have hc'0 : 0 ≤ c' * |h Y| := by positivity
    by_cases hY : ‖X - Y‖ < s
    · have hgY : g Y = (c * ‖X - Y‖ ^ (d - 1))⁻¹ := by
        simp only [g, k, indicator_of_mem (mem_ball_zero_iff.2 hY), mul_inv]
      rw [hgY]
      have := mul_le_mul_of_nonneg_right (hM Y)
        (inv_nonneg.2 (by positivity : 0 ≤ c * ‖X - Y‖ ^ (d - 1)))
      linarith
    · push Not at hY
      have hk : (c * ‖X - Y‖ ^ (d - 1))⁻¹ ≤ c' :=
        inv_anti₀ (by positivity) (by gcongr)
      have := mul_le_mul_of_nonneg_left hk (abs_nonneg (h Y))
      have := mul_nonneg hM0 hg0
      linarith
  refine (norm_integral_le_of_norm_le_add hg hhi (Eventually.of_forall hb)).trans ?_
  rw [hgint]
  have h1 : c' * ∫ Y, |h Y| ≤ c' * (M * unitBallVolume d * s ^ d) :=
    mul_le_mul_of_nonneg_left hmass (by positivity)
  have h2 : c' * (M * unitBallVolume d * s ^ d) ≤ M * s / a :=
    grad_mass_aux (by omega) hM0 hs hω ha
  calc M * (s / a) + c' * ∫ Y, |h Y| ≤ M * (s / a) + M * s / a := by linarith
    _ = 2 * M * s / a := by ring

/-! ### Rescaling the mass condition -/

/-- With `s = ε^{1/d} ρ`, the mass condition `∫ |h| ≤ ε M |B_ρ|` reads `∫ |h| ≤ M ω_d s^d`. -/
private lemma mass_le_of_le (hd : 1 ≤ d) {h : Space d → ℝ} {M ε ρ : ℝ} {X₀ : Space d}
    (hρ : 0 < ρ) (hε : 0 < ε) (hmass : ∫ Y, |h Y| ≤ ε * M * volume.real (ball X₀ ρ)) :
    ∫ Y, |h Y| ≤ M * unitBallVolume d * (ε ^ (1 / (d : ℝ)) * ρ) ^ d := by
  rw [mul_pow, one_div, rpow_inv_natCast_pow hε.le (by omega)]
  rw [volume_real_ball_space hd X₀ hρ.le] at hmass
  linarith

private lemma hasCompactSupport_of_support_subset {h : Space d → ℝ} {X₀ : Space d} {ρ : ℝ}
    (hsupp : Function.support h ⊆ closedBall X₀ ρ) : HasCompactSupport h :=
  HasCompactSupport.intro (isCompact_closedBall X₀ ρ) fun _ hx =>
    Function.notMem_support.1 fun h' => hx (hsupp h')

/-- **Gradient bound for small charges**: if `|h| ≤ M`, `supp h ⊆ B̄_ρ(X₀)` and
`∫ |h| ≤ ε M |B_ρ|`, then `|∇N[h]| ≤ (2 / a) M ρ ε^{1/d}` everywhere. -/
theorem norm_fderiv_newtonPotential_le (hd : 2 ≤ d) (ha : 0 < a) {h : Space d → ℝ}
    (hh : Measurable h) {M ε ρ : ℝ} {X₀ : Space d} (hM : ∀ Y, |h Y| ≤ M)
    (hsupp : Function.support h ⊆ closedBall X₀ ρ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hmass : ∫ Y, |h Y| ≤ ε * M * volume.real (ball X₀ ρ)) (X : Space d) :
    ‖fderiv ℝ (newtonPotential d a h) X‖ ≤ 2 / a * M * ρ * ε ^ (1 / (d : ℝ)) := by
  have hc := hasCompactSupport_of_support_subset hsupp
  have hhi :=
    integrable_of_aestronglyMeasurable_of_abs_le (μ := volume) hh.aestronglyMeasurable hM hc
  rw [fderiv_newtonPotential hd ha hh ⟨M, hM⟩ hc X, innerSL_apply_norm]
  refine (norm_integral_smul_gradFundamentalSolution_le hd ha hhi (by positivity) hM
    (mass_le_of_le (by omega) hρ hε hmass) X).trans_eq ?_
  ring

/-- **Lipschitz bound for small charges**: if `|h| ≤ M`, `supp h ⊆ B̄_ρ(X₀)` and
`∫ |h| ≤ ε M |B_ρ|`, then `|N[h](X) - N[h](X')| ≤ (2 / a) M ρ ε^{1/d} |X - X'|`. -/
theorem lipschitz_newtonPotential_le (hd : 2 ≤ d) (ha : 0 < a) {h : Space d → ℝ}
    (hh : Measurable h) {M ε ρ : ℝ} {X₀ : Space d} (hM : ∀ Y, |h Y| ≤ M)
    (hsupp : Function.support h ⊆ closedBall X₀ ρ) (hρ : 0 < ρ) (hε : 0 < ε)
    (hmass : ∫ Y, |h Y| ≤ ε * M * volume.real (ball X₀ ρ)) (X X' : Space d) :
    |newtonPotential d a h X - newtonPotential d a h X'| ≤
      2 / a * M * ρ * ε ^ (1 / (d : ℝ)) * ‖X - X'‖ := by
  have hc := hasCompactSupport_of_support_subset hsupp
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := newtonPotential d a h)
    (s := univ) (x := X') (y := X)
    (fun Z _ => (hasFDerivAt_newtonPotential hd ha hh ⟨M, hM⟩ hc Z).differentiableAt)
    (fun Z _ => norm_fderiv_newtonPotential_le hd ha hh hM hsupp hρ hε hmass Z) convex_univ
    (mem_univ _) (mem_univ _)
  rwa [Real.norm_eq_abs] at key

/-! ### The oscillation bound in dimension `d ≥ 3` -/

/-- In dimension `d ≥ 3`, `Γ(r) = r^{2-d} / (d (d - 2) ω_d a)` for `r ≥ 0`, with natural powers. -/
theorem fundamentalSolution_eq_of_three_le (hd : 3 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    fundamentalSolution d a r =
      ((d : ℝ) * (d - 2) * unitBallVolume d * a)⁻¹ * (r ^ (d - 2))⁻¹ := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [fundamentalSolution_of_ne_two (by omega), div_eq_inv_mul]
  congr 1
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_rpow (by linarith : (2 : ℝ) - d < 0).ne, zero_pow (by omega), inv_zero]
  · rw [show (2 : ℝ) - d = -((d - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
      rpow_neg hr.le, rpow_natCast]

/-- Algebraic core of `abs_newtonPotential_le_of_three_le`. -/
private lemma osc_three_aux {M s ω a D P A : ℝ} {n : ℕ} (hD : 3 ≤ D) (hP : 1 ≤ P) (hM : 0 ≤ M)
    (hs : 0 < s) (hω : 0 < ω) (ha : 0 < a) (hA : A ≤ M * ω * (s ^ n * s ^ 2)) :
    M * ((D * P * ω * a)⁻¹ * (D * ω * (s ^ 2 / 2))) + (D * P * ω * a)⁻¹ * (s ^ n)⁻¹ * A ≤
      M * s ^ 2 / a := by
  have hD0 : 0 < D := by linarith
  have hP0 : 0 < P := by linarith
  have e1 : M * ((D * P * ω * a)⁻¹ * (D * ω * (s ^ 2 / 2))) = M * s ^ 2 / (2 * P * a) := by
    field_simp
  have e2 : (D * P * ω * a)⁻¹ * (s ^ n)⁻¹ * (M * ω * (s ^ n * s ^ 2)) =
      M * s ^ 2 / (D * P * a) := by
    field_simp
  have h1 : (D * P * ω * a)⁻¹ * (s ^ n)⁻¹ * A ≤
      (D * P * ω * a)⁻¹ * (s ^ n)⁻¹ * (M * ω * (s ^ n * s ^ 2)) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have hDP : 2 ≤ D * P := by nlinarith
  have h2 : M * s ^ 2 / (2 * P * a) ≤ M * s ^ 2 / (2 * a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hP) ha.le)
  have h3 : M * s ^ 2 / (D * P * a) ≤ M * s ^ 2 / (2 * a) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hDP ha.le)
  have h4 : M * s ^ 2 / (2 * a) + M * s ^ 2 / (2 * a) = M * s ^ 2 / a := by
    field_simp
    ring
  linarith

/-- **Newtonian potentials of small charges in dimension `d ≥ 3`**: if `|h| ≤ M` and
`∫ |h| ≤ M ω_d s^d`, then `|N[h]| ≤ M s² / a` everywhere. -/
theorem abs_newtonPotential_le_of_three_le (hd : 3 ≤ d) (ha : 0 < a) {h : Space d → ℝ}
    (hhi : Integrable h) {M s : ℝ} (hs : 0 < s) (hM : ∀ Y, |h Y| ≤ M)
    (hmass : ∫ Y, |h Y| ≤ M * unitBallVolume d * s ^ d) (X : Space d) :
    |newtonPotential d a h X| ≤ M * s ^ 2 / a := by
  have hω := unitBallVolume_pos d
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hP : (1 : ℝ) ≤ d - 2 := by linarith
  have hc : 0 < (d : ℝ) * (d - 2) * unitBallVolume d * a := by
    have : (0 : ℝ) < d - 2 := by linarith
    positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set c := (d : ℝ) * (d - 2) * unitBallVolume d * a with hcdef
  set k : Space d → ℝ := fun z => c⁻¹ * (‖z‖ ^ (d - 2))⁻¹
  set g : Space d → ℝ := fun Y => (ball (0 : Space d) s).indicator k (X - Y)
  have hg : Integrable g :=
    (IntegrableOn.integrable_indicator
      ((integrableOn_ball_inv_norm_pow (n := d - 2) (by omega) s).const_mul c⁻¹)
      measurableSet_ball).comp_sub_left X
  have hgint : ∫ Y, g Y = c⁻¹ * (d * unitBallVolume d * (s ^ 2 / 2)) := by
    rw [integral_indicator_ball_sub, integral_const_mul,
      integral_ball_inv_norm_pow (by omega) hs.le, show d - (d - 2) = 2 by omega]
    norm_num
  set c' := c⁻¹ * (s ^ (d - 2))⁻¹
  have hb : ∀ Y, ‖fundamentalSolution d a ‖X - Y‖ * h Y‖ ≤ M * g Y + c' * |h Y| := by
    intro Y
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      fundamentalSolution_eq_of_three_le hd (norm_nonneg _), abs_of_nonneg (by positivity)]
    have hg0 : 0 ≤ g Y := indicator_nonneg (fun z _ => by positivity) _
    have hc'0 : 0 ≤ c' * |h Y| := by positivity
    by_cases hY : ‖X - Y‖ < s
    · have hgY : g Y = c⁻¹ * (‖X - Y‖ ^ (d - 2))⁻¹ := by
        simp only [g, k, indicator_of_mem (mem_ball_zero_iff.2 hY)]
      rw [hgY]
      have := mul_le_mul_of_nonneg_left (hM Y)
        (by positivity : 0 ≤ c⁻¹ * (‖X - Y‖ ^ (d - 2))⁻¹)
      linarith
    · push Not at hY
      have hk : c⁻¹ * (‖X - Y‖ ^ (d - 2))⁻¹ ≤ c' := by
        change c⁻¹ * (‖X - Y‖ ^ (d - 2))⁻¹ ≤ c⁻¹ * (s ^ (d - 2))⁻¹
        gcongr
      have := mul_le_mul_of_nonneg_right hk (abs_nonneg (h Y))
      have := mul_nonneg hM0 hg0
      linarith
  have key := norm_integral_le_of_norm_le_add hg hhi (Eventually.of_forall hb)
  rw [hgint, Real.norm_eq_abs] at key
  refine key.trans ?_
  have hsd : s ^ d = s ^ (d - 2) * s ^ 2 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hsd] at hmass
  exact osc_three_aux hd' hP hM0 hs hω ha hmass

/-! ### The oscillation bound in dimension `2` -/

/-- In dimension `2`, `Γ(r) - Γ(R) = (log R - log r) / (2 π a)`. -/
private lemma fundamentalSolution_two_sub (r R : ℝ) :
    fundamentalSolution 2 a r - fundamentalSolution 2 a R = (log R - log r) / (2 * π * a) := by
  rw [fundamentalSolution_two, fundamentalSolution_two]
  ring

/-- Algebraic core of `abs_newtonPotential_two_sub_le`. -/
private lemma osc_two_aux {M s a L A : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hA : A ≤ M * π * s ^ 2) :
    M * (s / (2 * π * a) * (2 * π * (s ^ 1 / 1))) + L / (2 * π * a) * A ≤
      M * s ^ 2 * (2 + L) / (2 * a) := by
  have h1 : L / (2 * π * a) * A ≤ L / (2 * π * a) * (M * π * s ^ 2) :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have h2 : M * (s / (2 * π * a) * (2 * π * (s ^ 1 / 1))) + L / (2 * π * a) * (M * π * s ^ 2) =
      M * s ^ 2 * (2 + L) / (2 * a) := by
    field_simp
  linarith

/-- **Newtonian potentials of small charges in dimension `2`**: if `|h| ≤ M`,
`supp h ⊆ B̄_ρ(X₀)`, `∫ |h| ≤ M π s²` and `0 < s ≤ 2ρ`, then on `B_ρ(X₀)`,
`|N[h](X) - Γ(2ρ) ∫ h| ≤ M s² (2 + log (2ρ) - log s) / (2a)`. -/
theorem abs_newtonPotential_two_sub_le (ha : 0 < a) {h : Space 2 → ℝ} (hh : Measurable h)
    {M ρ s : ℝ} {X₀ X : Space 2} (hs : 0 < s) (hsρ : s ≤ 2 * ρ) (hM : ∀ Y, |h Y| ≤ M)
    (hsupp : Function.support h ⊆ closedBall X₀ ρ) (hmass : ∫ Y, |h Y| ≤ M * π * s ^ 2)
    (hX : X ∈ ball X₀ ρ) :
    |newtonPotential 2 a h X - fundamentalSolution 2 a (2 * ρ) * ∫ Y, h Y| ≤
      M * s ^ 2 * (2 + (log (2 * ρ) - log s)) / (2 * a) := by
  have := nontrivial_space (d := 2) (by norm_num)
  have hc := hasCompactSupport_of_support_subset hsupp
  have hhi :=
    integrable_of_aestronglyMeasurable_of_abs_le (μ := volume) hh.aestronglyMeasurable hM hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hρ : 0 < 2 * ρ := hs.trans_le hsρ
  have hL : 0 ≤ log (2 * ρ) - log s := sub_nonneg.2 (log_le_log hs hsρ)
  have hint : Integrable fun Y => fundamentalSolution 2 a ‖X - Y‖ * h Y := by
    refine (integrable_smul_comp_sub (locallyIntegrable_fundamentalSolution (a := a) le_rfl)
      hh.aestronglyMeasurable hM hc X).congr (Eventually.of_forall fun Y => ?_)
    simp [mul_comm]
  have hsplit : newtonPotential 2 a h X - fundamentalSolution 2 a (2 * ρ) * ∫ Y, h Y =
      ∫ Y, (fundamentalSolution 2 a ‖X - Y‖ - fundamentalSolution 2 a (2 * ρ)) * h Y := by
    rw [newtonPotential, ← integral_const_mul, ← integral_sub hint (hhi.const_mul _)]
    congr 1
    funext Y
    ring
  set k : Space 2 → ℝ := fun z => s / (2 * π * a) * (‖z‖ ^ 1)⁻¹
  set g : Space 2 → ℝ := fun Y => (ball (0 : Space 2) s).indicator k (X - Y)
  have hg : Integrable g :=
    (IntegrableOn.integrable_indicator
      ((integrableOn_ball_inv_norm_pow (d := 2) (n := 1) (by norm_num) s).const_mul
        (s / (2 * π * a))) measurableSet_ball).comp_sub_left X
  have hgint : ∫ Y, g Y = s / (2 * π * a) * (2 * π * (s ^ 1 / 1)) := by
    rw [integral_indicator_ball_sub, integral_const_mul,
      integral_ball_inv_norm_pow (by norm_num) hs.le, unitBallVolume_two]
    norm_num
  set c := (log (2 * ρ) - log s) / (2 * π * a)
  have hb : ∀ᵐ Y, ‖(fundamentalSolution 2 a ‖X - Y‖ - fundamentalSolution 2 a (2 * ρ)) * h Y‖ ≤
      M * g Y + c * |h Y| := by
    filter_upwards [Measure.ae_ne volume X] with Y hYX
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, fundamentalSolution_two_sub]
    have hg0 : 0 ≤ g Y := indicator_nonneg (fun z _ => by positivity) _
    have hc0 : 0 ≤ c * |h Y| := by positivity
    by_cases hY0 : h Y = 0
    · rw [hY0, abs_zero, mul_zero]
      positivity
    have hr : 0 < ‖X - Y‖ := norm_pos_iff.2 (sub_ne_zero.2 hYX.symm)
    have hYρ : dist Y X₀ ≤ ρ := hsupp hY0
    have hXρ : dist X X₀ < ρ := hX
    have hr2 : ‖X - Y‖ < 2 * ρ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right X Y X₀]
    have hK0 : 0 ≤ log (2 * ρ) - log ‖X - Y‖ := sub_nonneg.2 (log_le_log hr hr2.le)
    rw [abs_of_nonneg (by positivity)]
    by_cases hY : ‖X - Y‖ < s
    · have hgY : g Y = s / (2 * π * a) * ‖X - Y‖⁻¹ := by
        simp only [g, k, indicator_of_mem (mem_ball_zero_iff.2 hY), pow_one]
      rw [hgY]
      have hlog : log s - log ‖X - Y‖ ≤ s * ‖X - Y‖⁻¹ := by
        rw [← log_div hs.ne' hr.ne', ← div_eq_mul_inv]
        linarith [log_le_sub_one_of_pos (div_pos hs hr)]
      have h1 : (log (2 * ρ) - log ‖X - Y‖) / (2 * π * a) ≤ c + s / (2 * π * a) * ‖X - Y‖⁻¹ := by
        rw [div_mul_eq_mul_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (h Y))
      have h3 := mul_le_mul_of_nonneg_left (hM Y)
        (by positivity : 0 ≤ s / (2 * π * a) * ‖X - Y‖⁻¹)
      linarith
    · push Not at hY
      have h1 : (log (2 * ρ) - log ‖X - Y‖) / (2 * π * a) ≤ c :=
        div_le_div_of_nonneg_right (by linarith [log_le_log hs hY]) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (h Y))
      have := mul_nonneg hM0 hg0
      linarith
  have key := norm_integral_le_of_norm_le_add hg hhi hb
  rw [hgint, Real.norm_eq_abs, ← hsplit] at key
  exact key.trans (osc_two_aux ha hL hmass)

/-! ### The modulus `ω_d(ε)` and the oscillation bound -/

/-- The modulus `ω_d(ε)` of the oscillation bound for Newtonian potentials of small charges:
`ε (1 + log (1/ε))` in dimension `2` and `ε^{2/d}` otherwise. -/
noncomputable def smallChargeModulus (d : ℕ) (ε : ℝ) : ℝ :=
  if d = 2 then ε * (1 + log ε⁻¹) else ε ^ ((2 : ℝ) / d)

theorem smallChargeModulus_two (ε : ℝ) : smallChargeModulus 2 ε = ε * (1 + log ε⁻¹) := by
  simp [smallChargeModulus]

theorem smallChargeModulus_of_ne_two (hd : d ≠ 2) (ε : ℝ) :
    smallChargeModulus d ε = ε ^ ((2 : ℝ) / d) := by
  simp [smallChargeModulus, hd]

theorem smallChargeModulus_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    0 ≤ smallChargeModulus d ε := by
  rcases eq_or_ne d 2 with rfl | hd
  · rw [smallChargeModulus_two]
    rcases hε.eq_or_lt with rfl | hε
    · simp
    · have : 0 ≤ log ε⁻¹ := log_nonneg (one_le_inv₀ hε |>.2 hε₁)
      positivity
  · rw [smallChargeModulus_of_ne_two hd]
    exact rpow_nonneg hε _

/-- `ω_d(ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_smallChargeModulus (hd : 2 ≤ d) :
    Tendsto (smallChargeModulus d) (𝓝[>] 0) (𝓝 0) := by
  refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
  rcases eq_or_ne d 2 with rfl | hd2
  · have h : Continuous fun ε : ℝ => ε - ε * log ε := continuous_id.sub continuous_mul_log
    have h0 := h.tendsto 0
    simp only [zero_mul, sub_zero] at h0
    refine h0.congr fun ε => ?_
    rw [smallChargeModulus_two, log_inv]
    ring
  · have hq : 0 < (2 : ℝ) / d := by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have h0 := (continuousAt_rpow_const 0 ((2 : ℝ) / d) (Or.inr hq.le)).tendsto
    rw [zero_rpow hq.ne'] at h0
    exact h0.congr fun ε => (smallChargeModulus_of_ne_two hd2 ε).symm

/-- Algebraic core of `osc_newtonPotential_le` in dimension `2`. -/
private lemma osc_two_final_aux {M ε ρ a T L R : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε) (ha : 0 < a)
    (hT : T ≤ 1) (hL : L ≤ 0) :
    2 * (M * (ε * ρ ^ 2) * (2 + (T + R - (L / 2 + R))) / (2 * a)) ≤
      4 / a * M * ρ ^ 2 * (ε * (1 + -L)) := by
  have hk : 0 ≤ M * ε * ρ ^ 2 / a := by positivity
  calc 2 * (M * (ε * ρ ^ 2) * (2 + (T + R - (L / 2 + R))) / (2 * a))
      = M * ε * ρ ^ 2 / a * (2 + T - L / 2) := by field_simp; ring
    _ ≤ M * ε * ρ ^ 2 / a * (4 - 4 * L) := mul_le_mul_of_nonneg_left (by linarith) hk
    _ = 4 / a * M * ρ ^ 2 * (ε * (1 + -L)) := by field_simp; ring

/-- **Oscillation of Newtonian potentials of small charges**: if `|h| ≤ M`,
`supp h ⊆ B̄_ρ(X₀)` and `∫ |h| ≤ ε M |B_ρ|` with `0 < ε ≤ 1`, then
`|N[h](X) - N[h](X')| ≤ (4 / a) M ρ² ω_d(ε)` for all `X, X' ∈ B_ρ(X₀)`. -/
theorem osc_newtonPotential_le (hd : 2 ≤ d) (ha : 0 < a) {h : Space d → ℝ} (hh : Measurable h)
    {M ε ρ : ℝ} {X₀ : Space d} (hM : ∀ Y, |h Y| ≤ M)
    (hsupp : Function.support h ⊆ closedBall X₀ ρ) (hρ : 0 < ρ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmass : ∫ Y, |h Y| ≤ ε * M * volume.real (ball X₀ ρ)) {X X' : Space d}
    (hX : X ∈ ball X₀ ρ) (hX' : X' ∈ ball X₀ ρ) :
    |newtonPotential d a h X - newtonPotential d a h X'| ≤
      4 / a * M * ρ ^ 2 * smallChargeModulus d ε := by
  have hc := hasCompactSupport_of_support_subset hsupp
  have hhi :=
    integrable_of_aestronglyMeasurable_of_abs_le (μ := volume) hh.aestronglyMeasurable hM hc
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmass' := mass_le_of_le (by omega) hρ hε hmass
  set s := ε ^ (1 / (d : ℝ)) * ρ with hsdef
  have hs : 0 < s := by positivity
  rcases eq_or_ne d 2 with rfl | hd2
  · rw [unitBallVolume_two] at hmass'
    have hε' : ε ^ (1 / ((2 : ℕ) : ℝ)) ≤ 1 := rpow_le_one hε.le hε₁ (by positivity)
    have hsρ : s ≤ 2 * ρ := by nlinarith
    have h1 := abs_newtonPotential_two_sub_le ha hh hs hsρ hM hsupp hmass' hX
    have h2 := abs_newtonPotential_two_sub_le ha hh hs hsρ hM hsupp hmass' hX'
    have htri := abs_sub_le (newtonPotential 2 a h X)
      (fundamentalSolution 2 a (2 * ρ) * ∫ Y, h Y) (newtonPotential 2 a h X')
    rw [abs_sub_comm (fundamentalSolution 2 a (2 * ρ) * ∫ Y, h Y)] at htri
    have hs2 : s ^ 2 = ε * ρ ^ 2 := by
      rw [hsdef, mul_pow, one_div, rpow_inv_natCast_pow hε.le (by norm_num)]
    have hlogs : log s = log ε / 2 + log ρ := by
      rw [hsdef, log_mul (by positivity) hρ.ne', log_rpow hε]
      push_cast
      ring
    have hlog2 : log (2 * ρ) = log 2 + log ρ := log_mul two_ne_zero hρ.ne'
    have hT : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hL : log ε ≤ 0 := log_nonpos hε.le hε₁
    rw [smallChargeModulus_two, log_inv]
    refine htri.trans ?_
    refine (add_le_add h1 h2).trans (le_of_eq_of_le ?_ (osc_two_final_aux hM0 hε.le ha hT hL
      (R := log ρ)))
    rw [hs2, hlogs, hlog2]
    ring
  · have hd3 : 3 ≤ d := by omega
    have h1 := abs_newtonPotential_le_of_three_le hd3 ha hhi hs hM hmass' X
    have h2 := abs_newtonPotential_le_of_three_le hd3 ha hhi hs hM hmass' X'
    have hs2 : s ^ 2 = ε ^ ((2 : ℝ) / d) * ρ ^ 2 := by
      rw [hsdef, mul_pow, ← rpow_natCast, ← rpow_mul hε.le]
      push_cast
      ring_nf
    have hq : 0 ≤ ε ^ ((2 : ℝ) / d) := rpow_nonneg hε.le _
    rw [smallChargeModulus_of_ne_two hd2]
    calc |newtonPotential d a h X - newtonPotential d a h X'|
        ≤ |newtonPotential d a h X| + |newtonPotential d a h X'| := abs_sub _ _
      _ ≤ M * s ^ 2 / a + M * s ^ 2 / a := add_le_add h1 h2
      _ = 2 / a * M * ρ ^ 2 * ε ^ ((2 : ℝ) / d) := by rw [hs2]; ring
      _ ≤ 4 / a * M * ρ ^ 2 * ε ^ ((2 : ℝ) / d) := by gcongr; norm_num

end SandpileBall
