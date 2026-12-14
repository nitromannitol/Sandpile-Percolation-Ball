import SandpilePercolationBall.Continuum.ProfileLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial calculus for the fundamental solution

For `d ≥ 2` and a conductivity `a`, the radial profile `Γ(r) = fundamentalSolution d a r` satisfies:

* `hasDerivAt_fundamentalSolution`: `Γ'(r) = -1 / (d ω_d a r^{d-1})` for `r > 0`, so that the flux
  of `-a ∇Γ` through every sphere centered at the origin is `1`;
* `antitoneOn_fundamentalSolution`: `Γ` is nonincreasing on `(0, ∞)` when `a > 0`;
* `abs_fundamentalSolution_sub_le`: `Γ` is Lipschitz on `[m, ∞)`, with constant
  `1 / (d ω_d a m^{d-1})`;
* `contDiffAt_fundamentalSolution`: `Γ` is smooth away from `0`;
* `integral_Ioi_pow_div_sqrt_pow`: `∫_0^∞ r^{d-1} (1 + r²)^{-(d+2)/2} dr = 1 / d`, the radial
  integral giving total mass one to the approximate identity `-a Δ Γ_ε`.
-/

open MeasureTheory Real Set Filter Topology

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The two cases of the definition -/

/-- In dimension `2`, `Γ(r) = -log r / (2π a)`. -/
theorem fundamentalSolution_two (a r : ℝ) :
    fundamentalSolution 2 a r = -log r / (2 * π * a) := by
  simp [fundamentalSolution]

/-- In dimension `d ≠ 2`, `Γ(r) = r^{2-d} / (d (d-2) ω_d a)`. -/
theorem fundamentalSolution_of_ne_two (hd : d ≠ 2) (a r : ℝ) :
    fundamentalSolution d a r = r ^ ((2 : ℝ) - d) / (d * (d - 2) * unitBallVolume d * a) := by
  simp [fundamentalSolution, hd]

/-- The radial profile `Γ` is measurable. -/
@[fun_prop]
theorem measurable_fundamentalSolution : Measurable (fundamentalSolution d a) := by
  rcases eq_or_ne d 2 with rfl | hd
  · rw [funext (fundamentalSolution_two a)]
    fun_prop
  · rw [funext (fundamentalSolution_of_ne_two hd a)]
    fun_prop

/-- The radial profile `Γ` is smooth away from the origin. -/
theorem contDiffAt_fundamentalSolution {n : WithTop ℕ∞} {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n (fundamentalSolution d a) r := by
  rcases eq_or_ne d 2 with rfl | hd
  · rw [funext (fundamentalSolution_two a)]
    exact ((contDiffAt_log.mpr hr).neg).div_const _
  · rw [funext (fundamentalSolution_of_ne_two hd a)]
    exact (contDiffAt_rpow_const_of_ne hr).div_const _

/-! ### The radial derivative -/

/-- Algebraic core of `hasDerivAt_fundamentalSolution` in dimension `d ≥ 3`. -/
private lemma deriv_aux {D k w a X : ℝ} (hk : k ≠ 0) :
    -k * X⁻¹ / (D * k * w * a) = -1 / (D * w * a * X) := by
  rw [show -k * X⁻¹ = k * -X⁻¹ by ring, show D * k * w * a = k * (D * w * a) by ring,
    mul_div_mul_left _ _ hk]
  ring

/-- The radial derivative of the fundamental solution: `Γ'(r) = -1 / (d ω_d a r^{d-1})`. -/
theorem hasDerivAt_fundamentalSolution (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fundamentalSolution d a) (-1 / (d * unitBallVolume d * a * r ^ (d - 1))) r := by
  rcases hd.eq_or_lt with rfl | hd₃
  · rw [funext (fundamentalSolution_two a), unitBallVolume_two]
    convert ((hasDerivAt_log hr.ne').neg).div_const (2 * π * a) using 1
    push_cast
    ring
  · have hd₂ : d ≠ 2 := by omega
    rw [funext (fundamentalSolution_of_ne_two hd₂ a)]
    convert (hasDerivAt_rpow_const (p := (2 : ℝ) - d) (Or.inl hr.ne')).div_const
      ((d : ℝ) * (d - 2) * unitBallVolume d * a) using 1
    have hpow : r ^ ((2 : ℝ) - d - 1) = (r ^ (d - 1))⁻¹ := by
      rw [show (2 : ℝ) - d - 1 = -((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring, rpow_neg hr.le, rpow_natCast]
    have hk : (d : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd₂)
    rw [hpow, show (2 : ℝ) - d = -((d : ℝ) - 2) by ring]
    exact (deriv_aux hk).symm

/-- The radial derivative of the fundamental solution is negative when `a > 0`. -/
private lemma radialDeriv_neg (hd : 2 ≤ d) (ha : 0 < a) {r : ℝ} (hr : 0 < r) :
    -1 / (d * unitBallVolume d * a * r ^ (d - 1)) < 0 := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [neg_div]
  exact neg_neg_of_pos (by positivity)

/-- The fundamental solution is nonincreasing on `(0, ∞)` when `a > 0`. -/
theorem antitoneOn_fundamentalSolution (hd : 2 ≤ d) (ha : 0 < a) :
    AntitoneOn (fundamentalSolution d a) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (f' := fun r => -1 / (d * unitBallVolume d * a * r ^ (d - 1)))
    (fun r hr => (hasDerivAt_fundamentalSolution hd hr).continuousAt.continuousWithinAt)
    (fun r hr => ?_) (fun r hr => ?_)
  · rw [interior_Ioi] at hr ⊢
    exact (hasDerivAt_fundamentalSolution hd hr).hasDerivWithinAt
  · rw [interior_Ioi] at hr
    exact (radialDeriv_neg hd ha hr).le

/-- The fundamental solution is Lipschitz on `[m, ∞)`, with constant `1 / (d ω_d a m^{d-1})`. -/
theorem abs_fundamentalSolution_sub_le (hd : 2 ≤ d) (ha : 0 < a) {m r s : ℝ} (hm : 0 < m)
    (hr : m ≤ r) (hs : m ≤ s) :
    |fundamentalSolution d a r - fundamentalSolution d a s| ≤
      |r - s| / (d * unitBallVolume d * a * m ^ (d - 1)) := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
    (f := fundamentalSolution d a) (s := Ici m)
    (f' := fun x => -1 / (d * unitBallVolume d * a * x ^ (d - 1)))
    (C := 1 / (d * unitBallVolume d * a * m ^ (d - 1)))
    (fun x hx => (hasDerivAt_fundamentalSolution hd (hm.trans_le hx)).hasDerivWithinAt)
    (fun x hx => ?_) (convex_Ici m) hs hr
  · rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
    rw [div_eq_mul_one_div, mul_comm]
    exact key
  · have hx' : m ≤ x := hx
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_one,
      abs_of_pos (by have := hm.trans_le hx'; positivity)]
    gcongr

/-! ### Integrability near the origin -/

/-- The radial weight `r^{d-1} Γ(r)` is integrable on `(0, R)`: this is the local integrability of
`Γ(|X|)` in polar coordinates. -/
theorem integrableOn_pow_smul_fundamentalSolution (hd : 2 ≤ d) (R : ℝ) :
    IntegrableOn (fun r : ℝ => r ^ (d - 1) • fundamentalSolution d a r) (Ioo 0 R) := by
  rcases hd.eq_or_lt with rfl | hd₃
  · have hc : Continuous fun r : ℝ => -(r * log r) / (2 * π * a) :=
      continuous_mul_log.neg.div_const _
    refine (hc.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun r _ => ?_) measurableSet_Ioo
    rw [fundamentalSolution_two, smul_eq_mul]
    ring
  · have hd₂ : d ≠ 2 := by omega
    have hc : Continuous fun r : ℝ => r / (d * (d - 2) * unitBallVolume d * a) :=
      continuous_id.div_const _
    refine (hc.integrableOn_Icc (a := 0) (b := R)).mono_set Ioo_subset_Icc_self |>.congr_fun
      (fun r hr => ?_) measurableSet_Ioo
    have hr : 0 < r := hr.1
    rw [fundamentalSolution_of_ne_two hd₂, smul_eq_mul, ← mul_div_assoc, ← rpow_natCast,
      ← rpow_add hr, Nat.cast_sub (by omega : 1 ≤ d)]
    push_cast
    rw [show (d : ℝ) - 1 + (2 - d) = 1 by ring, rpow_one]

/-! ### The radial mass integral -/

/-- `r / √(r² + 1) → 1` as `r → ∞`. -/
theorem tendsto_div_sqrt_sq_add_one :
    Tendsto (fun r : ℝ => r / √(r ^ 2 + 1)) atTop (𝓝 1) := by
  have h₁ : Tendsto (fun r : ℝ => √(1 - (r ^ 2 + 1)⁻¹)) atTop (𝓝 1) := by
    have h : Tendsto (fun r : ℝ => (r ^ 2 + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
        (tendsto_pow_atTop two_ne_zero))
    simpa using ((h.const_sub 1).sqrt)
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  have hpos : 0 < r ^ 2 + 1 := by positivity
  rw [show 1 - (r ^ 2 + 1)⁻¹ = r ^ 2 / (r ^ 2 + 1) by field_simp; ring, sqrt_div' _ hpos.le,
    sqrt_sq hr.le]

/-- An antiderivative of `r^{d-1} / √(r² + 1)^{d+2}`. -/
private lemma hasDerivAt_massPrimitive (hd : 1 ≤ d) (r : ℝ) :
    HasDerivAt (fun r : ℝ => (r / √(r ^ 2 + 1)) ^ d / d)
      (r ^ (d - 1) / √(r ^ 2 + 1) ^ (d + 2)) r := by
  have hpos : 0 < r ^ 2 + 1 := by positivity
  have hv : 0 < √(r ^ 2 + 1) := sqrt_pos.mpr hpos
  have hsq : √(r ^ 2 + 1) ^ 2 = r ^ 2 + 1 := sq_sqrt hpos.le
  have hsqrt : HasDerivAt (fun r : ℝ => √(r ^ 2 + 1)) (r / √(r ^ 2 + 1)) r := by
    convert (((hasDerivAt_pow 2 r).add_const 1).sqrt hpos.ne') using 1
    field_simp
    push_cast
    ring
  have hquot : HasDerivAt (fun r : ℝ => r / √(r ^ 2 + 1)) (1 / √(r ^ 2 + 1) ^ 3) r := by
    convert (hasDerivAt_id' r).div hsqrt hv.ne' using 1
    field_simp
    linear_combination -hsq
  convert (hquot.pow d).div_const (d : ℝ) using 1
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [div_pow, show n + 1 + 2 = n + 3 by ring, pow_add]
  field_simp

/-- The radial integral `∫_0^∞ r^{d-1} (1 + r²)^{-(d+2)/2} dr` is finite. -/
theorem integrableOn_Ioi_pow_div_sqrt_pow (hd : 1 ≤ d) :
    IntegrableOn (fun r : ℝ => r ^ (d - 1) / √(r ^ 2 + 1) ^ (d + 2)) (Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg
    (hasDerivAt_massPrimitive hd 0).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_massPrimitive hd r) (fun r hr => by have : 0 < r := hr; positivity)
    ((tendsto_div_sqrt_sq_add_one.pow d).div_const (d : ℝ))

/-- The radial integral `∫_0^∞ r^{d-1} (1 + r²)^{-(d+2)/2} dr` equals `1 / d`. -/
theorem integral_Ioi_pow_div_sqrt_pow (hd : 1 ≤ d) :
    ∫ r in Ioi (0 : ℝ), r ^ (d - 1) / √(r ^ 2 + 1) ^ (d + 2) = 1 / d := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    (hasDerivAt_massPrimitive hd 0).continuousAt.continuousWithinAt
    (fun r _ => hasDerivAt_massPrimitive hd r) (fun r hr => by have : 0 < r := hr; positivity)
    ((tendsto_div_sqrt_sq_add_one.pow d).div_const (d : ℝ))]
  have : d ≠ 0 := by omega
  simp [this]

end SandpileBall
