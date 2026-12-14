import SandpilePercolationBall.Continuum.NewtonRadial

/-!
# The fundamental solution at large scales and its truncation

Scalar facts about the radial fundamental solution `Γ` used to pass from lattice Green sums to
the Newtonian potential.

* `inv_pow_mul_fundamentalSolution_inv_mul`: the scaling identity
  `l^{-d} Γ(r / l) = l^{-2} (Γ(r) + 1_{d=2} log l / (2π a))`, so that the Green function at
  scale `l` (`shiftedGreen`) is `l^{d-2}` times the scaled kernel, up to the error of `(dg)`.
* `exists_abs_fundamentalSolution_le_rpow`: `|Γ(ρ)| ≤ A ρ^{3/2 - d}` for `0 < ρ ≤ 1`. In the
  plane this is `log (1/ρ) ≤ 2 ρ^{-1/2}`; for `d ≥ 3` it is `ρ^{2-d} ≤ ρ^{3/2-d}`. The exponent
  `3/2 - d` is also the exponent of the error in `(dg)`, so both are summed by the same lattice
  shell bound, with total `O(ε^{3/2})` up to scaled distance `ε`.
* `truncatedFundamentalSolution d a ε Z = Γ(max(|Z|, ε))`, the kernel truncated at radius `ε`:
  it equals `Γ(|Z|)` for `|Z| ≥ ε` and is Lipschitz with constant `1 / (d ω_d a ε^{d-1})`.
-/

open Real

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Scaling -/

/-- `l^{-d} · l^{-(2-d)} = l^{-2}` for `l > 0`. -/
private lemma inv_pow_mul_inv_rpow {l : ℝ} (hl : 0 < l) :
    l⁻¹ ^ d * l⁻¹ ^ ((2 : ℝ) - d) = l⁻¹ ^ 2 := by
  rw [← rpow_natCast, ← rpow_add (inv_pos.2 hl), add_sub_cancel, ← rpow_natCast]
  norm_num

/-- **Scaling of the fundamental solution.** For `l, r > 0`,
`l^{-d} Γ(r / l) = l^{-2} (Γ(r) + 1_{d=2} log l / (2π a))`. -/
theorem inv_pow_mul_fundamentalSolution_inv_mul {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    l⁻¹ ^ d * fundamentalSolution d a (l⁻¹ * r) =
      l⁻¹ ^ 2 * (fundamentalSolution d a r + if d = 2 then log l / (2 * π * a) else 0) := by
  rcases eq_or_ne d 2 with rfl | hd
  · rw [fundamentalSolution_two, fundamentalSolution_two, log_mul (inv_ne_zero hl.ne') hr.ne',
      log_inv]
    simp only [↓reduceIte]
    ring
  · rw [fundamentalSolution_of_ne_two hd, fundamentalSolution_of_ne_two hd,
      mul_rpow (inv_nonneg.2 hl.le) hr.le]
    simp only [hd, ↓reduceIte, add_zero]
    rw [← inv_pow_mul_inv_rpow (d := d) hl]
    ring

/-! ### Size near the origin -/

/-- For `d ≥ 2` and `a > 0`, `Γ(ρ) ≥ 0` for `0 < ρ ≤ 1`. -/
theorem fundamentalSolution_nonneg (hd : 2 ≤ d) (ha : 0 < a) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) : 0 ≤ fundamentalSolution d a ρ := by
  rcases eq_or_ne d 2 with rfl | hd₂
  · rw [fundamentalSolution_two]
    exact div_nonneg (neg_nonneg.2 (log_nonpos hρ.le hρ₁)) (by positivity)
  · rw [fundamentalSolution_of_ne_two hd₂]
    have hω := unitBallVolume_pos d
    have hd' : (2 : ℝ) < d := by
      have : 2 < d := lt_of_le_of_ne hd (Ne.symm hd₂)
      exact_mod_cast this
    have : (0 : ℝ) < d - 2 := by linarith
    positivity

/-- `log (1/ρ) ≤ 2 ρ^{-1/2}` for `ρ > 0`. -/
private lemma neg_log_le_two_mul_rpow {ρ : ℝ} (hρ : 0 < ρ) :
    -log ρ ≤ 2 * ρ ^ (-(1 / 2 : ℝ)) := by
  have h := log_le_rpow_div (inv_nonneg.2 hρ.le) (by norm_num : (0 : ℝ) < 1 / 2)
  rw [log_inv, inv_rpow hρ.le, ← rpow_neg hρ.le] at h
  linarith

/-- **Size of `Γ` near the origin.** For `d ≥ 2` and `a > 0` there is `A ≥ 0` with
`|Γ(ρ)| ≤ A ρ^{3/2 - d}` for all `0 < ρ ≤ 1`. -/
theorem exists_abs_fundamentalSolution_le_rpow (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      |fundamentalSolution d a ρ| ≤ A * ρ ^ ((3 / 2 : ℝ) - d) := by
  rcases eq_or_ne d 2 with rfl | hd₂
  · refine ⟨1 / (π * a), by positivity, fun ρ hρ hρ₁ => ?_⟩
    rw [abs_of_nonneg (fundamentalSolution_nonneg le_rfl ha hρ hρ₁), fundamentalSolution_two,
      show (3 / 2 : ℝ) - ((2 : ℕ) : ℝ) = -(1 / 2) by norm_num]
    have h := neg_log_le_two_mul_rpow hρ
    have hπa : 0 < π * a := by positivity
    rw [neg_div, ← neg_div, div_le_iff₀ (by positivity)]
    calc -log ρ ≤ 2 * ρ ^ (-(1 / 2 : ℝ)) := h
      _ = 1 / (π * a) * ρ ^ (-(1 / 2 : ℝ)) * (2 * π * a) := by field_simp
  · have hω := unitBallVolume_pos d
    have hd' : (2 : ℝ) < d := by
      have : 2 < d := lt_of_le_of_ne hd (Ne.symm hd₂)
      exact_mod_cast this
    have hc : 0 < (d : ℝ) * (d - 2) * unitBallVolume d * a := by
      have : (0 : ℝ) < d - 2 := by linarith
      positivity
    refine ⟨1 / ((d : ℝ) * (d - 2) * unitBallVolume d * a), by positivity,
      fun ρ hρ hρ₁ => ?_⟩
    rw [abs_of_nonneg (fundamentalSolution_nonneg hd ha hρ hρ₁),
      fundamentalSolution_of_ne_two hd₂, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hρ hρ₁ (by linarith)) (by positivity)

/-! ### The truncated kernel -/

/-- The fundamental solution truncated at radius `ε`: `Γ_ε(Z) = Γ(max(|Z|, ε))`. -/
noncomputable def truncatedFundamentalSolution (d : ℕ) (a ε : ℝ) (Z : Space d) : ℝ :=
  fundamentalSolution d a (max ‖Z‖ ε)

/-- The truncated kernel equals `Γ(|Z|)` for `|Z| ≥ ε`. -/
theorem truncatedFundamentalSolution_of_le {ε : ℝ} {Z : Space d} (h : ε ≤ ‖Z‖) :
    truncatedFundamentalSolution d a ε Z = fundamentalSolution d a ‖Z‖ := by
  rw [truncatedFundamentalSolution, max_eq_left h]

/-- The truncated kernel equals `Γ(ε)` for `|Z| ≤ ε`. -/
theorem truncatedFundamentalSolution_of_le' {ε : ℝ} {Z : Space d} (h : ‖Z‖ ≤ ε) :
    truncatedFundamentalSolution d a ε Z = fundamentalSolution d a ε := by
  rw [truncatedFundamentalSolution, max_eq_right h]

/-- The truncated kernel is Lipschitz, with constant `1 / (d ω_d a ε^{d-1})`. -/
theorem abs_truncatedFundamentalSolution_sub_le (hd : 2 ≤ d) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (Z Z' : Space d) :
    |truncatedFundamentalSolution d a ε Z - truncatedFundamentalSolution d a ε Z'| ≤
      ‖Z - Z'‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine (abs_fundamentalSolution_sub_le hd ha hε (le_max_right ‖Z‖ ε)
    (le_max_right ‖Z'‖ ε)).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_norm_sub_norm_le Z Z')

/-- The truncated kernel is continuous. -/
theorem continuous_truncatedFundamentalSolution {ε : ℝ} (hε : 0 < ε) :
    Continuous (truncatedFundamentalSolution d a ε) :=
  continuous_iff_continuousAt.2 fun Z =>
    (continuousAt_fundamentalSolution (hε.trans_le (le_max_right ‖Z‖ ε)).ne').comp
      (f := fun Z : Space d => max ‖Z‖ ε) (by fun_prop : Continuous fun Z : Space d =>
        max ‖Z‖ ε).continuousAt

end SandpileBall
