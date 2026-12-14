import SandpilePercolationBall.LocalDensity.PassLayerChoices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numeric bounds for the uniqueness of the original in a layer

For `0 < α < 1`, exponents `β₀ < βₑ` and `τ ≥ 0` with `2 τ + β₀ < α`, the following hold for
`D` large.

* The class spacing `⌈D^α⌉` is at most `(s - 2) / 32`, where `s - 2 ≥ D / (4 log D)` is the
  layer width. This uses `D^α log D = o(D)`, which follows from `log x = o(x^{1 - α})`.
* `4 d D^{-βₑ} ≤ D^{-β₀}`, since `D^{βₑ - β₀} → ∞`.
* `D^{-1} ≤ D^{-β₀} / (2 d)`, since `β₀ < 1` and `D^{1 - β₀} → ∞`.
* `K D^{2 τ} ≤ D^α D^{-β₀}`, since `α - β₀ - 2 τ > 0`.
* `K ≤ (D^α)^{1/8} = D^{α/8}` and `L < D`.

## Main statements

* `eventually_noTwoOriginals_numeric`: all of these bounds hold simultaneously for `D` large.
-/

open Filter Asymptotics

namespace SandpileBall

/-- For `0 < α < 1`, eventually `256 x^α log x ≤ x`. -/
private theorem eventually_rpow_mul_log_le {α : ℝ} (hα₁ : α < 1) :
    ∀ᶠ x : ℝ in atTop, 256 * (x ^ α * Real.log x) ≤ x := by
  have h := (isLittleO_log_rpow_atTop (sub_pos.2 hα₁)).bound (show (0 : ℝ) < 1 / 256 by norm_num)
  filter_upwards [h, eventually_gt_atTop 1] with x hx hx1
  have hx0 : (0 : ℝ) < x := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg hx1.le),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hmul : x ^ α * x ^ (1 - α) = x := by
    rw [← Real.rpow_add hx0]
    simp
  have hP : 0 ≤ x ^ α := Real.rpow_nonneg hx0.le _
  calc 256 * (x ^ α * Real.log x) ≤ 256 * (x ^ α * (1 / 256 * x ^ (1 - α))) := by gcongr
    _ = x := by linear_combination hmul

/-- Numeric core of the spacing bound: `⌈P⌉ * 32 ≤ w` when `1 ≤ P`, `256 P log D ≤ D` and
`D / (4 log D) ≤ w`. -/
private theorem ceil_mul_le_of_width {P D ℓ w : ℝ} (hP : 1 ≤ P) (hℓ : 0 < ℓ)
    (hD : 256 * (P * ℓ) ≤ D) (hw : 1 / 4 * D / ℓ ≤ w) : (⌈P⌉₊ : ℝ) * 32 ≤ w := by
  have hc : (⌈P⌉₊ : ℝ) ≤ P + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ P)]
  have h₁ : 64 * P ≤ 1 / 4 * D / ℓ := by
    rw [le_div_iff₀ hℓ]
    linarith
  linarith

/-- **Numeric bounds for the uniqueness of the original.** For `0 < α < 1`, `β₀ < βₑ`,
`0 ≤ τ`, `2 τ + β₀ < α`, `d ≥ 1` and constants `K, L`, for `D` large:
`D ≥ 2`, the step exceeds `3`, `⌈D^α⌉ ≤ (s - 2) / 32`, `4 d D^{-βₑ} ≤ D^{-β₀}`,
`D^{-1} ≤ D^{-β₀} / (2 d)`, `K D^{2 τ} ≤ D^α D^{-β₀}`, `K ≤ (D^α)^{1/8}` and `L < D`. -/
theorem eventually_noTwoOriginals_numeric (d : ℕ) {α β₀ βₑ τ K L : ℝ} (hα : 0 < α)
    (hα₁ : α < 1) (hβₑ : β₀ < βₑ) (hτ : 0 ≤ τ) (hτα : 2 * τ + β₀ < α) (hd : 1 ≤ d) :
    ∀ᶠ D : ℕ in atTop,
      2 ≤ D ∧ 3 < layerStep D ∧ classSpacing α D ≤ (layerStep D - 2) / 32 ∧
        4 * d * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (-β₀) ∧
        (D : ℝ) ^ (-1 : ℝ) ≤ (D : ℝ) ^ (-β₀) / (2 * d) ∧
        K * ((D : ℝ) ^ τ) ^ 2 ≤ (D : ℝ) ^ α * (D : ℝ) ^ (-β₀) ∧
        K ≤ ((D : ℝ) ^ α) ^ (1 / 8 : ℝ) ∧ L < D := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ1 : 0 < 1 - β₀ := by linarith
  have hA := eventually_rpow_mul_log_le hα₁
  have h4 : ∀ᶠ x : ℝ in atTop, 4 * d ≤ x ^ (βₑ - β₀) :=
    (tendsto_rpow_atTop (sub_pos.2 hβₑ)).eventually_ge_atTop _
  have h5 : ∀ᶠ x : ℝ in atTop, 2 * d ≤ x ^ (1 - β₀) :=
    (tendsto_rpow_atTop hβ1).eventually_ge_atTop _
  have h6 : ∀ᶠ x : ℝ in atTop, K ≤ x ^ (α - β₀ - 2 * τ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h7 : ∀ᶠ x : ℝ in atTop, K ≤ x ^ (α * (1 / 8 : ℝ)) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  filter_upwards [eventually_layerWidth, tendsto_natCast_atTop_atTop.eventually hA,
    tendsto_natCast_atTop_atTop.eventually h4, tendsto_natCast_atTop_atTop.eventually h5,
    tendsto_natCast_atTop_atTop.eventually h6, tendsto_natCast_atTop_atTop.eventually h7,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop L),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with D ⟨hs, hw⟩ hAD h4D h5D h6D h7D hLD h1D
  have hD2 : 2 ≤ D := by
    have : 1 < D := by exact_mod_cast h1D
    omega
  have hD0 : (0 : ℝ) < D := by linarith
  have hlog : 0 < Real.log D := Real.log_pos h1D
  have hP : 1 ≤ (D : ℝ) ^ α := Real.one_le_rpow h1D.le hα.le
  refine ⟨hD2, hs, ?_, ?_, ?_, ?_, ?_, hLD⟩
  · unfold classSpacing
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have := ceil_mul_le_of_width hP hlog hAD hw
    exact_mod_cast this
  · calc 4 * (d : ℝ) * (D : ℝ) ^ (-βₑ) ≤ (D : ℝ) ^ (βₑ - β₀) * (D : ℝ) ^ (-βₑ) := by
          gcongr
      _ = (D : ℝ) ^ (-β₀) := by
          rw [← Real.rpow_add hD0]
          congr 1
          ring
  · rw [le_div_iff₀ (by positivity)]
    calc (D : ℝ) ^ (-1 : ℝ) * (2 * d) ≤ (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (1 - β₀) := by
          gcongr
      _ = (D : ℝ) ^ (-β₀) := by
          rw [← Real.rpow_add hD0]
          congr 1
          ring
  · have hsq : ((D : ℝ) ^ τ) ^ 2 = (D : ℝ) ^ (2 * τ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]
      congr 1
      push_cast
      ring
    rw [hsq, ← Real.rpow_add hD0]
    calc K * (D : ℝ) ^ (2 * τ) ≤ (D : ℝ) ^ (α - β₀ - 2 * τ) * (D : ℝ) ^ (2 * τ) := by
          gcongr
      _ = (D : ℝ) ^ (α + -β₀) := by
          rw [← Real.rpow_add hD0]
          congr 1
          ring
  · rw [← Real.rpow_mul hD0.le]
    exact h7D

end SandpileBall
