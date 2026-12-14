import SandpilePercolationBall.LocalDensity.PassLayer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numeric bounds for the layers of `(pass)`

At scale `D`, the radii from `D` to `2 D` are cut into `K = ⌈log D⌉` layers of step
`s = ⌊D / K⌋`, and the layers have common width `s - 2`.

* *Widths.* For `D ≥ 3`, `1 ≤ log D`, so `K < log D + 1 ≤ 2 log D` and
  `s > D / K - 1 ≥ D / (2 log D) - 1`. Since `log D = o(D)`, eventually `12 log D ≤ D`, i.e.
  `D / (4 log D) ≥ 3`, whence `s - 2 > D / (2 log D) - 3 ≥ D / (4 log D)` and `s ≥ 5`.
* *Switching ratio.* With `q = ⌈D^α⌉ ≤ 2 D^α` and `m = d q^d` classes, `m² ≤ d² 4^d D^{2 d α}`.
  When `2 d α < 2/5`, eventually `ρ d² 4^d ≤ D^{2/5 - 2 d α}`, so that
  `ρ m² ≤ D^{2/5}` and `ρ m² / ⌈D^{9/10}⌉ ≤ D^{2/5 - 9/10} = D^{-1/2}`.

## Main statements

* `eventually_layerWidth`: the step exceeds `3` and the layer width is at least `D / (4 log D)`.
* `eventually_switchingRatio_le`: the numeric core of the switching bound in one layer.
-/

open Filter Asymptotics

namespace SandpileBall

/-! ### Widths of the layers -/

/-- Numeric core of the widths: if `1 ≤ L ≤ K ≤ 2 L`, `12 L ≤ D` and `D / K - 1 < s`, then
`D / (4 L) ≤ s - 2` and `5 ≤ s`. -/
private theorem layerWidth_core {D L K s : ℝ} (hL : 1 ≤ L) (hLK : L ≤ K) (hK : K ≤ 2 * L)
    (hD : 12 * L ≤ D) (hs : D / K - 1 < s) : D / (4 * L) ≤ s - 2 ∧ 5 ≤ s := by
  have hL0 : 0 < L := by linarith
  have hK0 : 0 < K := by linarith
  have hx : 3 ≤ D / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h₁ : D / (2 * L) ≤ D / K := by
    apply div_le_div_of_nonneg_left (by linarith) hK0 hK
  have h₂ : D / (2 * L) = 2 * (D / (4 * L)) := by
    field_simp
    ring
  constructor <;> linarith

/-- **Widths of the layers.** For `D` large the step `s = ⌊D / ⌈log D⌉⌋` exceeds `3` and the
common width `s - 2` of the layers is at least `D / (4 log D)`. -/
theorem eventually_layerWidth : ∀ᶠ D : ℕ in atTop,
    3 < layerStep D ∧ 1 / 4 * (D : ℝ) / Real.log D ≤ ((layerStep D - 2 : ℕ) : ℝ) := by
  have hlog := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 12 by norm_num)
  have h₁ : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.log x := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h₂ : ∀ᶠ x : ℝ in atTop, 12 * Real.log x ≤ x := by
    filter_upwards [hlog, eventually_gt_atTop 0, h₁] with x hx hx0 hx1
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ Real.log x)] at hx
    simp only [id, Real.norm_of_nonneg hx0.le] at hx
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h₁.and h₂)] with D ⟨hL, hD⟩
  have hL0 : 0 < Real.log D := by linarith
  have hKpos : 0 < numLayers D := by
    unfold numLayers
    exact Nat.ceil_pos.mpr hL0
  have hLK : Real.log D ≤ (numLayers D : ℝ) := Nat.le_ceil _
  have hK : (numLayers D : ℝ) ≤ 2 * Real.log D := by
    have := Nat.ceil_lt_add_one hL0.le
    unfold numLayers
    linarith
  have hs : (D : ℝ) / (numLayers D : ℝ) - 1 < (layerStep D : ℝ) := by
    have h : D < layerStep D * numLayers D + numLayers D := by
      unfold layerStep
      exact Nat.lt_div_mul_add hKpos
    have h' : (D : ℝ) < layerStep D * numLayers D + numLayers D := by exact_mod_cast h
    have hKr : (0 : ℝ) < numLayers D := by exact_mod_cast hKpos
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hKr]
    linarith
  obtain ⟨h₃, h₄⟩ := layerWidth_core hL hLK hK hD hs
  have h₅ : 5 ≤ layerStep D := by exact_mod_cast h₄
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub (by omega)]
  have : 1 / 4 * (D : ℝ) / Real.log D = D / (4 * Real.log D) := by
    field_simp
  rw [this]
  push_cast
  exact h₃

/-! ### The switching ratio -/

/-- Numeric core of the ratio: if `0 < Y ≤ c` and `A ≤ T` with `T / Y = Z`, then `A / c ≤ Z`. -/
private theorem div_le_of_le_of_div_eq {A T Y c Z : ℝ} (hY : 0 < Y) (hc : Y ≤ c) (hA : A ≤ T)
    (hZ : T / Y = Z) (hA0 : 0 ≤ A) : A / c ≤ Z := by
  rw [← hZ]
  calc A / c ≤ A / Y := div_le_div_of_nonneg_left hA0 hY hc
    _ ≤ T / Y := by gcongr

/-- Numeric core of the class count: if `1 ≤ P`, `q ≤ P + 1`, `0 ≤ ρ`, and
`ρ d² 4^d ≤ B`, then `ρ (d q^d)² ≤ B P^{2d}`. -/
private theorem rho_mul_sq_le {d : ℕ} {P q ρ B : ℝ} (hP : 1 ≤ P) (hq : q ≤ P + 1) (hq0 : 0 ≤ q)
    (hρ : 0 ≤ ρ) (hB : ρ * (d ^ 2 * 4 ^ d) ≤ B) : ρ * (d * q ^ d) ^ 2 ≤ B * (P ^ d) ^ 2 := by
  have h₁ : q ≤ 2 * P := by linarith
  have h₂ : q ^ d ≤ (2 * P) ^ d := pow_le_pow_left₀ hq0 h₁ d
  have h₃ : (d * q ^ d) ^ 2 ≤ (d * (2 * P) ^ d) ^ 2 := by gcongr
  have h₄ : (d * (2 * P) ^ d) ^ 2 = (d ^ 2 * 4 ^ d) * (P ^ d) ^ 2 := by
    have h4 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
    rw [h4]
    ring
  calc ρ * (d * q ^ d) ^ 2 ≤ ρ * ((d ^ 2 * 4 ^ d) * (P ^ d) ^ 2) := by
        rw [← h₄]; exact mul_le_mul_of_nonneg_left h₃ hρ
    _ = (ρ * (d ^ 2 * 4 ^ d)) * (P ^ d) ^ 2 := by ring
    _ ≤ B * (P ^ d) ^ 2 := by gcongr

/-- **Numeric core of the switching bound in one layer.** With `q = ⌈D^α⌉` and `m = d q^d`
classes, `ρ m² / ⌈D^{9/10}⌉ ≤ D^{-1/2}` for `D` large when `2 d α < 2/5`. -/
theorem eventually_switchingRatio_le (d : ℕ) {α ρ : ℝ} (hα : 0 ≤ α) (hα₁ : 2 * d * α < 2 / 5)
    (hρ : 0 ≤ ρ) :
    ∀ᶠ D : ℕ in atTop,
      ρ * ((d * ⌈(D : ℝ) ^ α⌉₊ ^ d : ℕ) : ℝ) ^ 2 / ⌈(D : ℝ) ^ (9 / 10 : ℝ)⌉₊ ≤
        (D : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hκ : 0 < 2 / 5 - 2 * d * α := by linarith
  have hB : ∀ᶠ D : ℝ in atTop, ρ * (d ^ 2 * 4 ^ d) ≤ D ^ (2 / 5 - 2 * d * α) :=
    (tendsto_rpow_atTop hκ).eventually_ge_atTop _
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop (1 : ℝ)).and hB)]
    with D ⟨hD, hBD⟩
  have hD0 : (0 : ℝ) < D := by linarith
  have hP : 1 ≤ (D : ℝ) ^ α := Real.one_le_rpow hD hα
  have hq : (⌈(D : ℝ) ^ α⌉₊ : ℝ) ≤ (D : ℝ) ^ α + 1 := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (D : ℝ) ^ α)]
  have hcore := rho_mul_sq_le (d := d) hP hq (Nat.cast_nonneg _) hρ hBD
  have hPd : (((D : ℝ) ^ α) ^ d) ^ 2 = (D : ℝ) ^ (2 * d * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le,
      ← Real.rpow_mul hD0.le]
    congr 1
    push_cast
    ring
  have hT : (D : ℝ) ^ (2 / 5 - 2 * d * α) * (D : ℝ) ^ (2 * d * α) = (D : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hD0]
    congr 1
    ring
  have hY : 0 < (D : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hZ : (D : ℝ) ^ (2 / 5 : ℝ) / (D : ℝ) ^ (9 / 10 : ℝ) = (D : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_sub hD0]
    congr 1
    norm_num
  push_cast
  refine div_le_of_le_of_div_eq hY (Nat.le_ceil _) ?_ hZ (by positivity)
  rw [hPd, hT] at hcore
  exact hcore

end SandpileBall
