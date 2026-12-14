import SandpilePercolationBall.LocalDensity.PassLayerChoices
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numeric bounds for the regularity at scale `D`

Fix `0 < τ < γ`, `0 ≤ βₑ` and `8 (τ + βₑ) < α₁ < α`. Write `x = D`, `P = x^{α₁}` and
`s - 2` for the common width of the layers.

* *Thresholds.* Since `x^τ → ∞`, eventually `T₁ ≤ x^τ` and `1 < x^τ`. Since
  `⌊P⌋ > P - 1` and `P ≥ 5 x^τ`, `4 x^τ ≤ ⌊P⌋`; since `⌈x^γ⌉ ≥ x^γ ≥ 8 K x^τ`,
  `K x^τ ≤ ⌈x^γ⌉ / 8`; since `x^α ≥ 3 P ≥ P + 2`, `⌊P⌋ + 2 ≤ ⌈x^α⌉`.
* *Decay.* Once `P ≥ 2`, `⌊P⌋ ≥ P / 2`, so that
  `K x^τ ⌊P⌋^{-1/8} ≤ K 2^{1/8} x^{τ - α₁/8} ≤ x^{-βₑ}`, because `τ + βₑ < α₁ / 8`.
* *Layers.* Since `log x = o(x^{1/2})` and `s - 2 ≥ x / (4 log x)`, eventually
  `s - 2 ≥ 16 x^{1/2} + 16`; in particular `(s - 2) / 16 ≥ 1` and `⌊(s - 2) / 16⌋ ≥ x^{1/2}`.
* *Tails.* For `c, B > 0`, `(4 x + 1)^m ≤ exp(m (log 5 + log x))` and
  `(log x)² = o(x^c)`, whence `C (4 x + 1)^m exp(-x^c / B) ≤ exp(-(log x)²)` eventually.
  The three failure exponents are at least `x^{1/2} / A`, `x^{τ b} / A` and `x^{α₁} / (2 A)`.

## Main statements

* `eventually_passRegular_numeric`: the numeric conditions of the regularity at scale `D`.
* `eventually_passRegular_tail`: the failure probabilities are at most `exp(-(log D)²)`.
-/

open Filter Asymptotics

namespace SandpileBall

/-! ### Width of the layers -/

/-- For `D` large, the layer width `s - 2` is at least `16 D^{1/2} + 16`. -/
private theorem eventually_layerWidth_sqrt : ∀ᶠ D : ℕ in atTop,
    16 * (D : ℝ) ^ (1 / 2 : ℝ) + 16 ≤ ((layerStep D - 2 : ℕ) : ℝ) := by
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / 128 by norm_num)
  filter_upwards [eventually_layerWidth,
    tendsto_natCast_atTop_atTop.eventually (hlog.and (eventually_gt_atTop 1))]
    with D ⟨_, hw⟩ ⟨hx, hx1⟩
  have hx0 : (0 : ℝ) < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hx1
  have hs1 : 1 ≤ (D : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hx1.le (by norm_num)
  have hss : (D : ℝ) ^ (1 / 2 : ℝ) * (D : ℝ) ^ (1 / 2 : ℝ) = D := by
    rw [← Real.rpow_add hx0]
    norm_num
  rw [Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  refine le_trans ?_ hw
  rw [le_div_iff₀ hL]
  calc (16 * (D : ℝ) ^ (1 / 2 : ℝ) + 16) * Real.log D
      ≤ (32 * (D : ℝ) ^ (1 / 2 : ℝ)) * Real.log D := by gcongr; linarith
    _ ≤ (32 * (D : ℝ) ^ (1 / 2 : ℝ)) * (1 / 128 * (D : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
    _ = 1 / 4 * D := by linear_combination (1 / 4 : ℝ) * hss

/-! ### The numeric conditions -/

/-- Numeric core of the decay: if `P = x^{α₁} > 0`, `P / 2 ≤ F` and
`max(K, 0) 2^{1/8} ≤ x^{α₁/8 - τ - βₑ}`, then `K x^τ F^{-1/8} ≤ x^{-βₑ}`. -/
private theorem mul_rpow_floor_le {x F K τ βₑ α₁ : ℝ} (hx : 0 < x) (hF : x ^ α₁ / 2 ≤ F)
    (hK : max K 0 * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ x ^ (α₁ / 8 - τ - βₑ)) :
    K * x ^ τ * F ^ (-(1 / 8 : ℝ)) ≤ x ^ (-βₑ) := by
  have hP0 : 0 < x ^ α₁ := Real.rpow_pos_of_pos hx _
  have hF0 : 0 < F := by linarith
  have h1 : F ^ (-(1 / 8 : ℝ)) ≤ (x ^ α₁ * (1 / 2)) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h2 : (x ^ α₁ * (1 / 2)) ^ (-(1 / 8 : ℝ)) =
      x ^ (α₁ * -(1 / 8 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [Real.mul_rpow hP0.le (by norm_num), ← Real.rpow_mul hx.le]
  have h3 : x ^ (α₁ / 8 - τ - βₑ) * x ^ τ * x ^ (α₁ * -(1 / 8 : ℝ)) = x ^ (-βₑ) := by
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hτ0 : 0 ≤ x ^ τ := Real.rpow_nonneg hx.le _
  have hF8 : 0 ≤ F ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hF0.le _
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  calc K * x ^ τ * F ^ (-(1 / 8 : ℝ)) ≤ max K 0 * x ^ τ * F ^ (-(1 / 8 : ℝ)) := by
        gcongr
        exact le_max_left _ _
    _ ≤ max K 0 * x ^ τ * (x ^ (α₁ * -(1 / 8 : ℝ)) * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ))) := by
        rw [← h2]
        gcongr
    _ = (max K 0 * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ))) * x ^ τ * x ^ (α₁ * -(1 / 8 : ℝ)) := by ring
    _ ≤ x ^ (α₁ / 8 - τ - βₑ) * x ^ τ * x ^ (α₁ * -(1 / 8 : ℝ)) := by gcongr
    _ = x ^ (-βₑ) := h3

/-- The numeric conditions of the regularity at scale `D`. -/
theorem eventually_passRegular_numeric {γ τ α α₁ βₑ K T₁ : ℝ} (hτ : 0 < τ) (hτγ : τ < γ)
    (hβₑ₀ : 0 ≤ βₑ) (hα₁ : α₁ < α) (hβₑ : 8 * (τ + βₑ) < α₁) :
    ∀ᶠ D : ℕ in atTop,
      T₁ ≤ (D : ℝ) ^ τ ∧ 1 < (D : ℝ) ^ τ ∧ 4 * (D : ℝ) ^ τ ≤ (⌊(D : ℝ) ^ α₁⌋₊ : ℝ) ∧
      K * (D : ℝ) ^ τ ≤ (⌈(D : ℝ) ^ γ⌉₊ : ℝ) / 8 ∧
      K * (D : ℝ) ^ τ * (⌊(D : ℝ) ^ α₁⌋₊ : ℝ) ^ (-(1 / 8 : ℝ)) ≤ (D : ℝ) ^ (-βₑ) ∧
      ⌊(D : ℝ) ^ α₁⌋₊ + 2 ≤ classSpacing α D ∧
      2 ≤ layerStep D ∧ 16 * ((layerStep D - 2) / 16 - 1 + 1) ≤ layerStep D - 2 := by
  have hα₁0 : 0 < α₁ := by linarith
  have h1 : ∀ᶠ x : ℝ in atTop, T₁ ≤ x ^ τ := (tendsto_rpow_atTop hτ).eventually_ge_atTop _
  have h2 : ∀ᶠ x : ℝ in atTop, 5 ≤ x ^ (α₁ - τ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, 8 * K ≤ x ^ (γ - τ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h4 : ∀ᶠ x : ℝ in atTop,
      max K 0 * (1 / 2 : ℝ) ^ (-(1 / 8 : ℝ)) ≤ x ^ (α₁ / 8 - τ - βₑ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h5 : ∀ᶠ x : ℝ in atTop, 3 ≤ x ^ (α - α₁) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h6 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ α₁ := (tendsto_rpow_atTop hα₁0).eventually_ge_atTop _
  filter_upwards [eventually_layerWidth, eventually_layerWidth_sqrt,
    tendsto_natCast_atTop_atTop.eventually
      (h1.and (h2.and (h3.and (h4.and (h5.and (h6.and (eventually_gt_atTop 1)))))))]
    with D ⟨hs, _⟩ hw ⟨h1D, h2D, h3D, h4D, h5D, h6D, hD1⟩
  have hD0 : (0 : ℝ) < D := by linarith
  have hτ1 : 1 < (D : ℝ) ^ τ := Real.one_lt_rpow hD1 hτ
  have hP : (D : ℝ) ^ α₁ < (⌊(D : ℝ) ^ α₁⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hP' : (⌊(D : ℝ) ^ α₁⌋₊ : ℝ) ≤ (D : ℝ) ^ α₁ := Nat.floor_le (by linarith)
  have hsplit : ∀ a : ℝ, (D : ℝ) ^ (a - τ) * (D : ℝ) ^ τ = (D : ℝ) ^ a := fun a => by
    rw [← Real.rpow_add hD0, sub_add_cancel]
  refine ⟨h1D, hτ1, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · have := mul_le_mul_of_nonneg_right h2D (by linarith : (0 : ℝ) ≤ (D : ℝ) ^ τ)
    rw [hsplit] at this
    linarith
  · have := mul_le_mul_of_nonneg_right h3D (by linarith : (0 : ℝ) ≤ (D : ℝ) ^ τ)
    rw [hsplit] at this
    linarith [Nat.le_ceil ((D : ℝ) ^ γ)]
  · exact mul_rpow_floor_le hD0 (by linarith) h4D
  · have := mul_le_mul_of_nonneg_right h5D (by linarith : (0 : ℝ) ≤ (D : ℝ) ^ α₁)
    rw [← Real.rpow_add hD0, sub_add_cancel] at this
    have hc : ((⌊(D : ℝ) ^ α₁⌋₊ + 2 : ℕ) : ℝ) ≤ (classSpacing α D : ℝ) := by
      unfold classSpacing
      push_cast
      linarith [Nat.le_ceil ((D : ℝ) ^ α)]
    exact_mod_cast hc
  · have : (16 : ℝ) ≤ ((layerStep D - 2 : ℕ) : ℝ) := by
      linarith [Real.rpow_nonneg hD0.le (1 / 2 : ℝ)]
    have h16 : 16 ≤ layerStep D - 2 := by exact_mod_cast this
    omega

/-! ### The failure probabilities -/

/-- For `c, B > 0` and any `C`, eventually `C (4 x + 1)^m exp(-x^c / B) ≤ exp(-(log x)²)`. -/
private theorem eventually_mul_exp_le (m : ℕ) {c B C : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ x : ℝ in atTop,
      C * (4 * x + 1) ^ m * Real.exp (-x ^ c / B) ≤ Real.exp (-(Real.log x ^ 2)) := by
  have ho := (isLittleO_log_rpow_rpow_atTop 2 hc).bound
    (show (0 : ℝ) < 1 / (3 * B) by positivity)
  have hL := Real.tendsto_log_atTop.eventually_ge_atTop (max (C + m * Real.log 5) (max m 1))
  filter_upwards [ho, hL, eventually_gt_atTop 1] with x hx hLx hx1
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hL1 : C + m * Real.log 5 ≤ Real.log x := le_trans (le_max_left _ _) hLx
  have hL2 : (m : ℝ) ≤ Real.log x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLx
  have hL3 : 1 ≤ Real.log x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLx
  have hlog0 : 0 ≤ Real.log x := by linarith
  have h5 : 4 * x + 1 ≤ Real.exp (Real.log 5 + Real.log x) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hx0]
    linarith
  have hpow : (4 * x + 1) ^ m ≤ Real.exp (m * (Real.log 5 + Real.log x)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) h5 m
  have hCe : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have hm : (m : ℝ) * Real.log x ≤ Real.log x ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hL2 hlog0
  have hl : Real.log x ≤ Real.log x ^ 2 := by
    rw [sq]
    simpa using mul_le_mul_of_nonneg_left hL3 hlog0
  have hdiv : x ^ c / B = 3 * (1 / (3 * B) * x ^ c) := by
    field_simp
  have hkey : C + m * (Real.log 5 + Real.log x) + -x ^ c / B ≤ -(Real.log x ^ 2) := by
    rw [neg_div, hdiv]
    linarith
  have hP0 : 0 ≤ (4 * x + 1) ^ m := pow_nonneg (by linarith) m
  calc C * (4 * x + 1) ^ m * Real.exp (-x ^ c / B)
      ≤ Real.exp C * Real.exp (m * (Real.log 5 + Real.log x)) * Real.exp (-x ^ c / B) := by
        gcongr
    _ = Real.exp (C + m * (Real.log 5 + Real.log x) + -x ^ c / B) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (-(Real.log x ^ 2)) := Real.exp_le_exp.mpr hkey

/-- The failure probabilities of the regularity at scale `D` are at most `exp(-(log D)²)`. -/
theorem eventually_passRegular_tail {τ α₁ A b : ℝ} (m : ℕ) (hτ : 0 < τ) (hα₁ : 0 < α₁)
    (hA : 0 < A) (hb : 0 < b) :
    ∀ᶠ D : ℕ in atTop,
      (2 * ((2 * D : ℕ) : ℝ) + 1) ^ m *
          (A * (Real.exp (-((((layerStep D - 2) / 16 - 1 : ℕ) : ℝ) + 1) / A) +
            Real.exp (-(((D : ℝ) ^ τ) ^ b) / A) +
            Real.exp (-((⌊(D : ℝ) ^ α₁⌋₊ : ℕ) : ℝ) / A))) ≤
        Real.exp (-(Real.log D ^ 2)) := by
  have g1 := eventually_mul_exp_le m (c := 1 / 2) (B := A) (C := 3 * A) (by norm_num) hA
  have g2 := eventually_mul_exp_le m (c := τ * b) (B := A) (C := 3 * A) (by positivity) hA
  have g3 := eventually_mul_exp_le m (c := α₁) (B := 2 * A) (C := 3 * A) hα₁ (by positivity)
  have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ x ^ α₁ := (tendsto_rpow_atTop hα₁).eventually_ge_atTop 2
  filter_upwards [eventually_layerWidth_sqrt, tendsto_natCast_atTop_atTop.eventually
    (g1.and (g2.and (g3.and (h2.and (eventually_gt_atTop 0)))))]
    with D hw ⟨k1, k2, k3, hP, hD0⟩
  have hn16 : 16 ≤ layerStep D - 2 := by
    have : (16 : ℝ) ≤ ((layerStep D - 2 : ℕ) : ℝ) := by
      linarith [Real.rpow_nonneg hD0.le (1 / 2 : ℝ)]
    exact_mod_cast this
  have hE1 : (D : ℝ) ^ (1 / 2 : ℝ) ≤ (((layerStep D - 2) / 16 - 1 : ℕ) : ℝ) + 1 := by
    have hq : 1 ≤ (layerStep D - 2) / 16 := by omega
    rw [Nat.cast_sub hq, Nat.cast_one, sub_add_cancel]
    have hlt := Nat.lt_div_mul_add (a := layerStep D - 2) (b := 16) (by norm_num)
    have hlt' : ((layerStep D - 2 : ℕ) : ℝ) < (((layerStep D - 2) / 16 : ℕ) : ℝ) * 16 + 16 := by
      exact_mod_cast hlt
    linarith
  have hE3 : (D : ℝ) ^ α₁ / 2 ≤ ((⌊(D : ℝ) ^ α₁⌋₊ : ℕ) : ℝ) := by
    have := Nat.lt_floor_add_one ((D : ℝ) ^ α₁)
    linarith
  have e1 : Real.exp (-((((layerStep D - 2) / 16 - 1 : ℕ) : ℝ) + 1) / A) ≤
      Real.exp (-(D : ℝ) ^ (1 / 2 : ℝ) / A) := by
    gcongr
  have e2 : Real.exp (-(((D : ℝ) ^ τ) ^ b) / A) = Real.exp (-(D : ℝ) ^ (τ * b) / A) := by
    rw [← Real.rpow_mul hD0.le]
  have e3 : Real.exp (-((⌊(D : ℝ) ^ α₁⌋₊ : ℕ) : ℝ) / A) ≤
      Real.exp (-(D : ℝ) ^ α₁ / (2 * A)) := by
    have : -(D : ℝ) ^ α₁ / (2 * A) = -((D : ℝ) ^ α₁ / 2) / A := by ring
    rw [this]
    gcongr
  have hc : (2 * ((2 * D : ℕ) : ℝ) + 1) = 4 * (D : ℝ) + 1 := by
    push_cast
    ring
  rw [hc, e2]
  have hP0 : 0 ≤ (4 * (D : ℝ) + 1) ^ m := by positivity
  calc (4 * (D : ℝ) + 1) ^ m *
        (A * (Real.exp (-((((layerStep D - 2) / 16 - 1 : ℕ) : ℝ) + 1) / A) +
          Real.exp (-(D : ℝ) ^ (τ * b) / A) + Real.exp (-((⌊(D : ℝ) ^ α₁⌋₊ : ℕ) : ℝ) / A)))
      ≤ (4 * (D : ℝ) + 1) ^ m * (A * (Real.exp (-(D : ℝ) ^ (1 / 2 : ℝ) / A) +
          Real.exp (-(D : ℝ) ^ (τ * b) / A) + Real.exp (-(D : ℝ) ^ α₁ / (2 * A)))) := by
        gcongr
    _ ≤ Real.exp (-(Real.log D ^ 2)) := by linarith

end SandpileBall
