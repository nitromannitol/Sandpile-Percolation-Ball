import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Scale bookkeeping for the comparable scale

Parameters as `R → ∞`: `L = log R`, `log D ≥ c₁ L^α` (`α = 0.612` in the application),
`N ≤ 2 L`, `r, s ≤ C N` (dimension and number of poles), `I = ⌊D^β⌋` (`β = 0.02`).

* *Room for the witness.* For large `D`, `⌈D^{0.84}⌉ + B + 6 ≤ ⌈4 D^{0.85}⌉ = L₀`, since
  `⌈D^{0.84}⌉ < D^{0.85} + 1` and `B + 7 ≤ 3 D^{0.85}` eventually.
* *The condition of `(simul)`.* With `κ = R^{-2}`, `(κ + s) / κ = 1 + s R²`, so
  `log (1 + s R²) ≤ log (1 + s) + 2 L ≤ s + 2 L ≤ (2 C + 2) L`, and
  `r log₂ ((κ + s) / κ) ≤ K L²` with `K = 4 C (C + 1) / log 2`. On the other hand
  `D^β ≥ exp (β c₁ L^α)`, and `K L² + 1 = o(exp (β c₁ L^α))` since `L² = (L^α)^{2/α}` is
  `o(exp (b t))` in `t = L^α`. Hence `r log₂ ((κ + s) / κ) < ⌊D^β⌋` for large `R`.
* *The size of the signal.* If `D^{-C} exp (-Q) ≤ W ≤ K L^k` with `1 ≤ D`,
  `log D ≤ C₁ L^α`, `α < 1` and `Q = o(L)`, then
  `-C log D - Q ≤ log W ≤ log K + k log L`, and both bounds are `o(L)`
  (`L^α = o(L)` for `α < 1`, `log L = o(L)`). Hence `log W = o(log R)`.

## Main statements

* `eventually_ceil_rpow_add_le_ceil`: `⌈D^{0.84}⌉ + B + 6 ≤ ⌈4 D^{0.85}⌉` for large `D`.
* `eventually_simul_condition`: `r log₂ ((R^{-2} + s) / R^{-2}) < ⌊D^β⌋` for large `R`.
* `isLittleO_log_of_le_of_le`: a function squeezed between two `o(log R)` functions is
  `o(log R)`.
* `isLittleO_log_signal`: `log W = o(log R)`.
-/

open Filter Asymptotics

namespace SandpileBall

/-! ### Room for the witness -/

/-- For large `D`, `⌈D^{0.84}⌉ + B + 6 ≤ ⌈4 D^{0.85}⌉`. -/
theorem eventually_ceil_rpow_add_le_ceil (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ⌈(D : ℝ) ^ (21 / 25 : ℝ)⌉₊ + B + 6 ≤ ⌈4 * (D : ℝ) ^ (17 / 20 : ℝ)⌉₊ := by
  have hlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 17 / 20)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_ge_atTop ((B : ℝ) + 7), eventually_ge_atTop 1] with D hD hD1
  simp only [Function.comp_apply] at hD
  have hD1' : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have h₁ : (D : ℝ) ^ (21 / 25 : ℝ) ≤ (D : ℝ) ^ (17 / 20 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hD1' (by norm_num)
  have h₂ : (⌈(D : ℝ) ^ (21 / 25 : ℝ)⌉₊ : ℝ) < (D : ℝ) ^ (21 / 25 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h₃ : 4 * (D : ℝ) ^ (17 / 20 : ℝ) ≤ ⌈4 * (D : ℝ) ^ (17 / 20 : ℝ)⌉₊ := Nat.le_ceil _
  have h₄ : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have h : ((⌈(D : ℝ) ^ (21 / 25 : ℝ)⌉₊ + B + 6 : ℕ) : ℝ) ≤ ⌈4 * (D : ℝ) ^ (17 / 20 : ℝ)⌉₊ := by
    push_cast
    linarith
  exact_mod_cast h

/-! ### The condition of `(simul)` -/

/-- For `b, α > 0` and every `K`, `K L² + 1 < exp (b L^α)` for large `L`. -/
theorem eventually_mul_sq_add_one_lt_exp {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, K * L ^ 2 + 1 < Real.exp (b * L ^ α) := by
  have htα := tendsto_rpow_atTop hα
  have hsq : (fun L : ℝ => L ^ 2) =o[atTop] fun L => Real.exp (b * L ^ α) := by
    refine ((isLittleO_rpow_exp_pos_mul_atTop (2 / α) hb).comp_tendsto htα).congr' ?_
      EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 0] with L hL
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hL, mul_div_cancel₀ _ hα.ne', Real.rpow_two]
  have hexp : Tendsto (fun L : ℝ => Real.exp (b * L ^ α)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (htα.const_mul_atTop hb)
  have hone : (fun _ : ℝ => (1 : ℝ)) =o[atTop] fun L => Real.exp (b * L ^ α) := by
    rw [isLittleO_one_left_iff]
    exact tendsto_norm_atTop_atTop.comp hexp
  have hsum := (hsq.const_mul_left K).add hone
  filter_upwards [hsum.def (by norm_num : (0 : ℝ) < 1 / 2)] with L hL
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hL
  have := Real.exp_pos (b * L ^ α)
  linarith [le_abs_self (K * L ^ 2 + 1)]

/-- **The condition of `(simul)`.** Let `α, β, c₁ > 0`, `C ≥ 0`, and as `R → ∞` let `D > 0`,
`log D ≥ c₁ (log R)^α`, `N ≤ 2 log R`, `0 ≤ r ≤ C N` and `0 ≤ s ≤ C N`. Then for large `R`,
`r log₂ ((R^{-2} + s) / R^{-2}) < ⌊D^β⌋`. -/
theorem eventually_simul_condition {α β c₁ C : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc₁ : 0 < c₁)
    (hC : 0 ≤ C) {D N r s : ℝ → ℝ} (hD0 : ∀ᶠ R in atTop, 0 < D R)
    (hD : ∀ᶠ R in atTop, c₁ * Real.log R ^ α ≤ Real.log (D R))
    (hN : ∀ᶠ R in atTop, N R ≤ 2 * Real.log R) (hr : ∀ᶠ R in atTop, 0 ≤ r R ∧ r R ≤ C * N R)
    (hs : ∀ᶠ R in atTop, 0 ≤ s R ∧ s R ≤ C * N R) :
    ∀ᶠ R in atTop, r R * Real.logb 2 (((R ^ 2)⁻¹ + s R) / (R ^ 2)⁻¹) < ⌊D R ^ β⌋₊ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K := 4 * C * (C + 1) / Real.log 2 with hK
  have hexp := Real.tendsto_log_atTop.eventually
    (eventually_mul_sq_add_one_lt_exp hα (mul_pos hβ hc₁) K)
  filter_upwards [hD0, hD, hN, hr, hs, hexp, eventually_ge_atTop 1] with R hD0 hD hN hr hs hexp hR
  obtain ⟨hr0, hr⟩ := hr
  obtain ⟨hs0, hs⟩ := hs
  set L := Real.log R with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hR
  have hR0 : 0 < R := by linarith
  have hR2 : 1 ≤ R ^ 2 := one_le_pow₀ hR
  -- the ratio
  have hratio : ((R ^ 2)⁻¹ + s R) / (R ^ 2)⁻¹ = 1 + s R * R ^ 2 := by
    field_simp
  have hpos : 0 < 1 + s R * R ^ 2 := by positivity
  have hsR : 0 ≤ s R * R ^ 2 := by positivity
  have hCN : C * N R ≤ 2 * C * L := by
    have := mul_le_mul_of_nonneg_left hN hC
    linarith
  have hlog : Real.log (1 + s R * R ^ 2) ≤ (2 * C + 2) * L := by
    have h₁ : Real.log (1 + s R * R ^ 2) ≤ Real.log ((1 + s R) * R ^ 2) :=
      Real.log_le_log hpos (by linarith [add_mul 1 (s R) (R ^ 2)])
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h₁
    have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + s R)
    push_cast at h₁
    linarith
  have hlog0 : 0 ≤ Real.log (1 + s R * R ^ 2) := Real.log_nonneg (by linarith)
  have hleft : r R * Real.logb 2 (((R ^ 2)⁻¹ + s R) / (R ^ 2)⁻¹) ≤ K * L ^ 2 := by
    rw [hratio, Real.logb, hK]
    have h₁ : r R * Real.log (1 + s R * R ^ 2) ≤ 2 * C * L * ((2 * C + 2) * L) :=
      mul_le_mul (by linarith) hlog hlog0 (by positivity)
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
    linarith
  have hright : Real.exp (β * c₁ * L ^ α) ≤ D R ^ β := by
    rw [Real.rpow_def_of_pos hD0]
    refine Real.exp_le_exp.2 ?_
    calc β * c₁ * L ^ α = β * (c₁ * L ^ α) := by ring
      _ ≤ β * Real.log (D R) := mul_le_mul_of_nonneg_left hD hβ.le
      _ = Real.log (D R) * β := mul_comm _ _
  have hfloor := Nat.lt_floor_add_one (D R ^ β)
  linarith

/-! ### The size of the signal -/

/-- A function squeezed between two `o(log R)` functions is `o(log R)`. -/
theorem isLittleO_log_of_le_of_le {a b w : ℝ → ℝ} (ha : a =o[atTop] Real.log)
    (hb : b =o[atTop] Real.log) (hlow : ∀ᶠ R in atTop, a R ≤ w R)
    (hup : ∀ᶠ R in atTop, w R ≤ b R) : w =o[atTop] Real.log := by
  have hO : w =O[atTop] fun R => ‖a R‖ + ‖b R‖ := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hlow, hup] with R h₁ h₂
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |a R| + |b R|), abs_le]
    constructor <;> linarith [neg_abs_le (a R), le_abs_self (b R), abs_nonneg (a R),
      abs_nonneg (b R)]
  exact hO.trans_isLittleO (ha.norm_left.add hb.norm_left)

/-- `(log R)^α = o(log R)` for `α < 1`. -/
theorem isLittleO_log_rpow_log {α : ℝ} (hα : α < 1) :
    (fun R => Real.log R ^ α) =o[atTop] Real.log := by
  have h : (fun L : ℝ => L ^ α) =o[atTop] id := by
    refine isLittleO_of_tendsto' ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with L hL h
      exact absurd h hL.ne'
    · refine (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with L hL
      rw [neg_sub, Real.rpow_sub_one hL.ne', id]
  exact h.comp_tendsto Real.tendsto_log_atTop

/-- **The size of the signal.** Let `α < 1`, `K > 0`, and as `R → ∞` let `1 ≤ D`,
`log D ≤ C₁ (log R)^α`, `Q = o(log R)`, and `D^{-C} exp (-Q) ≤ W ≤ K (log R)^k`. Then
`log W = o(log R)`. -/
theorem isLittleO_log_signal {α C C₁ K : ℝ} {k : ℕ} (hα : α < 1) (hK : 0 < K)
    {D Q W : ℝ → ℝ} (hD1 : ∀ᶠ R in atTop, 1 ≤ D R)
    (hD : ∀ᶠ R in atTop, Real.log (D R) ≤ C₁ * Real.log R ^ α) (hQ : Q =o[atTop] Real.log)
    (hlow : ∀ᶠ R in atTop, D R ^ (-C) * Real.exp (-Q R) ≤ W R)
    (hup : ∀ᶠ R in atTop, W R ≤ K * Real.log R ^ k) :
    (fun R => Real.log (W R)) =o[atTop] Real.log := by
  -- `log D = o(log R)`
  have hlogD : (fun R => Real.log (D R)) =o[atTop] Real.log := by
    refine IsBigO.trans_isLittleO (g := fun R => Real.log R ^ α) ?_ (isLittleO_log_rpow_log hα)
    refine IsBigO.of_bound C₁ ?_
    filter_upwards [hD1, hD, eventually_ge_atTop 1] with R h₁ h₂ hR
    have h₃ : 0 ≤ Real.log (D R) := Real.log_nonneg h₁
    have h₄ : 0 ≤ Real.log R ^ α := Real.rpow_nonneg (Real.log_nonneg hR) α
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h₃, abs_of_nonneg h₄]
    exact h₂
  -- `log log R = o(log R)`
  have hloglog : (fun R => Real.log (Real.log R)) =o[atTop] Real.log :=
    Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop
  have hconst : (fun _ : ℝ => Real.log K) =o[atTop] Real.log := by
    rw [isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)
  refine isLittleO_log_of_le_of_le ((hlogD.const_mul_left (-C)).sub hQ)
    (hconst.add (hloglog.const_mul_left k)) ?_ ?_
  · filter_upwards [hD1, hlow] with R h₁ h₂
    have hD0 : 0 < D R := by linarith
    have hpos : 0 < D R ^ (-C) * Real.exp (-Q R) := by positivity
    have := Real.log_le_log hpos h₂
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_rpow hD0,
      Real.log_exp] at this
    linarith
  · filter_upwards [hD1, hlow, hup, eventually_gt_atTop 1] with R h₁ h₂ h₃ hR
    have hD0 : 0 < D R := by linarith
    have hpos : 0 < W R := (by positivity : 0 < D R ^ (-C) * Real.exp (-Q R)).trans_le h₂
    have hL : 0 < Real.log R := Real.log_pos hR
    have := Real.log_le_log hpos h₃
    rw [Real.log_mul hK.ne' (by positivity), Real.log_pow] at this
    linarith

end SandpileBall
