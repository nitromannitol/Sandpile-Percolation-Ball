import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The number and the spacing of the slots in a block

In dimension `d`, at scale `D` and for a frequency scale `M ≥ 1`, the blocks consist of
`k = 1 + ⌈log M / (0.22 d log D)⌉` slots spaced `l = ⌈C_* k ^ 10 M ^ (1 / (d (k - 1)))⌉`
apart. In the band
`100 d log D - log P_D ≤ log M ≤ (log D) ^ 1.9 + log P_D`, `P_D = (log D) ^ C`,
these satisfy, for `D` large, `k ≥ 2`, `k log k ≤ ε log D` for any fixed `ε > 0`, and
`D ^ 0.2 < l < D ^ 0.24`.

The proof rests on two elementary bounds and on asymptotic facts in `L = log D`.
* Since `k - 1 ≥ log M / (0.22 d L)` and `k - 1 < log M / (0.22 d L) + 1`, the exponent
  `log M / (d (k - 1))` of `M ^ (1 / (d (k - 1)))` lies in `[0.21 L, 0.22 L]` once
  `log M ≥ 99 d L` (`slot_exponent_bounds`).
* `k ≤ 2 + log M / (0.22 L) ≤ (7 + 5 C) L ^ 0.9` (`slotCount_le`), and
  `x log x = o(L)` for `x = (7 + 5 C) L ^ 0.9`, by `log L = o(L ^ 0.1)`.

## Main definitions

* `SandpileBall.slotCount d D M`: the number `k` of slots in a block.
* `SandpileBall.slotSpacing d C_* D M`: the spacing `l` of the slots.

## Main statements

* `SandpileBall.slot_exponent_bounds`, `SandpileBall.slotCount_le`: the elementary bounds.
* `SandpileBall.slotCount_slotSpacing_bounds`: `k ≥ 2`, `k log k ≤ ε log D`,
  `D ^ 0.21 ≤ M ^ (1 / (d (k - 1))) ≤ D ^ 0.22` and `D ^ 0.2 < l < D ^ 0.24` for `D ≥ D₀`,
  uniformly over the band.
-/

open Real Filter Asymptotics

namespace SandpileBall

/-- The number `k = 1 + ⌈log M / (0.22 d log D)⌉` of slots in a block. -/
noncomputable def slotCount (d : ℕ) (D M : ℝ) : ℕ :=
  1 + ⌈log M / (0.22 * d * log D)⌉₊

/-- The spacing `l = ⌈C_* k ^ 10 M ^ (1 / (d (k - 1)))⌉` of the slots in a block, where
`k = slotCount d D M`. -/
noncomputable def slotSpacing (d : ℕ) (Cstar D M : ℝ) : ℕ :=
  ⌈Cstar * (slotCount d D M : ℝ) ^ 10 *
    M ^ (1 / ((d : ℝ) * ((slotCount d D M - 1 : ℕ) : ℝ)))⌉₊

lemma slotCount_sub_one (d : ℕ) (D M : ℝ) :
    slotCount d D M - 1 = ⌈log M / (0.22 * d * log D)⌉₊ :=
  Nat.add_sub_cancel_left _ _

/-- **The exponent.** If `d, L > 0`, `y ≥ 99 d L` and `m = ⌈y / (0.22 d L)⌉`, then
`0.21 L ≤ y / (d m) ≤ 0.22 L`. -/
lemma slot_exponent_bounds {d L y : ℝ} (hd : 0 < d) (hL : 0 < L) (hy : 99 * (d * L) ≤ y) :
    0.21 * L ≤ y / (d * ⌈y / (0.22 * d * L)⌉₊) ∧
      y / (d * ⌈y / (0.22 * d * L)⌉₊) ≤ 0.22 * L := by
  set u := 0.22 * d * L with hu
  have hu₀ : 0 < u := by positivity
  have hdL : 0 < d * L := mul_pos hd hL
  have hy₀ : 0 < y := by linarith
  set m : ℝ := (⌈y / u⌉₊ : ℝ) with hm
  have hm₁ : y / u ≤ m := Nat.le_ceil _
  have hm₂ : m < y / u + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀ : 0 < m := lt_of_lt_of_le (by positivity) hm₁
  have h₁ : y ≤ u * m := by
    rw [div_le_iff₀ hu₀] at hm₁
    linarith
  have h₂ : u * m < y + u := by
    have := mul_lt_mul_of_pos_left hm₂ hu₀
    rwa [mul_add, mul_div_cancel₀ _ hu₀.ne', mul_one] at this
  have hdm : 0 < d * m := mul_pos hd hm₀
  constructor
  · rw [le_div_iff₀ hdm]
    have h₃ : 0.21 * L * (d * m) = 21 / 22 * (u * m) := by
      rw [hu]
      ring
    have h₄ : u = 0.22 * (d * L) := by
      rw [hu]
      ring
    rw [h₃]
    linarith
  · rw [div_le_iff₀ hdm]
    have h₃ : 0.22 * L * (d * m) = u * m := by
      rw [hu]
      ring
    linarith

/-- **The number of slots.** If `d ≥ 1`, `C ≥ 0`, `log D ≥ 1` and
`0 ≤ log M ≤ (log D) ^ 1.9 + C log log D`, then `k ≤ (7 + 5 C) (log D) ^ 0.9`. -/
lemma slotCount_le {d : ℕ} (hd : 1 ≤ d) {D M C : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ log D)
    (hM₀ : 0 ≤ log M) (hM : log M ≤ log D ^ (1.9 : ℝ) + C * log (log D)) :
    (slotCount d D M : ℝ) ≤ (7 + 5 * C) * log D ^ (0.9 : ℝ) := by
  set L := log D with hLdef
  set y := log M with hy
  set P := L ^ (0.9 : ℝ) with hP
  have hL₀ : 0 < L := by linarith
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hP₁ : 1 ≤ P := one_le_rpow hL (by norm_num)
  have hL19 : L ^ (1.9 : ℝ) = P * L := by
    rw [hP, ← rpow_add_one hL₀.ne']
    norm_num
  have hlogL : log L ≤ L := (log_le_sub_one_of_pos hL₀).trans (by linarith)
  have hlogL₀ : 0 ≤ log L := log_nonneg hL
  have hu₀ : 0 < 0.22 * (d : ℝ) * L := by positivity
  have hx₀ : 0 ≤ y / (0.22 * d * L) := div_nonneg hM₀ hu₀.le
  have hceil : (⌈y / (0.22 * d * L)⌉₊ : ℝ) < y / (0.22 * d * L) + 1 := Nat.ceil_lt_add_one hx₀
  have hx : y / (0.22 * d * L) ≤ 5 * (P + C) := by
    rw [div_le_iff₀ hu₀]
    have h₁ : C * log L ≤ C * L := mul_le_mul_of_nonneg_left hlogL hC
    have hPL : 0 ≤ P * L := by positivity
    have hCL : 0 ≤ C * L := by positivity
    have h₂ : P * L + C * L ≤ d * (P * L + C * L) :=
      le_mul_of_one_le_left (by positivity) hd₁
    rw [hL19] at hM
    linarith
  have hk : (slotCount d D M : ℝ) = 1 + (⌈y / (0.22 * d * L)⌉₊ : ℝ) := by
    simp [slotCount, hLdef, hy]
  rw [hk]
  have h₃ : 2 + 5 * C ≤ (2 + 5 * C) * P := le_mul_of_one_le_right (by positivity) hP₁
  linarith

/-- The asymptotic facts in `L = log D` used for the slot parameters. -/
lemma eventually_slot_conditions {C Cstar ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L in atTop, 1 ≤ L ∧ C * log L ≤ L ∧ log (2 * Cstar) < 0.01 * L ∧
      (7 + 5 * C) * L ^ (0.9 : ℝ) * log ((7 + 5 * C) * L ^ (0.9 : ℝ)) ≤
        min ε 0.001 * L := by
  set A := 7 + 5 * C with hA
  set ε' := min ε 0.001 with hε'
  have hA₁ : 1 < A := by linarith
  have hA₀ : 0 < A := by linarith
  have hε'₀ : 0 < ε' := lt_min hε (by norm_num)
  have hlogA : 0 < log A := log_pos hA₁
  have h₁ : ∀ᶠ L : ℝ in atTop, ‖log L‖ ≤ ε' / (2 * A) * ‖L ^ (0.1 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).bound (by positivity)
  have h₂ : ∀ᶠ L : ℝ in atTop, 2 * A * log A / ε' ≤ L ^ (0.1 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1)).eventually_ge_atTop _
  have h₃ : ∀ᶠ L : ℝ in atTop, ‖log L‖ ≤ 1 / (C + 1) * ‖L‖ :=
    isLittleO_log_id_atTop.bound (by positivity)
  filter_upwards [h₁, h₂, h₃, eventually_ge_atTop 1,
    eventually_gt_atTop (100 * log (2 * Cstar))] with L h₁ h₂ h₃ hL hL'
  have hL₀ : 0 < L := by linarith
  have hlogL : 0 ≤ log L := log_nonneg hL
  have hQ : 0 ≤ L ^ (0.1 : ℝ) := rpow_nonneg hL₀.le _
  have hP : 0 ≤ L ^ (0.9 : ℝ) := rpow_nonneg hL₀.le _
  rw [Real.norm_of_nonneg hlogL, Real.norm_of_nonneg hQ] at h₁
  rw [Real.norm_of_nonneg hlogL, Real.norm_of_nonneg hL₀.le] at h₃
  have hQP : L ^ (0.1 : ℝ) * L ^ (0.9 : ℝ) = L := by
    rw [← rpow_add hL₀]
    norm_num
  refine ⟨hL, ?_, by linarith, ?_⟩
  · calc C * log L ≤ C * (1 / (C + 1) * L) := mul_le_mul_of_nonneg_left h₃ hC
      _ = C / (C + 1) * L := by ring
      _ ≤ 1 * L := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).2 (by linarith)) hL₀.le
      _ = L := one_mul L
  · rw [log_mul hA₀.ne' (rpow_pos_of_pos hL₀ _).ne', log_rpow hL₀]
    have h₄ : A * log A * L ^ (0.9 : ℝ) ≤ ε' / 2 * L := by
      have : A * log A ≤ ε' / 2 * L ^ (0.1 : ℝ) := by
        rw [div_le_iff₀ hε'₀] at h₂
        linarith
      calc A * log A * L ^ (0.9 : ℝ) ≤ ε' / 2 * L ^ (0.1 : ℝ) * L ^ (0.9 : ℝ) :=
            mul_le_mul_of_nonneg_right this hP
        _ = ε' / 2 * L := by rw [mul_assoc, hQP]
    have h₅ : A * L ^ (0.9 : ℝ) * log L ≤ ε' / 2 * L := by
      calc A * L ^ (0.9 : ℝ) * log L ≤ A * L ^ (0.9 : ℝ) * (ε' / (2 * A) * L ^ (0.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = ε' / 2 * (L ^ (0.1 : ℝ) * L ^ (0.9 : ℝ)) := by
            field_simp
        _ = ε' / 2 * L := by rw [hQP]
    have h₆ : 0 ≤ A * L ^ (0.9 : ℝ) * log L := by positivity
    calc A * L ^ (0.9 : ℝ) * (log A + 0.9 * log L) =
          A * log A * L ^ (0.9 : ℝ) + 0.9 * (A * L ^ (0.9 : ℝ) * log L) := by ring
      _ ≤ ε' * L := by linarith

/-- **The slot parameters.** Let `d ≥ 1`, `C ≥ 0`, `C_* ≥ 1` and `ε > 0`. There is `D₀` such that
for `D ≥ D₀` and every `M ≥ 1` in the band
`100 d log D - C log log D ≤ log M ≤ (log D) ^ 1.9 + C log log D`, the number of slots
`k = slotCount d D M` and the spacing `l = slotSpacing d C_* D M` satisfy `k ≥ 2`,
`k log k ≤ ε log D`, `D ^ 0.21 ≤ M ^ (1 / (d (k - 1))) ≤ D ^ 0.22` and `D ^ 0.2 < l < D ^ 0.24`.
Here `C log log D = log P_D` for `P_D = (log D) ^ C`. -/
theorem slotCount_slotSpacing_bounds {d : ℕ} (hd : 1 ≤ d) {C Cstar ε : ℝ} (hC : 0 ≤ C)
    (hCstar : 1 ≤ Cstar) (hε : 0 < ε) :
    ∃ D₀ : ℝ, ∀ D ≥ D₀, ∀ M : ℝ, 1 ≤ M →
      100 * d * log D - C * log (log D) ≤ log M →
      log M ≤ log D ^ (1.9 : ℝ) + C * log (log D) →
      2 ≤ slotCount d D M ∧
      (slotCount d D M : ℝ) * log (slotCount d D M) ≤ ε * log D ∧
      D ^ (0.21 : ℝ) ≤ M ^ (1 / ((d : ℝ) * ((slotCount d D M - 1 : ℕ) : ℝ))) ∧
      M ^ (1 / ((d : ℝ) * ((slotCount d D M - 1 : ℕ) : ℝ))) ≤ D ^ (0.22 : ℝ) ∧
      D ^ (0.2 : ℝ) < slotSpacing d Cstar D M ∧ (slotSpacing d Cstar D M : ℝ) < D ^ (0.24 : ℝ) := by
  have hev := (tendsto_log_atTop.eventually (eventually_slot_conditions (Cstar := Cstar) hC hε)).and
    (eventually_gt_atTop (1 : ℝ))
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 hev
  refine ⟨D₀, fun D hD M hM hlo hhi => ?_⟩
  obtain ⟨⟨hL, hCL, hlog2, hkey⟩, hD⟩ := hD₀ D hD
  set L := log D with hLdef
  set y := log M with hy
  set A := 7 + 5 * C with hA
  set ε' := min ε 0.001 with hε'
  have hL₀ : 0 < L := by linarith
  have hD₀' : 0 < D := by linarith
  have hM₀ : 0 < M := by linarith
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  -- the band gives `y ≥ 99 d L`
  have hy99 : 99 * (d * L) ≤ y := by
    have : L ≤ d * L := le_mul_of_one_le_left hL₀.le hd₁
    linarith
  have hdL : 0 < d * L := mul_pos hd₀ hL₀
  have hy₀ : 0 < y := by linarith
  set m : ℕ := ⌈y / (0.22 * d * L)⌉₊ with hm
  have hk : slotCount d D M = 1 + m := rfl
  have hkm : slotCount d D M - 1 = m := slotCount_sub_one d D M
  have hm₁ : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2
    (div_pos hy₀ (by positivity))))
  -- the number of slots
  have hk₂ : 2 ≤ slotCount d D M := by omega
  set k : ℝ := (slotCount d D M : ℝ) with hkdef
  have hk₁ : 1 ≤ k := by
    rw [hkdef]
    exact_mod_cast (by omega : 1 ≤ slotCount d D M)
  have hkA : k ≤ A * L ^ (0.9 : ℝ) := slotCount_le hd hC hL hy₀.le hhi
  have hlogk : 0 ≤ log k := log_nonneg hk₁
  have hklogk : k * log k ≤ ε' * L := by
    have h₁ : log k ≤ log (A * L ^ (0.9 : ℝ)) := log_le_log (by linarith) hkA
    calc k * log k ≤ A * L ^ (0.9 : ℝ) * log (A * L ^ (0.9 : ℝ)) :=
          mul_le_mul hkA h₁ hlogk (by linarith)
      _ ≤ ε' * L := hkey
  have hε'ε : ε' ≤ ε := min_le_left _ _
  have hε'₁ : ε' ≤ 0.001 := min_le_right _ _
  -- the exponent
  have hexp := slot_exponent_bounds hd₀ hL₀ hy99
  rw [← hm] at hexp
  have hpow : M ^ (1 / ((d : ℝ) * ((slotCount d D M - 1 : ℕ) : ℝ))) =
      exp (y / (d * (m : ℝ))) := by
    rw [hkm, rpow_def_of_pos hM₀, ← hy]
    congr 1
    ring
  have hDpow (a : ℝ) : D ^ a = exp (a * L) := by
    rw [rpow_def_of_pos hD₀', ← hLdef, mul_comm]
  have hlo' : exp (0.21 * L) ≤ exp (y / (d * (m : ℝ))) := exp_le_exp.2 hexp.1
  have hhi' : exp (y / (d * (m : ℝ))) ≤ exp (0.22 * L) := exp_le_exp.2 hexp.2
  -- the spacing
  set Z := Cstar * k ^ 10 * exp (y / (d * (m : ℝ))) with hZ
  have hl : slotSpacing d Cstar D M = ⌈Z⌉₊ := by
    rw [slotSpacing, hpow]
  have hCk : 1 ≤ Cstar * k ^ 10 := one_le_mul_of_one_le_of_one_le hCstar (one_le_pow₀ hk₁)
  have hZlo : exp (0.21 * L) ≤ Z := by
    calc exp (0.21 * L) ≤ exp (y / (d * (m : ℝ))) := hlo'
      _ ≤ Z := le_mul_of_one_le_left (exp_pos _).le hCk
  have h2Ck : 2 * Cstar * k ^ 10 < exp (0.02 * L) := by
    rw [← log_lt_iff_lt_exp (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have h₁ : log k ≤ k * log k := le_mul_of_one_le_left hlogk hk₁
    have h₂ : ε' * L ≤ 0.001 * L := mul_le_mul_of_nonneg_right hε'₁ hL₀.le
    push_cast
    linarith
  have hZhi : Z + 1 < exp (0.24 * L) := by
    have h₁ : Z ≤ Cstar * k ^ 10 * exp (0.22 * L) :=
      mul_le_mul_of_nonneg_left hhi' (by positivity)
    have h₂ : 1 ≤ Cstar * k ^ 10 * exp (0.22 * L) :=
      one_le_mul_of_one_le_of_one_le hCk (one_le_exp (by positivity))
    have h₃ : 2 * Cstar * k ^ 10 * exp (0.22 * L) < exp (0.02 * L) * exp (0.22 * L) :=
      mul_lt_mul_of_pos_right h2Ck (exp_pos _)
    rw [← exp_add] at h₃
    have h₄ : 0.02 * L + 0.22 * L = 0.24 * L := by ring
    rw [h₄] at h₃
    linarith
  refine ⟨hk₂, ?_, ?_, ?_, ?_, ?_⟩
  · calc k * log k ≤ ε' * L := hklogk
      _ ≤ ε * L := mul_le_mul_of_nonneg_right hε'ε hL₀.le
  · rw [hpow, hDpow]
    exact hlo'
  · rw [hpow, hDpow]
    exact hhi'
  · rw [hl, hDpow]
    calc exp (0.2 * L) < exp (0.21 * L) := exp_lt_exp.2 (by linarith)
      _ ≤ Z := hZlo
      _ ≤ ⌈Z⌉₊ := Nat.le_ceil Z
  · rw [hl, hDpow]
    calc (⌈Z⌉₊ : ℝ) < Z + 1 := Nat.ceil_lt_add_one (by positivity)
      _ < exp (0.24 * L) := hZhi

end SandpileBall
