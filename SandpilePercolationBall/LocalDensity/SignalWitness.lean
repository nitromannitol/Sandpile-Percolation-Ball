import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The doubling search and dyadic rounding

*The doubling search.* Let `δ` be a real weight on a type `α` and `R` a relation on `α`
(`R e e'`: `e'` is near `e`). Starting from `e₀`, the doubling search moves from the current
point `e` to a near point `e'` with `δ e' > 2 δ e` whenever there is one, and stops otherwise.
After `k` moves the weight is at least `2^k δ e₀`. Let `P k` be a property of the points reached
after `k` moves, propagated along `R` (for instance "within distance `ρ k` of `e₀`"), and assume
that `δ ≤ M` at the points with `P k` for `k ≤ n`, where `M < 2^n δ e₀`. Then the search stops
after `k < n` moves, at a point `e_*` with `P k e_*`, `δ e_* ≥ 2^k δ e₀`, and `δ e' ≤ 2 δ e_*`
for every `e'` near `e_*`: otherwise `n` moves would reach weight more than `2^n δ e₀ > M`. In
particular, if `0 < a ≤ δ e₀` and the bound holds for `k ≤ ⌈log₂ (M / a)⌉ + 1`, the search
stops after at most `⌈log₂ (M / a)⌉` moves.

The bound is needed one move beyond the number of moves: if `δ e₀ = M`, the bound at `e₀` alone
does not prevent a move from `e₀` to a near point of weight larger than `2 M`.

*Dyadic rounding.* For `Δ > 0`, `W = 2^{⌊log₂ Δ⌋}` satisfies `0 < W ≤ Δ < 2 W`. Hence for
`P ≥ 4`, `W / P ≤ Δ`, and every `x ≤ 2 Δ` satisfies `x < 4 W ≤ P W`.

## Main definitions

* `doublingStep R δ`: one move of the doubling search.
* `dyadicFloor Δ = 2^{⌊log₂ Δ⌋}`.

## Main statements

* `exists_iterate_doublingStep_stop`: the doubling search stops after fewer than `n` moves when
  `δ ≤ M < 2^n δ e₀` along the search region.
* `exists_iterate_doublingStep_stop_logb`: it stops after at most `⌈log₂ (M / a)⌉` moves.
* `dyadicFloor_le`, `lt_two_mul_dyadicFloor`, `dyadicFloor_signal`: the dyadic rounding.
-/

namespace SandpileBall

/-! ### The doubling search -/

section Doubling

variable {α : Type*} {R : α → α → Prop} {δ : α → ℝ} {e e₀ : α}

open Classical in
/-- One move of the doubling search: from `e`, move to some `e'` with `R e e'` and
`δ e' > 2 δ e` when there is one, and stay at `e` otherwise. -/
noncomputable def doublingStep (R : α → α → Prop) (δ : α → ℝ) (e : α) : α :=
  if h : ∃ e', R e e' ∧ 2 * δ e < δ e' then h.choose else e

/-- When a move is possible, the doubling search moves to a near point of more than twice the
weight. -/
theorem doublingStep_spec (h : ∃ e', R e e' ∧ 2 * δ e < δ e') :
    R e (doublingStep R δ e) ∧ 2 * δ e < δ (doublingStep R δ e) := by
  classical
  simp only [doublingStep, h, ↓reduceDIte]
  exact h.choose_spec

/-- **Growth along the doubling search.** Let `P k` be a property propagated along `R` from
`P 0 e₀`. If each of the first `k` moves of the doubling search from `e₀` is possible, then the
point `e_k` reached after `k` moves satisfies `P k e_k` and `2^k δ e₀ ≤ δ e_k`. -/
theorem iterate_doublingStep_of_forall_lt (P : ℕ → α → Prop) (hP₀ : P 0 e₀)
    (hPR : ∀ k e e', P k e → R e e' → P (k + 1) e') :
    ∀ k, (∀ j < k, ∃ e', R ((doublingStep R δ)^[j] e₀) e' ∧
        2 * δ ((doublingStep R δ)^[j] e₀) < δ e') →
      P k ((doublingStep R δ)^[k] e₀) ∧ 2 ^ k * δ e₀ ≤ δ ((doublingStep R δ)^[k] e₀)
  | 0, _ => by simpa using hP₀
  | k + 1, h => by
    obtain ⟨hPk, hk⟩ := iterate_doublingStep_of_forall_lt P hP₀ hPR k fun j hj => h j (by omega)
    obtain ⟨hR, hlt⟩ := doublingStep_spec (h k (Nat.lt_succ_self k))
    rw [Function.iterate_succ_apply']
    refine ⟨hPR k _ _ hPk hR, ?_⟩
    calc 2 ^ (k + 1) * δ e₀ = 2 * (2 ^ k * δ e₀) := by ring
      _ ≤ 2 * δ ((doublingStep R δ)^[k] e₀) := by linarith
      _ ≤ _ := hlt.le

/-- **The doubling search stops.** Let `P k` be a property propagated along `R` from `P 0 e₀`
(the region reached after `k` moves). Assume `δ ≤ M` at the points with `P k`, `k ≤ n`, where
`M < 2^n δ e₀`. Then after some number `k < n` of moves the doubling search from `e₀` stops at a
point `e_*` with `P k e_*`, `2^k δ e₀ ≤ δ e_*`, and `δ e' ≤ 2 δ e_*` for every `e'` near
`e_*`. -/
theorem exists_iterate_doublingStep_stop (P : ℕ → α → Prop) (hP₀ : P 0 e₀)
    (hPR : ∀ k e e', P k e → R e e' → P (k + 1) e') {n : ℕ} {M : ℝ}
    (hbd : ∀ k ≤ n, ∀ e, P k e → δ e ≤ M) (hM : M < 2 ^ n * δ e₀) :
    ∃ k < n, P k ((doublingStep R δ)^[k] e₀) ∧
      2 ^ k * δ e₀ ≤ δ ((doublingStep R δ)^[k] e₀) ∧
      ∀ e, R ((doublingStep R δ)^[k] e₀) e → δ e ≤ 2 * δ ((doublingStep R δ)^[k] e₀) := by
  by_contra hcon
  push Not at hcon
  -- Every one of the first `n` moves is possible.
  have hmove : ∀ k ≤ n, ∀ j < k, ∃ e', R ((doublingStep R δ)^[j] e₀) e' ∧
      2 * δ ((doublingStep R δ)^[j] e₀) < δ e' := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      have hk' := ih (by omega)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hk' j hj
      · obtain ⟨hPk, hgrow⟩ := iterate_doublingStep_of_forall_lt P hP₀ hPR j hk'
        exact hcon j (by omega) hPk hgrow
  obtain ⟨hPn, hgrow⟩ := iterate_doublingStep_of_forall_lt P hP₀ hPR n (hmove n le_rfl)
  linarith [hbd n le_rfl _ hPn]

/-- **The doubling search stops after at most `⌈log₂ (M / a)⌉` moves.** Let `P k` be a property
propagated along `R` from `P 0 e₀`, let `0 < a ≤ δ e₀`, and assume `δ ≤ M` at the points with
`P k` for `k ≤ ⌈log₂ (M / a)⌉ + 1`. Then after some number `k ≤ ⌈log₂ (M / a)⌉` of moves the
doubling search from `e₀` stops at a point `e_*` with `P k e_*`, `δ e₀ ≤ δ e_*`, and
`δ e' ≤ 2 δ e_*` for every `e'` near `e_*`. -/
theorem exists_iterate_doublingStep_stop_logb (P : ℕ → α → Prop) (hP₀ : P 0 e₀)
    (hPR : ∀ k e e', P k e → R e e' → P (k + 1) e') {a M : ℝ} (ha : 0 < a) (hae : a ≤ δ e₀)
    (hbd : ∀ k ≤ ⌈Real.logb 2 (M / a)⌉₊ + 1, ∀ e, P k e → δ e ≤ M) :
    ∃ k ≤ ⌈Real.logb 2 (M / a)⌉₊, P k ((doublingStep R δ)^[k] e₀) ∧
      δ e₀ ≤ δ ((doublingStep R δ)^[k] e₀) ∧
      ∀ e, R ((doublingStep R δ)^[k] e₀) e → δ e ≤ 2 * δ ((doublingStep R δ)^[k] e₀) := by
  set m := ⌈Real.logb 2 (M / a)⌉₊ with hm
  have hMpos : 0 < M := by linarith [hbd 0 (Nat.zero_le _) e₀ hP₀]
  -- `M ≤ 2^m a < 2^(m+1) δ e₀`.
  have hMa : M / a ≤ 2 ^ m := by
    calc M / a = (2 : ℝ) ^ Real.logb 2 (M / a) :=
          (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hMpos ha)).symm
      _ ≤ (2 : ℝ) ^ (m : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ m := Real.rpow_natCast 2 m
  have hM : M < 2 ^ (m + 1) * δ e₀ := by
    rw [div_le_iff₀ ha] at hMa
    have h2m : (0 : ℝ) < 2 ^ m := by positivity
    calc M ≤ 2 ^ m * a := hMa
      _ < 2 ^ m * (2 * a) := by nlinarith
      _ ≤ 2 ^ m * (2 * δ e₀) := by nlinarith
      _ = 2 ^ (m + 1) * δ e₀ := by ring
  obtain ⟨k, hk, hPk, hgrow, hstop⟩ := exists_iterate_doublingStep_stop P hP₀ hPR hbd hM
  refine ⟨k, by omega, hPk, le_trans ?_ hgrow, hstop⟩
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  nlinarith

end Doubling

/-! ### Dyadic rounding -/

section Dyadic

variable {Δ : ℝ}

/-- The dyadic rounding `2^{⌊log₂ Δ⌋}` of a real number `Δ > 0`: the largest power of two (with
integer exponent) not exceeding `Δ`. -/
noncomputable def dyadicFloor (Δ : ℝ) : ℝ := (2 : ℝ) ^ Int.log 2 Δ

theorem dyadicFloor_pos (Δ : ℝ) : 0 < dyadicFloor Δ :=
  zpow_pos (by norm_num) _

/-- `2^{⌊log₂ Δ⌋} ≤ Δ` for `Δ > 0`. -/
theorem dyadicFloor_le (hΔ : 0 < Δ) : dyadicFloor Δ ≤ Δ := by
  have := Int.zpow_log_le_self (b := 2) (by norm_num) hΔ
  simpa [dyadicFloor] using this

/-- `Δ < 2 · 2^{⌊log₂ Δ⌋}`. -/
theorem lt_two_mul_dyadicFloor (Δ : ℝ) : Δ < 2 * dyadicFloor Δ := by
  have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) Δ
  rw [zpow_add_one₀ (by norm_num)] at this
  simpa [dyadicFloor, mul_comm] using this

/-- **Dyadic signal bounds.** For `Δ > 0` and `P ≥ 4`, the dyadic rounding
`W = 2^{⌊log₂ Δ⌋}` satisfies `0 < W ≤ Δ < 2 W`, `W / P ≤ Δ`, and every `x ≤ 2 Δ` satisfies
`x ≤ P W`. -/
theorem dyadicFloor_signal (hΔ : 0 < Δ) {P : ℝ} (hP : 4 ≤ P) :
    0 < dyadicFloor Δ ∧ dyadicFloor Δ ≤ Δ ∧ Δ < 2 * dyadicFloor Δ ∧ dyadicFloor Δ / P ≤ Δ ∧
      ∀ x, x ≤ 2 * Δ → x ≤ P * dyadicFloor Δ := by
  have hW := dyadicFloor_pos Δ
  have hle := dyadicFloor_le hΔ
  have hlt := lt_two_mul_dyadicFloor Δ
  refine ⟨hW, hle, hlt, ?_, fun x hx => ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    nlinarith
  · nlinarith

end Dyadic

end SandpileBall
