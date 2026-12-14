import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Growth of `d`-th roots under an isoperimetric recursion

Real-analysis steps for growth arguments driven by the lattice isoperimetric inequality.

## Main statements

* `SandpileBall.rpow_one_div_add_le_of_le_mul_sub`: for `a ≥ 1` and `0 ≤ b ≤ a`, the bound
  `2d a^(1 - 1/d) ≤ C (a - b)` forces `b^(1/d) + 2/C ≤ a^(1/d)`.
* `SandpileBall.nat_mul_le_rpow_of_forall_add_le`: if the `d`-th roots of a sequence grow by `c`
  at every step of length `2` in a range of indices, then after `k` steps the `d`-th root is at
  least `k c`.
* `SandpileBall.pow_le_of_le_rpow_one_div`: `x ≤ W^(1/d)` gives `x^d ≤ W`.

## Proof

With `s = a^(1/d)` and `t = b^(1/d)` one has `a = s^d`, `b = t^d`, `a^(1 - 1/d) = s^(d-1)` and
`s^d - t^d ≤ d s^(d-1) (s - t)`, so the hypothesis gives `2 d s^(d-1) ≤ C d s^(d-1) (s - t)`.
-/

namespace SandpileBall

/-- For `x ≥ 0` and `d ≥ 1`, `(x^(1/d))^d = x`. -/
private theorem rpow_one_div_pow {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (d : ℝ))) ^ d = x := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hx (by omega)

/-- One step of growth: if `2d a^(1-1/d) ≤ C (a - b)` then `b^(1/d) + 2/C ≤ a^(1/d)`. -/
theorem rpow_one_div_add_le_of_le_mul_sub {d : ℕ} (hd : 1 ≤ d) {a b C : ℝ} (ha : 1 ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) (hC : 0 < C)
    (h : 2 * d * a ^ (1 - 1 / (d : ℝ)) ≤ C * (a - b)) :
    b ^ (1 / (d : ℝ)) + 2 / C ≤ a ^ (1 / (d : ℝ)) := by
  have ha0 : 0 < a := by linarith
  set s := a ^ (1 / (d : ℝ)) with hs_def
  set t := b ^ (1 / (d : ℝ)) with ht_def
  have hexp : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  have hs1 : 1 ≤ s := Real.one_le_rpow ha hexp
  have ht0 : 0 ≤ t := Real.rpow_nonneg hb _
  have hts : t ≤ s := Real.rpow_le_rpow hb hba hexp
  have hsd : s ^ d = a := rpow_one_div_pow hd ha0.le
  have htd : t ^ d = b := rpow_one_div_pow hd hb
  have hpow : a ^ (1 - 1 / (d : ℝ)) = s ^ (d - 1) := by
    rw [Real.rpow_sub ha0, Real.rpow_one, ← hs_def, ← hsd, div_eq_iff (by positivity),
      ← pow_succ, Nat.sub_add_cancel hd]
  have hdiff : s ^ d - t ^ d ≤ (s - t) * d * s ^ (d - 1) := by
    have h₁ := abs_pow_sub_pow_le s t d
    rwa [abs_of_nonneg (sub_nonneg.2 (pow_le_pow_left₀ ht0 hts d)),
      abs_of_nonneg (sub_nonneg.2 hts), abs_of_nonneg (by linarith), abs_of_nonneg ht0,
      max_eq_left hts] at h₁
  rw [hpow, ← hsd, ← htd] at h
  have hpos : 0 < (d : ℝ) * s ^ (d - 1) := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have key : 2 * ((d : ℝ) * s ^ (d - 1)) ≤ C * (s - t) * ((d : ℝ) * s ^ (d - 1)) := by
    calc 2 * ((d : ℝ) * s ^ (d - 1)) = 2 * d * s ^ (d - 1) := by ring
      _ ≤ C * (s ^ d - t ^ d) := h
      _ ≤ C * ((s - t) * d * s ^ (d - 1)) := by gcongr
      _ = C * (s - t) * ((d : ℝ) * s ^ (d - 1)) := by ring
  have h2 : 2 ≤ C * (s - t) := le_of_mul_le_mul_right key hpos
  have h3 : 2 / C ≤ s - t := by
    rw [div_le_iff₀ hC]
    linarith
  linarith

/-- If `W(r - 2)^(1/d) + c ≤ W(r)^(1/d)` for all `r₁ ≤ r ≤ r₀`, then for every `k` with
`r₁ - 2 + 2k ≤ r₀` one has `k c ≤ W(r₁ - 2 + 2k)^(1/d)`. -/
theorem nat_mul_le_rpow_of_forall_add_le {d : ℕ} {W : ℕ → ℝ} (hW : ∀ r, 0 ≤ W r) {c : ℝ}
    {r₁ r₀ : ℕ} (h2 : 2 ≤ r₁)
    (h : ∀ r, r₁ ≤ r → r ≤ r₀ → W (r - 2) ^ (1 / (d : ℝ)) + c ≤ W r ^ (1 / (d : ℝ)))
    (k : ℕ) (hk : r₁ - 2 + 2 * k ≤ r₀) : (k : ℝ) * c ≤ W (r₁ - 2 + 2 * k) ^ (1 / (d : ℝ)) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Real.rpow_nonneg (hW _) _
  | succ k ih =>
    have ih' := ih (by omega)
    have hstep := h (r₁ - 2 + 2 * (k + 1)) (by omega) hk
    have e : r₁ - 2 + 2 * (k + 1) - 2 = r₁ - 2 + 2 * k := by omega
    rw [e] at hstep
    push_cast
    linarith

/-- For `d ≥ 1`, `x ≥ 0` and `W ≥ 0`, the bound `x ≤ W^(1/d)` gives `x^d ≤ W`. -/
theorem pow_le_of_le_rpow_one_div {d : ℕ} (hd : 1 ≤ d) {x W : ℝ} (hx : 0 ≤ x) (hW : 0 ≤ W)
    (h : x ≤ W ^ (1 / (d : ℝ))) : x ^ d ≤ W := by
  calc x ^ d ≤ (W ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hx h d
    _ = W := rpow_one_div_pow hd hW

end SandpileBall
