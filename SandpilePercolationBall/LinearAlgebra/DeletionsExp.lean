import SandpilePercolationBall.LinearAlgebra.Deletions

/-!
# An exponential bound on the number of deletions

The count `card_le_of_deletion_relations` bounds the number of words of length `J` on `q` letters
of a family satisfying the deletion relations by `∑_{j ≤ m} (J choose j) q^j`, with
`m = ⌊C J (k/J)^η₀⌋`, where `k` bounds the dimensions of the auxiliary subspaces. When the number
of letters stays bounded, `q ≤ Q`, and the dimension ratio `k / J` is small, this is at most
`exp (c J)` for any prescribed `c > 0`.

## Proof

For `A ≥ 1` and `j ≤ m` we have `q^j ≤ A^m (q/A)^j`, so by the binomial theorem
`∑_{j ≤ m} (J choose j) q^j ≤ A^m (1 + q/A)^J ≤ exp (A m + q J / A)`. With
`A = max 1 (2Q/c)` the second exponent is at most `c J / 2`, and so is the first once
`m ≤ c J / (2A)`. Finally `m ≤ C J (k/J)^η₀ ≤ C δ^η₀ J` when `k ≤ δ J`, which is at most
`c J / (2A)` for `δ` small.

## Main statements

* `SandpileBall.sum_range_choose_mul_pow_le`: the truncated binomial bound
  `∑_{j ≤ m} (J choose j) q^j ≤ A^m (1 + q/A)^J`.
* `SandpileBall.exists_sum_choose_mul_pow_le_exp`: `∑_{j ≤ C J (k/J)^η₀} (J choose j) q^j ≤
  exp (c J)` for `q ≤ Q` and `k ≤ δ J`, `δ` small in terms of `C`, `η₀`, `Q` and `c`.
* `SandpileBall.card_le_exp_of_deletion_relations`: under the deletion relations, a family with
  at most `Q` letters and dimension ratio `k / J ≤ δ` has at most `exp (c J)` words.
-/

open Finset

namespace SandpileBall

/-! ### Truncated binomial sums -/

/-- **Truncated binomial sums.** For `q ≥ 0` and `A ≥ 1`,
`∑_{j ≤ m} (J choose j) q^j ≤ A^m (1 + q/A)^J`. -/
theorem sum_range_choose_mul_pow_le (J m : ℕ) {q A : ℝ} (hq : 0 ≤ q) (hA : 1 ≤ A) :
    ∑ j ∈ range (m + 1), (J.choose j : ℝ) * q ^ j ≤ A ^ m * (1 + q / A) ^ J := by
  have hA0 : 0 < A := by linarith
  set f : ℕ → ℝ := fun j => (J.choose j : ℝ) * (q / A) ^ j with hf
  have hf0 : ∀ j, 0 ≤ f j := fun j => by positivity
  have h₁ : ∀ j ∈ range (m + 1), (J.choose j : ℝ) * q ^ j ≤ A ^ m * f j := by
    intro j hj
    have hjm : j ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have heq : (J.choose j : ℝ) * q ^ j = A ^ j * f j := by
      simp only [hf, div_pow]
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hA hjm) (hf0 j)
  have h₂ : ∑ j ∈ range (m + 1), f j ≤ (1 + q / A) ^ J := by
    rw [add_comm 1 (q / A), add_pow]
    calc ∑ j ∈ range (m + 1), f j = ∑ j ∈ range (m + 1) with j ≤ J, f j := by
          refine (sum_filter_of_ne fun j _ hj => ?_).symm
          by_contra h
          exact hj (by simp [hf, Nat.choose_eq_zero_of_lt (not_le.1 h)])
      _ ≤ ∑ j ∈ range (J + 1), f j :=
          sum_le_sum_of_subset_of_nonneg
            (fun j hj => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hj).2))
            fun j _ _ => hf0 j
      _ = ∑ j ∈ range (J + 1), (q / A) ^ j * 1 ^ (J - j) * (J.choose j : ℝ) :=
          sum_congr rfl fun j _ => by rw [one_pow, mul_one, mul_comm]
  calc ∑ j ∈ range (m + 1), (J.choose j : ℝ) * q ^ j
      ≤ ∑ j ∈ range (m + 1), A ^ m * f j := sum_le_sum h₁
    _ = A ^ m * ∑ j ∈ range (m + 1), f j := (mul_sum _ _ _).symm
    _ ≤ A ^ m * (1 + q / A) ^ J := mul_le_mul_of_nonneg_left h₂ (by positivity)

/-- **Short binomial sums are exponentially small.** For every `Q` and `c > 0` there is `ρ > 0`
such that `∑_{j ≤ m} (J choose j) q^j ≤ exp (c J)` whenever `0 ≤ q ≤ Q` and `m ≤ ρ J`. -/
theorem exists_sum_range_choose_mul_pow_le_exp (Q : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ ρ > (0 : ℝ), ∀ (J m : ℕ) (q : ℝ), 0 ≤ q → q ≤ Q → (m : ℝ) ≤ ρ * J →
      ∑ j ∈ range (m + 1), (J.choose j : ℝ) * q ^ j ≤ Real.exp (c * J) := by
  set A : ℝ := max 1 (2 * Q / c) with hAdef
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 : 0 < A := by linarith
  refine ⟨c / (2 * A), by positivity, fun J m q hq hqQ hm => ?_⟩
  have h₁ : A * m ≤ c / 2 * J :=
    calc A * m ≤ A * (c / (2 * A) * J) := mul_le_mul_of_nonneg_left hm hA0.le
      _ = c / 2 * J := by field_simp
  have h₂ : q / A ≤ c / 2 := by
    have hQA : 2 * Q / c ≤ A := le_max_right _ _
    rw [div_le_iff₀ hc] at hQA
    rw [div_le_iff₀ hA0]
    calc q ≤ Q := hqQ
      _ ≤ A * c / 2 := by linarith
      _ = c / 2 * A := by ring
  have hpowA : A ^ m ≤ Real.exp (A * m) := by
    calc A ^ m ≤ Real.exp A ^ m :=
          pow_le_pow_left₀ hA0.le (by linarith [Real.add_one_le_exp A]) m
      _ = Real.exp (A * m) := by rw [← Real.exp_nat_mul, mul_comm]
  have hpow : (1 + q / A) ^ J ≤ Real.exp (c / 2 * J) := by
    calc (1 + q / A) ^ J ≤ Real.exp (q / A) ^ J :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (q / A)]) J
      _ = Real.exp (q / A * J) := by rw [← Real.exp_nat_mul, mul_comm]
      _ ≤ Real.exp (c / 2 * J) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg J))
  calc ∑ j ∈ range (m + 1), (J.choose j : ℝ) * q ^ j ≤ A ^ m * (1 + q / A) ^ J :=
        sum_range_choose_mul_pow_le J m hq hA
    _ ≤ Real.exp (A * m) * Real.exp (c / 2 * J) :=
        mul_le_mul hpowA hpow (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (c / 2 * J) * Real.exp (c / 2 * J) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h₁) (Real.exp_pos _).le
    _ = Real.exp (c * J) := by
        rw [← Real.exp_add]
        ring_nf

/-- **Exponential bound for the count of deletions.** For every real `C`, `η₀ > 0`, `Q` and
`c > 0` there is `δ > 0` such that `∑_{j ≤ C J (k/J)^η₀} (J choose j) q^j ≤ exp (c J)`
whenever `0 ≤ q ≤ Q` and `k ≤ δ J`. -/
theorem exists_sum_choose_mul_pow_le_exp (C : ℝ) {η₀ : ℝ} (hη₀ : 0 < η₀) (Q : ℝ) {c : ℝ}
    (hc : 0 < c) :
    ∃ δ > (0 : ℝ), ∀ (J k : ℕ) (q : ℝ), 0 ≤ q → q ≤ Q → (k : ℝ) ≤ δ * J →
      ∑ j ∈ range (⌊C * J * ((k : ℝ) / J) ^ η₀⌋₊ + 1), (J.choose j : ℝ) * q ^ j ≤
        Real.exp (c * J) := by
  obtain ⟨ρ, hρ, hsum⟩ := exists_sum_range_choose_mul_pow_le_exp Q hc
  set C' : ℝ := max C 1 with hC'def
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨(ρ / C') ^ η₀⁻¹, by positivity, fun J k q hq hqQ hk => hsum J _ q hq hqQ ?_⟩
  have hkJ : (k : ℝ) / J ≤ (ρ / C') ^ η₀⁻¹ :=
    div_le_of_le_mul₀ (Nat.cast_nonneg _) (by positivity) hk
  have hpow : ((k : ℝ) / J) ^ η₀ ≤ ρ / C' :=
    calc ((k : ℝ) / J) ^ η₀ ≤ ((ρ / C') ^ η₀⁻¹) ^ η₀ :=
          Real.rpow_le_rpow (by positivity) hkJ hη₀.le
      _ = ρ / C' := Real.rpow_inv_rpow (by positivity) hη₀.ne'
  have hle : C * J * ((k : ℝ) / J) ^ η₀ ≤ ρ * J :=
    calc C * J * ((k : ℝ) / J) ^ η₀ ≤ C' * J * ((k : ℝ) / J) ^ η₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg J)) (by positivity)
      _ ≤ C' * J * (ρ / C') := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = ρ * J := by field_simp
  calc (⌊C * J * ((k : ℝ) / J) ^ η₀⌋₊ : ℝ) ≤ (⌊ρ * J⌋₊ : ℝ) :=
        Nat.cast_le.2 (Nat.floor_le_floor hle)
    _ ≤ ρ * J := Nat.floor_le (by positivity)

/-! ### The number of words -/

/-- **Determining the deletions, exponential form.** In the setting of
`card_le_of_deletion_relations`, with `a₀ > 3d/2`, there is `ε₀ > 0` depending only on `d`, `a₀`
and `b` with the following property. For every bound `Q` on the number of letters and every
`c > 0` there is `δ > 0` such that a family `W` of words of length `J` on `q ≤ Q` letters
satisfying (a) with `ε₀` and (b) with subspaces of dimension at most `k ≤ δ J` has at most
`exp (c J)` elements. -/
theorem card_le_exp_of_deletion_relations (d b : ℕ) (a₀ : ℝ) (ha₀ : 3 * d / 2 < a₀) :
    ∃ ε₀ > (0 : ℝ), ∀ Q c : ℝ, 0 < c → ∃ δ > (0 : ℝ),
      ∀ (J q k : ℕ) (x : Fin J → EuclideanSpace ℝ (Fin d)),
      (q : ℝ) ≤ Q → (k : ℝ) ≤ δ * J →
      (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ∀ (W : Finset (Fin J → Fin q))
        (u : (Fin J → Fin q) → Fin J → Fin J → Fin b → ℝ)
        (v : (Fin J → Fin q) → Fin J → Fin q → Fin J → Fin b → ℝ)
        (S : (Fin J → Fin q) → Submodule ℝ (Fin J → Fin b → ℝ)),
        (∀ w ∈ W, Module.finrank ℝ (S w) ≤ k) →
        (∀ w ∈ W, ∀ i, u w i i ≠ 0 ∧
          ∀ e, e ≠ w i → LinearIndependent ℝ ![u w i i, v w i e i] ∧
            ∀ α β : ℝ, ∀ j, j ≠ i →
              blockNorm (α • u w i + β • v w i e) j ≤
                ε₀ * (1 + dist (x i) (x j)) ^ (-a₀) * blockNorm (α • u w i + β • v w i e) i) →
        (∀ w ∈ W, ∀ w' ∈ W, ∃ c : Fin J → ℝ, (∀ i, w' i ≠ w i → c i ≠ 0) ∧
          ∑ i ∈ Finset.univ.filter (fun i => w' i ≠ w i), c i • v w i (w' i) ∈
            S w ⊔ Submodule.span ℝ (Set.range (u w))) →
        (W.card : ℝ) ≤ Real.exp (c * J) := by
  obtain ⟨ε₀, hε₀, C, -, η₀, hη₀, hcard⟩ := card_le_of_deletion_relations d b a₀ ha₀
  refine ⟨ε₀, hε₀, fun Q c hc => ?_⟩
  obtain ⟨δ, hδ, hsum⟩ := exists_sum_choose_mul_pow_le_exp C hη₀ Q hc
  exact ⟨δ, hδ, fun J q k x hqQ hk hx W u v S hS ha hb =>
    (hcard J q k x hx W u v S hS ha hb).trans (hsum J k q (Nat.cast_nonneg q) hqQ hk)⟩

end SandpileBall
