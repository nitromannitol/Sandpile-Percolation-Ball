import SandpilePercolationBall.Percolation.CancelPerturb
import SandpilePercolationBall.Probability.MixedCancellationCondition

/-!
# The cancellation for one value of the remaining bits

Section 5 of the proof, the paragraph "Mixed differences" and the end of the proof of `(cancel)`
(l. 641: the bound holds for every value of the non-selected bits). Fix a reveal, `J` blocks of
`k = n + 1` selected open unrevealed bonds, and a value `y` of the remaining unrevealed bits.

The phase on the completions `ω_X` is a walk phase in the flips `X` of the selected bits
(`RevealData.walk_phase`), with the kernel `K₂`, the drops `U₂` and the lift drops `z₂` of the
second reference `ω₂ = ω_0`. These are close to the quantities `K`, `U⁰ = D u` and `⟪v, ξ⟫` of the
first reference (`RevealData.abs_kernel_second_sub_le`, `RevealData.abs_drop_second_sub_le`). At
the selected bonds, which are open in `ω₀`, the walk coefficients are
`t = -1 / (1 - K₂ i i)` with `1 / (2 (1 + B)) ≤ 1 - K₂ i i ≤ 2`, so after the rescaling
`t' = t / λ`, `K' = λ K₂`, `V' = λ z₂` with `λ = 2 (1 + B)` one has `1 / (2 λ) ≤ |t'| ≤ 1`.

The hypothesis `hslots` is the slot placement of `exists_slots_bounds`, specialized to the
selected bonds: for every kernel `K` with the mixed asymptotics in the blocks and mesh decay
between blocks, drops `U` close to `⟪g₁, ξ⟫`, `V = ⟪v, ξ⟫` and `|t| ≤ 1`, it gives the sign and size
conditions and the row sums. Fed with the rescaled quantities of the second reference, it gives
every hypothesis of `norm_blockExpect_exp_walk_phase_le`.

## Main statements

* `RevealData.norm_blockExpect_flip_le`: the bound on the block expectation of the phase for one
  value of the remaining bits.
-/

open Finset Function Complex
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- If `X Diam^{1/128} ≤ Y` and `0 < r ≤ Diam`, then `X (d₀ ∨ r)^{-n} ≤ Y r^{-n - 1/128}`. -/
lemma mul_inv_max_pow_le_mul_rpow {X Y d₀ r Diam : ℝ} {n : ℕ} (hX : 0 ≤ X) (hr : 0 < r)
    (hrD : r ≤ Diam) (hXY : X * Diam ^ (1 / 128 : ℝ) ≤ Y) :
    X * (max d₀ r ^ n)⁻¹ ≤ Y * r ^ (-(n : ℝ) - 1 / 128) := by
  have h₁ : (max d₀ r ^ n)⁻¹ ≤ (r ^ n)⁻¹ :=
    inv_anti₀ (pow_pos hr n) (pow_le_pow_left₀ hr.le (le_max_right _ _) n)
  have h₂ : (r ^ n)⁻¹ = r ^ (1 / 128 : ℝ) * r ^ (-(n : ℝ) - 1 / 128) := by
    rw [← Real.rpow_add hr, ← Real.rpow_natCast, ← Real.rpow_neg hr.le]
    congr 1
    ring
  have h₃ : r ^ (1 / 128 : ℝ) ≤ Diam ^ (1 / 128 : ℝ) :=
    Real.rpow_le_rpow hr.le hrD (by norm_num)
  have h₄ : 0 ≤ r ^ (-(n : ℝ) - 1 / 128) := Real.rpow_nonneg hr.le _
  calc X * (max d₀ r ^ n)⁻¹ ≤ X * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_left h₁ hX
    _ = X * r ^ (1 / 128 : ℝ) * r ^ (-(n : ℝ) - 1 / 128) := by rw [h₂, mul_assoc]
    _ ≤ X * Diam ^ (1 / 128 : ℝ) * r ^ (-(n : ℝ) - 1 / 128) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hX) h₄
    _ ≤ Y * r ^ (-(n : ℝ) - 1 / 128) := mul_le_mul_of_nonneg_right hXY h₄

/-- The sum of `|U i|` over `J` blocks of `k` slots is at most `J k M` when `|U i| ≤ M`. -/
lemma sum_abs_le_of_abs_le {J k : ℕ} {U : Fin J × Fin k → ℝ} {M : ℝ} (hU : ∀ i, |U i| ≤ M) :
    ∑ i, |U i| ≤ J * k * M := by
  calc ∑ i, |U i| ≤ ∑ _i : Fin J × Fin k, M := sum_le_sum fun i _ => hU i
    _ = J * k * M := by
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- `1 - (2 p (1 - p))^n (1 - bernoulliCharBound p δ) ≥ 1 / 2` for `0 ≤ p ≤ 1`. -/
lemma one_half_le_one_sub_pow_mul {p δ : ℝ} (n : ℕ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    1 / 2 ≤ 1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p δ) := by
  have h₁ : 0 ≤ 2 * p * (1 - p) := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  have h₂ : 2 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h₃ : (2 * p * (1 - p)) ^ n ≤ 1 := pow_le_one₀ h₁ h₂
  have h₄ : 1 - bernoulliCharBound p δ ≤ 1 / 2 := by
    have := le_max_left (1 / 2 : ℝ) (1 - 2 * p * (1 - p) * δ ^ 2 / Real.pi ^ 2)
    rw [bernoulliCharBound]
    linarith
  have h₅ : (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p δ) ≤
      (2 * p * (1 - p)) ^ n * (1 / 2) := mul_le_mul_of_nonneg_left h₄ (pow_nonneg h₁ n)
  nlinarith

end SandpileBall
