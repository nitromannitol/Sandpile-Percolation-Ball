import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Algebra of polynomially decaying kernels

For points `x₁, …, x_J` of a metric space the kernel `K_{ji} = (1 + |x_i - x_j|)^(-a)` satisfies
`∑ₗ K_{jl} K_{li} ≤ 2^a (2R) K_{ji}` as soon as its row and column sums are at most `R`: for each
`l` one of `|x_l - x_j|`, `|x_i - x_l|` is at least half of `|x_i - x_j|`.

For an abstract nonnegative kernel `κ` with `κ² ≤ C₁ κ` entrywise we prove the a priori estimate
that replaces a Neumann series: if `|g| ≤ ε κ |g| + c κ f` entrywise with `ε C₁ ≤ 1/2` and
`κ f > 0`, then `|g| ≤ 2c κ f`. We also record the Schur test `‖κ f‖₂ ≤ R ‖f‖₂` for a kernel
whose row and column sums are at most `R`.

## Main statements

* `SandpileBall.sum_decayKernel_mul_le`: the composition bound for `decayKernel`.
* `SandpileBall.abs_le_of_le_kernel`: the a priori estimate.
* `SandpileBall.sum_sq_sum_kernel_mul_le`: the Schur test.
-/

open Finset

namespace SandpileBall

/-- The decay kernel `K_{ji} = (1 + |x_i - x_j|)^(-a)` of a family of points. -/
noncomputable def decayKernel {E : Type*} [PseudoMetricSpace E] {J : ℕ} (x : Fin J → E) (a : ℝ)
    (j i : Fin J) : ℝ :=
  (1 + dist (x i) (x j)) ^ (-a)

section DecayKernel

variable {E : Type*} [PseudoMetricSpace E] {J : ℕ} (x : Fin J → E) (a : ℝ)

lemma decayKernel_pos (j i : Fin J) : 0 < decayKernel x a j i :=
  Real.rpow_pos_of_pos (by positivity) _

lemma decayKernel_comm (j i : Fin J) : decayKernel x a j i = decayKernel x a i j := by
  rw [decayKernel, decayKernel, dist_comm]

@[simp]
lemma decayKernel_self (i : Fin J) : decayKernel x a i i = 1 := by
  simp [decayKernel]

/-- If `D ≤ 2A` then `(1 + A)^(-a) ≤ 2^a (1 + D)^(-a)`. -/
private lemma one_add_rpow_neg_le_two_rpow_mul {a A D : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (h : D ≤ 2 * A) : (1 + A) ^ (-a) ≤ 2 ^ a * (1 + D) ^ (-a) := by
  have h1 : (2 * (1 + A)) ^ (-a) ≤ (1 + D) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h2 : (2 : ℝ) ^ a * 2 ^ (-a) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc (1 + A) ^ (-a) = 2 ^ a * (2 ^ (-a) * (1 + A) ^ (-a)) := by
        rw [← mul_assoc, h2, one_mul]
    _ ≤ 2 ^ a * (1 + D) ^ (-a) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The pointwise form of `K² ≤ C K`: if `D ≤ A + B` then
`(1 + A)^(-a) (1 + B)^(-a) ≤ 2^a (1 + D)^(-a) ((1 + A)^(-a) + (1 + B)^(-a))`. -/
private lemma one_add_rpow_neg_mul_le {a A B D : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (h : D ≤ A + B) :
    (1 + A) ^ (-a) * (1 + B) ^ (-a) ≤
      2 ^ a * (1 + D) ^ (-a) * ((1 + A) ^ (-a) + (1 + B) ^ (-a)) := by
  have hA' : 0 ≤ (1 + A) ^ (-a) := Real.rpow_nonneg (by linarith) _
  have hB' : 0 ≤ (1 + B) ^ (-a) := Real.rpow_nonneg (by linarith) _
  rcases le_total B A with hBA | hAB
  · have := one_add_rpow_neg_le_two_rpow_mul ha hA hD (by linarith)
    calc (1 + A) ^ (-a) * (1 + B) ^ (-a) ≤ (2 ^ a * (1 + D) ^ (-a)) * (1 + B) ^ (-a) :=
          mul_le_mul_of_nonneg_right this hB'
      _ ≤ 2 ^ a * (1 + D) ^ (-a) * ((1 + A) ^ (-a) + (1 + B) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have := one_add_rpow_neg_le_two_rpow_mul ha hB hD (by linarith)
    calc (1 + A) ^ (-a) * (1 + B) ^ (-a) ≤ (1 + A) ^ (-a) * (2 ^ a * (1 + D) ^ (-a)) :=
          mul_le_mul_of_nonneg_left this hA'
      _ = (2 ^ a * (1 + D) ^ (-a)) * (1 + A) ^ (-a) := mul_comm _ _
      _ ≤ 2 ^ a * (1 + D) ^ (-a) * ((1 + A) ^ (-a) + (1 + B) ^ (-a)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Composition bound.** If the row and column sums of the decay kernel are at most `R`, then
`∑ₗ K_{jl} K_{li} ≤ 2^a (2R) K_{ji}`. -/
theorem sum_decayKernel_mul_le {a : ℝ} (ha : 0 ≤ a) {R : ℝ}
    (hrow : ∀ j, ∑ i, decayKernel x a j i ≤ R) (hcol : ∀ i, ∑ j, decayKernel x a j i ≤ R)
    (j i : Fin J) :
    ∑ l, decayKernel x a j l * decayKernel x a l i ≤ 2 ^ a * (2 * R) * decayKernel x a j i := by
  have hpt : ∀ l, decayKernel x a j l * decayKernel x a l i ≤
      2 ^ a * decayKernel x a j i * (decayKernel x a j l + decayKernel x a l i) := by
    intro l
    refine one_add_rpow_neg_mul_le ha dist_nonneg dist_nonneg dist_nonneg ?_
    have := dist_triangle (x i) (x l) (x j)
    linarith
  calc ∑ l, decayKernel x a j l * decayKernel x a l i
      ≤ ∑ l, 2 ^ a * decayKernel x a j i * (decayKernel x a j l + decayKernel x a l i) :=
        sum_le_sum fun l _ => hpt l
    _ = 2 ^ a * decayKernel x a j i *
          (∑ l, decayKernel x a j l + ∑ l, decayKernel x a l i) := by
        rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 ^ a * decayKernel x a j i * (R + R) := by
        gcongr
        · exact mul_nonneg (by positivity) (decayKernel_pos x a j i).le
        · exact hrow j
        · exact hcol i
    _ = 2 ^ a * (2 * R) * decayKernel x a j i := by ring

end DecayKernel

section Abstract

variable {J : ℕ} {κ : Fin J → Fin J → ℝ}

/-- If `κ² ≤ C₁ κ` entrywise and `f ≥ 0`, then `κ (κ f) ≤ C₁ κ f`. -/
theorem sum_mul_sum_kernel_mul_le {C₁ : ℝ} (hκκ : ∀ j i, ∑ l, κ j l * κ l i ≤ C₁ * κ j i)
    {f : Fin J → ℝ} (hf : ∀ i, 0 ≤ f i) (j : Fin J) :
    ∑ m, κ j m * ∑ i, κ m i * f i ≤ C₁ * ∑ i, κ j i * f i := by
  calc ∑ m, κ j m * ∑ i, κ m i * f i = ∑ i, (∑ m, κ j m * κ m i) * f i := by
        simp only [mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i, C₁ * κ j i * f i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hκκ j i) (hf i)
    _ = C₁ * ∑ i, κ j i * f i := by simp only [mul_sum, mul_assoc]

/-- **A priori estimate.** Let `κ ≥ 0` satisfy `∑ₗ κ_{jl} κ_{li} ≤ C₁ κ_{ji}` and let `f ≥ 0` be
such that `φ = κ f` is positive. If `|g_j| ≤ ε ∑ₗ κ_{jl} |g_l| + c φ_j` for all `j`, where
`ε C₁ ≤ 1/2`, then `|g_j| ≤ 2 c φ_j` for all `j`. -/
theorem abs_le_of_le_kernel {C₁ ε c : ℝ} (hκ : ∀ j i, 0 ≤ κ j i)
    (hκκ : ∀ j i, ∑ l, κ j l * κ l i ≤ C₁ * κ j i) (hε : 0 ≤ ε) (hεC : ε * C₁ ≤ 1 / 2)
    {f g : Fin J → ℝ} (hf : ∀ i, 0 ≤ f i) (hpos : ∀ j, 0 < ∑ i, κ j i * f i)
    (hg : ∀ j, |g j| ≤ ε * ∑ l, κ j l * |g l| + c * ∑ i, κ j i * f i) (j : Fin J) :
    |g j| ≤ 2 * c * ∑ i, κ j i * f i := by
  set φ : Fin J → ℝ := fun j => ∑ i, κ j i * f i with hφ
  set M := univ.sup' ⟨j, mem_univ j⟩ fun l => |g l| / φ l
  have hM : ∀ l, |g l| ≤ M * φ l := fun l => by
    have := le_sup' (fun l => |g l| / φ l) (mem_univ l)
    rwa [div_le_iff₀ (hpos l)] at this
  have hM0 : 0 ≤ M :=
    le_trans (div_nonneg (abs_nonneg _) (hpos j).le) (le_sup' (fun l => |g l| / φ l) (mem_univ j))
  have hcomp : ∀ l, ∑ m, κ l m * φ m ≤ C₁ * φ l := sum_mul_sum_kernel_mul_le hκκ hf
  have hbound : ∀ l, |g l| ≤ (ε * C₁ * M + c) * φ l := by
    intro l
    calc |g l| ≤ ε * ∑ m, κ l m * |g m| + c * φ l := hg l
      _ ≤ ε * ∑ m, κ l m * (M * φ m) + c * φ l :=
          add_le_add_left (mul_le_mul_of_nonneg_left
            (sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hM m) (hκ l m)) hε) _
      _ = ε * M * ∑ m, κ l m * φ m + c * φ l := by
          simp only [mul_sum]
          congr 1
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ ε * M * (C₁ * φ l) + c * φ l :=
          add_le_add_left (mul_le_mul_of_nonneg_left (hcomp l) (mul_nonneg hε hM0)) _
      _ = (ε * C₁ * M + c) * φ l := by ring
  have hMle : M ≤ ε * C₁ * M + c :=
    sup'_le _ _ fun l _ => by rw [div_le_iff₀ (hpos l)]; exact hbound l
  have h2 : ε * C₁ * M ≤ 1 / 2 * M := mul_le_mul_of_nonneg_right hεC hM0
  have hM2 : M ≤ 2 * c := by linarith
  calc |g j| ≤ M * φ j := hM j
    _ ≤ 2 * c * φ j := mul_le_mul_of_nonneg_right hM2 (hpos j).le

/-- **Schur test.** If `κ ≥ 0` has row and column sums at most `R`, then for `f ≥ 0`,
`∑ⱼ (∑ᵢ κ_{ji} f_i)² ≤ R² ∑ᵢ f_i²`. -/
theorem sum_sq_sum_kernel_mul_le {R : ℝ} (hκ : ∀ j i, 0 ≤ κ j i) (hR : 0 ≤ R)
    (hrow : ∀ j, ∑ i, κ j i ≤ R) (hcol : ∀ i, ∑ j, κ j i ≤ R) (f : Fin J → ℝ) :
    ∑ j, (∑ i, κ j i * f i) ^ 2 ≤ R ^ 2 * ∑ i, f i ^ 2 := by
  have hj : ∀ j, (∑ i, κ j i * f i) ^ 2 ≤ R * ∑ i, κ j i * f i ^ 2 := by
    intro j
    calc (∑ i, κ j i * f i) ^ 2 ≤ (∑ i, κ j i) * ∑ i, κ j i * f i ^ 2 :=
          sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => hκ j i)
            (fun i _ => mul_nonneg (hκ j i) (sq_nonneg _)) fun i _ => le_of_eq (by ring)
      _ ≤ R * ∑ i, κ j i * f i ^ 2 :=
          mul_le_mul_of_nonneg_right (hrow j)
            (sum_nonneg fun i _ => mul_nonneg (hκ j i) (sq_nonneg _))
  calc ∑ j, (∑ i, κ j i * f i) ^ 2 ≤ ∑ j, R * ∑ i, κ j i * f i ^ 2 := sum_le_sum fun j _ => hj j
    _ = R * ∑ i, (∑ j, κ j i) * f i ^ 2 := by
        rw [← mul_sum, sum_comm]
        simp only [sum_mul]
    _ ≤ R * ∑ i, R * f i ^ 2 := by
        gcongr with i
        exact hcol i
    _ = R ^ 2 * ∑ i, f i ^ 2 := by rw [← mul_sum, ← mul_assoc, sq]

end Abstract

end SandpileBall
