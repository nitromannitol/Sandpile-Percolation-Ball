import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverses of kernel-dominated matrices

Let `A` be a real square matrix whose diagonal is bounded below, `a ≤ |A i i|`, and whose
off-diagonal part is dominated by a nonnegative kernel, `|A i j| ≤ η C i j` for `i ≠ j`. Assume
that `C` has row sums at most `ρ` and composes with itself like a small multiple of itself,
`∑ₗ C i l C l j ≤ ρ C i j`. If `2 η ρ ≤ a`, then `A` is invertible and its inverse is the inverse
of the diagonal up to an error dominated by the same kernel:
`|A⁻¹ i j - δ i j / A i i| ≤ 2 η / a² · C i j`.

Such matrices arise as the linear systems `(I + K diag σ) z = w` for the potential drops across a
family of bonds whose conductances change by `σ`, where `K` is the matrix of mutual responses of
the bonds; hence the name drop system.

This is what one obtains by separating the diagonal, `A = D (I + D⁻¹ N)`, and summing the
geometric series of `D⁻¹ N`, whose powers are dominated by `(η / a)ᵏ ρᵏ⁻¹ C`. Instead of the
series we use an a priori estimate: the error `E = A⁻¹ - D⁻¹` satisfies the fixed point relation
`E = -D⁻¹ N (E + D⁻¹)`, and a maximum principle for the kernel `C` turns the resulting entrywise
inequality into the bound. Invertibility follows from strict diagonal dominance.

## Main statements

* `SandpileBall.le_zero_of_le_kernel_mul`: maximum principle for a kernel with small row sums.
* `SandpileBall.abs_le_two_mul_of_abs_le_kernel_mul`: the a priori estimate.
* `SandpileBall.drop_system_inverse_bound`: invertibility and the entrywise bound on the inverse.
* `SandpileBall.drop_system_inverse`: the same statement for a kernel normalized to `ρ = 1`.
* `SandpileBall.abs_inv_mulVec_sub_le`, `SandpileBall.sum_abs_inv_apply_le`,
  `SandpileBall.sum_kernel_mul_abs_inv_mul_kernel_le`: consequences for solutions, row norms
  and kernels sandwiching the inverse.
* `SandpileBall.sum_abs_inv_sub_inv_apply_le`: row norm of the difference of two inverses.
-/

open Finset
open scoped Matrix

namespace SandpileBall

variable {ι : Type*} [Fintype ι]

section Kernel

variable {C : ι → ι → ℝ} {ρ : ℝ}

/-- **Maximum principle for a kernel.** If `C ≥ 0` has row sums at most `ρ`, `0 ≤ α`, `α ρ < 1`
and `h ≤ α C h` entrywise, then `h ≤ 0`. -/
theorem le_zero_of_le_kernel_mul {α : ℝ} {h : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hα : 0 ≤ α) (hαρ : α * ρ < 1)
    (hh : ∀ i, h i ≤ α * ∑ l, C i l * h l) (i : ι) : h i ≤ 0 := by
  obtain ⟨k, -, hk⟩ := exists_max_image univ h ⟨i, mem_univ i⟩
  by_contra hi
  have hpos : 0 < h k := (lt_of_not_ge hi).trans_le (hk i (mem_univ i))
  have hle : h k ≤ α * ρ * h k :=
    calc h k ≤ α * ∑ l, C k l * h l := hh k
      _ ≤ α * ∑ l, C k l * h k :=
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hk l (mem_univ l)) (hC k l)) hα
      _ = α * (∑ l, C k l) * h k := by rw [← sum_mul, mul_assoc]
      _ ≤ α * ρ * h k := by gcongr; exact hrow k
  nlinarith

/-- **A priori estimate.** Let `C ≥ 0` have row sums at most `ρ` and let `c ≥ 0` satisfy
`C c ≤ ρ c`. If `|g| ≤ α C |g| + β c` entrywise, where `α, β ≥ 0` and `2 α ρ ≤ 1`, then
`|g| ≤ 2 β c`. -/
theorem abs_le_two_mul_of_abs_le_kernel_mul {α β : ℝ} {c g : ι → ℝ} (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hc : ∀ i, 0 ≤ c i) (hCc : ∀ i, ∑ l, C i l * c l ≤ ρ * c i)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαρ : 2 * α * ρ ≤ 1)
    (hg : ∀ i, |g i| ≤ α * ∑ l, C i l * |g l| + β * c i) (i : ι) :
    |g i| ≤ 2 * β * c i := by
  have key : ∀ k, |g k| - 2 * β * c k ≤ α * ∑ l, C k l * (|g l| - 2 * β * c l) := by
    intro k
    have hsplit : ∑ l, C k l * (|g l| - 2 * β * c l) =
        ∑ l, C k l * |g l| - 2 * β * ∑ l, C k l * c l := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by ring
    have hcomp : 2 * α * β * ∑ l, C k l * c l ≤ β * c k :=
      calc 2 * α * β * ∑ l, C k l * c l ≤ 2 * α * β * (ρ * c k) := by
            gcongr
            exact hCc k
        _ = 2 * α * ρ * (β * c k) := by ring
        _ ≤ 1 * (β * c k) := by
            gcongr
            exact mul_nonneg hβ (hc k)
        _ = β * c k := one_mul _
    rw [hsplit]
    nlinarith [hg k]
  have := le_zero_of_le_kernel_mul hC hrow hα (by linarith) key i
  linarith

end Kernel

section DropSystem

variable [DecidableEq ι] {A : Matrix ι ι ℝ} {C : ι → ι → ℝ} {a η ρ : ℝ}

/-- The off-diagonal part of a row of `A`, against a nonnegative vector, is dominated by the
kernel. -/
private lemma sum_erase_abs_mul_le (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j) {x : ι → ℝ} (hx : ∀ l, 0 ≤ x l) (i : ι) :
    ∑ l ∈ univ.erase i, |A i l| * x l ≤ η * ∑ l, C i l * x l :=
  calc ∑ l ∈ univ.erase i, |A i l| * x l ≤ ∑ l ∈ univ.erase i, η * C i l * x l :=
        sum_le_sum fun l hl =>
          mul_le_mul_of_nonneg_right (hoff i l (ne_of_mem_erase hl).symm) (hx l)
    _ ≤ ∑ l, η * C i l * x l :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun l _ _ =>
          mul_nonneg (mul_nonneg hη (hC i l)) (hx l)
    _ = η * ∑ l, C i l * x l := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- A matrix whose diagonal dominates its kernel-bounded off-diagonal part is invertible. -/
theorem det_ne_zero_of_abs_le_kernel (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hdiag : ∀ i, a ≤ |A i i|)
    (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j) (hsmall : η * ρ < a) : A.det ≠ 0 := by
  refine det_ne_zero_of_sum_row_lt_diag fun k => ?_
  simp only [Real.norm_eq_abs]
  have hk := sum_erase_abs_mul_le hη hC hoff (x := fun _ => 1) (fun _ => zero_le_one) k
  simp only [mul_one] at hk
  calc ∑ j ∈ univ.erase k, |A k j| ≤ η * ∑ j, C k j := hk
    _ ≤ η * ρ := mul_le_mul_of_nonneg_left (hrow k) hη
    _ < a := hsmall
    _ ≤ |A k k| := hdiag k

/-- **Inverse of a drop system.** Let `|A i i| ≥ a > 0` and `|A i j| ≤ η C i j` for `i ≠ j`, where
the kernel `C ≥ 0` has row sums at most `ρ` and satisfies `∑ₗ C i l C l j ≤ ρ C i j`. If
`2 η ρ ≤ a`, then `A` is invertible and `|A⁻¹ i j - δ i j / A i i| ≤ 2 η / a² · C i j`. -/
theorem drop_system_inverse_bound (ha : 0 < a) (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j)
    (hsmall : 2 * η * ρ ≤ a) :
    IsUnit A.det ∧
      ∀ i j, |A⁻¹ i j - (1 : Matrix ι ι ℝ) i j / A i i| ≤ 2 * η / a ^ 2 * C i j := by
  have hdet : IsUnit A.det :=
    (det_ne_zero_of_abs_le_kernel hη hC hrow hdiag hoff (by linarith)).isUnit
  refine ⟨hdet, fun i j => ?_⟩
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAi : ∀ i, A i i ≠ 0 := fun i => abs_pos.mp (ha.trans_le (hdiag i))
  set E : ι → ι → ℝ := fun l m => A⁻¹ l m - (1 : Matrix ι ι ℝ) l m / A l l with hE
  -- the fixed point relation `E = -D⁻¹ N A⁻¹`
  have hrel : ∀ l, E l j * A l l = -∑ m ∈ univ.erase l, A l m * A⁻¹ m j := by
    intro l
    have h1 : ∑ m, A l m * A⁻¹ m j = (1 : Matrix ι ι ℝ) l j := by
      rw [← Matrix.mul_apply, hAinv]
    rw [← add_sum_erase _ _ (mem_univ l)] at h1
    simp only [hE]
    field_simp [hAi l]
    linarith
  -- the entrywise inequality `|E| ≤ (η / a) C |E| + (η / a²) C`
  have hineq : ∀ l, |E l j| ≤ η / a * ∑ m, C l m * |E m j| + η / a ^ 2 * C l j := by
    intro l
    have hx : ∀ m, |A⁻¹ m j| ≤ |E m j| + |(1 : Matrix ι ι ℝ) m j / A m m| := fun m => by
      simpa [hE] using abs_sub_le (A⁻¹ m j) ((1 : Matrix ι ι ℝ) m j / A m m) 0
    have hS : |∑ m ∈ univ.erase l, A l m * A⁻¹ m j| ≤
        η * ∑ m, C l m * (|E m j| + |(1 : Matrix ι ι ℝ) m j / A m m|) :=
      calc |∑ m ∈ univ.erase l, A l m * A⁻¹ m j|
          ≤ ∑ m ∈ univ.erase l, |A l m| * |A⁻¹ m j| := by
            simpa only [abs_mul] using
              abs_sum_le_sum_abs (fun m => A l m * A⁻¹ m j) (univ.erase l)
        _ ≤ ∑ m ∈ univ.erase l, |A l m| * (|E m j| + |(1 : Matrix ι ι ℝ) m j / A m m|) :=
            sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hx m) (abs_nonneg _)
        _ ≤ η * ∑ m, C l m * (|E m j| + |(1 : Matrix ι ι ℝ) m j / A m m|) :=
            sum_erase_abs_mul_le hη hC hoff (fun m => by positivity) l
    have hone : ∑ m, C l m * |(1 : Matrix ι ι ℝ) m j / A m m| ≤ C l j / a := by
      rw [sum_eq_single j (fun m _ hm => by simp [Matrix.one_apply_ne hm]) (by simp)]
      rw [Matrix.one_apply_eq, abs_div, abs_one, mul_one_div]
      exact div_le_div_of_nonneg_left (hC l j) ha (hdiag j)
    have hEl : |E l j| * |A l l| ≤
        η * ∑ m, C l m * |E m j| + η * (C l j / a) := by
      have hsum : ∑ m, C l m * (|E m j| + |(1 : Matrix ι ι ℝ) m j / A m m|) =
          ∑ m, C l m * |E m j| + ∑ m, C l m * |(1 : Matrix ι ι ℝ) m j / A m m| := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun _ _ => mul_add _ _ _
      rw [← abs_mul, hrel l, abs_neg]
      refine hS.trans ?_
      rw [hsum, mul_add]
      gcongr
    have hEa : |E l j| * a ≤ |E l j| * |A l l| :=
      mul_le_mul_of_nonneg_left (hdiag l) (abs_nonneg _)
    calc |E l j| = |E l j| * a / a := (mul_div_cancel_right₀ _ ha.ne').symm
      _ ≤ (η * ∑ m, C l m * |E m j| + η * (C l j / a)) / a := by
          gcongr
          exact hEa.trans hEl
      _ = η / a * ∑ m, C l m * |E m j| + η / a ^ 2 * C l j := by ring
  have key := abs_le_two_mul_of_abs_le_kernel_mul (C := C) (ρ := ρ) (c := fun l => C l j)
    (g := fun l => E l j) (α := η / a) (β := η / a ^ 2) hC hrow (fun l => hC l j)
    (fun l => hCC l j) (by positivity) (by positivity)
    (by rw [show 2 * (η / a) * ρ = 2 * η * ρ / a by ring, div_le_one ha]; exact hsmall)
    hineq i
  calc |A⁻¹ i j - (1 : Matrix ι ι ℝ) i j / A i i| = |E i j| := rfl
    _ ≤ 2 * (η / a ^ 2) * C i j := key
    _ = 2 * η / a ^ 2 * C i j := by ring

/-- **Inverse of a drop system, normalized kernel.** Let `|A i i| ≥ a > 0` and
`|A i j| ≤ ε C i j` for `i ≠ j`, where the kernel `C ≥ 0` has row sums at most `1` and satisfies
`C² ≤ C` entrywise. If `ε ≤ a / 2`, then `A` is invertible and
`|A⁻¹ i j - δ i j / A i i| ≤ (2 / a²) ε C i j`. -/
theorem drop_system_inverse {ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ 1) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ ε * C i j) (hεa : ε ≤ a / 2) :
    IsUnit A.det ∧
      ∀ i j, |A⁻¹ i j - (1 : Matrix ι ι ℝ) i j / A i i| ≤ 2 / a ^ 2 * ε * C i j := by
  obtain ⟨hdet, hbound⟩ := drop_system_inverse_bound (ρ := 1) ha hε hC hrow
    (fun i j => (hCC i j).trans_eq (one_mul _).symm) hdiag hoff (by linarith)
  exact ⟨hdet, fun i j => (hbound i j).trans_eq (by ring)⟩

/-- Under the hypotheses of `drop_system_inverse_bound`, the solution of `A z = v` differs from
`D⁻¹ v` by at most `2 η / a² · C |v|`. -/
theorem abs_inv_mulVec_sub_le (ha : 0 < a) (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j)
    (hsmall : 2 * η * ρ ≤ a) (v : ι → ℝ) (i : ι) :
    |(A⁻¹ *ᵥ v) i - v i / A i i| ≤ 2 * η / a ^ 2 * ∑ j, C i j * |v j| := by
  have hbound := (drop_system_inverse_bound ha hη hC hrow hCC hdiag hoff hsmall).2 i
  have hsplit : (A⁻¹ *ᵥ v) i - v i / A i i =
      ∑ j, (A⁻¹ i j - (1 : Matrix ι ι ℝ) i j / A i i) * v j := by
    simp only [Matrix.mulVec, dotProduct, sub_mul, sum_sub_distrib, div_mul_eq_mul_div,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, ← sum_div, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [hsplit, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound j) (abs_nonneg _)

/-- Under the hypotheses of `drop_system_inverse_bound`, `|A⁻¹ i j| ≤ δ i j / a + 2 η / a² · C i j`.
-/
theorem abs_inv_apply_le (ha : 0 < a) (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j)
    (hsmall : 2 * η * ρ ≤ a) (i j : ι) :
    |A⁻¹ i j| ≤ (1 : Matrix ι ι ℝ) i j / a + 2 * η / a ^ 2 * C i j := by
  have hbound := (drop_system_inverse_bound ha hη hC hrow hCC hdiag hoff hsmall).2 i j
  have hone : |(1 : Matrix ι ι ℝ) i j / A i i| ≤ (1 : Matrix ι ι ℝ) i j / a := by
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq, abs_div, abs_one]
      exact div_le_div_of_nonneg_left zero_le_one ha (hdiag i)
    · simp [Matrix.one_apply_ne hij]
  have := abs_sub_abs_le_abs_sub (A⁻¹ i j) ((1 : Matrix ι ι ℝ) i j / A i i)
  linarith

/-- Under the hypotheses of `drop_system_inverse_bound`, the rows of `A⁻¹` have absolute sums at
most `2 / a`. -/
theorem sum_abs_inv_apply_le (ha : 0 < a) (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j)
    (hsmall : 2 * η * ρ ≤ a) (i : ι) :
    ∑ j, |A⁻¹ i j| ≤ 2 / a := by
  calc ∑ j, |A⁻¹ i j| ≤ ∑ j, ((1 : Matrix ι ι ℝ) i j / a + 2 * η / a ^ 2 * C i j) :=
        sum_le_sum fun j _ => abs_inv_apply_le ha hη hC hrow hCC hdiag hoff hsmall i j
    _ = 1 / a + 2 * η / a ^ 2 * ∑ j, C i j := by
        rw [sum_add_distrib, ← mul_sum, ← sum_div]
        simp [Matrix.one_apply]
    _ ≤ 1 / a + 2 * η / a ^ 2 * ρ := by gcongr; exact hrow i
    _ ≤ 2 / a := by
        rw [show 2 * η / a ^ 2 * ρ = (2 * η * ρ) / a / a by ring, show 2 / a = 1 / a + a / a / a by
          rw [div_self ha.ne']; ring]
        gcongr

/-- Under the hypotheses of `drop_system_inverse_bound`, the inverse sandwiched between two copies
of the kernel is dominated by the kernel: `∑ₗ ∑ₘ C i l |A⁻¹ l m| C m j ≤ (2 ρ / a) C i j`. -/
theorem sum_kernel_mul_abs_inv_mul_kernel_le (ha : 0 < a) (hη : 0 ≤ η) (hC : ∀ i j, 0 ≤ C i j)
    (hrow : ∀ i, ∑ j, C i j ≤ ρ) (hCC : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j)
    (hdiag : ∀ i, a ≤ |A i i|) (hoff : ∀ i j, i ≠ j → |A i j| ≤ η * C i j)
    (hsmall : 2 * η * ρ ≤ a) (i j : ι) :
    ∑ l, ∑ m, C i l * |A⁻¹ l m| * C m j ≤ 2 * ρ / a * C i j := by
  have hρ : 0 ≤ ρ := (sum_nonneg fun j _ => hC i j).trans (hrow i)
  set k := 2 * η / a ^ 2 with hk
  have hk0 : 0 ≤ k := by positivity
  calc ∑ l, ∑ m, C i l * |A⁻¹ l m| * C m j
      ≤ ∑ l, ∑ m, C i l * ((1 : Matrix ι ι ℝ) l m / a + k * C l m) * C m j :=
        sum_le_sum fun l _ => sum_le_sum fun m _ =>
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (abs_inv_apply_le ha hη hC hrow hCC hdiag hoff hsmall l m)
              (hC i l)) (hC m j)
    _ = (∑ l, C i l * C l j) / a + k * ∑ l, C i l * ∑ m, C l m * C m j := by
        simp only [mul_add, add_mul, sum_add_distrib, mul_sum, sum_div]
        congr 1
        · refine sum_congr rfl fun l _ => ?_
          rw [sum_eq_single l (fun m _ hm => by simp [Matrix.one_apply_ne hm.symm]) (by simp)]
          rw [Matrix.one_apply_eq]
          ring
        · exact sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring
    _ ≤ ρ * C i j / a + k * ∑ l, C i l * (ρ * C l j) := by
        gcongr with l
        · exact hCC i j
        · exact hC i l
        · exact hCC l j
    _ = ρ / a * C i j + k * ρ * ∑ l, C i l * C l j := by
        rw [mul_sum, mul_sum]
        congr 1
        · ring
        · exact sum_congr rfl fun l _ => by ring
    _ ≤ ρ / a * C i j + k * ρ * (ρ * C i j) := by
        gcongr
        exact hCC i j
    _ ≤ ρ / a * C i j + ρ / a * C i j := by
        have hkρ : k * ρ ≤ 1 / a := by
          rw [hk, show 2 * η / a ^ 2 * ρ = 2 * η * ρ / a / a by ring]
          gcongr
          exact div_le_one_of_le₀ hsmall ha.le
        have : k * ρ * (ρ * C i j) ≤ 1 / a * (ρ * C i j) :=
          mul_le_mul_of_nonneg_right hkρ (mul_nonneg hρ (hC i j))
        linarith [show 1 / a * (ρ * C i j) = ρ / a * C i j by ring]
    _ = 2 * ρ / a * C i j := by ring

end DropSystem

section RowNorm

/-- The absolute row sums of a product are at most the products of the absolute row sums. -/
theorem sum_abs_mul_apply_le {X Y : Matrix ι ι ℝ} {R S : ℝ} (hX : ∀ i, ∑ j, |X i j| ≤ R)
    (hY : ∀ i, ∑ j, |Y i j| ≤ S) (i : ι) : ∑ j, |(X * Y) i j| ≤ R * S := by
  have hS : 0 ≤ S := (sum_nonneg fun _ _ => abs_nonneg _).trans (hY i)
  calc ∑ j, |(X * Y) i j| ≤ ∑ j, ∑ k, |X i k| * |Y k j| := by
        refine sum_le_sum fun j _ => ?_
        rw [Matrix.mul_apply]
        simpa only [abs_mul] using abs_sum_le_sum_abs (fun k => X i k * Y k j) univ
    _ = ∑ k, |X i k| * ∑ j, |Y k j| := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ k, |X i k| * S := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hY k) (abs_nonneg _)
    _ = (∑ k, |X i k|) * S := (sum_mul _ _ _).symm
    _ ≤ R * S := mul_le_mul_of_nonneg_right (hX i) hS

/-- **Difference of two inverses.** If `A` and `A'` are invertible, the rows of `A⁻¹` and `A'⁻¹`
have absolute sums at most `R` and `R'`, and those of `A' - A` at most `S`, then the rows of
`A⁻¹ - A'⁻¹` have absolute sums at most `R S R'`. -/
theorem sum_abs_inv_sub_inv_apply_le [DecidableEq ι] {A A' : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (hA' : IsUnit A'.det) {R R' S : ℝ} (hR : ∀ i, ∑ j, |A⁻¹ i j| ≤ R)
    (hR' : ∀ i, ∑ j, |A'⁻¹ i j| ≤ R') (hS : ∀ i, ∑ j, |(A' - A) i j| ≤ S) (i : ι) :
    ∑ j, |(A⁻¹ - A'⁻¹) i j| ≤ R * S * R' := by
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det A).mpr hA)
    ((Matrix.isUnit_iff_isUnit_det A').mpr hA'))]
  exact sum_abs_mul_apply_le (sum_abs_mul_apply_le hR hS) hR' i

end RowNorm

end SandpileBall
