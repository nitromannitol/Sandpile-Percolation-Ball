import SandpilePercolationBall.LinearAlgebra.DropSystem
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Perturbation bounds for the drop system

Let `ι` be a finite set of positions (bonds), `K` the matrix of mutual responses of the
positions in a reference graph and `σ i ∈ [-1, 1]` the conductance changes, `σ i = 0` at the
unchanged positions. The drops `z` after the change and the drops `w` before it satisfy, at
every position, the drop system

  `z i + ∑ⱼ K i j σ j z j = w i`,

whose matrix is `A = I + K diag σ` (`dropMatrix K σ`). The same system holds for vector-valued
drops (the increments of a coordinate lift) and, column by column, for the mixed kernel `K'` of
the changed graph, with right-hand side the corresponding column of `K`.

Assume the bypass bound `1 + K i i σ i ≥ a > 0` on the diagonal and `|K i j| ≤ P C i j` off the
diagonal, where the kernel `C ≥ 0` has row sums at most `ρ`, satisfies `C² ≤ ρ C` entrywise, and
`2 P ρ ≤ a`. By `drop_system_inverse_bound`, `A` is invertible with
`|A⁻¹ i j - δ i j / A i i| ≤ 2 P / a² · C i j`. Moreover the column `j` of `A` is the unit vector
when `σ j = 0`, so the error vanishes on unchanged columns. Hence, at an unchanged position `i`,

* `‖z i - w i‖ ≤ 2 P / a² ∑_{σ j ≠ 0} C i j ‖w j‖ ≤ 2 P ρ / a² · max_{σ j ≠ 0} ‖w j‖`;
* `|K' i j - K i j| ≤ 2 P² ρ / a² · C i j` if also `σ j = 0`: the intermediate positions are
  changed, hence differ from `j`, and `|K l j| ≤ P C l j` for them.

## Main definitions

* `SandpileBall.dropMatrix K σ`: the matrix `I + K diag σ`.
* `SandpileBall.IsDropSystemBound K σ C a P ρ`: the hypotheses of the perturbation bounds.

## Main statements

* `SandpileBall.eq_sum_inv_smul_of_sum_smul_eq`: solutions of an invertible system.
* `SandpileBall.inv_dropMatrix_apply_of_eq_zero`: unchanged columns of the inverse.
* `SandpileBall.IsDropSystemBound.norm_sub_inv_smul_le`: the solution is the rescaled
  right-hand side up to a kernel error carried by the changed positions.
* `SandpileBall.IsDropSystemBound.norm_drop_sub_le`: the drops at an unchanged position move
  by at most `2 P ρ / a² · M`.
* `SandpileBall.IsDropSystemBound.abs_kernel_sub_le`: the kernel between unchanged positions
  moves by at most `2 P² ρ / a² · C i j`.
-/

open Finset

namespace SandpileBall

variable {ι : Type*}

/-- The matrix `I + K diag σ` of the drop system. -/
def dropMatrix [DecidableEq ι] (K : ι → ι → ℝ) (σ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (1 : Matrix ι ι ℝ) i j + K i j * σ j

section Basic

variable [DecidableEq ι] {K : ι → ι → ℝ} {σ : ι → ℝ}

lemma dropMatrix_apply (i j : ι) : dropMatrix K σ i j = (1 : Matrix ι ι ℝ) i j + K i j * σ j :=
  rfl

lemma dropMatrix_apply_self (i : ι) : dropMatrix K σ i i = 1 + K i i * σ i := by
  rw [dropMatrix_apply, Matrix.one_apply_eq]

lemma dropMatrix_apply_of_ne {i j : ι} (hij : i ≠ j) : dropMatrix K σ i j = K i j * σ j := by
  rw [dropMatrix_apply, Matrix.one_apply_ne hij, zero_add]

variable [Fintype ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Row `i` of the drop system: `∑ⱼ A i j z j = z i + ∑ⱼ K i j σ j z j`. -/
lemma sum_dropMatrix_smul (z : ι → E) (i : ι) :
    ∑ j, dropMatrix K σ i j • z j = z i + ∑ j, (K i j * σ j) • z j := by
  simp only [dropMatrix_apply, add_smul, sum_add_distrib, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Solutions of an invertible system.** If `det A` is a unit and `∑ⱼ A i j z j = w i` for all
`i`, then `z i = ∑ⱼ A⁻¹ i j w j`. -/
theorem eq_sum_inv_smul_of_sum_smul_eq {A : Matrix ι ι ℝ} (hA : IsUnit A.det) {z w : ι → E}
    (h : ∀ i, ∑ j, A i j • z j = w i) (i : ι) : z i = ∑ j, A⁻¹ i j • w j := by
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA
  simp_rw [← h, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, ← Matrix.mul_apply, hinv]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ↓reduceIte]

/-- **Unchanged columns.** If `σ j = 0`, the column `j` of `I + K diag σ` is the unit vector, and
so is the column `j` of its inverse. -/
theorem inv_dropMatrix_apply_of_eq_zero (hA : IsUnit (dropMatrix K σ).det) {j : ι} (hj : σ j = 0)
    (i : ι) : (dropMatrix K σ)⁻¹ i j = (1 : Matrix ι ι ℝ) i j := by
  have hcol : ∀ l, dropMatrix K σ l j = (1 : Matrix ι ι ℝ) l j := fun l => by
    rw [dropMatrix_apply, hj, mul_zero, add_zero]
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul (dropMatrix K σ) hA) i) j
  rw [Matrix.mul_apply] at h
  simp_rw [hcol, ← Matrix.mul_apply, Matrix.mul_one] at h
  exact h

end Basic

/-- **Hypotheses of the perturbation bounds.** For the drop system `I + K diag σ`: conductance
changes `|σ i| ≤ 1`, the bypass bound `a ≤ 1 + K i i σ i` on the diagonal with `a > 0`, the
off-diagonal bound `|K i j| ≤ P C i j` with `P ≥ 0`, a kernel `C ≥ 0` with row sums at most `ρ`
and `∑ₗ C i l C l j ≤ ρ C i j`, and the smallness condition `2 P ρ ≤ a`. -/
structure IsDropSystemBound [Fintype ι] (K : ι → ι → ℝ) (σ : ι → ℝ) (C : ι → ι → ℝ)
    (a P ρ : ℝ) : Prop where
  pos : 0 < a
  nonneg : 0 ≤ P
  abs_sigma_le : ∀ i, |σ i| ≤ 1
  le_diag : ∀ i, a ≤ 1 + K i i * σ i
  abs_off_le : ∀ i j, i ≠ j → |K i j| ≤ P * C i j
  kernel_nonneg : ∀ i j, 0 ≤ C i j
  row_le : ∀ i, ∑ j, C i j ≤ ρ
  comp_le : ∀ i j, ∑ l, C i l * C l j ≤ ρ * C i j
  small : 2 * P * ρ ≤ a

namespace IsDropSystemBound

variable [Fintype ι] {K : ι → ι → ℝ} {σ : ι → ℝ} {C : ι → ι → ℝ} {a P ρ : ℝ}
  (h : IsDropSystemBound K σ C a P ρ)
include h

section Inverse

variable [DecidableEq ι]

lemma le_abs_dropMatrix_self (i : ι) : a ≤ |dropMatrix K σ i i| := by
  rw [dropMatrix_apply_self]
  exact (h.le_diag i).trans (le_abs_self _)

lemma abs_dropMatrix_le {i j : ι} (hij : i ≠ j) : |dropMatrix K σ i j| ≤ P * C i j := by
  rw [dropMatrix_apply_of_ne hij, abs_mul]
  calc |K i j| * |σ j| ≤ |K i j| * 1 :=
        mul_le_mul_of_nonneg_left (h.abs_sigma_le j) (abs_nonneg _)
    _ ≤ P * C i j := by
        rw [mul_one]
        exact h.abs_off_le i j hij

/-- The drop system is invertible, and its inverse is the inverse of its diagonal up to
`2 P / a² · C`. -/
theorem inverse_bound :
    IsUnit (dropMatrix K σ).det ∧ ∀ i j,
      |(dropMatrix K σ)⁻¹ i j - (1 : Matrix ι ι ℝ) i j / dropMatrix K σ i i| ≤
        2 * P / a ^ 2 * C i j :=
  drop_system_inverse_bound h.pos h.nonneg h.kernel_nonneg h.row_le h.comp_le
    h.le_abs_dropMatrix_self (fun _ _ hij => h.abs_dropMatrix_le hij) h.small

lemma isUnit_det : IsUnit (dropMatrix K σ).det :=
  h.inverse_bound.1

/-- The error `A⁻¹ i j - δ i j / A i i` vanishes on unchanged columns. -/
lemma inv_sub_eq_zero {j : ι} (hj : σ j = 0) (i : ι) :
    (dropMatrix K σ)⁻¹ i j - (1 : Matrix ι ι ℝ) i j / dropMatrix K σ i i = 0 := by
  rw [inv_dropMatrix_apply_of_eq_zero h.isUnit_det hj]
  rcases eq_or_ne i j with rfl | hij
  · rw [dropMatrix_apply_self, hj, mul_zero, add_zero, div_one, sub_self]
  · rw [Matrix.one_apply_ne hij, zero_div, sub_zero]

end Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The drops after the change.** If `z i + ∑ⱼ K i j σ j z j = w i` for all `i`, then
`‖z i - (1 + K i i σ i)⁻¹ w i‖ ≤ 2 P / a² ∑_{σ j ≠ 0} C i j ‖w j‖`. -/
theorem norm_sub_inv_smul_le {z w : ι → E} (hzw : ∀ i, z i + ∑ j, (K i j * σ j) • z j = w i)
    (i : ι) :
    ‖z i - (1 + K i i * σ i)⁻¹ • w i‖ ≤
      2 * P / a ^ 2 * ∑ j with σ j ≠ 0, C i j * ‖w j‖ := by
  classical
  set A := dropMatrix K σ with hAdef
  set Er : ι → ℝ := fun j => A⁻¹ i j - (1 : Matrix ι ι ℝ) i j / A i i with hEr
  have hz := eq_sum_inv_smul_of_sum_smul_eq h.isUnit_det
    (fun l => (sum_dropMatrix_smul z l).trans (hzw l)) i
  have hdiag : ∑ j, ((1 : Matrix ι ι ℝ) i j / A i i) • w j = (1 + K i i * σ i)⁻¹ • w i := by
    rw [sum_eq_single i (fun j _ hj => by rw [Matrix.one_apply_ne hj.symm, zero_div, zero_smul])
      (by simp), Matrix.one_apply_eq, one_div, hAdef, dropMatrix_apply_self]
  have hsplit : z i - (1 + K i i * σ i)⁻¹ • w i = ∑ j with σ j ≠ 0, Er j • w j := by
    rw [hz, ← hdiag, ← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · rw [hEr, sub_smul]
    · rw [not_not] at hj
      have := h.inv_sub_eq_zero hj i
      rw [← sub_smul, this, zero_smul]
  rw [hsplit, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_smul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.inverse_bound.2 i j) (norm_nonneg _)

/-- **Drops at an unchanged position.** If `z i + ∑ⱼ K i j σ j z j = w i` for all `i`,
`‖w j‖ ≤ M` at the changed positions and `σ i = 0`, then `‖z i - w i‖ ≤ 2 P ρ / a² · M`. -/
theorem norm_drop_sub_le {z w : ι → E} (hzw : ∀ i, z i + ∑ j, (K i j * σ j) • z j = w i)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ j, σ j ≠ 0 → ‖w j‖ ≤ M) {i : ι} (hi : σ i = 0) :
    ‖z i - w i‖ ≤ 2 * P * ρ / a ^ 2 * M := by
  have key := h.norm_sub_inv_smul_le hzw i
  rw [hi, mul_zero, add_zero, inv_one, one_smul] at key
  have ha : 0 ≤ 2 * P / a ^ 2 := div_nonneg (mul_nonneg zero_le_two h.nonneg) (sq_nonneg _)
  calc ‖z i - w i‖ ≤ 2 * P / a ^ 2 * ∑ j with σ j ≠ 0, C i j * ‖w j‖ := key
    _ ≤ 2 * P / a ^ 2 * (ρ * M) := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        calc ∑ j with σ j ≠ 0, C i j * ‖w j‖ ≤ ∑ j with σ j ≠ 0, C i j * M :=
              sum_le_sum fun j hj =>
                mul_le_mul_of_nonneg_left (hM j (mem_filter.1 hj).2) (h.kernel_nonneg i j)
          _ ≤ ∑ j, C i j * M :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
                mul_nonneg (h.kernel_nonneg i j) hM₀
          _ = (∑ j, C i j) * M := (sum_mul _ _ _).symm
          _ ≤ ρ * M := mul_le_mul_of_nonneg_right (h.row_le i) hM₀
    _ = 2 * P * ρ / a ^ 2 * M := by ring

/-- **Drops at an unchanged position, scalar version.** -/
theorem abs_drop_sub_le {z w : ι → ℝ} (hzw : ∀ i, z i + ∑ j, K i j * σ j * z j = w i) {M : ℝ}
    (hM₀ : 0 ≤ M) (hM : ∀ j, σ j ≠ 0 → |w j| ≤ M) {i : ι} (hi : σ i = 0) :
    |z i - w i| ≤ 2 * P * ρ / a ^ 2 * M :=
  h.norm_drop_sub_le (E := ℝ) (fun l => by simpa only [smul_eq_mul] using hzw l) hM₀ hM hi

/-- **The kernel between unchanged positions.** If the kernel `K'` of the changed graph satisfies
`K' i j + ∑ₗ K i l σ l K' l j = K i j` for all `i, j`, then for `σ i = σ j = 0`,
`|K' i j - K i j| ≤ 2 P² ρ / a² · C i j`. -/
theorem abs_kernel_sub_le {K' : ι → ι → ℝ}
    (hK' : ∀ i j, K' i j + ∑ l, K i l * σ l * K' l j = K i j) {i j : ι} (hi : σ i = 0)
    (hj : σ j = 0) : |K' i j - K i j| ≤ 2 * P ^ 2 * ρ / a ^ 2 * C i j := by
  have key := h.norm_sub_inv_smul_le (E := ℝ) (z := fun l => K' l j) (w := fun l => K l j)
    (fun l => by simpa only [smul_eq_mul] using hK' l j) i
  rw [hi, mul_zero, add_zero, inv_one, one_smul] at key
  have ha : 0 ≤ 2 * P / a ^ 2 := div_nonneg (mul_nonneg zero_le_two h.nonneg) (sq_nonneg _)
  calc |K' i j - K i j| ≤ 2 * P / a ^ 2 * ∑ l with σ l ≠ 0, C i l * ‖K l j‖ := key
    _ ≤ 2 * P / a ^ 2 * (P * (ρ * C i j)) := by
        refine mul_le_mul_of_nonneg_left ?_ ha
        calc ∑ l with σ l ≠ 0, C i l * ‖K l j‖ ≤ ∑ l with σ l ≠ 0, C i l * (P * C l j) :=
              sum_le_sum fun l hl => by
                have hlj : l ≠ j := fun hlj => (mem_filter.1 hl).2 (hlj ▸ hj)
                rw [Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_left (h.abs_off_le l j hlj) (h.kernel_nonneg i l)
          _ ≤ ∑ l, C i l * (P * C l j) :=
              sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun l _ _ =>
                mul_nonneg (h.kernel_nonneg i l) (mul_nonneg h.nonneg (h.kernel_nonneg l j))
          _ = P * ∑ l, C i l * C l j := by
              rw [mul_sum]
              exact sum_congr rfl fun l _ => by ring
          _ ≤ P * (ρ * C i j) := mul_le_mul_of_nonneg_left (h.comp_le i j) h.nonneg
    _ = 2 * P ^ 2 * ρ / a ^ 2 * C i j := by ring

end IsDropSystemBound

end SandpileBall
