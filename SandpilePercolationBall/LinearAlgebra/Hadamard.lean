import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Hadamard's inequality and integer solutions of linear systems

*Hadamard's inequality.* The absolute value of the determinant of a real square matrix is at
most the product of the Euclidean norms of its rows. This is the bound
`|o.volumeForm v| ≤ ∏ i, ‖v i‖` of Mathlib (`Orientation.abs_volumeForm_apply_le`, proved with
the Gram–Schmidt process), read in the standard orthonormal basis of `EuclideanSpace ℝ ι`.

*Cramer's rule over the integers.* If `A` is an integer matrix and `b` an integer vector, every
solution `x` of `A x = b` in a commutative ring satisfies `det A • x = cramer A b`, an integer
vector. In an ordered field, a nonzero integer combination of the entries of `x` is therefore at
least `1 / |det A|` in absolute value.

## Main statements

* `SandpileBall.abs_det_le_prod_norm_rows`: `|det A| ≤ ∏ i, ‖row i‖₂`.
* `SandpileBall.abs_det_le_prod_sqrt_sum_sq`, `SandpileBall.det_sq_le_prod_sum_sq`: the same
  bound with explicit sums of squares.
* `SandpileBall.abs_det_le_pow_of_sum_sq_le`, `SandpileBall.abs_det_int_le_pow_of_sum_sq_le`: if
  every row has squared Euclidean norm at most `c ^ 2`, then `|det A| ≤ c ^ n`.
* `SandpileBall.det_smul_eq_cramer`, `SandpileBall.exists_int_mul_eq_of_cramer`: a solution of an
  integer linear system, multiplied by the determinant, is an integer vector.
* `SandpileBall.one_le_abs_det_mul_abs_sum`: a nonzero integer combination of the entries of
  such a solution has absolute value at least `1 / |det A|`.
-/

namespace SandpileBall

open Matrix Finset Module

/-! ### Hadamard's inequality -/

section Hadamard

/-- **Hadamard's inequality** for matrices indexed by `Fin n`. -/
theorem abs_det_le_prod_norm_rows_fin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |A.det| ≤ ∏ i, ‖WithLp.toLp 2 (A i)‖ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin n)) = n) := ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin n) ℝ
  set o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) := b.toBasis.orientation
  have h := o.abs_volumeForm_apply_le fun i => WithLp.toLp 2 (A i)
  rw [o.volumeForm_robust' b] at h
  refine le_of_eq_of_le ?_ h
  rw [Basis.det_apply, ← det_transpose A]
  congr 2

/-- The Euclidean norm of a row, as a square root of a sum of squares. -/
theorem norm_toLp_eq_sqrt_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ‖WithLp.toLp 2 v‖ = √(∑ j, v j ^ 2) := by
  simp [EuclideanSpace.norm_eq]

/-- **Hadamard's inequality.** The absolute value of the determinant of a real square matrix is
at most the product of the Euclidean norms `√(∑ j, A i j ^ 2)` of its rows. -/
theorem abs_det_le_prod_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : |A.det| ≤ ∏ i, √(∑ j, A i j ^ 2) := by
  set e := Fintype.equivFin ι
  have h := abs_det_le_prod_norm_rows_fin (reindex e e A)
  rw [det_reindex_self] at h
  refine h.trans_eq ?_
  simp_rw [norm_toLp_eq_sqrt_sum_sq, reindex_apply, submatrix_apply]
  rw [← e.symm.prod_comp fun i => √(∑ j, A i j ^ 2)]
  congr 1
  ext i
  rw [← e.symm.sum_comp fun j => A (e.symm i) j ^ 2]

/-- **Hadamard's inequality**, with the rows viewed in `EuclideanSpace ℝ ι`. -/
theorem abs_det_le_prod_norm_rows {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det| ≤ ∏ i, ‖WithLp.toLp 2 (A i)‖ := by
  simpa only [norm_toLp_eq_sqrt_sum_sq] using abs_det_le_prod_sqrt_sum_sq A

/-- **Hadamard's inequality**, squared form: `det A ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2`. -/
theorem det_sq_le_prod_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_det_le_prod_sqrt_sum_sq A) 2
  rwa [sq_abs, ← prod_pow, prod_congr rfl fun i _ =>
    Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg (A i j))] at h

/-- **Hadamard's inequality** for integer matrices, squared form. -/
theorem det_sq_le_prod_sum_sq_int {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) :
    A.det ^ 2 ≤ ∏ i, ∑ j, A i j ^ 2 := by
  have h := det_sq_le_prod_sum_sq (A.map (Int.cast : ℤ → ℝ))
  simp only [← Int.cast_det, map_apply] at h
  exact_mod_cast h

/-- If every row of a real square matrix has squared Euclidean norm at most `c ^ 2`, then
`|det A| ≤ c ^ n`. -/
theorem abs_det_le_pow_of_sum_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i, ∑ j, A i j ^ 2 ≤ c ^ 2) :
    |A.det| ≤ c ^ Fintype.card ι := by
  calc |A.det| ≤ ∏ i, √(∑ j, A i j ^ 2) := abs_det_le_prod_sqrt_sum_sq A
    _ ≤ ∏ _i : ι, c := prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ =>
        (Real.sqrt_le_left hc).2 (hA i)
    _ = c ^ Fintype.card ι := by rw [prod_const, card_univ]

/-- If every row of an integer square matrix has squared Euclidean norm at most `c ^ 2`, then
`|det A| ≤ c ^ n`. -/
theorem abs_det_int_le_pow_of_sum_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {c : ℕ} (hA : ∀ i, ∑ j, A i j ^ 2 ≤ (c : ℤ) ^ 2) :
    |A.det| ≤ (c : ℤ) ^ Fintype.card ι := by
  have h := abs_det_le_pow_of_sum_sq_le (A := A.map (Int.cast : ℤ → ℝ)) (Nat.cast_nonneg c)
    fun i => by
      simp only [map_apply]
      exact_mod_cast hA i
  rw [← Int.cast_det] at h
  exact_mod_cast h

end Hadamard

/-! ### Cramer's rule over the integers -/

section Cramer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Cramer's rule over the integers.** If `A` is an integer matrix, `b` an integer vector and
`x` a solution of `A x = b` in a commutative ring `R`, then `det A • x` is the integer vector
`cramer A b`. -/
theorem det_smul_eq_cramer {R : Type*} [CommRing R] (A : Matrix ι ι ℤ) (b : ι → ℤ)
    {x : ι → R} (hx : A.map (Int.cast : ℤ → R) *ᵥ x = fun i => (b i : R)) :
    (A.det : R) • x = fun i => (cramer A b i : R) := by
  set f := Int.castRingHom R
  have hA : A.map (Int.cast : ℤ → R) = f.mapMatrix A := rfl
  have hdet : (A.det : R) = (f.mapMatrix A).det := RingHom.map_det f A
  calc (A.det : R) • x = ((f.mapMatrix A).det • (1 : Matrix ι ι R)) *ᵥ x := by
        rw [smul_mulVec, one_mulVec, hdet]
    _ = (f.mapMatrix A).adjugate *ᵥ (f.mapMatrix A *ᵥ x) := by
        rw [← adjugate_mul, mulVec_mulVec]
    _ = f.mapMatrix A.adjugate *ᵥ fun i => f (b i) := by
        rw [← hA, hx, RingHom.map_adjugate]
        rfl
    _ = fun i => (cramer A b i : R) := by
        rw [cramer_eq_adjugate_mulVec]
        funext i
        exact (RingHom.map_mulVec f A.adjugate b i).symm

/-- **Cramer's rule over the integers**, existential form: the entries of a solution of an
integer linear system, multiplied by the determinant, are integers. -/
theorem exists_int_mul_eq_of_cramer {R : Type*} [CommRing R] (A : Matrix ι ι ℤ) (b : ι → ℤ)
    {x : ι → R} (hx : A.map (Int.cast : ℤ → R) *ᵥ x = fun i => (b i : R)) :
    ∃ z : ι → ℤ, ∀ i, (A.det : R) * x i = z i :=
  ⟨cramer A b, fun i => congrFun (det_smul_eq_cramer A b hx) i⟩

/-- A nonzero integer combination `∑ i, c i * x i` of the entries of a solution of an integer
linear system `A x = b` with `det A ≠ 0` has absolute value at least `1 / |det A|`. -/
theorem one_le_abs_det_mul_abs_sum {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix ι ι ℤ) (hA : A.det ≠ 0) (b : ι → ℤ) {x : ι → K}
    (hx : A.map (Int.cast : ℤ → K) *ᵥ x = fun i => (b i : K)) (c : ι → ℤ)
    (hne : ∑ i, (c i : K) * x i ≠ 0) :
    1 ≤ |(A.det : K)| * |∑ i, (c i : K) * x i| := by
  obtain ⟨z, hz⟩ := exists_int_mul_eq_of_cramer A b hx
  have hsum : (A.det : K) * ∑ i, (c i : K) * x i = ((∑ i, c i * z i : ℤ) : K) := by
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_mul, ← hz i]
    ring
  rw [← abs_mul, hsum]
  have hne' : (∑ i, c i * z i : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, mul_eq_zero, Int.cast_eq_zero] at hsum
    exact hsum.elim hA hne
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hne'

end Cramer

end SandpileBall
