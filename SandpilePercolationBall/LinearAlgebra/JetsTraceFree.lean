import SandpilePercolationBall.Lattice.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A bounded right inverse of `H ↦ H v` on trace-free symmetric matrices

Section 4.3 of the proof, display `(jets)`: for a unit vector `v ∈ ℝ^d`, `d ≥ 2`, the map
`H ↦ H v` from trace-free symmetric matrices to `ℝ^d` has a right inverse of operator norm at
most `3`. Matrices act on `ℝ^d` through `Matrix.toEuclideanLin`, and the operator norm refers to
the Euclidean norm.

With `c = 1 / (d - 1)`, the right inverse is
`T(w) = w vᵀ + v wᵀ - ⟪v, w⟫ ((1 - c) v vᵀ + c I)` (`traceFreeRightInv d v w`). It is symmetric,
`T(w) v = w + ⟪w, v⟫ v - ⟪v, w⟫ ((1 - c) v + c v) = w`, its trace is
`2 ⟪v, w⟫ - ⟪v, w⟫ ((1 - c) + c d) = ⟪v, w⟫ (1 - c (d - 1)) = 0`, and since `0 ≤ c ≤ 1`,
`|T(w) X| ≤ |w| |X| + |w| |X| + |w| ((1 - c) |X| + c |X|) = 3 |w| |X|`.

## Main definitions

* `traceFreeUnitBall d`: the trace-free symmetric matrices of operator norm at most one.
* `traceFreeRightInv d v w`: the matrix `T(w)` above.

## Main results

* `exists_rightInverse_traceFree`: the right inverse, as a linear map.
* `exists_mem_traceFreeUnitBall_apply_eq`: for every `Δ ∈ ℝ^d` and `|w| ≤ 1` there is `H` in
  `traceFreeUnitBall d` with `H Δ = (|Δ| / 3) w`.
-/

open Matrix InnerProductSpace WithLp

namespace SandpileBall

variable {d : ℕ}

/-- The trace-free symmetric `d × d` matrices whose operator norm on `ℝ^d` is at most one. -/
def traceFreeUnitBall (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {H | H.IsSymm ∧ H.trace = 0 ∧ ∀ X : Space d, ‖H.toEuclideanLin X‖ ≤ ‖X‖}

theorem zero_mem_traceFreeUnitBall : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ traceFreeUnitBall d :=
  ⟨isSymm_zero, trace_zero _ _, fun X => by simp⟩

theorem real_inner_eq_ofLp_dotProduct (X Y : Space d) : ⟪X, Y⟫_ℝ = ofLp X ⬝ᵥ ofLp Y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The rank-one matrix `u vᵀ` acts as `X ↦ ⟪v, X⟫ u`. -/
theorem toEuclideanLin_vecMulVec (u v X : Space d) :
    (vecMulVec (ofLp u) (ofLp v)).toEuclideanLin X = ⟪v, X⟫_ℝ • u := by
  rw [toLpLin_apply, vecMulVec_mulVec, real_inner_eq_ofLp_dotProduct, op_smul_eq_smul,
    WithLp.toLp_smul, toLp_ofLp]

theorem toEuclideanLin_one_apply (X : Space d) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin X = X := by
  rw [toLpLin_apply, one_mulVec, toLp_ofLp]

/-- The matrix `w vᵀ + v wᵀ - ⟪v, w⟫ ((1 - c) v vᵀ + c I)` with `c = 1 / (d - 1)`. For a unit
vector `v` and `d ≥ 2` it is trace-free and symmetric and maps `v` to `w`. -/
noncomputable def traceFreeRightInv (d : ℕ) (v w : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  vecMulVec (ofLp w) (ofLp v) + vecMulVec (ofLp v) (ofLp w) -
    ⟪v, w⟫_ℝ • ((1 - ((d : ℝ) - 1)⁻¹) • vecMulVec (ofLp v) (ofLp v) +
      ((d : ℝ) - 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem toEuclideanLin_traceFreeRightInv (v w X : Space d) :
    (traceFreeRightInv d v w).toEuclideanLin X = ⟪v, X⟫_ℝ • w + ⟪w, X⟫_ℝ • v -
      ⟪v, w⟫_ℝ • ((1 - ((d : ℝ) - 1)⁻¹) • (⟪v, X⟫_ℝ • v) + ((d : ℝ) - 1)⁻¹ • X) := by
  simp only [traceFreeRightInv, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, toEuclideanLin_vecMulVec, toEuclideanLin_one_apply]

theorem isSymm_traceFreeRightInv (v w : Space d) : (traceFreeRightInv d v w).IsSymm := by
  unfold traceFreeRightInv IsSymm
  simp only [transpose_add, transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
  abel

private theorem sub_one_ne_zero_of_two_le (hd : 2 ≤ d) : ((d : ℝ) - 1) ≠ 0 := by
  have : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

theorem trace_traceFreeRightInv (hd : 2 ≤ d) {v : Space d} (hv : ‖v‖ = 1) (w : Space d) :
    (traceFreeRightInv d v w).trace = 0 := by
  have hv' : ofLp v ⬝ᵥ ofLp v = 1 := by
    rw [← real_inner_eq_ofLp_dotProduct, real_inner_self_eq_norm_sq, hv, one_pow]
  have hd' := sub_one_ne_zero_of_two_le hd
  simp only [traceFreeRightInv, trace_add, trace_sub, trace_smul, trace_vecMulVec, trace_one,
    hv', Fintype.card_fin, smul_eq_mul, real_inner_eq_ofLp_dotProduct]
  rw [dotProduct_comm (ofLp v) (ofLp w)]
  field_simp
  ring

theorem toEuclideanLin_traceFreeRightInv_self {v : Space d} (hv : ‖v‖ = 1) (w : Space d) :
    (traceFreeRightInv d v w).toEuclideanLin v = w := by
  have hv' : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [toEuclideanLin_traceFreeRightInv, hv', real_inner_comm w v, one_smul, smul_smul,
    mul_one, ← add_smul, sub_add_cancel, one_smul, add_sub_cancel_right]

/-- **Operator norm of the right inverse.** For a unit vector `v` and `d ≥ 2`,
`|T(w) X| ≤ 3 |w| |X|`. -/
theorem norm_toEuclideanLin_traceFreeRightInv_le (hd : 2 ≤ d) {v : Space d} (hv : ‖v‖ = 1)
    (w X : Space d) : ‖(traceFreeRightInv d v w).toEuclideanLin X‖ ≤ 3 * ‖w‖ * ‖X‖ := by
  set c : ℝ := ((d : ℝ) - 1)⁻¹ with hc
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ c := inv_nonneg.2 (by linarith)
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h₁ : |⟪v, X⟫_ℝ| ≤ ‖X‖ := by
    simpa [hv] using abs_real_inner_le_norm v X
  have h₂ : |⟪w, X⟫_ℝ| ≤ ‖w‖ * ‖X‖ := abs_real_inner_le_norm w X
  have h₃ : |⟪v, w⟫_ℝ| ≤ ‖w‖ := by
    simpa [hv] using abs_real_inner_le_norm v w
  have h₄ : ‖(1 - c) • (⟪v, X⟫_ℝ • v) + c • X‖ ≤ ‖X‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - c), abs_of_nonneg hc0, hv, mul_one]
    nlinarith
  rw [toEuclideanLin_traceFreeRightInv]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, hv,
    mul_one]
  have h₅ : |⟪v, X⟫_ℝ| * ‖w‖ ≤ ‖X‖ * ‖w‖ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg w)
  have h₆ : |⟪v, w⟫_ℝ| * ‖(1 - c) • (⟪v, X⟫_ℝ • v) + c • X‖ ≤ ‖w‖ * ‖X‖ :=
    mul_le_mul h₃ h₄ (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- `T(w)` as a linear map of `w`. -/
noncomputable def traceFreeRightInvₗ (d : ℕ) (v : Space d) :
    Space d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toFun := traceFreeRightInv d v
  map_add' w₁ w₂ := by
    ext i j
    simp only [traceFreeRightInv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply,
      ofLp_add, Pi.add_apply, inner_add_right, smul_eq_mul]
    ring
  map_smul' t w := by
    ext i j
    simp only [traceFreeRightInv, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      vecMulVec_apply,
      ofLp_smul, Pi.smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply]
    ring

/-- **A bounded right inverse of `H ↦ H v`.** For `d ≥ 2` and a unit vector `v ∈ ℝ^d`, there is
a linear map `T` from `ℝ^d` to matrices such that every `T(w)` is symmetric and trace-free, with
`T(w) v = w` and operator norm at most `3 |w|`. -/
theorem exists_rightInverse_traceFree (hd : 2 ≤ d) {v : Space d} (hv : ‖v‖ = 1) :
    ∃ T : Space d →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ, ∀ w : Space d,
      (T w).IsSymm ∧ (T w).trace = 0 ∧ (T w).toEuclideanLin v = w ∧
        ∀ X : Space d, ‖(T w).toEuclideanLin X‖ ≤ 3 * ‖w‖ * ‖X‖ :=
  ⟨traceFreeRightInvₗ d v, fun w => ⟨isSymm_traceFreeRightInv v w,
    trace_traceFreeRightInv hd hv w, toEuclideanLin_traceFreeRightInv_self hv w,
    norm_toEuclideanLin_traceFreeRightInv_le hd hv w⟩⟩

/-- For `d ≥ 2`, every `Δ ∈ ℝ^d` and every `w` with `|w| ≤ 1`, some trace-free symmetric matrix
`H` of operator norm at most one maps `Δ` to `(|Δ| / 3) w`. -/
theorem exists_mem_traceFreeUnitBall_apply_eq (hd : 2 ≤ d) (Δ : Space d) {w : Space d}
    (hw : ‖w‖ ≤ 1) : ∃ H ∈ traceFreeUnitBall d, H.toEuclideanLin Δ = (‖Δ‖ / 3) • w := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · exact ⟨0, zero_mem_traceFreeUnitBall, by simp⟩
  have hn : 0 < ‖Δ‖ := norm_pos_iff.2 hΔ
  set v : Space d := ‖Δ‖⁻¹ • Δ with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hΔv : Δ = ‖Δ‖ • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  refine ⟨(1 / 3 : ℝ) • traceFreeRightInv d v w, ⟨(isSymm_traceFreeRightInv v w).smul _, ?_,
    fun X => ?_⟩, ?_⟩
  · rw [trace_smul, trace_traceFreeRightInv hd hv1, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
    have h := norm_toEuclideanLin_traceFreeRightInv_le hd hv1 w X
    have h' : 3 * ‖w‖ * ‖X‖ ≤ 3 * ‖X‖ := by nlinarith [norm_nonneg X]
    linarith
  · have h₁ : ∀ X, ((1 / 3 : ℝ) • traceFreeRightInv d v w).toEuclideanLin X =
        (1 / 3 : ℝ) • (traceFreeRightInv d v w).toEuclideanLin X := fun X => by
      rw [map_smul, LinearMap.smul_apply]
    conv_lhs => rw [hΔv]
    rw [h₁, LinearMap.map_smul, toEuclideanLin_traceFreeRightInv_self hv1, smul_smul]
    congr 1
    ring

end SandpileBall
