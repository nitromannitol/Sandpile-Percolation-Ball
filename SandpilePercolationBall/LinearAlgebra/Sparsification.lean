import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef

/-!
# One-sided spectral sparsification

For an `r`-dimensional subspace `S ⊆ ℝ^M` there are weights `w ≥ 0` on the coordinates, at most
`8r` of them nonzero and with `∑ⱼ wⱼ ≤ 4M`, such that `‖y‖² ≤ ∑ⱼ wⱼ yⱼ²` for all `y ∈ S`.

The proof is the lower-barrier half of the argument of Batson, Spielman and Srivastava
(*Twice-Ramanujan sparsifiers*, SIAM J. Comput. 41 (2012)). Let `vⱼ ∈ ℝ^r` be the rows of an
orthonormal frame of `S`, so that `∑ⱼ vⱼ vⱼᵀ = I`. Starting from `A = 0` and `b = -4r` one keeps
`A - b I` positive definite with `tr (A - b I)⁻¹ ≤ 1/4`. At each step some `j` allows to add
`2M vⱼ vⱼᵀ` to `A` and to increase `b` by one: with `C = A - (b + 1) I` and
`D = tr C⁻¹ - tr (C + I)⁻¹`, the Sherman–Morrison formula shows that the potential decreases by at
least `D` as soon as `vⱼᵀ (C⁻² / D - C⁻¹) vⱼ ≥ 1 / (2M)`, and these quantities sum to at least
`2/3` over `j`. After `8r` steps `A = ∑ⱼ aⱼ vⱼ vⱼᵀ ≥ 4r I`, and `w = a / (4r)` works.

## Main statements

* `SandpileBall.exists_sparse_weights_of_sum_vecMulVec`: the statement for a tight frame
  `∑ⱼ vⱼ vⱼᵀ = I` in `ℝⁿ`.
* `SandpileBall.exists_sparse_weights`: the statement for a subspace of `ℝ^M`.
-/

open Matrix Finset

namespace SandpileBall

section Barrier

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Diagonal matrices conjugated by a unitary matrix -/

section Conj

variable {U : Matrix n n ℝ}

private lemma conj_diagonal_mul (hU : star U * U = 1) (d e : n → ℝ) :
    U * diagonal d * star U * (U * diagonal e * star U) = U * diagonal (d * e) * star U := by
  calc U * diagonal d * star U * (U * diagonal e * star U)
      = U * diagonal d * (star U * U) * diagonal e * star U := by simp only [Matrix.mul_assoc]
    _ = U * diagonal (d * e) * star U := by
      rw [hU, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]; rfl

private lemma conj_diagonal_sub_one (hU' : U * star U = 1) (d : n → ℝ) :
    U * diagonal d * star U - 1 = U * diagonal (d - 1) * star U := by
  calc U * diagonal d * star U - 1 = U * diagonal d * star U - U * diagonal 1 * star U := by
        rw [diagonal_one', Matrix.mul_one, hU']
    _ = U * diagonal (d - 1) * star U := by
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, diagonal_sub]; rfl

private lemma conj_diagonal_inv (hU : star U * U = 1) (hU' : U * star U = 1) {d : n → ℝ}
    (hd : ∀ i, d i ≠ 0) : (U * diagonal d * star U)⁻¹ = U * diagonal d⁻¹ * star U := by
  refine inv_eq_right_inv ?_
  rw [conj_diagonal_mul hU, show d * d⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (hd i),
    diagonal_one', Matrix.mul_one, hU']

private lemma trace_conj_diagonal (hU : star U * U = 1) (d : n → ℝ) :
    trace (U * diagonal d * star U) = ∑ i, d i := by
  rw [trace_mul_cycle, hU, Matrix.one_mul, trace_diagonal]

private lemma posDef_conj_diagonal (hU : star U * U = 1) (hU' : U * star U = 1) {d : n → ℝ}
    (hd : ∀ i, 0 < d i) : (U * diagonal d * star U).PosDef :=
  (Matrix.IsUnit.posDef_star_right_conjugate_iff ⟨⟨U, star U, hU', hU⟩, rfl⟩).2
    (PosDef.diagonal hd)

end Conj

/-! ### The barrier potential -/

/-- Scalar inequalities behind `barrier_shift`, for an eigenvalue `m ≥ 4` of `A - b I`. -/
private lemma barrier_shift_scalar {m : ℝ} (hm : 4 ≤ m) :
    (m - 1)⁻¹ ≤ 4 / 3 * m⁻¹ ∧ 0 < (m - 1)⁻¹ - m⁻¹ ∧
      (m - 1)⁻¹ - m⁻¹ ≤ (m - 1)⁻¹ * (m - 1)⁻¹ := by
  have hm1 : 0 < m - 1 := by linarith
  have hm0 : 0 < m := by linarith
  have hsub : (m - 1)⁻¹ - m⁻¹ = (m - 1)⁻¹ * m⁻¹ := by
    field_simp
    ring
  refine ⟨?_, sub_pos.2 (inv_strictAnti₀ hm1 (by linarith)), ?_⟩
  · rw [show (4 : ℝ) / 3 * m⁻¹ = 4 / (3 * m) by field_simp, inv_eq_one_div,
      div_le_div_iff₀ hm1 (by positivity)]
    linarith
  · rw [hsub]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hm1 (by linarith)) (inv_nonneg.2 hm1.le)

/-- Moving the barrier by one. If `X = A - b I` is positive definite with `tr X⁻¹ ≤ 1/4`, then
`C = X - I` is positive definite with `tr C⁻¹ ≤ 1/3`, and `D = tr C⁻¹ - tr X⁻¹` satisfies
`0 < D ≤ tr C⁻²`. -/
private theorem barrier_shift [Nonempty n] {X : Matrix n n ℝ} (hX : X.PosDef)
    (htr : trace X⁻¹ ≤ 1 / 4) :
    (X - 1).PosDef ∧ trace (X - 1)⁻¹ ≤ 1 / 3 ∧ 0 < trace (X - 1)⁻¹ - trace X⁻¹ ∧
      trace (X - 1)⁻¹ - trace X⁻¹ ≤ trace ((X - 1)⁻¹ * (X - 1)⁻¹) := by
  set H := hX.isHermitian
  set μ := H.eigenvalues
  set U : Matrix n n ℝ := (H.eigenvectorUnitary : Matrix n n ℝ)
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem H.eigenvectorUnitary.2
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem H.eigenvectorUnitary.2
  have hXU : X = U * diagonal μ * star U := by
    conv_lhs => rw [H.spectral_theorem]
    simp [U, μ, RCLike.ofReal_real_eq_id]
  have hμ : ∀ i, 0 < μ i := hX.eigenvalues_pos
  have hXinv : trace X⁻¹ = ∑ i, (μ i)⁻¹ := by
    rw [hXU, conj_diagonal_inv hU hU' fun i => (hμ i).ne', trace_conj_diagonal hU]
    rfl
  have hμ4 : ∀ i, 4 ≤ μ i := by
    intro i
    have h : (μ i)⁻¹ ≤ 1 / 4 := (single_le_sum (fun j _ => (inv_pos.2 (hμ j)).le)
      (mem_univ i)).trans (hXinv ▸ htr)
    by_contra! h'
    have := inv_strictAnti₀ (hμ i) h'
    norm_num at h this
    linarith
  have hX1 : X - 1 = U * diagonal (μ - 1) * star U := by rw [hXU, conj_diagonal_sub_one hU']
  have hne : ∀ i, (μ - 1) i ≠ 0 := fun i => by
    simp only [Pi.sub_apply, Pi.one_apply]; linarith [hμ4 i]
  have hX1inv : (X - 1)⁻¹ = U * diagonal (μ - 1)⁻¹ * star U := by
    rw [hX1, conj_diagonal_inv hU hU' hne]
  have h1 : trace (X - 1)⁻¹ = ∑ i, (μ i - 1)⁻¹ := by
    rw [hX1inv, trace_conj_diagonal hU]
    rfl
  have h2 : trace ((X - 1)⁻¹ * (X - 1)⁻¹) = ∑ i, (μ i - 1)⁻¹ * (μ i - 1)⁻¹ := by
    rw [hX1inv, conj_diagonal_mul hU, trace_conj_diagonal hU]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hX1]
    exact posDef_conj_diagonal hU hU' fun i => by
      simp only [Pi.sub_apply, Pi.one_apply]; linarith [hμ4 i]
  · calc trace (X - 1)⁻¹ ≤ ∑ i, 4 / 3 * (μ i)⁻¹ := by
          rw [h1]; exact sum_le_sum fun i _ => (barrier_shift_scalar (hμ4 i)).1
      _ = 4 / 3 * trace X⁻¹ := by rw [hXinv, mul_sum]
      _ ≤ 1 / 3 := by linarith
  · rw [h1, hXinv, ← sum_sub_distrib]
    exact sum_pos (fun i _ => (barrier_shift_scalar (hμ4 i)).2.1) univ_nonempty
  · rw [h1, hXinv, h2, ← sum_sub_distrib]
    exact sum_le_sum fun i _ => (barrier_shift_scalar (hμ4 i)).2.2

omit [DecidableEq n] in
/-- `vᵀ N v = tr (N v vᵀ)`. -/
private lemma dotProduct_mulVec_eq_trace (N : Matrix n n ℝ) (u : n → ℝ) :
    u ⬝ᵥ N *ᵥ u = trace (N * vecMulVec u u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

/-- `∑ⱼ vⱼᵀ N vⱼ = tr N` for a tight frame `∑ⱼ vⱼ vⱼᵀ = I`. -/
private lemma sum_dotProduct_mulVec {ι : Type*} [Fintype ι] {v : ι → n → ℝ}
    (hv : ∑ j, vecMulVec (v j) (v j) = 1) (N : Matrix n n ℝ) :
    ∑ j, v j ⬝ᵥ N *ᵥ v j = trace N := by
  simp_rw [dotProduct_mulVec_eq_trace, ← trace_sum, ← mul_sum, hv, Matrix.mul_one]

/-- The trace form of the Sherman–Morrison formula:
`tr (C + t u uᵀ)⁻¹ = tr C⁻¹ - t uᵀ C⁻² u / (1 + t uᵀ C⁻¹ u)`. -/
private lemma trace_inv_add_smul_vecMulVec {C : Matrix n n ℝ} (hC : IsUnit C) (u : n → ℝ)
    {t : ℝ} (ht : 1 + t * (u ⬝ᵥ C⁻¹ *ᵥ u) ≠ 0) :
    trace (C + t • vecMulVec u u)⁻¹ =
      trace C⁻¹ - t * (u ⬝ᵥ (C⁻¹ * C⁻¹) *ᵥ u) / (1 + t * (u ⬝ᵥ C⁻¹ *ᵥ u)) := by
  set q := u ⬝ᵥ C⁻¹ *ᵥ u
  set W := vecMulVec u u with hW
  have hCC : C⁻¹ * C = 1 := nonsing_inv_mul C ((isUnit_iff_isUnit_det C).1 hC)
  have hWW : W * (C⁻¹ * W) = q • W := by
    rw [hW, ← Matrix.mul_assoc, vecMulVec_mul, vecMulVec_mul_vecMulVec, ← dotProduct_mulVec,
      vecMulVec_smul]
  have hinv : (C + t • W)⁻¹ = C⁻¹ - (t / (1 + t * q)) • (C⁻¹ * W * C⁻¹) := by
    refine inv_eq_left_inv ?_
    have hc : t - t / (1 + t * q) - t / (1 + t * q) * (t * q) = 0 := by
      field_simp
      ring
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, hCC, Matrix.mul_one, hWW]
    linear_combination (norm := module) hc • (C⁻¹ * W)
  have htrW : trace (C⁻¹ * W * C⁻¹) = u ⬝ᵥ (C⁻¹ * C⁻¹) *ᵥ u := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, dotProduct_mulVec_eq_trace]
  rw [hinv, trace_sub, trace_smul, htrW, smul_eq_mul, div_mul_eq_mul_div]

/-- One step of the barrier argument: for a tight frame `(vⱼ)` indexed by `M` elements, if
`X = A - b I` is positive definite with `tr X⁻¹ ≤ 1/4`, then for some `j` the matrix
`X - I + 2M vⱼ vⱼᵀ` is positive definite with the same trace bound. -/
private theorem exists_barrier_step [Nonempty n] {M : ℕ} (hM : 0 < M) {v : Fin M → n → ℝ}
    (hv : ∑ j, vecMulVec (v j) (v j) = 1) {X : Matrix n n ℝ} (hX : X.PosDef)
    (htr : trace X⁻¹ ≤ 1 / 4) :
    ∃ j, (X - 1 + (2 * M : ℝ) • vecMulVec (v j) (v j)).PosDef ∧
      trace (X - 1 + (2 * M : ℝ) • vecMulVec (v j) (v j))⁻¹ ≤ 1 / 4 := by
  obtain ⟨hC, hC3, hD0, hD⟩ := barrier_shift hX htr
  set C := X - 1
  set D := trace C⁻¹ - trace X⁻¹
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ univ, 1 / (2 * M : ℝ) ≤
      v j ⬝ᵥ (C⁻¹ * C⁻¹) *ᵥ v j / D - v j ⬝ᵥ C⁻¹ *ᵥ v j := by
    refine exists_le_of_sum_le univ_nonempty ?_
    have hsum : ∑ j, (v j ⬝ᵥ (C⁻¹ * C⁻¹) *ᵥ v j / D - v j ⬝ᵥ C⁻¹ *ᵥ v j) =
        trace (C⁻¹ * C⁻¹) / D - trace C⁻¹ := by
      rw [sum_sub_distrib, ← sum_div, sum_dotProduct_mulVec hv, sum_dotProduct_mulVec hv]
    rw [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : 1 ≤ trace (C⁻¹ * C⁻¹) / D := (one_le_div hD0).2 hD
    have h2 : (M : ℝ) * (1 / (2 * M)) = 1 / 2 := by field_simp
    linarith
  set q₁ := v j ⬝ᵥ C⁻¹ *ᵥ v j
  set q₂ := v j ⬝ᵥ (C⁻¹ * C⁻¹) *ᵥ v j
  have hq₁ : 0 ≤ q₁ := by simpa using hC.inv.posSemidef.dotProduct_mulVec_nonneg (v j)
  have ht : (0 : ℝ) < 2 * M := by positivity
  have hden : 0 < 1 + 2 * M * q₁ := by positivity
  have hW : (vecMulVec (v j) (v j)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (v j)
  refine ⟨j, hC.add_posSemidef (hW.smul ht.le), ?_⟩
  rw [trace_inv_add_smul_vecMulVec hC.isUnit (v j) hden.ne']
  have hj' : (1 / (2 * M) + q₁) * D ≤ q₂ := by
    rw [← le_div_iff₀ hD0]
    linarith
  have : D ≤ 2 * M * q₂ / (1 + 2 * M * q₁) := by
    rw [le_div_iff₀ hden]
    calc D * (1 + 2 * M * q₁) = 2 * M * ((1 / (2 * M) + q₁) * D) := by field_simp
      _ ≤ 2 * M * q₂ := by gcongr
  linarith

/-- After `k` steps of the barrier argument: weights `a ≥ 0` with at most `k` nonzero entries and
total `2Mk` such that `X = ∑ⱼ aⱼ vⱼ vⱼᵀ - (k - 4r) I` is positive definite with
`tr X⁻¹ ≤ 1/4`. -/
private theorem exists_barrier_iterate [Nonempty n] {M : ℕ} (hM : 0 < M) {v : Fin M → n → ℝ}
    (hv : ∑ j, vecMulVec (v j) (v j) = 1) (k : ℕ) :
    ∃ a : Fin M → ℝ, (∀ j, 0 ≤ a j) ∧ #{j | a j ≠ 0} ≤ k ∧ ∑ j, a j = 2 * M * k ∧
      (∑ j, a j • vecMulVec (v j) (v j) - ((k : ℝ) - 4 * Fintype.card n) • 1).PosDef ∧
      trace (∑ j, a j • vecMulVec (v j) (v j) - ((k : ℝ) - 4 * Fintype.card n) • 1)⁻¹ ≤
        1 / 4 := by
  induction k with
  | zero =>
    have hr : (0 : ℝ) < 4 * Fintype.card n := by
      have : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
      positivity
    have h : ∑ j, (0 : Fin M → ℝ) j • vecMulVec (v j) (v j) -
        (((0 : ℕ) : ℝ) - 4 * Fintype.card n) • (1 : Matrix n n ℝ) =
          (4 * Fintype.card n : ℝ) • 1 := by
      simp
    refine ⟨0, fun _ => le_rfl, by simp, by simp, ?_⟩
    rw [h]
    refine ⟨PosDef.one.smul hr, ?_⟩
    rw [inv_eq_left_inv (B := (4 * Fintype.card n : ℝ)⁻¹ • 1) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hr.ne',
        one_smul]), trace_smul, trace_one, smul_eq_mul]
    field_simp
    rfl
  | succ k ih =>
    obtain ⟨a, ha0, hacard, hasum, hX, htr⟩ := ih
    obtain ⟨j, hj, htrj⟩ := exists_barrier_step hM hv hX htr
    have hX' : ∑ i, (a + Pi.single j (2 * M : ℝ) : Fin M → ℝ) i • vecMulVec (v i) (v i) -
        (((k + 1 : ℕ) : ℝ) - 4 * Fintype.card n) • (1 : Matrix n n ℝ) =
          ∑ i, a i • vecMulVec (v i) (v i) - ((k : ℝ) - 4 * Fintype.card n) • 1 - 1 +
            (2 * M : ℝ) • vecMulVec (v j) (v j) := by
      simp only [Pi.add_apply, add_smul, sum_add_distrib, Pi.single_apply, ite_smul, zero_smul,
        sum_ite_eq', mem_univ, ite_true, Nat.cast_succ]
      module
    refine ⟨a + Pi.single j (2 * M : ℝ), fun i => add_nonneg (ha0 i) ?_, ?_, ?_, ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> positivity
    · calc #{i | (a + Pi.single j (2 * M : ℝ) : Fin M → ℝ) i ≠ 0}
            ≤ #(insert j ({i | a i ≠ 0} : Finset (Fin M))) := by
            refine card_le_card fun i hi => ?_
            simp only [mem_filter, mem_univ, true_and, mem_insert] at hi ⊢
            by_cases hij : i = j
            · exact Or.inl hij
            · right
              simpa [Pi.single_apply, hij] using hi
        _ ≤ #{i | a i ≠ 0} + 1 := card_insert_le _ _
        _ ≤ k + 1 := by omega
    · simp only [Pi.add_apply, sum_add_distrib, hasum, Pi.single_apply, sum_ite_eq', mem_univ,
        ite_true, Nat.cast_succ]
      ring
    · rw [hX']
      exact ⟨hj, htrj⟩

end Barrier

section Frame

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- `cᵀ (∑ⱼ aⱼ vⱼ vⱼᵀ) c = ∑ⱼ aⱼ ⟪vⱼ, c⟫²`. -/
private lemma dotProduct_sum_smul_vecMulVec_mulVec {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (v : ι → n → ℝ) (c : n → ℝ) :
    c ⬝ᵥ (∑ j, a j • vecMulVec (v j) (v j)) *ᵥ c = ∑ j, a j * (v j ⬝ᵥ c) ^ 2 := by
  rw [sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, dotProduct_comm c]
  ring

/-- **One-sided spectral sparsification of a tight frame.** If `(vⱼ)_{j < M}` in `ℝⁿ` satisfies
`∑ⱼ vⱼ vⱼᵀ = I`, there are weights `w ≥ 0` with at most `8 · card n` nonzero entries and total
`4M` such that `∑ⱼ ⟪vⱼ, c⟫² ≤ ∑ⱼ wⱼ ⟪vⱼ, c⟫²` for every `c ∈ ℝⁿ`. -/
theorem exists_sparse_weights_of_sum_vecMulVec [Nonempty n] {M : ℕ} {v : Fin M → n → ℝ}
    (hv : ∑ j, vecMulVec (v j) (v j) = 1) :
    ∃ w : Fin M → ℝ, (∀ j, 0 ≤ w j) ∧ #{j | w j ≠ 0} ≤ 8 * Fintype.card n ∧
      ∑ j, w j = 4 * M ∧ ∀ c : n → ℝ, ∑ j, (v j ⬝ᵥ c) ^ 2 ≤ ∑ j, w j * (v j ⬝ᵥ c) ^ 2 := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · simp at hv
    · exact h
  obtain ⟨a, ha0, hcard, hsum, hX, -⟩ := exists_barrier_iterate hM hv (8 * Fintype.card n)
  have hr : (0 : ℝ) < 4 * Fintype.card n := by
    have : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
    positivity
  refine ⟨fun j => a j / (4 * Fintype.card n), fun j => div_nonneg (ha0 j) hr.le, ?_, ?_,
    fun c => ?_⟩
  · simpa [hr.ne'] using hcard
  · rw [← sum_div, hsum, div_eq_iff hr.ne']
    push_cast
    ring
  · have hc := hX.posSemidef.dotProduct_mulVec_nonneg c
    have h1 := dotProduct_sum_smul_vecMulVec_mulVec (fun _ => (1 : ℝ)) v c
    simp only [one_smul, hv, one_mulVec, one_mul] at h1
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_sum_smul_vecMulVec_mulVec] at hc
    rw [← h1]
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    rw [le_div_iff₀ hr]
    push_cast at hc
    linarith

end Frame

/-- An orthonormal frame of a subspace `S ⊆ ℝ^M`: a matrix `V` with `Vᵀ V = I` whose columns
span `S`. -/
private theorem exists_orthonormal_frame {M : ℕ} (S : Submodule ℝ (Fin M → ℝ)) :
    ∃ V : Matrix (Fin M) (Fin (Module.finrank ℝ S)) ℝ, Vᵀ * V = 1 ∧
      ∀ y ∈ S, ∃ c, y = V *ᵥ c := by
  let e : (Fin M → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin M) := (WithLp.linearEquiv 2 ℝ _).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin M)) := S.map (e : (Fin M → ℝ) →ₗ[ℝ] _)
  let b := (stdOrthonormalBasis ℝ S').reindex (finCongr (LinearEquiv.finrank_map_eq e S))
  refine ⟨Matrix.of fun j i => (b i : EuclideanSpace ℝ (Fin M)) j, ?_, fun y hy => ?_⟩
  · ext i i'
    have h := orthonormal_iff_ite.1 b.orthonormal i i'
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    simp only [transpose_apply, of_apply, dotProduct, star_trivial]
    exact sum_congr rfl fun j _ => mul_comm _ _
  · refine ⟨fun i => b.repr ⟨e y, Submodule.mem_map_of_mem hy⟩ i, ?_⟩
    have h := congrArg (fun z : S' => WithLp.ofLp (z : EuclideanSpace ℝ (Fin M)))
      (b.sum_repr ⟨e y, Submodule.mem_map_of_mem hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, WithLp.ofLp_sum, WithLp.ofLp_smul] at h
    ext j
    have hj := congrFun h j
    rw [Finset.sum_apply] at hj
    rw [show y j = (e y).ofLp j from rfl, ← hj]
    simp only [mulVec, dotProduct, of_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun i _ => mul_comm _ _

/-- **One-sided spectral sparsification.** For an `r`-dimensional subspace `S` of `ℝ^M` there
are weights `w ≥ 0` with at most `8r` nonzero entries and total at most `4M` such that
`‖y‖² ≤ ∑ⱼ wⱼ yⱼ²` for every `y ∈ S`. -/
theorem exists_sparse_weights {M : ℕ} (S : Submodule ℝ (Fin M → ℝ)) :
    ∃ w : Fin M → ℝ, (∀ j, 0 ≤ w j) ∧
      (Finset.univ.filter (fun j => w j ≠ 0)).card ≤ 8 * Module.finrank ℝ S ∧
      ∑ j, w j ≤ 4 * M ∧
      ∀ y ∈ S, ∑ j, y j ^ 2 ≤ ∑ j, w j * y j ^ 2 := by
  obtain ⟨V, hVV, hVS⟩ := exists_orthonormal_frame S
  rcases (Module.finrank ℝ S).eq_zero_or_pos with hr | hr
  · refine ⟨0, fun _ => le_rfl, by simp, by simp, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := hVS y hy
    have : IsEmpty (Fin (Module.finrank ℝ S)) := by rw [hr]; infer_instance
    simp [mulVec, dotProduct]
  · have : Nonempty (Fin (Module.finrank ℝ S)) := ⟨⟨0, hr⟩⟩
    have hv : ∑ j, vecMulVec (V j) (V j) = 1 := by
      rw [← hVV]
      ext a b
      simp [Matrix.sum_apply, vecMulVec_apply, Matrix.mul_apply]
    obtain ⟨w, hw0, hcard, hsum, hw⟩ := exists_sparse_weights_of_sum_vecMulVec hv
    rw [Fintype.card_fin] at hcard
    refine ⟨w, hw0, hcard, hsum.le, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := hVS y hy
    exact hw c

end SandpileBall
