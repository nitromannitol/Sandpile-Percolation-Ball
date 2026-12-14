import Mathlib.Analysis.InnerProductSpace.PiL2
import SandpilePercolationBall.LinearAlgebra.Sparsification

/-!
# Block norms and blockwise sparsification

Vectors of `(Fin J → Fin b → ℝ)` consist of `J` blocks of `b` coordinates. The block norm
`blockNorm z j` is the Euclidean norm of the block `z j`. We record its basic properties and
deduce from the one-sided spectral sparsification lemma a version with one weight per block: for
a subspace `T` there are weights `W ≥ 0` on the blocks, at most `8 dim T` of them nonzero and of
total at most `4Jb`, with `∑ⱼ |y_j|² ≤ ∑ⱼ W_j |y_j|²` for `y ∈ T`.

## Main statements

* `SandpileBall.blockNorm`: the Euclidean norm of a block.
* `SandpileBall.exists_block_weights`: blockwise one-sided spectral sparsification.
-/

open Finset Module

namespace SandpileBall

/-- The Euclidean norm of the block `j` of a vector made of `J` blocks of `b` coordinates. -/
noncomputable def blockNorm {J b : ℕ} (z : Fin J → Fin b → ℝ) (j : Fin J) : ℝ :=
  √(∑ β, z j β ^ 2)

section BlockNorm

variable {J b : ℕ}

lemma blockNorm_eq_norm (z : Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm z j = ‖(WithLp.toLp 2 (z j) : EuclideanSpace ℝ (Fin b))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [blockNorm, Real.norm_eq_abs, sq_abs]

lemma blockNorm_nonneg (z : Fin J → Fin b → ℝ) (j : Fin J) : 0 ≤ blockNorm z j :=
  Real.sqrt_nonneg _

lemma blockNorm_sq (z : Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm z j ^ 2 = ∑ β, z j β ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

lemma blockNorm_eq_zero {z : Fin J → Fin b → ℝ} {j : Fin J} : blockNorm z j = 0 ↔ z j = 0 := by
  rw [blockNorm_eq_norm, norm_eq_zero]
  exact ⟨fun h => by simpa using congrArg WithLp.ofLp h, fun h => by simp [h]⟩

lemma blockNorm_pos {z : Fin J → Fin b → ℝ} {j : Fin J} (h : z j ≠ 0) : 0 < blockNorm z j :=
  (blockNorm_nonneg z j).lt_of_ne fun h' => h (blockNorm_eq_zero.1 h'.symm)

lemma blockNorm_add_le (z z' : Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm (z + z') j ≤ blockNorm z j + blockNorm z' j := by
  simp only [blockNorm_eq_norm, Pi.add_apply, WithLp.toLp_add]
  exact norm_add_le _ _

lemma blockNorm_sub_le (z z' : Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm (z - z') j ≤ blockNorm z j + blockNorm z' j := by
  simp only [blockNorm_eq_norm, Pi.sub_apply, WithLp.toLp_sub]
  exact norm_sub_le _ _

lemma blockNorm_smul (c : ℝ) (z : Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm (c • z) j = |c| * blockNorm z j := by
  simp only [blockNorm_eq_norm, Pi.smul_apply, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma blockNorm_neg (z : Fin J → Fin b → ℝ) (j : Fin J) : blockNorm (-z) j = blockNorm z j := by
  simp only [blockNorm_eq_norm, Pi.neg_apply, WithLp.toLp_neg, norm_neg]

lemma blockNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Fin J → Fin b → ℝ) (j : Fin J) :
    blockNorm (∑ i ∈ s, f i) j ≤ ∑ i ∈ s, blockNorm (f i) j := by
  simp only [blockNorm_eq_norm, Finset.sum_apply, WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma abs_dotProduct_le (z z' : Fin J → Fin b → ℝ) (j : Fin J) :
    |z j ⬝ᵥ z' j| ≤ blockNorm z j * blockNorm z' j := by
  have h : z j ⬝ᵥ z' j = inner ℝ (WithLp.toLp 2 (z' j) : EuclideanSpace ℝ (Fin b))
      (WithLp.toLp 2 (z j)) := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
  rw [h, blockNorm_eq_norm, blockNorm_eq_norm, mul_comm]
  exact abs_real_inner_le_norm _ _

lemma dotProduct_self_eq_blockNorm_sq (z : Fin J → Fin b → ℝ) (j : Fin J) :
    z j ⬝ᵥ z j = blockNorm z j ^ 2 := by
  rw [blockNorm_sq, dotProduct]
  exact sum_congr rfl fun _ _ => (sq _).symm

end BlockNorm

/-- **Blockwise one-sided spectral sparsification.** For a subspace `T` of
`Fin J → Fin b → ℝ` there are weights `W ≥ 0` on the blocks, at most `8 dim T` of them nonzero
and of total at most `4Jb`, such that `∑ⱼ |y_j|² ≤ ∑ⱼ W_j |y_j|²` for every `y ∈ T`. -/
theorem exists_block_weights {J b : ℕ} (T : Submodule ℝ (Fin J → Fin b → ℝ)) :
    ∃ W : Fin J → ℝ, (∀ j, 0 ≤ W j) ∧
      (univ.filter fun j => W j ≠ 0).card ≤ 8 * finrank ℝ T ∧
      ∑ j, W j ≤ 4 * (J * b) ∧
      ∀ y ∈ T, ∑ j, blockNorm y j ^ 2 ≤ ∑ j, W j * blockNorm y j ^ 2 := by
  let e : (Fin J → Fin b → ℝ) ≃ₗ[ℝ] (Fin (J * b) → ℝ) :=
    (LinearEquiv.curry ℝ ℝ (Fin J) (Fin b)).symm ≪≫ₗ
      LinearEquiv.funCongrLeft ℝ ℝ finProdFinEquiv.symm
  have he : ∀ y p, e y (finProdFinEquiv p) = y p.1 p.2 := fun y p => by
    simp [e, LinearEquiv.funCongrLeft_apply, LinearEquiv.coe_curry_symm, Function.uncurry]
  obtain ⟨w, hw0, hcard, hsum, hw⟩ :=
    exists_sparse_weights (T.map (e : (Fin J → Fin b → ℝ) →ₗ[ℝ] (Fin (J * b) → ℝ)))
  rw [LinearEquiv.finrank_map_eq] at hcard
  refine ⟨fun j => ∑ β, w (finProdFinEquiv (j, β)), fun j => sum_nonneg fun β _ => hw0 _,
    ?_, ?_, fun y hy => ?_⟩
  · have hsub : (univ.filter fun j => ∑ β, w (finProdFinEquiv (j, β)) ≠ 0) ⊆
        (univ.filter fun m => w m ≠ 0).image fun m => (finProdFinEquiv.symm m).1 := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj
      obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hj
      exact mem_image.2 ⟨finProdFinEquiv (j, β), by simp [hβ], by simp⟩
    exact (card_le_card hsub).trans (card_image_le.trans hcard)
  · calc ∑ j, ∑ β, w (finProdFinEquiv (j, β)) = ∑ p : Fin J × Fin b, w (finProdFinEquiv p) :=
          (Fintype.sum_prod_type (fun p => w (finProdFinEquiv p))).symm
      _ = ∑ m, w m := Equiv.sum_comp finProdFinEquiv w
      _ ≤ 4 * (J * b) := by exact_mod_cast hsum
  · have h := hw (e y) (Submodule.mem_map_of_mem hy)
    rw [← Equiv.sum_comp finProdFinEquiv, ← Equiv.sum_comp finProdFinEquiv] at h
    simp only [he, Fintype.sum_prod_type] at h
    calc ∑ j, blockNorm y j ^ 2 = ∑ j, ∑ β, y j β ^ 2 := sum_congr rfl fun j _ => blockNorm_sq y j
      _ ≤ ∑ j, ∑ β, w (finProdFinEquiv (j, β)) * y j β ^ 2 := h
      _ ≤ ∑ j, ∑ β, w (finProdFinEquiv (j, β)) * blockNorm y j ^ 2 := by
          refine sum_le_sum fun j _ => sum_le_sum fun β _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw0 _)
          rw [blockNorm_sq]
          exact single_le_sum (f := fun β => y j β ^ 2) (fun _ _ => sq_nonneg _) (mem_univ β)
      _ = ∑ j, (∑ β, w (finProdFinEquiv (j, β))) * blockNorm y j ^ 2 :=
          sum_congr rfl fun j _ => (sum_mul _ _ _).symm

end SandpileBall
