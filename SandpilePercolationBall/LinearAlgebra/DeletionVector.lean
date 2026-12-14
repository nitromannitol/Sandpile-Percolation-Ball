import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SandpilePercolationBall.LinearAlgebra.BlockWeights
import SandpilePercolationBall.LinearAlgebra.DecayKernel

/-!
# The vector produced by a deletion relation

Vectors of `(Fin J → Fin b → ℝ)` consist of `J` blocks of `b` coordinates. Let `u₁, …, u_J` be
vectors whose block `i` of `u_i` is a unit vector `e_i`, while the other blocks of `u_i` are small:
`|u_{i,j}| ≤ ε κ_{ji}` for a kernel `κ > 0` with `κ² ≤ C₁ κ` entrywise and `ε C₁ ≤ 1/2`. Write
`D z = (⟪e_j, z_j⟫)_j` for the blockwise scalar product with these unit vectors.

* The Gram matrix `DU` is invertible (`isUnit_blockGram`), so the subspace
  `(S + span{u_i}) ∩ ker D` has dimension at most `dim S` (`finrank_inf_ker_blockProj_le`).
* Given alternatives `a_i` whose block `i` is a unit vector orthogonal to `e_i` and whose other
  blocks are small, and coefficients `t` with `∑ t_i a_i ∈ S + span{u_i}`, subtracting a suitable
  combination of the `u_i` produces `y ∈ (S + span{u_i}) ∩ ker D` with
  `|y_j - t_j a_{j,j}| ≤ ε (1 + 2C₁) ∑ᵢ κ_{ji} |t_i|` (`exists_mem_inf_ker_blockProj`).
* If moreover `κ` has row and column sums at most `R` and `2 (ε (1 + 2C₁) R)² ≤ 1/2`, then
  `∑ t_j² ≤ 4 ∑ |y_j|²` (`sum_sq_le_four_mul_sum_blockNorm_sq`).

This is the display (PS) of the source: the matrix `P = I - U (DU)⁻¹ D` is never formed, its
role being played by the a priori estimate `abs_le_of_le_kernel`.
-/

open Finset Module Matrix

namespace SandpileBall

variable {J b : ℕ}

/-- The Gram matrix `(⟪u_{j,j}, u_{i,j}⟫)_{j,i}` of a family of block vectors. -/
def blockGram (u : Fin J → Fin J → Fin b → ℝ) : Matrix (Fin J) (Fin J) ℝ :=
  Matrix.of fun j i => u j j ⬝ᵥ u i j

/-- The blockwise scalar product `z ↦ (⟪u_{j,j}, z_j⟫)_j`. -/
def blockProj (u : Fin J → Fin J → Fin b → ℝ) : (Fin J → Fin b → ℝ) →ₗ[ℝ] (Fin J → ℝ) where
  toFun z j := u j j ⬝ᵥ z j
  map_add' z z' := by ext j; simp [dotProduct_add]
  map_smul' c z := by ext j; simp [dotProduct_smul]

lemma blockProj_apply (u : Fin J → Fin J → Fin b → ℝ) (z : Fin J → Fin b → ℝ) (j : Fin J) :
    blockProj u z j = u j j ⬝ᵥ z j := rfl

lemma blockProj_sum_smul (u : Fin J → Fin J → Fin b → ℝ) (c : Fin J → ℝ) :
    blockProj u (∑ i, c i • u i) = blockGram u *ᵥ c := by
  ext j
  rw [blockProj_apply, Finset.sum_apply, dotProduct_sum, mulVec, dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, dotProduct_smul, smul_eq_mul, blockGram, of_apply, mul_comm]

section Gram

variable {κ : Fin J → Fin J → ℝ} {C₁ ε : ℝ} {u : Fin J → Fin J → Fin b → ℝ}

/-- The entries of `blockGram u - 1` are bounded by `ε κ`. -/
lemma abs_blockGram_sub_le (hκ : ∀ j i, 0 < κ j i) (hε : 0 ≤ ε)
    (hu1 : ∀ i, blockNorm (u i) i = 1) (hu : ∀ i j, j ≠ i → blockNorm (u i) j ≤ ε * κ j i)
    (j i : Fin J) : |blockGram u j i - if i = j then 1 else 0| ≤ ε * κ j i := by
  simp only [blockGram, of_apply]
  split_ifs with h
  · subst h
    rw [dotProduct_self_eq_blockNorm_sq, hu1, one_pow, sub_self, abs_zero]
    exact mul_nonneg hε (hκ _ _).le
  · rw [sub_zero]
    calc |u j j ⬝ᵥ u i j| ≤ blockNorm (u j) j * blockNorm (u i) j := abs_dotProduct_le _ _ _
      _ = blockNorm (u i) j := by rw [hu1, one_mul]
      _ ≤ ε * κ j i := hu i j (Ne.symm h)

/-- Splitting off the diagonal of the Gram matrix. -/
private lemma sum_blockGram_mul_eq (c : Fin J → ℝ) (j : Fin J) :
    ∑ i, blockGram u j i * c i =
      c j + ∑ i, (blockGram u j i - if i = j then 1 else 0) * c i := by
  simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]
  ring

variable (hκ : ∀ j i, 0 < κ j i) (hκκ : ∀ j i, ∑ l, κ j l * κ l i ≤ C₁ * κ j i)
  (hε : 0 ≤ ε) (hεC : ε * C₁ ≤ 1 / 2) (hu1 : ∀ i, blockNorm (u i) i = 1)
  (hu : ∀ i j, j ≠ i → blockNorm (u i) j ≤ ε * κ j i)
include hκ hκκ hε hεC hu1 hu

/-- The Gram matrix of nearly block-diagonal unit vectors has trivial kernel. -/
theorem eq_zero_of_blockGram_mulVec_eq_zero {c : Fin J → ℝ} (hc : blockGram u *ᵥ c = 0) :
    c = 0 := by
  ext j
  have hj : ∀ l, |c l| ≤ ε * ∑ i, κ l i * |c i| + 0 * ∑ i, κ l i * 1 := by
    intro l
    have h := congrFun hc l
    simp only [mulVec, dotProduct, Pi.zero_apply] at h
    rw [sum_blockGram_mul_eq] at h
    have heq : c l = -∑ i, (blockGram u l i - if i = l then 1 else 0) * c i := by linarith
    rw [heq, abs_neg, zero_mul, add_zero, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_blockGram_sub_le hκ hε hu1 hu l i) (abs_nonneg _)
  have := abs_le_of_le_kernel (fun j i => (hκ j i).le) hκκ hε hεC (f := fun _ => 1)
    (fun _ => zero_le_one) (fun l => sum_pos (fun i _ => by simpa using hκ l i)
      ⟨j, mem_univ j⟩) hj j
  simpa using this

theorem blockGram_mulVec_injective : Function.Injective (blockGram u *ᵥ ·) := by
  intro c c' hcc
  have h : blockGram u *ᵥ (c - c') = 0 := by
    simp only at hcc
    rw [mulVec_sub, hcc, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_blockGram_mulVec_eq_zero hκ hκκ hε hεC hu1 hu h)

theorem isUnit_blockGram : IsUnit (blockGram u) :=
  mulVec_injective_iff_isUnit.1
    (blockGram_mulVec_injective hκ hκκ hε hεC hu1 hu)

/-- The span of the `u_i` meets the kernel of the blockwise scalar product trivially. -/
theorem span_inf_ker_blockProj_eq_bot :
    Submodule.span ℝ (Set.range u) ⊓ LinearMap.ker (blockProj u) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro z ⟨hz, hzk⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hz
  rw [SetLike.mem_coe, LinearMap.mem_ker, blockProj_sum_smul] at hzk
  have hc : c = 0 := eq_zero_of_blockGram_mulVec_eq_zero hκ hκκ hε hεC hu1 hu hzk
  simp [hc]

/-- **Dimension count.** `(S + span{u_i}) ∩ ker D` has dimension at most `dim S`. -/
theorem finrank_inf_ker_blockProj_le (S : Submodule ℝ (Fin J → Fin b → ℝ)) :
    finrank ℝ ↥((S ⊔ Submodule.span ℝ (Set.range u)) ⊓ LinearMap.ker (blockProj u)) ≤
      finrank ℝ S := by
  set U := Submodule.span ℝ (Set.range u)
  set T := (S ⊔ U) ⊓ LinearMap.ker (blockProj u)
  have hTU : T ⊓ U = ⊥ := by
    rw [eq_bot_iff, ← span_inf_ker_blockProj_eq_bot hκ hκκ hε hεC hu1 hu]
    exact fun z hz => ⟨hz.2, hz.1.2⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq T U
  rw [hTU, finrank_bot, add_zero] at h1
  have h2 : finrank ℝ ↥(T ⊔ U) ≤ finrank ℝ ↥(S ⊔ U) :=
    Submodule.finrank_mono (sup_le (inf_le_left) le_sup_right)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank S U
  omega

end Gram

section Vector

variable {κ : Fin J → Fin J → ℝ} {C₁ ε : ℝ} {u : Fin J → Fin J → Fin b → ℝ}
  (hκ : ∀ j i, 0 < κ j i) (hκ1 : ∀ i, 1 ≤ κ i i)
  (hκκ : ∀ j i, ∑ l, κ j l * κ l i ≤ C₁ * κ j i)
  (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεC : ε * C₁ ≤ 1 / 2) (hu1 : ∀ i, blockNorm (u i) i = 1)
  (hu : ∀ i j, j ≠ i → blockNorm (u i) j ≤ ε * κ j i)
  {a : Fin J → Fin J → Fin b → ℝ} {t : Fin J → ℝ}
  (ha0 : ∀ i, t i ≠ 0 → u i i ⬝ᵥ a i i = 0)
  (ha : ∀ i j, t i ≠ 0 → j ≠ i → blockNorm (a i) j ≤ ε * κ j i)

include hκ hε hu1 ha0 ha in
/-- The blockwise scalar products of `∑ t_i a_i` are bounded by `ε κ |t|`. -/
private lemma abs_blockProj_sum_le (j : Fin J) :
    |blockProj u (∑ i, t i • a i) j| ≤ ε * ∑ i, κ j i * |t i| := by
  rw [blockProj_apply, Finset.sum_apply, dotProduct_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Pi.smul_apply, dotProduct_smul, smul_eq_mul, abs_mul]
  by_cases hti : t i = 0
  · rw [hti, abs_zero, zero_mul, mul_zero, mul_zero]
  by_cases hij : i = j
  · subst hij
    rw [ha0 i hti, abs_zero, mul_zero]
    exact mul_nonneg hε (mul_nonneg (hκ _ _).le (abs_nonneg _))
  calc |t i| * |u j j ⬝ᵥ a i j| ≤ |t i| * (blockNorm (u j) j * blockNorm (a i) j) :=
        mul_le_mul_of_nonneg_left (abs_dotProduct_le _ _ _) (abs_nonneg _)
    _ ≤ |t i| * (ε * κ j i) := by
        rw [hu1, one_mul]
        exact mul_le_mul_of_nonneg_left (ha i j hti (Ne.symm hij)) (abs_nonneg _)
    _ = ε * (κ j i * |t i|) := by ring

include hκ hε ha in
/-- Removing the diagonal term, `∑ t_i a_i` has block `j` bounded by `ε κ |t|`. -/
private lemma blockNorm_sum_sub_le (j : Fin J) :
    blockNorm (∑ i, t i • a i - t j • a j) j ≤ ε * ∑ i, κ j i * |t i| := by
  have hsplit : ∑ i, t i • a i - t j • a j =
      ∑ i, (t i • a i - if i = j then t i • a i else 0) := by
    rw [sum_sub_distrib, sum_ite_eq' univ j (fun i => t i • a i)]
    simp
  rw [hsplit, mul_sum]
  refine (blockNorm_sum_le _ _ _).trans (sum_le_sum fun i _ => ?_)
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, sub_self]
    rw [blockNorm_eq_zero.2 rfl]
    exact mul_nonneg hε (mul_nonneg (hκ _ _).le (abs_nonneg _))
  simp only [hij, ↓reduceIte, sub_zero]
  rw [blockNorm_smul]
  by_cases hti : t i = 0
  · rw [hti, abs_zero, zero_mul, mul_zero, mul_zero]
  calc |t i| * blockNorm (a i) j ≤ |t i| * (ε * κ j i) :=
        mul_le_mul_of_nonneg_left (ha i j hti (Ne.symm hij)) (abs_nonneg _)
    _ = ε * (κ j i * |t i|) := by ring

include hκ hκ1 hκκ hε hε1 hεC hu1 hu ha0 ha in
/-- **The vector of display (PS).** If `∑ t_i a_i ∈ S + span{u_i}`, then subtracting a
combination of the `u_i` gives `y ∈ (S + span{u_i}) ∩ ker D` whose blocks satisfy
`|y_j - t_j a_{j,j}| ≤ ε (1 + 2C₁) ∑ᵢ κ_{ji} |t_i|`. -/
theorem exists_mem_inf_ker_blockProj (S : Submodule ℝ (Fin J → Fin b → ℝ))
    (hmem : ∑ i, t i • a i ∈ S ⊔ Submodule.span ℝ (Set.range u)) :
    ∃ y ∈ (S ⊔ Submodule.span ℝ (Set.range u)) ⊓ LinearMap.ker (blockProj u),
      ∀ j, blockNorm (y - t j • a j) j ≤ ε * (1 + 2 * C₁) * ∑ i, κ j i * |t i| := by
  have hsurj : Function.Surjective (blockGram u *ᵥ ·) :=
    mulVec_surjective_iff_isUnit.2 (isUnit_blockGram hκ hκκ hε hεC hu1 hu)
  obtain ⟨s, hs⟩ := hsurj (blockProj u (∑ i, t i • a i))
  simp only at hs
  refine ⟨∑ i, t i • a i - ∑ i, s i • u i, ⟨?_, ?_⟩, fun j => ?_⟩
  · refine Submodule.sub_mem _ hmem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, blockProj_sum_smul, hs, sub_self]
  by_cases ht : ∀ i, t i = 0
  · have hs0 : s = 0 := by
      refine eq_zero_of_blockGram_mulVec_eq_zero hκ hκκ hε hεC hu1 hu ?_
      rw [hs]
      simp [ht]
    simp only [ht, hs0, zero_smul, sum_const_zero, Pi.zero_apply, sub_self, abs_zero, mul_zero]
    exact (blockNorm_eq_zero.2 rfl).le
  push Not at ht
  obtain ⟨i₀, hi₀⟩ := ht
  have hφ : ∀ j, 0 < ∑ i, κ j i * |t i| := fun j =>
    lt_of_lt_of_le (mul_pos (hκ j i₀) (abs_pos.2 hi₀))
      (single_le_sum (f := fun i => κ j i * |t i|)
        (fun i _ => mul_nonneg (hκ j i).le (abs_nonneg _)) (mem_univ i₀))
  -- the a priori bound on the coefficients `s`
  have hsj : ∀ l, |s l| ≤ ε * ∑ m, κ l m * |s m| + ε * ∑ i, κ l i * |t i| := by
    intro l
    have h := congrFun hs l
    simp only [mulVec, dotProduct] at h
    rw [sum_blockGram_mul_eq] at h
    have heq : s l = blockProj u (∑ i, t i • a i) l -
        ∑ i, (blockGram u l i - if i = l then 1 else 0) * s i := by linarith
    rw [heq]
    refine (abs_sub _ _).trans ?_
    rw [add_comm]
    refine add_le_add ?_ (abs_blockProj_sum_le hκ hε hu1 ha0 ha l)
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (abs_blockGram_sub_le hκ hε hu1 hu l i) (abs_nonneg _)
  have hs2 : ∀ l, |s l| ≤ 2 * ε * ∑ i, κ l i * |t i| := fun l =>
    abs_le_of_le_kernel (fun j i => (hκ j i).le) hκκ hε hεC (fun i => abs_nonneg (t i)) hφ hsj l
  -- the bound on the blocks
  have hu' : ∀ i, blockNorm (u i) j ≤ κ j i := by
    intro i
    by_cases hij : j = i
    · subst hij
      rw [hu1]
      exact hκ1 j
    · exact (hu i j hij).trans (mul_le_of_le_one_left (hκ j i).le hε1)
  have hsum : blockNorm (∑ i, s i • u i) j ≤ 2 * ε * (C₁ * ∑ i, κ j i * |t i|) := by
    refine (blockNorm_sum_le _ _ _).trans ?_
    calc ∑ i, blockNorm (s i • u i) j ≤ ∑ i, κ j i * (2 * ε * ∑ l, κ i l * |t l|) := by
          refine sum_le_sum fun i _ => ?_
          rw [blockNorm_smul, mul_comm]
          exact mul_le_mul (hu' i) (hs2 i) (abs_nonneg _) (hκ j i).le
      _ = 2 * ε * ∑ i, κ j i * ∑ l, κ i l * |t l| := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * ε * (C₁ * ∑ i, κ j i * |t i|) :=
          mul_le_mul_of_nonneg_left
            (sum_mul_sum_kernel_mul_le hκκ (fun i => abs_nonneg (t i)) j) (by positivity)
  have hrearr : ∑ i, t i • a i - ∑ i, s i • u i - t j • a j =
      (∑ i, t i • a i - t j • a j) - ∑ i, s i • u i := by abel
  rw [hrearr]
  calc blockNorm ((∑ i, t i • a i - t j • a j) - ∑ i, s i • u i) j
      ≤ blockNorm (∑ i, t i • a i - t j • a j) j + blockNorm (∑ i, s i • u i) j :=
        blockNorm_sub_le _ _ _
    _ ≤ ε * ∑ i, κ j i * |t i| + 2 * ε * (C₁ * ∑ i, κ j i * |t i|) :=
        add_le_add (blockNorm_sum_sub_le hκ hε ha j) hsum
    _ = ε * (1 + 2 * C₁) * ∑ i, κ j i * |t i| := by ring

end Vector

/-- `|t| ≤ A + B` implies `t² ≤ 2A² + 2B²`. -/
private lemma sq_le_two_mul_sq_add {t A B : ℝ} (h : |t| ≤ A + B) :
    t ^ 2 ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
  have h1 : t ^ 2 ≤ (A + B) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h2 : 2 * A ^ 2 + 2 * B ^ 2 - (A + B) ^ 2 = (A - B) ^ 2 := by ring
  linarith [sq_nonneg (A - B)]

/-- **Lower bound for the vector of display (PS).** If the blocks of `y` are within
`Λ ∑ᵢ κ_{ji} |t_i|` of `t_j a_{j,j}`, where `|a_{j,j}| = 1` whenever `t_j ≠ 0`, and the kernel has
row and column sums at most `R` with `2 (Λ R)² ≤ 1/2`, then `∑ t_j² ≤ 4 ∑ |y_j|²`. -/
theorem sum_sq_le_four_mul_sum_blockNorm_sq {κ : Fin J → Fin J → ℝ} {R Λ : ℝ}
    (hκ : ∀ j i, 0 ≤ κ j i) (hR : 0 ≤ R) (hrow : ∀ j, ∑ i, κ j i ≤ R)
    (hcol : ∀ i, ∑ j, κ j i ≤ R) (hΛR : 2 * (Λ * R) ^ 2 ≤ 1 / 2)
    {a : Fin J → Fin J → Fin b → ℝ} {t : Fin J → ℝ} (ha1 : ∀ j, t j ≠ 0 → blockNorm (a j) j = 1)
    {y : Fin J → Fin b → ℝ} (hy : ∀ j, blockNorm (y - t j • a j) j ≤ Λ * ∑ i, κ j i * |t i|) :
    ∑ j, t j ^ 2 ≤ 4 * ∑ j, blockNorm y j ^ 2 := by
  have hj : ∀ j, t j ^ 2 ≤ 2 * blockNorm y j ^ 2 + 2 * (Λ ^ 2 * (∑ i, κ j i * |t i|) ^ 2) := by
    intro j
    have hB := hy j
    have hB0 := blockNorm_nonneg (y - t j • a j) j
    have hta : |t j| ≤ blockNorm y j + blockNorm (y - t j • a j) j := by
      have h1 : |t j| = blockNorm (t j • a j) j := by
        rw [blockNorm_smul]
        by_cases htj : t j = 0
        · simp [htj]
        · rw [ha1 j htj, mul_one]
      rw [h1]
      calc blockNorm (t j • a j) j = blockNorm (y - (y - t j • a j)) j := by rw [sub_sub_cancel]
        _ ≤ blockNorm y j + blockNorm (y - t j • a j) j := blockNorm_sub_le _ _ _
    have h2 := sq_le_two_mul_sq_add hta
    have h3 : blockNorm (y - t j • a j) j ^ 2 ≤ Λ ^ 2 * (∑ i, κ j i * |t i|) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hB0 hB 2
    linarith
  have hschur := sum_sq_sum_kernel_mul_le hκ hR hrow hcol (fun i => |t i|)
  simp only [sq_abs] at hschur
  have hsum : ∑ j, t j ^ 2 ≤ 2 * ∑ j, blockNorm y j ^ 2 + 2 * Λ ^ 2 * (R ^ 2 * ∑ j, t j ^ 2) := by
    calc ∑ j, t j ^ 2 ≤ ∑ j, (2 * blockNorm y j ^ 2 + 2 * (Λ ^ 2 * (∑ i, κ j i * |t i|) ^ 2)) :=
          sum_le_sum fun j _ => hj j
      _ = 2 * ∑ j, blockNorm y j ^ 2 + 2 * Λ ^ 2 * ∑ j, (∑ i, κ j i * |t i|) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, mul_assoc]
      _ ≤ 2 * ∑ j, blockNorm y j ^ 2 + 2 * Λ ^ 2 * (R ^ 2 * ∑ j, t j ^ 2) := by
          gcongr
  have hT : 0 ≤ ∑ j, t j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hc : 2 * Λ ^ 2 * (R ^ 2 * ∑ j, t j ^ 2) ≤ 1 / 2 * ∑ j, t j ^ 2 := by
    rw [← mul_assoc, show 2 * Λ ^ 2 * R ^ 2 = 2 * (Λ * R) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hΛR hT
  linarith

end SandpileBall
