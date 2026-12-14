import SandpilePercolationBall.Green.SlotsPlacement
import SandpilePercolationBall.Green.MultiFlipPacking

/-!
# Row sums of the kernel on the points grouped in blocks

Let `y` be the points of `SandpileBall.slotPoint`, in `J ≤ N²` blocks of `k` points, each moved by
at most `ρ`, in a space of dimension `n`, and suppose that `2 ((k - 1) l + 2 ρ) ≤ σ` and
`|K i j| ≤ P (d₀ ∨ |y i - y j|)^{-n}` between blocks. Points of distinct blocks are at least half
as far apart as the anchors of the blocks, so the packing bound `SandpileBall.sum_meshKernel_le`
bounds the row sums between blocks by `P k 2^n 6^n (2 + 2 log (4 N)) σ^{-n}`. If `|K i j| ≤ C₀` for
distinct points of one block, the whole off-diagonal row sum is at most `(k - 1) C₀` plus this
bound. The rows carry factors `t i` with `|t i| ≤ 1`.
-/

open Finset RealInnerProductSpace

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {x₀ e₁ e₂ n : E} {σ l ρ d₀ : ℝ} {N J k : ℕ}

/-- **The kernel between blocks.** If each point is moved by at most `ρ` and
`2 ((k - 1) l + 2 ρ) ≤ σ`, then for points `i, j` of distinct blocks the mesh kernel of the points
is at most `2^p` times the mesh kernel of the anchors with spacing `σ`. -/
theorem meshKernel_le_of_block_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0)
    (hn : ‖n‖ = 1) (hσ : 0 < σ) (hl : 0 ≤ l) (hkσ : 2 * ((k - 1) * l + 2 * ρ) ≤ σ)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    {i j : Fin J × Fin k} (hij : i.1 ≠ j.1) (p : ℕ) :
    meshKernel y d₀ p i j ≤
      2 ^ p * meshKernel (fun b : Fin J => blockAnchor x₀ e₁ e₂ σ N b) σ p i.1 j.1 := by
  set A := ‖blockAnchor x₀ e₁ e₂ σ N i.1 - blockAnchor x₀ e₁ e₂ σ N j.1‖ with hA
  have hσA : σ ≤ A := le_norm_blockAnchor_sub he₁ he₂ he hσ.le (Fin.val_injective.ne hij)
  have hAd := norm_blockAnchor_sub_le_dist hn hl hy i j
  rw [← hA] at hAd
  have hhalf : A / 2 ≤ dist (y i) (y j) := by linarith
  have hA0 : 0 < A / 2 := by linarith
  have hmesh : meshKernel (fun b : Fin J => blockAnchor x₀ e₁ e₂ σ N b) σ p i.1 j.1 =
      (A ^ p)⁻¹ := by
    rw [meshKernel, dist_eq_norm, ← hA, max_eq_right hσA]
  rw [hmesh]
  calc meshKernel y d₀ p i j ≤ ((A / 2) ^ p)⁻¹ := meshKernel_le_of_le_dist hA0 hhalf
    _ = 2 ^ p * (A ^ p)⁻¹ := by rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]

/-- `∑_{(b, c)} f b = k ∑_b f b` over the positions `Fin J × Fin k`. -/
lemma sum_prod_fst_eq (f : Fin J → ℝ) : ∑ j : Fin J × Fin k, f j.1 = k * ∑ b, f b := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

variable [FiniteDimensional ℝ E] {p : ℕ}

/-- **Row sums between blocks.** Let `E` have dimension `p`, let each point of the blocks
`b < J ≤ N²`, `N ≥ 1`, be moved by at most `ρ`, with `2 ((k - 1) l + 2 ρ) ≤ σ`, and let
`|K i j| ≤ P (d₀ ∨ |y i - y j|)^{-p}` for points of distinct blocks. If `|t i| ≤ 1`, then
`∑_{j ∉ block of i} |t i K i j| ≤ P k 2^p 6^p (2 + 2 log (4 N)) σ^{-p}`. -/
theorem sum_abs_mul_kernel_block_ne_le (hdim : Module.finrank ℝ E = p) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (hn : ‖n‖ = 1) (hσ : 0 < σ) (hl : 0 ≤ l) (hN : 1 ≤ N)
    (hJ : J ≤ N * N) (hkσ : 2 * ((k - 1) * l + 2 * ρ) ≤ σ) {y : Fin J × Fin k → E}
    (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    {t : Fin J × Fin k → ℝ} {K : Fin J × Fin k → Fin J × Fin k → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (ht : ∀ i, |t i| ≤ 1) (hK : ∀ i j, i.1 ≠ j.1 → |K i j| ≤ P * meshKernel y d₀ p i j)
    (i : Fin J × Fin k) :
    ∑ j with j.1 ≠ i.1, |t i * K i j| ≤
      P * k * 2 ^ p * (6 ^ p * (2 + 2 * Real.log (4 * N)) / σ ^ p) := by
  set a := fun b : Fin J => blockAnchor x₀ e₁ e₂ σ N b with ha
  set C := meshKernel a σ p with hC
  have hC0 : ∀ b b', 0 ≤ C b b' := meshKernel_nonneg hσ.le
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsep : ∀ b b', b ≠ b' → σ ≤ dist (a b) (a b') := fun b b' hb => by
    rw [dist_eq_norm]
    exact le_norm_blockAnchor_sub he₁ he₂ he hσ.le (Fin.val_injective.ne hb)
  have hdiam : ∀ b b', dist (a b) (a b') ≤ 4 * σ * N := fun b b' => by
    have h₁ := norm_blockAnchor_sub_le (x₀ := x₀) he₁ he₂ hσ.le (lt_of_lt_of_le b.2 hJ)
    have h₂ := norm_blockAnchor_sub_le (x₀ := x₀) he₁ he₂ hσ.le (lt_of_lt_of_le b'.2 hJ)
    have h₃ := norm_sub_le (a b - x₀) (a b' - x₀)
    rw [sub_sub_sub_cancel_right] at h₃
    rw [dist_eq_norm]
    linarith
  have hσN : σ ≤ 4 * σ * N := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 4 * N by linarith) hσ.le
    linarith
  have hrow := sum_meshKernel_le hσ hsep hdiam hσN i.1
  rw [hdim, show 4 * σ * N / σ = 4 * N by field_simp] at hrow
  have hterm : ∀ j : Fin J × Fin k, j.1 ≠ i.1 → |t i * K i j| ≤ P * 2 ^ p * C i.1 j.1 := by
    intro j hj
    rw [abs_mul]
    calc |t i| * |K i j| ≤ 1 * |K i j| := by gcongr; exact ht i
      _ = |K i j| := one_mul _
      _ ≤ P * meshKernel y d₀ p i j := hK i j (Ne.symm hj)
      _ ≤ P * (2 ^ p * C i.1 j.1) := by
          gcongr
          exact meshKernel_le_of_block_ne he₁ he₂ he hn hσ hl hkσ hy (Ne.symm hj) p
      _ = P * 2 ^ p * C i.1 j.1 := by ring
  calc ∑ j with j.1 ≠ i.1, |t i * K i j|
        ≤ ∑ j : Fin J × Fin k with j.1 ≠ i.1, P * 2 ^ p * C i.1 j.1 :=
        sum_le_sum fun j hj => hterm j (mem_filter.1 hj).2
    _ ≤ ∑ j : Fin J × Fin k, P * 2 ^ p * C i.1 j.1 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ => by
          have := hC0 i.1 j.1
          positivity
    _ = P * 2 ^ p * (k * ∑ b, C i.1 b) := by
        rw [← mul_sum, sum_prod_fst_eq (fun b => C i.1 b)]
    _ ≤ P * 2 ^ p * (k * (6 ^ p * (2 + 2 * Real.log (4 * N)) / σ ^ p)) := by
        gcongr
    _ = P * k * 2 ^ p * (6 ^ p * (2 + 2 * Real.log (4 * N)) / σ ^ p) := by ring

omit [FiniteDimensional ℝ E] in
/-- **The whole off-diagonal row sums.** If `|t i| ≤ 1`, `|K (b, c) (b, c')| ≤ C₀` for
`c ≠ c'` with `C₀ ≥ 0`, and the row sums of `|t i K i j|` over the other blocks are at most `ε`,
then `∑_{j ≠ i} |t i K i j| ≤ (k - 1) C₀ + ε`. -/
theorem sum_abs_mul_kernel_erase_le {t : Fin J × Fin k → ℝ}
    {K : Fin J × Fin k → Fin J × Fin k → ℝ} {C₀ ε : ℝ} (hC₀ : 0 ≤ C₀) (ht : ∀ i, |t i| ≤ 1)
    (hblock : ∀ b c c', c ≠ c' → |K (b, c) (b, c')| ≤ C₀)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤ ε) (i : Fin J × Fin k) :
    ∑ j ∈ univ.erase i, |t i * K i j| ≤ (k - 1) * C₀ + ε := by
  rw [← sum_filter_add_sum_filter_not (univ.erase i) (fun j => j.1 = i.1)]
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Fin.pos_iff_nonempty.2 ⟨i.2⟩).ne'
  have hsub : (univ.erase i).filter (fun j => j.1 = i.1) ⊆
      (univ.erase i.2).image (fun c => (i.1, c)) := by
    intro j hj
    obtain ⟨hj₁, hj₂⟩ := mem_filter.1 hj
    refine mem_image.2 ⟨j.2, mem_erase.2 ⟨fun h => (mem_erase.1 hj₁).1 (Prod.ext hj₂ h),
      mem_univ _⟩, Prod.ext hj₂.symm rfl⟩
  have hcard : (((univ.erase i).filter (fun j => j.1 = i.1)).card : ℝ) ≤ k - 1 := by
    have h₁ := (card_le_card hsub).trans card_image_le
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h₁
    have h₂ : (((univ.erase i).filter (fun j => j.1 = i.1)).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast h₁
    rwa [Nat.cast_sub hk, Nat.cast_one] at h₂
  have hsame : ∑ j ∈ (univ.erase i).filter (fun j => j.1 = i.1), |t i * K i j| ≤
      (k - 1) * C₀ := by
    refine (sum_le_card_nsmul _ _ C₀ fun j hj => ?_).trans ?_
    · obtain ⟨hj₁, hj₂⟩ := mem_filter.1 hj
      have hc : i.2 ≠ j.2 := fun h => (mem_erase.1 hj₁).1 (Prod.ext hj₂ h.symm)
      have hj' : j = (i.1, j.2) := Prod.ext hj₂ rfl
      rw [abs_mul, hj']
      calc |t i| * |K i (i.1, j.2)| ≤ 1 * |K i (i.1, j.2)| := by gcongr; exact ht i
        _ ≤ C₀ := by rw [one_mul]; exact hblock i.1 i.2 j.2 hc
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard hC₀
  have hother : ∑ j ∈ (univ.erase i).filter (fun j => ¬j.1 = i.1), |t i * K i j| ≤ ε := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => abs_nonneg _) (hinter i)
    intro j hj
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2⟩
  linarith

/-- **Row sums.** Under the hypotheses of `sum_abs_mul_kernel_block_ne_le`, if moreover
`|K (b, c) (b, c')| ≤ C₀` for `c ≠ c'` with `C₀ ≥ 0`, then with
`ε = P k 2^p 6^p (2 + 2 log (4 N)) σ^{-p}` the row sums of `|t i K i j|` over the other blocks are
at most `ε`, and the whole off-diagonal row sums at most `(k - 1) C₀ + ε`. -/
theorem slots_row_sums (hdim : Module.finrank ℝ E = p) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (hn : ‖n‖ = 1) (hσ : 0 < σ) (hl : 0 ≤ l) (hN : 1 ≤ N)
    (hJ : J ≤ N * N) (hkσ : 2 * ((k - 1) * l + 2 * ρ) ≤ σ) {y : Fin J × Fin k → E}
    (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    {t : Fin J × Fin k → ℝ} {K : Fin J × Fin k → Fin J × Fin k → ℝ} {P C₀ : ℝ} (hP : 0 ≤ P)
    (hC₀ : 0 ≤ C₀) (ht : ∀ i, |t i| ≤ 1)
    (hK : ∀ i j, i.1 ≠ j.1 → |K i j| ≤ P * meshKernel y d₀ p i j)
    (hblock : ∀ b c c', c ≠ c' → |K (b, c) (b, c')| ≤ C₀) :
    (∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤
        P * k * 2 ^ p * (6 ^ p * (2 + 2 * Real.log (4 * N)) / σ ^ p)) ∧
      ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤
        (k - 1) * C₀ + P * k * 2 ^ p * (6 ^ p * (2 + 2 * Real.log (4 * N)) / σ ^ p) := by
  have hinter := sum_abs_mul_kernel_block_ne_le hdim he₁ he₂ he hn hσ hl hN hJ hkσ hy hP ht hK
  exact ⟨hinter, sum_abs_mul_kernel_erase_le hC₀ ht hblock hinter⟩

end SandpileBall
