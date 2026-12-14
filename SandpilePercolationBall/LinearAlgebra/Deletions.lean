import Mathlib.Tactic.Module
import SandpilePercolationBall.LinearAlgebra.DeletionVector
import SandpilePercolationBall.LinearAlgebra.Packing
import SandpilePercolationBall.LinearAlgebra.Recording

/-!
# Determining the deletions

The possible originals giving one graph are indexed by words of length `J` on `q` letters.
Positions `x_i ∈ ℝ^d` are at mutual distance at least one, and outputs consist of one block of
`b` coordinates per position. For a fixed word `w` there are, for each position `i`, a column
`u_i` and, for every alternative letter `e ≠ w_i`, a column `v_{i,e}`, together with a subspace `S`
of dimension at most `k`. Suppose that for every word of the family

* (a) on block `i`, `u_i ≠ 0` and `u_i, v_{i,e}` are independent, and every combination `z` of
  `u_i, v_{i,e}` satisfies `|z_j| ≤ ε K_{ji} |z_i|` for `j ≠ i`, where
  `K_{ji} = (1 + |x_i - x_j|)^(-a₀)` with `a₀ > 3d/2`;
* (b) for every other word `w'` of the family, with change set `I`, there is a relation
  `∑_{i ∈ I} c_i v_{i,w'_i} ∈ S + span{u_i}` with all `c_i ≠ 0`.

If `ε` is small in terms of `d` and `a₀`, the family has at most
`∑_{j ≤ C J (k/J)^η₀} (J choose j) q^j` words, for some `η₀ > 0` and `C = C(d, a₀, b)`.

## Proof

Normalize `u_i` so that its block `i` is a unit vector, and write `D` for the blockwise scalar
product with these unit vectors. Adjust each alternative by a multiple of `u_i` so that its block
`i` is a unit vector orthogonal to that of `u_i`. Relation (b) gives a vector
`y ∈ T = (S + span{u_i}) ∩ ker D` with `∑ t_j² ≤ 4 ∑ |y_j|²` and
`|y_j - t_j a_{j,j}| ≤ C ε ∑ᵢ K_{ji} |t_i|`, where `t` is supported on `I` (display (PS),
`SandpileBall.exists_mem_inf_ker_blockProj`); `T` has dimension at most `k`. Blockwise
sparsification of `T` gives weights `W_j`, at most `8k` of them positive, with total at most
`4bJ`. Choose `d/2 < σ/2 < γ < a₀ - d`. If `w'` agrees with `w` on the recording set (the positions
`i` with `(1 + |x_i - x_j|)^(2γ) ≤ 1 + W_j` for some `j` of positive weight), then
`√W_j |y_j| ≤ C ε ∑ᵢ (1 + |x_i - x_j|)^(-(a₀ - γ)) |t_i|`, which contradicts (PS) for small `ε`.
The recording set has at most `C J (k/J)^(1 - σ/2γ)` positions by packing and concavity, and the
count follows by recording the letters on it.

## Main statements

* `SandpileBall.exists_weights_determining`: for one word, weights whose recording set
  determines the word within the family.
* `SandpileBall.card_le_of_deletion_relations`: the bound on the number of words.
-/

open Finset Module

namespace SandpileBall

/-! ### Scalar inequalities -/

/-- Away from the recording radius the weight is absorbed by the kernel: if
`1 + W < (1 + D)^(2γ)` then `√W (1 + D)^(-a) ≤ (1 + D)^(-(a - γ))`. -/
private lemma sqrt_mul_rpow_neg_le {D W γ a : ℝ} (hD : 0 ≤ D)
    (h : 1 + W < (1 + D) ^ (2 * γ)) : √W * (1 + D) ^ (-a) ≤ (1 + D) ^ (-(a - γ)) := by
  have hpos : 0 < 1 + D := by linarith
  have hsq : (1 + D) ^ (2 * γ) = ((1 + D) ^ γ) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
    congr 1
    push_cast
    ring
  have h1 : √W ≤ (1 + D) ^ γ := by
    rw [Real.sqrt_le_left (Real.rpow_nonneg hpos.le _), ← hsq]
    linarith
  calc √W * (1 + D) ^ (-a) ≤ (1 + D) ^ γ * (1 + D) ^ (-a) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hpos.le _)
    _ = (1 + D) ^ (-(a - γ)) := by
        rw [← Real.rpow_add hpos]
        congr 1
        ring

/-- The smallness conditions on `ε`. -/
private lemma exists_eps {R R' C₁ : ℝ} (hR : 0 ≤ R) (hR' : 0 ≤ R') (hC₁ : 0 ≤ C₁) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε * C₁ ≤ 1 / 2 ∧ 2 * (ε * (1 + 2 * C₁) * R) ^ 2 ≤ 1 / 2 ∧
      4 * (ε * (1 + 2 * C₁) * R') ^ 2 < 1 := by
  set L := 1 + 2 * C₁
  set M := 1 + R + R'
  have hL : 1 ≤ L := by linarith
  have hM : 1 ≤ M := by linarith
  set ε := 1 / (4 * L * M)
  have hε : 0 < ε := by positivity
  have hεLM : ε * L * M = 1 / 4 := by
    simp only [ε]
    field_simp
  have hεL : ε * L ≤ 1 / 4 := by
    calc ε * L = ε * L * 1 := (mul_one _).symm
      _ ≤ ε * L * M := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = 1 / 4 := hεLM
  have hεLR : ∀ X, 0 ≤ X → X ≤ M → (ε * L * X) ^ 2 ≤ 1 / 16 := by
    intro X hX0 hXM
    have : ε * L * X ≤ 1 / 4 := by
      rw [← hεLM]
      exact mul_le_mul_of_nonneg_left hXM (by positivity)
    calc (ε * L * X) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 1 / 16 := by norm_num
  refine ⟨ε, hε, ?_, ?_, ?_, ?_⟩
  · calc ε = ε * 1 := (mul_one _).symm
      _ ≤ ε * L := mul_le_mul_of_nonneg_left hL hε.le
      _ ≤ 1 := by linarith
  · calc ε * C₁ ≤ ε * L := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ ≤ 1 / 2 := by linarith
  · have := hεLR R hR (by linarith)
    linarith
  · have := hεLR R' hR' (by linarith)
    linarith

private lemma false_of_le_mul {Q c : ℝ} (hQ : 0 < Q) (hc : c < 1) (h : Q ≤ c * Q) : False := by
  have := mul_lt_mul_of_pos_right hc hQ
  linarith

/-! ### Adjusting the alternatives -/

/-- **Adjusted alternative.** Let `û = n⁻¹ u` be normalized on block `i`. Subtracting from `v` its
component along `û` on block `i` and normalizing gives `a` with `⟪û_i, a_i⟫ = 0`, `|a_i| = 1`,
`v = m a + c û` for some `m > 0`, and the decay of the combinations of `u, v` passes to `a`. -/
private lemma exists_adjusted_alternative {J b : ℕ} {u v : Fin J → Fin b → ℝ} {i : Fin J}
    (K : Fin J → ℝ) {n : ℝ} (hn : 0 < n) (hun : blockNorm u i = n)
    (hli : LinearIndependent ℝ ![u i, v i])
    (hdec : ∀ α β : ℝ, ∀ j, j ≠ i →
      blockNorm (α • u + β • v) j ≤ K j * blockNorm (α • u + β • v) i) :
    ∃ (a : Fin J → Fin b → ℝ) (m c : ℝ), 0 < m ∧ (n⁻¹ • u) i ⬝ᵥ a i = 0 ∧ blockNorm a i = 1 ∧
      (∀ j, j ≠ i → blockNorm a j ≤ K j) ∧ v = m • a + c • (n⁻¹ • u) := by
  set û := n⁻¹ • u with hû
  set c := û i ⬝ᵥ v i
  set v' := v - c • û with hv'
  have hû1 : blockNorm û i = 1 := by
    rw [hû, blockNorm_smul, hun, abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
  have hv'i : v' i ≠ 0 := by
    intro h
    have h' : v i - c • (n⁻¹ • u i) = 0 := by simpa [v', û] using h
    have := LinearIndependent.pair_iff.1 hli (-(c * n⁻¹)) 1 (by rw [← h']; module)
    exact one_ne_zero this.2
  set m := blockNorm v' i
  have hm : 0 < m := blockNorm_pos hv'i
  have hnorm : blockNorm (m⁻¹ • v') i = 1 := by
    rw [blockNorm_smul, abs_of_pos (inv_pos.2 hm), inv_mul_cancel₀ hm.ne']
  refine ⟨m⁻¹ • v', m, c, hm, ?_, hnorm, fun j hj => ?_, ?_⟩
  · simp only [v', Pi.smul_apply, Pi.sub_apply, dotProduct_smul, dotProduct_sub, smul_eq_mul]
    rw [dotProduct_self_eq_blockNorm_sq, hû1]
    simp [c]
  · have heq : m⁻¹ • v' = (-(m⁻¹ * c * n⁻¹)) • u + m⁻¹ • v := by
      rw [hv', hû]
      module
    have := hdec (-(m⁻¹ * c * n⁻¹)) m⁻¹ j hj
    rw [← heq, hnorm, mul_one] at this
    exact this
  · rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, hv', sub_add_cancel]

/-! ### The recording set of one word -/

/-- **One word is determined by its recording set.** Under (a) and (b) at the word `w`, there are
weights `W ≥ 0` on the blocks, at most `8k` of them nonzero and of total at most `4Jb`, such that
every word of the family agreeing with `w` on the recording set `recordingSet x γ W` is `w`. -/
theorem exists_weights_determining {E : Type*} [PseudoMetricSpace E] {J q b k : ℕ}
    {x : Fin J → E} {a₀ γ ε R R' : ℝ} (ha₀ : 0 ≤ a₀)
    (hR : 0 ≤ R) (hrow : ∀ j, ∑ i, decayKernel x a₀ j i ≤ R)
    (hR' : 0 ≤ R') (hrow' : ∀ j, ∑ i, decayKernel x (a₀ - γ) j i ≤ R')
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hεC : ε * (2 ^ a₀ * (2 * R)) ≤ 1 / 2)
    (hεR : 2 * (ε * (1 + 2 * (2 ^ a₀ * (2 * R))) * R) ^ 2 ≤ 1 / 2)
    (hεR' : 4 * (ε * (1 + 2 * (2 ^ a₀ * (2 * R))) * R') ^ 2 < 1)
    (hq : 2 ≤ q) (Wd : Finset (Fin J → Fin q)) (w : Fin J → Fin q)
    (u : Fin J → Fin J → Fin b → ℝ) (v : Fin J → Fin q → Fin J → Fin b → ℝ)
    (S : Submodule ℝ (Fin J → Fin b → ℝ)) (hS : finrank ℝ S ≤ k)
    (ha : ∀ i, u i i ≠ 0 ∧ ∀ e, e ≠ w i → LinearIndependent ℝ ![u i i, v i e i] ∧
      ∀ α β : ℝ, ∀ j, j ≠ i → blockNorm (α • u i + β • v i e) j ≤
        ε * (1 + dist (x i) (x j)) ^ (-a₀) * blockNorm (α • u i + β • v i e) i)
    (hb : ∀ w' ∈ Wd, ∃ c : Fin J → ℝ, (∀ i, w' i ≠ w i → c i ≠ 0) ∧
      ∑ i ∈ univ.filter (fun i => w' i ≠ w i), c i • v i (w' i) ∈
        S ⊔ Submodule.span ℝ (Set.range u)) :
    ∃ W : Fin J → ℝ, (∀ j, 0 ≤ W j) ∧ (univ.filter fun j => W j ≠ 0).card ≤ 8 * k ∧
      ∑ j, W j ≤ 4 * (J * b) ∧
      ∀ w' ∈ Wd, (∀ i ∈ recordingSet x γ W, w' i = w i) → w' = w := by
  set κ := decayKernel x a₀ with hκdef
  set κ' := decayKernel x (a₀ - γ) with hκ'def
  set C₁ : ℝ := 2 ^ a₀ * (2 * R) with hC₁
  set Λ : ℝ := ε * (1 + 2 * C₁) with hΛ
  have hcol : ∀ i, ∑ j, κ j i ≤ R := fun i => by
    simpa only [κ, decayKernel_comm x a₀ _ i] using hrow i
  have hcol' : ∀ i, ∑ j, κ' j i ≤ R' := fun i => by
    simpa only [κ', decayKernel_comm x (a₀ - γ) _ i] using hrow' i
  have hκκ : ∀ j i, ∑ l, κ j l * κ l i ≤ C₁ * κ j i := sum_decayKernel_mul_le x ha₀ hrow hcol
  -- the decay of `u` alone
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.2 hq
  have hu_dec : ∀ i j, j ≠ i → blockNorm (u i) j ≤ ε * κ j i * blockNorm (u i) i := by
    intro i j hji
    obtain ⟨e, he⟩ := exists_ne (w i)
    have h := ((ha i).2 e he).2 1 0 j hji
    simp only [one_smul, zero_smul, add_zero] at h
    exact h
  -- normalization of `u`
  set n : Fin J → ℝ := fun i => blockNorm (u i) i with hn
  have hn0 : ∀ i, 0 < n i := fun i => blockNorm_pos (ha i).1
  set û : Fin J → Fin J → Fin b → ℝ := fun i => (n i)⁻¹ • u i with hû
  have hû1 : ∀ i, blockNorm (û i) i = 1 := fun i => by
    simp only [û, blockNorm_smul, abs_of_pos (inv_pos.2 (hn0 i))]
    exact inv_mul_cancel₀ (hn0 i).ne'
  have hû : ∀ i j, j ≠ i → blockNorm (û i) j ≤ ε * κ j i := fun i j hji => by
    simp only [û, blockNorm_smul, abs_of_pos (inv_pos.2 (hn0 i))]
    rw [inv_mul_le_iff₀ (hn0 i), mul_comm]
    exact hu_dec i j hji
  -- the subspace and its weights
  set T := (S ⊔ Submodule.span ℝ (Set.range û)) ⊓ LinearMap.ker (blockProj û)
  have hT : finrank ℝ T ≤ k :=
    (finrank_inf_ker_blockProj_le (fun j i => decayKernel_pos x a₀ j i) hκκ hε hεC hû1 hû
      S).trans hS
  obtain ⟨W, hW0, hWcard, hWsum, hWy⟩ := exists_block_weights T
  refine ⟨W, hW0, hWcard.trans (by omega), hWsum, fun w' hw' hagree => ?_⟩
  by_contra hne
  obtain ⟨c, hc0, hcmem⟩ := hb w' hw'
  -- the adjusted alternatives
  have hadj : ∀ i, ∃ (a : Fin J → Fin b → ℝ) (m cf : ℝ), w' i ≠ w i →
      0 < m ∧ û i i ⬝ᵥ a i = 0 ∧ blockNorm a i = 1 ∧
        (∀ j, j ≠ i → blockNorm a j ≤ ε * κ j i) ∧ v i (w' i) = m • a + cf • û i := by
    intro i
    by_cases hi : w' i ≠ w i
    · obtain ⟨a, m, cf, h⟩ := exists_adjusted_alternative
        (fun j => ε * (1 + dist (x i) (x j)) ^ (-a₀)) (hn0 i) rfl ((ha i).2 _ hi).1
        ((ha i).2 _ hi).2
      exact ⟨a, m, cf, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h => absurd h hi⟩
  choose aa m cf haa using hadj
  set t : Fin J → ℝ := fun i => if w' i ≠ w i then c i * m i else 0 with ht_def
  have ht : ∀ i, t i ≠ 0 → w' i ≠ w i := fun i h hi => h (by simp [t, hi])
  -- the relation in terms of the adjusted alternatives
  have hmem : ∑ i, t i • aa i ∈ S ⊔ Submodule.span ℝ (Set.range û) := by
    have hsum_eq : ∑ i, t i • aa i =
        ∑ i ∈ univ.filter (fun i => w' i ≠ w i), c i • v i (w' i) -
          ∑ i ∈ univ.filter (fun i => w' i ≠ w i), (c i * cf i) • û i := by
      rw [← sum_sub_distrib, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : w' i ≠ w i
      · simp only [t, hi, ne_eq, not_false_eq_true, ↓reduceIte]
        rw [(haa i hi).2.2.2.2]
        module
      · simp [t, hi]
    rw [hsum_eq]
    refine Submodule.sub_mem _ ?_
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    have hle : S ⊔ Submodule.span ℝ (Set.range u) ≤ S ⊔ Submodule.span ℝ (Set.range û) := by
      refine sup_le_sup_left (Submodule.span_le.2 ?_) S
      rintro _ ⟨i, rfl⟩
      have hu_eq : u i = n i • û i := by
        simp only [û, smul_smul, mul_inv_cancel₀ (hn0 i).ne', one_smul]
      rw [SetLike.mem_coe, hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hle hcmem
  -- the vector of display (PS)
  obtain ⟨y, hyT, hy⟩ := exists_mem_inf_ker_blockProj (κ := κ) (C₁ := C₁) (u := û) (a := aa)
    (t := t) (fun j i => decayKernel_pos x a₀ j i) (fun i => (decayKernel_self x a₀ i).ge) hκκ
    hε hε1 hεC hû1 hû (fun i hti => (haa i (ht i hti)).2.1)
    (fun i j hti hj => (haa i (ht i hti)).2.2.2.1 j hj) S hmem
  have h1 : ∑ j, t j ^ 2 ≤ 4 * ∑ j, blockNorm y j ^ 2 :=
    sum_sq_le_four_mul_sum_blockNorm_sq (fun j i => (decayKernel_pos x a₀ j i).le) hR hrow hcol
      hεR (fun j htj => (haa j (ht j htj)).2.2.1) hy
  have h2 := hWy y hyT
  -- away from the recording set the weights are absorbed by the kernel
  have h3 : ∀ j, W j * blockNorm y j ^ 2 ≤ Λ ^ 2 * (∑ i, κ' j i * |t i|) ^ 2 := by
    intro j
    by_cases hWj : W j = 0
    · rw [hWj, zero_mul]
      positivity
    have hjrec : j ∈ recordingSet x γ W := mem_recordingSet.2
      ⟨j, hWj, by rw [dist_self, add_zero, Real.one_rpow]; linarith [hW0 j]⟩
    have htj : t j = 0 := by simp [t, hagree j hjrec]
    have hyj : blockNorm y j ≤ Λ * ∑ i, κ j i * |t i| := by simpa [htj] using hy j
    have hφ0 : 0 ≤ ∑ i, κ j i * |t i| :=
      sum_nonneg fun i _ => mul_nonneg (decayKernel_pos x a₀ j i).le (abs_nonneg _)
    have hφ : √(W j) * ∑ i, κ j i * |t i| ≤ ∑ i, κ' j i * |t i| := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hti : t i = 0
      · simp [hti]
      have hirec : i ∉ recordingSet x γ W := fun h => ht i hti (hagree i h)
      have hlt : 1 + W j < (1 + dist (x i) (x j)) ^ (2 * γ) := by
        by_contra hle
        push Not at hle
        exact hirec (mem_recordingSet.2 ⟨j, hWj, hle⟩)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (sqrt_mul_rpow_neg_le dist_nonneg hlt) (abs_nonneg _)
    calc W j * blockNorm y j ^ 2 ≤ W j * (Λ * ∑ i, κ j i * |t i|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (blockNorm_nonneg _ _) hyj 2) (hW0 j)
      _ = Λ ^ 2 * (√(W j) * ∑ i, κ j i * |t i|) ^ 2 := by
          rw [mul_pow (√(W j)), Real.sq_sqrt (hW0 j)]
          ring
      _ ≤ Λ ^ 2 * (∑ i, κ' j i * |t i|) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hφ0) hφ 2) (sq_nonneg _)
  have h4 := sum_sq_sum_kernel_mul_le (fun j i => (decayKernel_pos x (a₀ - γ) j i).le) hR' hrow'
    hcol' (fun i => |t i|)
  simp only [sq_abs] at h4
  have h5 : ∑ j, t j ^ 2 ≤ 4 * (Λ * R') ^ 2 * ∑ j, t j ^ 2 := by
    calc ∑ j, t j ^ 2 ≤ 4 * ∑ j, blockNorm y j ^ 2 := h1
      _ ≤ 4 * ∑ j, W j * blockNorm y j ^ 2 := by linarith
      _ ≤ 4 * ∑ j, Λ ^ 2 * (∑ i, κ' j i * |t i|) ^ 2 := by
          have := sum_le_sum fun j (_ : j ∈ univ) => h3 j
          linarith
      _ = 4 * Λ ^ 2 * ∑ j, (∑ i, κ' j i * |t i|) ^ 2 := by rw [← mul_sum, mul_assoc]
      _ ≤ 4 * Λ ^ 2 * (R' ^ 2 * ∑ j, t j ^ 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * (Λ * R') ^ 2 * ∑ j, t j ^ 2 := by ring
  obtain ⟨i₀, hi₀⟩ : ∃ i, w' i ≠ w i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  have hti₀ : t i₀ ≠ 0 := by
    simp only [t, hi₀, ne_eq, not_false_eq_true, ↓reduceIte]
    exact mul_ne_zero (hc0 i₀ hi₀) (haa i₀ hi₀).1.ne'
  have hpos : 0 < ∑ j, t j ^ 2 :=
    lt_of_lt_of_le (pow_pos (abs_pos.2 hti₀) 2 |>.trans_le (by rw [sq_abs]))
      (single_le_sum (f := fun j => t j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i₀))
  exact false_of_le_mul hpos hεR' h5

/-! ### The number of words -/

/-- **Determining the deletions.** Words of length `J` on `q` letters index the possible
originals; positions `x_i ∈ ℝ^d` are one-separated and outputs have a block of `b` coordinates
per position. If at every word `w` of the family `W` the columns `u w i`, `v w i e` and the
subspace `S w` of dimension at most `k` satisfy
(a) `u_i ≠ 0` on block `i`, `u_i, v_{i,e}` are independent on block `i` and every combination
`z` of them satisfies `|z_j| ≤ ε₀ (1 + |x_i - x_j|)^(-a₀) |z_i|` for `j ≠ i`, and
(b) for every other word `w'` of the family there is a relation
`∑_{w'_i ≠ w_i} c_i v_{i,w'_i} ∈ S + span{u_i}` with all `c_i ≠ 0`,
then `W` has at most `∑_{j ≤ C J (k/J)^η₀} (J choose j) q^j` elements. Here `a₀ > 3d/2`, and
`ε₀`, `C`, `η₀` are real numbers depending only on `d`, `a₀` and `b`. -/
theorem card_le_of_deletion_relations (d b : ℕ) (a₀ : ℝ) (ha₀ : 3 * d / 2 < a₀) :
    ∃ ε₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ η₀ > (0 : ℝ),
      ∀ (J q k : ℕ) (x : Fin J → EuclideanSpace ℝ (Fin d)),
      (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ∀ (W : Finset (Fin J → Fin q))
        (u : (Fin J → Fin q) → Fin J → Fin J → Fin b → ℝ)
        (v : (Fin J → Fin q) → Fin J → Fin q → Fin J → Fin b → ℝ)
        (S : (Fin J → Fin q) → Submodule ℝ (Fin J → Fin b → ℝ)),
        (∀ w ∈ W, Module.finrank ℝ (S w) ≤ k) →
        (∀ w ∈ W, ∀ i, u w i i ≠ 0 ∧
          ∀ e, e ≠ w i → LinearIndependent ℝ ![u w i i, v w i e i] ∧
            ∀ α β : ℝ, ∀ j, j ≠ i →
              blockNorm (α • u w i + β • v w i e) j ≤
                ε₀ * (1 + dist (x i) (x j)) ^ (-a₀) * blockNorm (α • u w i + β • v w i e) i) →
        (∀ w ∈ W, ∀ w' ∈ W, ∃ c : Fin J → ℝ, (∀ i, w' i ≠ w i → c i ≠ 0) ∧
          ∑ i ∈ Finset.univ.filter (fun i => w' i ≠ w i), c i • v w i (w' i) ∈
            S w ⊔ Submodule.span ℝ (Set.range (u w))) →
        (W.card : ℝ) ≤ ∑ j ∈ Finset.range (⌊C * J * ((k : ℝ) / J) ^ η₀⌋₊ + 1),
          ((J.choose j : ℕ) : ℝ) * (q : ℝ) ^ j := by
  have hd : (finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    rw [finrank_euclideanSpace_fin]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨σ, hσd, hσa⟩ : ∃ σ : ℝ, (d : ℝ) < σ ∧ σ < 2 * (a₀ - d) :=
    exists_between (by linarith)
  obtain ⟨γ, hγσ, hγa⟩ : ∃ γ : ℝ, σ / 2 < γ ∧ γ < a₀ - d := exists_between (by linarith)
  have hσ0 : 0 < σ := by linarith
  have hγ0 : 0 < γ := by linarith
  have ha₀0 : 0 ≤ a₀ := by linarith
  have hσγ : σ < 2 * γ := by linarith
  obtain ⟨R, hR0, hR⟩ := exists_sum_one_add_dist_rpow_neg_le (EuclideanSpace ℝ (Fin d))
    (σ := a₀) (by rw [hd]; linarith)
  obtain ⟨R', hR'0, hR'⟩ := exists_sum_one_add_dist_rpow_neg_le (EuclideanSpace ℝ (Fin d))
    (σ := a₀ - γ) (by rw [hd]; linarith)
  obtain ⟨Cσ, hCσ0, hCσ⟩ := exists_card_le_of_one_add_dist_le (EuclideanSpace ℝ (Fin d))
    (σ := σ) (by rw [hd]; linarith)
  obtain ⟨ε, hε0, hε1, hεC, hεR, hεR'⟩ :=
    exists_eps (C₁ := 2 ^ a₀ * (2 * R)) hR0 hR'0 (by positivity)
  have hη : 0 < 1 - σ / (2 * γ) := by
    have : σ / (2 * γ) < 1 := (div_lt_one (by positivity)).2 hσγ
    linarith
  refine ⟨ε, hε0, max 1 (Cσ * (8 * (8 + 4 * b))), lt_of_lt_of_le one_pos (le_max_left _ _),
    1 - σ / (2 * γ), hη, ?_⟩
  intro J q k x hx W u v S hS ha hb
  have hrow : ∀ j, ∑ i, decayKernel x a₀ j i ≤ R := fun j => by
    simpa only [decayKernel, dist_comm (x _) (x j)] using hR J x hx (x j)
  have hrow' : ∀ j, ∑ i, decayKernel x (a₀ - γ) j i ≤ R' := fun j => by
    simpa only [decayKernel, dist_comm (x _) (x j)] using hR' J x hx (x j)
  have hrec : ∀ w ∈ W, ∃ Rs : Finset (Fin J),
      Rs.card ≤ ⌊max 1 (Cσ * (8 * (8 + 4 * b))) * J * ((k : ℝ) / J) ^ (1 - σ / (2 * γ))⌋₊ ∧
        ∀ w' ∈ W, (∀ i ∈ Rs, w' i = w i) → w' = w := by
    intro w hw
    by_cases hq : 2 ≤ q
    · obtain ⟨Wt, hW0, hWcard, hWsum, hdet⟩ := exists_weights_determining ha₀0 hR0 hrow
        hR'0 hrow' hε0.le hε1 hεC hεR hεR' hq W w (u w) (v w) (S w) (hS w hw) (ha w hw)
        (hb w hw)
      exact ⟨recordingSet x γ Wt, Nat.le_floor (card_recordingSet_le_rpow x hγ0 hσ0 hσγ hCσ0
        (fun z ρ hρ => hCσ J x hx z hρ) hW0 hWcard hWsum), hdet⟩
    · refine ⟨∅, Nat.zero_le _, fun w' _ _ => funext fun i => Fin.ext ?_⟩
      have h1 := (w' i).isLt
      have h2 := (w i).isLt
      omega
  choose! Rs hRs hRdet using hrec
  exact_mod_cast card_le_sum_choose_mul_pow W Rs hRs hRdet

end SandpileBall
