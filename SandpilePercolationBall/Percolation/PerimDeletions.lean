import SandpilePercolationBall.LinearAlgebra.DeletionsExp

/-!
# Determining the deletions, uniformly in the block size

The count `card_le_of_deletion_relations` bounds the number of words of a family satisfying the
deletion relations (a) and (b) when the smallness parameter `ε₀` of the decay condition (a) is
small in terms of the dimension `d` and the decay exponent `a₀ > 3d/2`. We record two
refinements.

## Uniformity in the block size

In the proof of `card_le_of_deletion_relations`, the smallness conditions on `ε₀` involve only
the row sums `R`, `R'` of the kernels `(1 + |x_i - x_j|)^(-a₀)` and
`(1 + |x_i - x_j|)^(-(a₀ - γ))` over one-separated points of `ℝ^d`, together with the constant
`2^a₀ · 2R` of the kernel composition bound. These depend on `d`, `a₀` and the auxiliary exponent
`γ ∈ (d/2, a₀ - d)`, but not on the number `b` of coordinates per block; the block size enters
only through the total `4Jb` of the sparsification weights, hence only through the constant `C`
of the packing bound. Re-running the same proof with the quantifiers reordered gives `ε₀` before
`b` (`card_le_of_deletion_relations_uniform`), and the exponential form follows as before
(`card_le_exp_of_deletion_relations_uniform`).

## Pairwise form

Condition (a) asks for the decay of all combinations of `u_i` and `v_{i,e}` for every letter
`e ≠ w_i`, while the relations (b) only involve the alternatives `v_{i,w'_i}` used by other words
`w'` of the family. When `b ≥ 2` the unused alternatives can be replaced by a dummy: a nonzero
vector `z`, supported on block `i` and orthogonal there to `u_i`. Then `u_i, z` are independent on
block `i`, and for a combination `αu_i + βz` we have, for `j ≠ i`,
`|(αu_i + βz)_j| = |α| |(u_i)_j| ≤ ε₀ K_{ji} |α| |(u_i)_i| ≤ ε₀ K_{ji} |(αu_i + βz)_i|`, the last
step by Pythagoras on block `i`. The relations (b) are unchanged, so it suffices to require (a)
for the decay of `u_i` alone and for the alternatives actually used
(`card_le_exp_of_pairwise_deletion_relations`).

## Main statements

* `SandpileBall.card_le_of_deletion_relations_uniform`: the count, with `ε₀` independent of `b`.
* `SandpileBall.card_le_exp_of_deletion_relations_uniform`: its exponential form.
* `SandpileBall.card_le_exp_of_pairwise_deletion_relations`: the exponential bound when the
  decay of the combinations is only known for the alternatives used by the family.
-/

open Finset Module

namespace SandpileBall

/-! ### Scalar and block lemmas -/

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

/-- In dimension `b ≥ 2` every vector `p` has a nonzero vector orthogonal to it. -/
private lemma exists_ne_zero_dotProduct_eq_zero {b : ℕ} (hb : 2 ≤ b) (p : Fin b → ℝ) :
    ∃ y : Fin b → ℝ, y ≠ 0 ∧ p ⬝ᵥ y = 0 := by
  set i₀ : Fin b := ⟨0, by omega⟩
  set i₁ : Fin b := ⟨1, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  by_cases hp : p i₀ = 0
  · refine ⟨Pi.single i₀ 1, fun h => ?_, by rw [dotProduct_single, hp, zero_mul]⟩
    simpa using congrFun h i₀
  · refine ⟨p i₁ • Pi.single i₀ 1 - p i₀ • Pi.single i₁ 1, fun h => hp ?_, ?_⟩
    · simpa [Pi.single_eq_of_ne h01] using congrFun h i₁
    · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single,
        smul_eq_mul, smul_eq_mul]
      ring

/-- **Dummy alternatives.** If `u` decays away from block `i` and `y` is a nonzero vector
orthogonal to `u_i`, then the vector `z` equal to `y` on block `i` and to `0` elsewhere is
independent of `u` on block `i`, and every combination `αu + βz` decays like `u`. -/
private lemma dummy_alternative {J b : ℕ} {u : Fin J → Fin b → ℝ} {y : Fin b → ℝ} {i : Fin J}
    {K : Fin J → ℝ} (hK : ∀ j, 0 ≤ K j) (hu : u i ≠ 0) (hy : y ≠ 0) (horth : u i ⬝ᵥ y = 0)
    (hdec : ∀ j, j ≠ i → blockNorm u j ≤ K j * blockNorm u i) :
    LinearIndependent ℝ ![u i, (Pi.single i y : Fin J → Fin b → ℝ) i] ∧
      ∀ α β : ℝ, ∀ j, j ≠ i →
        blockNorm (α • u + β • (Pi.single i y : Fin J → Fin b → ℝ)) j ≤
          K j * blockNorm (α • u + β • (Pi.single i y : Fin J → Fin b → ℝ)) i := by
  set z : Fin J → Fin b → ℝ := Pi.single i y
  have hzi : z i = y := by simp only [z, Pi.single_eq_same]
  have hyy : 0 < y ⬝ᵥ y := by
    have h := dotProduct_self_eq_blockNorm_sq z i
    rw [hzi] at h
    rw [h]
    exact pow_pos (blockNorm_pos (by rwa [hzi])) 2
  refine ⟨?_, fun α β j hj => ?_⟩
  · rw [hzi, LinearIndependent.pair_iff]
    intro s t hst
    have h1 : t * (y ⬝ᵥ y) = 0 := by
      have h := congrArg (· ⬝ᵥ y) hst
      simp only [add_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, horth,
        mul_zero, zero_add] at h
      exact h
    have ht : t = 0 := (mul_eq_zero.1 h1).resolve_right hyy.ne'
    refine ⟨?_, ht⟩
    rw [ht, zero_smul, add_zero] at hst
    exact (smul_eq_zero.1 hst).resolve_right hu
  · have hzj : z j = 0 := by simp only [z, Pi.single_eq_of_ne hj]
    have hj' : blockNorm (α • u + β • z) j = |α| * blockNorm u j := by
      have h : (α • u + β • z) j = (α • u) j := by
        rw [Pi.add_apply, Pi.smul_apply β z j, hzj, smul_zero, add_zero]
      rw [← blockNorm_smul]
      unfold blockNorm
      rw [h]
    have hi' : |α| * blockNorm u i ≤ blockNorm (α • u + β • z) i := by
      rw [← blockNorm_smul]
      have hsq : blockNorm (α • u) i ^ 2 ≤ blockNorm (α • u + β • z) i ^ 2 := by
        rw [← dotProduct_self_eq_blockNorm_sq, ← dotProduct_self_eq_blockNorm_sq]
        simp only [Pi.add_apply, Pi.smul_apply, hzi, add_dotProduct, dotProduct_add,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, horth, dotProduct_comm y (u i)]
        have : 0 ≤ β * (β * (y ⬝ᵥ y)) := by
          rw [← mul_assoc]
          exact mul_nonneg (mul_self_nonneg β) hyy.le
        linarith
      exact (pow_le_pow_iff_left₀ (blockNorm_nonneg _ _) (blockNorm_nonneg _ _)
        two_ne_zero).1 hsq
    calc blockNorm (α • u + β • z) j = |α| * blockNorm u j := hj'
      _ ≤ |α| * (K j * blockNorm u i) := mul_le_mul_of_nonneg_left (hdec j hj) (abs_nonneg α)
      _ = K j * (|α| * blockNorm u i) := by ring
      _ ≤ K j * blockNorm (α • u + β • z) i := mul_le_mul_of_nonneg_left hi' (hK j)

/-! ### The number of words -/

/-- **Determining the deletions, uniformly in the block size.** In the setting of
`card_le_of_deletion_relations`, with `a₀ > 3d/2`, there is `ε₀ > 0` depending only on `d` and
`a₀` such that for every block size `b` there are `C > 0` and `η₀ > 0` with the following
property: a family `W` of words of length `J` on `q` letters satisfying (a) with `ε₀` and (b)
with subspaces of dimension at most `k` has at most `∑_{j ≤ C J (k/J)^η₀} (J choose j) q^j`
elements. -/
theorem card_le_of_deletion_relations_uniform (d : ℕ) (a₀ : ℝ) (ha₀ : 3 * d / 2 < a₀) :
    ∃ ε₀ > (0 : ℝ), ∀ b : ℕ, ∃ C > (0 : ℝ), ∃ η₀ > (0 : ℝ),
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
  refine ⟨ε, hε0, fun b => ⟨max 1 (Cσ * (8 * (8 + 4 * b))),
    lt_of_lt_of_le one_pos (le_max_left _ _), 1 - σ / (2 * γ), hη, ?_⟩⟩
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

/-- **Determining the deletions, exponential form, uniformly in the block size.** With
`a₀ > 3d/2` there is `ε₀ > 0` depending only on `d` and `a₀` with the following property. For
every block size `b`, every bound `Q` on the number of letters and every `c > 0` there is
`δ > 0` such that a family `W` of words of length `J` on `q ≤ Q` letters satisfying (a) with
`ε₀` and (b) with subspaces of dimension at most `k ≤ δ J` has at most `exp (c J)` elements. -/
theorem card_le_exp_of_deletion_relations_uniform (d : ℕ) (a₀ : ℝ) (ha₀ : 3 * d / 2 < a₀) :
    ∃ ε₀ > (0 : ℝ), ∀ (b : ℕ) (Q c : ℝ), 0 < c → ∃ δ > (0 : ℝ),
      ∀ (J q k : ℕ) (x : Fin J → EuclideanSpace ℝ (Fin d)),
      (q : ℝ) ≤ Q → (k : ℝ) ≤ δ * J →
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
        (W.card : ℝ) ≤ Real.exp (c * J) := by
  obtain ⟨ε₀, hε₀, hcard⟩ := card_le_of_deletion_relations_uniform d a₀ ha₀
  refine ⟨ε₀, hε₀, fun b Q c hc => ?_⟩
  obtain ⟨C, -, η₀, hη₀, hcount⟩ := hcard b
  obtain ⟨δ, hδ, hsum⟩ := exists_sum_choose_mul_pow_le_exp C hη₀ Q hc
  exact ⟨δ, hδ, fun J q k x hqQ hk hx W u v S hS ha hb =>
    (hcount J q k x hx W u v S hS ha hb).trans (hsum J k q (Nat.cast_nonneg q) hqQ hk)⟩

/-- **Determining the deletions, pairwise form.** With `a₀ > 3d/2` there is `ε₀ > 0` depending
only on `d` and `a₀` with the following property. For every block size `b ≥ 2`, every bound `Q`
on the number of letters and every `c > 0` there is `δ > 0` such that a family `W` of words of
length `J` on `q ≤ Q` letters has at most `exp (c J)` elements as soon as, at every word `w` of
the family,
* `u_i ≠ 0` on block `i` and `|(u_i)_j| ≤ ε₀ (1 + |x_i - x_j|)^(-a₀) |(u_i)_i|` for `j ≠ i`;
* for every other word `w'` of the family and every position `i` with `w'_i ≠ w_i`, the vectors
  `u_i, v_{i,w'_i}` are independent on block `i` and every combination `z` of them satisfies
  `|z_j| ≤ ε₀ (1 + |x_i - x_j|)^(-a₀) |z_i|` for `j ≠ i`;
* (b) holds with subspaces of dimension at most `k ≤ δ J`. -/
theorem card_le_exp_of_pairwise_deletion_relations (d : ℕ) (a₀ : ℝ) (ha₀ : 3 * d / 2 < a₀) :
    ∃ ε₀ > (0 : ℝ), ∀ (b : ℕ) (Q c : ℝ), 2 ≤ b → 0 < c → ∃ δ > (0 : ℝ),
      ∀ (J q k : ℕ) (x : Fin J → EuclideanSpace ℝ (Fin d)),
      (q : ℝ) ≤ Q → (k : ℝ) ≤ δ * J →
      (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ∀ (W : Finset (Fin J → Fin q))
        (u : (Fin J → Fin q) → Fin J → Fin J → Fin b → ℝ)
        (v : (Fin J → Fin q) → Fin J → Fin q → Fin J → Fin b → ℝ)
        (S : (Fin J → Fin q) → Submodule ℝ (Fin J → Fin b → ℝ)),
        (∀ w ∈ W, Module.finrank ℝ (S w) ≤ k) →
        (∀ w ∈ W, ∀ i, u w i i ≠ 0 ∧ ∀ j, j ≠ i →
          blockNorm (u w i) j ≤ ε₀ * (1 + dist (x i) (x j)) ^ (-a₀) * blockNorm (u w i) i) →
        (∀ w ∈ W, ∀ w' ∈ W, ∀ i, w' i ≠ w i →
          LinearIndependent ℝ ![u w i i, v w i (w' i) i] ∧
            ∀ α β : ℝ, ∀ j, j ≠ i →
              blockNorm (α • u w i + β • v w i (w' i)) j ≤
                ε₀ * (1 + dist (x i) (x j)) ^ (-a₀) *
                  blockNorm (α • u w i + β • v w i (w' i)) i) →
        (∀ w ∈ W, ∀ w' ∈ W, ∃ c : Fin J → ℝ, (∀ i, w' i ≠ w i → c i ≠ 0) ∧
          ∑ i ∈ Finset.univ.filter (fun i => w' i ≠ w i), c i • v w i (w' i) ∈
            S w ⊔ Submodule.span ℝ (Set.range (u w))) →
        (W.card : ℝ) ≤ Real.exp (c * J) := by
  obtain ⟨ε₀, hε₀, hexp⟩ := card_le_exp_of_deletion_relations_uniform d a₀ ha₀
  refine ⟨ε₀, hε₀, fun b Q c hb2 hc => ?_⟩
  obtain ⟨δ, hδ, hcount⟩ := hexp b Q c hc
  refine ⟨δ, hδ, fun J q k x hqQ hk hx W u v S hS hu hpair hrel => ?_⟩
  classical
  choose yv hyv0 hyvorth using exists_ne_zero_dotProduct_eq_zero hb2
  -- unused alternatives are replaced by orthogonal dummies
  set v' : (Fin J → Fin q) → Fin J → Fin q → Fin J → Fin b → ℝ := fun w i e =>
    if ∃ w' ∈ W, w' i = e then v w i e else Pi.single i (yv (u w i i))
  have hused : ∀ w w', w' ∈ W → ∀ i, v' w i (w' i) = v w i (w' i) := fun w w' hw' i => by
    have hex : ∃ w'' ∈ W, w'' i = w' i := ⟨w', hw', rfl⟩
    simp only [v', hex, ↓reduceIte]
  refine hcount J q k x hqQ hk hx W u v' S hS
    (fun w hw i => ⟨(hu w hw i).1, fun e he => ?_⟩) (fun w hw w' hw' => ?_)
  · by_cases he' : ∃ w' ∈ W, w' i = e
    · obtain ⟨w', hw', rfl⟩ := he'
      rw [hused w w' hw' i]
      exact hpair w hw w' hw' i he
    · have hvz : v' w i e = Pi.single i (yv (u w i i)) := by simp only [v', he', ↓reduceIte]
      rw [hvz]
      exact dummy_alternative (fun j => by positivity) (hu w hw i).1 (hyv0 _) (hyvorth _)
        (hu w hw i).2
  · obtain ⟨cc, hcc, hmem⟩ := hrel w hw w' hw'
    refine ⟨cc, hcc, ?_⟩
    rw [sum_congr rfl fun i _ => by rw [hused w w' hw' i]]
    exact hmem

end SandpileBall
