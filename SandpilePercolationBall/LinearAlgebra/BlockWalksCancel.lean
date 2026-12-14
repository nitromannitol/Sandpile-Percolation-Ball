import SandpilePercolationBall.LinearAlgebra.BlockWalksMixed
import SandpilePercolationBall.Probability.MixedCancellation

/-!
# From the walk expansion to cancellation from mixed differences

Let the positions be `Fin J × Fin k`: `J` blocks of `k` slots each, the slot number being the
colour. Let `X b c ∈ {0, 1}` indicate flips, and let the signed changed drops `Z` solve
`Z i = t i X i (V i - ∑_{j ≠ i} K i j Z j)`, where the off-diagonal row sums of `diag t · K` are
at most `q < 1`. For a phase `Ψ X = Ψ₀ + ∑ᵢ U i Z i`, the walk expansion
(`SandpileBall.hasSum_walkTerm_mul_prod_visited`) regrouped by visited sets writes `Ψ` as the
multilinear polynomial `∑_S a_S X^S` with `a = walkPhaseCoeff Ψ₀ (walkTerm t K U V)`; this is the
form consumed by `SandpileBall.norm_expect_exp_le_of_mixed`. For this polynomial:

* the coefficient of the full block `{b} × [k]` is the full mixed difference of the walks
  inside the block, to which `SandpileBall.mixed_difference_walkTerm_le_abs_sub` applies;
* the interactions (sets meeting two blocks and containing every colour) are visited only by
  walks of length at least `k - 1` with a jump between blocks, so with `q ≤ 1/4` and row sums
  between blocks at most `ε`,
  `∑_{S interaction} |a_S| 2 ^ #S ≤ 8 k (2q) ^ (k - 2) ε β ∑ᵢ |U i|` where `|t l V l| ≤ β`.

Combining the two with the cancellation lemma bounds `|E e^{iΨ}|`.

## Main definitions

* `SandpileBall.bitIndicator`: the bits `X b c` as real numbers indexed by positions.

## Main statements

* `SandpileBall.eq_sum_walkPhaseCoeff_mul_slotMonomial`: the multilinear form of a phase given by
  an absolutely summable walk series.
* `SandpileBall.walk_phase_eq_sum_slotMonomial`: the multilinear form of the phase of the walk
  system.
* `SandpileBall.walkPhaseCoeff_fullBlock`: the full-block coefficient is computed from the walks
  inside the block.
* `SandpileBall.sum_interactionSet_abs_walkPhaseCoeff_le_tsum`: the interactions are bounded by
  the long walks with a jump between blocks.
* `SandpileBall.sum_interactionSet_abs_walkPhaseCoeff_le`,
  `SandpileBall.sum_interactionSet_abs_walkPhaseCoeff_endpoint_le`: the interaction bound.
* `SandpileBall.le_abs_walkPhaseCoeff_fullBlock_sub`: the full mixed differences are away from
  `2πℤ`.
* `SandpileBall.norm_blockExpect_exp_walk_phase_le`: the resulting cancellation bound.
-/

open Finset Real

namespace SandpileBall

section Bits

variable {J k : ℕ}

/-- The bits `X b c ∈ {0, 1}` as real numbers indexed by the positions `(b, c)`. -/
def bitIndicator (X : Fin J → Fin k → Bool) (x : Fin J × Fin k) : ℝ :=
  if X x.1 x.2 then 1 else 0

lemma bitIndicator_eq_zero_or_one (X : Fin J → Fin k → Bool) (x : Fin J × Fin k) :
    bitIndicator X x = 0 ∨ bitIndicator X x = 1 := by
  unfold bitIndicator
  split_ifs <;> simp

lemma prod_bitIndicator (X : Fin J → Fin k → Bool) (S : Finset (Fin J × Fin k)) :
    ∏ x ∈ S, bitIndicator X x = slotMonomial S X :=
  rfl

lemma slotMonomial_emptyset (X : Fin J → Fin k → Bool) : slotMonomial ∅ X = 1 := by
  simp [slotMonomial]

lemma fullBlock_eq_image (b : Fin J) :
    (fullBlock b : Finset (Fin J × Fin k)) = univ.image (Prod.mk b) := by
  ext ⟨b', c⟩
  simp only [fullBlock, mem_product, mem_singleton, mem_univ, and_true, mem_image, true_and,
    Prod.mk.injEq]
  constructor
  · rintro rfl
    exact ⟨c, rfl, rfl⟩
  · rintro ⟨c', rfl, -⟩
    rfl

/-- A set of positions containing every colour has at least `k` elements. -/
lemma le_card_of_forall_colour {S : Finset (Fin J × Fin k)} (hS : ∀ c, ∃ x ∈ S, x.2 = c) :
    k ≤ #S := by
  have hsub : (univ : Finset (Fin k)) ⊆ S.image Prod.snd := fun c _ => by
    obtain ⟨x, hx, rfl⟩ := hS c
    exact mem_image_of_mem _ hx
  calc k = #(univ : Finset (Fin k)) := by simp
    _ ≤ #(S.image Prod.snd) := card_le_card hsub
    _ ≤ #S := card_image_le

end Bits

section Expansion

variable {J k : ℕ}

/-- **Multilinear form of a walk series.** If `Ψ X - Ψ₀ = ∑_w c w X^{visited w}` for every `X`,
with `c` absolutely summable, then `Ψ X = ∑_S a_S X^S` with `a = walkPhaseCoeff Ψ₀ c`. -/
theorem eq_sum_walkPhaseCoeff_mul_slotMonomial {Ψ : (Fin J → Fin k → Bool) → ℝ} {Ψ₀ : ℝ}
    {c : SiteWalk (Fin J × Fin k) → ℝ} (hc : Summable c)
    (hΨ : ∀ X, HasSum (fun w => c w * slotMonomial (walkVisited w) X) (Ψ X - Ψ₀))
    (X : Fin J → Fin k → Bool) :
    Ψ X = ∑ S, walkPhaseCoeff Ψ₀ c S * slotMonomial S X := by
  have h := add_eq_sum_walkPhaseCoeff_mul (f := fun S => slotMonomial S X) hc
    (slotMonomial_emptyset X) (hΨ X) Ψ₀
  linarith

/-- **Multilinear form of the phase of the walk system.** Let the off-diagonal row sums of
`diag t · K` be at most `q < 1`, let `Z X` solve `Z i = t i X i (V i - ∑_{j ≠ i} K i j Z j)` with
the bits `X i ∈ {0, 1}`, and let `Ψ X = Ψ₀ + ∑ᵢ U i Z X i`. Then
`Ψ X = ∑_S a_S X^S` with `a = walkPhaseCoeff Ψ₀ (walkTerm t K U V)`. -/
theorem walk_phase_eq_sum_slotMonomial {t U V : Fin J × Fin k → ℝ}
    {K : Fin J × Fin k → Fin J × Fin k → ℝ} {q : ℝ} (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ q)
    (Z : (Fin J → Fin k → Bool) → Fin J × Fin k → ℝ)
    (hZ : ∀ X i, Z X i = t i * bitIndicator X i * (V i - ∑ j ∈ univ.erase i, K i j * Z X j))
    {Ψ : (Fin J → Fin k → Bool) → ℝ} {Ψ₀ : ℝ} (hΨ : ∀ X, Ψ X = Ψ₀ + ∑ i, U i * Z X i)
    (X : Fin J → Fin k → Bool) :
    Ψ X = ∑ S, walkPhaseCoeff Ψ₀ (fun w => walkTerm t K U V w.2.1) S * slotMonomial S X := by
  have hrow' : ∀ i, ∑ j ∈ univ.erase i, ‖t i * K i j‖ ≤ q := by
    simpa only [Real.norm_eq_abs] using hrow
  refine eq_sum_walkPhaseCoeff_mul_slotMonomial (summable_norm_walkTerm hq hrow' U V).of_norm
    (fun X => ?_) X
  rw [hΨ X, add_sub_cancel_left]
  exact hasSum_walkTerm_mul_prod_visited hq (bitIndicator_eq_zero_or_one X) hrow' (hZ X) U

/-- **The full-block coefficient.** The coefficient of the full block `{b} × [k]` is the
coefficient of all `k` slots for the walks inside the block. -/
theorem walkPhaseCoeff_fullBlock (hk : 0 < k) (Ψ₀ : ℝ) (c : SiteWalk (Fin J × Fin k) → ℝ)
    (b : Fin J) :
    walkPhaseCoeff Ψ₀ c (fullBlock b) =
      visitedCoeff (fun w => c (SiteWalk.map (Prod.mk b) (Prod.mk_right_injective b) w)) univ := by
  rw [walkPhaseCoeff_of_nonempty _ _ ⟨(b, ⟨0, hk⟩), by simp [fullBlock]⟩, fullBlock_eq_image,
    visitedCoeff_image]

/-- **Interactions and walks.** For absolutely summable coefficients `c` (with the weight
`2 ^ #visited`), the interactions of `walkPhaseCoeff Ψ₀ c` are bounded by the weighted walks of
length at least `k - 1` with a jump between blocks: an interaction contains every colour, hence
at least `k` positions, and meets two blocks. -/
theorem sum_interactionSet_abs_walkPhaseCoeff_le_tsum {c : SiteWalk (Fin J × Fin k) → ℝ}
    (hc : Summable fun w => |c w| * 2 ^ #(walkVisited w)) (Ψ₀ : ℝ) :
    ∑ S ∈ interactionSet J k, |walkPhaseCoeff Ψ₀ c S| * 2 ^ S.card ≤
      ∑' w, if HasBlockJump Prod.fst w.2.1 ∧ k - 1 ≤ w.1 then
        |c w| * 2 ^ #(walkVisited w) else 0 := by
  have hS : ∀ S ∈ interactionSet J k,
      |walkPhaseCoeff Ψ₀ c S| * 2 ^ S.card = |visitedCoeff c S| * 2 ^ #S := by
    intro S hS
    simp only [interactionSet, mem_filter, mem_univ, true_and] at hS
    obtain ⟨x, hx, -⟩ := hS.2
    rw [walkPhaseCoeff_of_nonempty _ _ ⟨x, hx⟩]
  rw [sum_congr rfl hS]
  refine sum_abs_visitedCoeff_mul_two_pow_le hc _ _ fun w hw => ?_
  simp only [interactionSet, mem_filter, mem_univ, true_and] at hw
  obtain ⟨hcol, x, hx, y, hy, hxy⟩ := hw
  refine ⟨hasBlockJump_of_mem_walkVisited Prod.fst hx hy hxy, ?_⟩
  have := (le_card_of_forall_colour hcol).trans (card_walkVisited_le w)
  omega

private lemma cast_sub_one_add_one (hk : 2 ≤ k) : ((k - 1 : ℕ) : ℝ) + 1 = k := by
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

/-- **The interaction bound.** Let `k ≥ 2`, let the off-diagonal row sums of `diag t · K` be at
most `q ≤ 1/4`, their parts between blocks at most `ε`, and `|t l V l| ≤ β`. Then the
interactions of the multilinear form of the walk phase satisfy
`∑_{S interaction} |a_S| 2 ^ #S ≤ 8 k (2q) ^ (k - 2) ε β ∑ᵢ |U i|`. -/
theorem sum_interactionSet_abs_walkPhaseCoeff_le {t U V : Fin J × Fin k → ℝ}
    {K : Fin J × Fin k → Fin J × Fin k → ℝ} {q ε β : ℝ} (hk : 2 ≤ k) (hq : q ≤ 1 / 4)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤ ε) (hβ : ∀ l, |t l * V l| ≤ β)
    (Ψ₀ : ℝ) :
    ∑ S ∈ interactionSet J k,
        |walkPhaseCoeff Ψ₀ (fun w => walkTerm t K U V w.2.1) S| * 2 ^ S.card ≤
      8 * k * (2 * q) ^ (k - 2) * ε * β * ∑ i, |U i| := by
  have hrow' : ∀ i, ∑ j ∈ univ.erase i, ‖t i * K i j‖ ≤ q := by
    simpa only [Real.norm_eq_abs] using hrow
  have hinter' : ∀ i, ∑ j with j.1 ≠ i.1, ‖t i * K i j‖ ≤ ε := by
    simpa only [Real.norm_eq_abs] using hinter
  have hβ' : ∀ l, ‖t l * V l‖ ≤ β := by simpa only [Real.norm_eq_abs] using hβ
  have hsum := summable_norm_walkTerm_mul_two_pow (a := t) (K := K) (by linarith) hrow' U V
  refine (sum_interactionSet_abs_walkPhaseCoeff_le_tsum
    (by simpa only [Real.norm_eq_abs] using hsum) Ψ₀).trans ?_
  have h := tsum_norm_walkTerm_hasBlockJump_le Prod.fst hq hrow' hinter' hβ' U
    (N := k - 1) (by omega)
  simp only [Real.norm_eq_abs] at h
  rwa [cast_sub_one_add_one hk, show k - 1 - 1 = k - 2 by omega] at h

/-- **The interaction bound, general endpoint factor.** Let `k ≥ 2`, let the off-diagonal row
sums of `diag a · K` be at most `q ≤ 1/4`, their parts between blocks at most `ε`,
`|E i j| ≤ ME` and `|a l| ≤ β`. Then the interactions of `walkPhaseCoeff Ψ₀` of the walk terms
with endpoint factor `E` satisfy
`∑_{S interaction} |a_S| 2 ^ #S ≤ 8 k (2q) ^ (k - 2) ε β J k ME`. -/
theorem sum_interactionSet_abs_walkPhaseCoeff_endpoint_le {a : Fin J × Fin k → ℝ}
    {K E : Fin J × Fin k → Fin J × Fin k → ℝ} {q ε β ME : ℝ} (hk : 2 ≤ k) (hq : q ≤ 1 / 4)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |a i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |a i * K i j| ≤ ε) (hE : ∀ i j, |E i j| ≤ ME)
    (hβ : ∀ l, |a l| ≤ β) (Ψ₀ : ℝ) :
    ∑ S ∈ interactionSet J k,
        |walkPhaseCoeff Ψ₀ (fun w => endpointWalkTerm a K E w.2.1) S| * 2 ^ S.card ≤
      8 * k * (2 * q) ^ (k - 2) * ε * β * (J * k * ME) := by
  refine (sum_interactionSet_abs_walkPhaseCoeff_le_tsum
    (summable_abs_endpointWalkTerm_mul_two_pow (by linarith) hrow hE) Ψ₀).trans ?_
  have h := tsum_abs_endpointWalkTerm_hasBlockJump_le Prod.fst hq hrow hinter hE hβ
    (N := k - 1) (by omega)
  rwa [cast_sub_one_add_one hk, show k - 1 - 1 = k - 2 by omega, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h

end Expansion

section Mixed

variable {J n : ℕ}

/-- The off-diagonal row sums inside a block are bounded by the full off-diagonal row sums. -/
lemma sum_erase_block_le {t : Fin J × Fin (n + 1) → ℝ}
    {K : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} (b : Fin J) (i : Fin (n + 1)) :
    ∑ j ∈ univ.erase i, |t (b, i) * K (b, i) (b, j)| ≤
      ∑ j ∈ univ.erase (b, i), |t (b, i) * K (b, i) j| := by
  rw [← sum_image (f := fun j => |t (b, i) * K (b, i) j|)
    fun x _ y _ h => Prod.mk_right_injective b h]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun _ _ _ => abs_nonneg _
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
  exact mem_erase.2 ⟨fun h => (mem_erase.1 hj).1 (Prod.mk_right_injective b h), mem_univ _⟩

/-- **The full mixed differences.** Under the hypotheses of
`mixed_difference_walkTerm_le_abs_sub` for each block (constant signs of `U` and `V` within
each block, `c₀ ≤ K ≤ C₀` between distinct slots of a block, `τ₀ ≤ |t| ≤ 1`, off-diagonal row
sums at most `q < 1`), the full-block coefficients of the multilinear form of the walk phase are
at distance at least `δ / 2` from `2πℤ`. -/
theorem le_abs_walkPhaseCoeff_fullBlock_sub {t U V : Fin J × Fin (n + 1) → ℝ}
    {K : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} {τ₀ c₀ C₀ mU MU mV MV q δ : ℝ}
    (hU : ∀ b, (∀ c, 0 ≤ U (b, c)) ∨ ∀ c, U (b, c) ≤ 0)
    (hV : ∀ b, (∀ c, 0 ≤ V (b, c)) ∨ ∀ c, V (b, c) ≤ 0)
    (hmU : 0 ≤ mU) (hUlo : ∀ i, mU ≤ |U i|) (hUhi : ∀ i, |U i| ≤ MU)
    (hmV : 0 ≤ mV) (hVlo : ∀ i, mV ≤ |V i|) (hVhi : ∀ i, |V i| ≤ MV) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ b c c', c ≠ c' → c₀ ≤ K (b, c) (b, c'))
    (hKhi : ∀ b c c', c ≠ c' → K (b, c) (b, c') ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (htlo : ∀ i, τ₀ ≤ |t i|) (hthi : ∀ i, |t i| ≤ 1) (hq : q < 1)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ q)
    (hδ : δ ≤ ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    (hπ : ((n + 1).factorial : ℝ) * (MU * MV) * C₀ ^ n ≤ π)
    (htail : (n + 1) * (MU * MV) * q ^ (n + 1) / (1 - q) ≤ δ / 2) (Ψ₀ : ℝ) (b : Fin J)
    (m : ℤ) :
    δ / 2 ≤ |walkPhaseCoeff Ψ₀ (fun w => walkTerm t K U V w.2.1) (fullBlock b) - 2 * π * m| := by
  rw [walkPhaseCoeff_fullBlock (Nat.succ_pos n)]
  simp only [walkTerm_map]
  exact mixed_difference_walkTerm_le_abs_sub (hU b) (hV b) hmU (fun c => hUlo _)
    (fun c => hUhi _) hmV (fun c => hVlo _) (fun c => hVhi _) hc₀ (hKlo b) (hKhi b) hτ₀
    (fun c => htlo _) (fun c => hthi _) hq
    (fun i => (sum_erase_block_le b i).trans (hrow (b, i))) hδ hπ htail m

/-- **Cancellation for the walk phase.** Let the bits `X b c`, `b < J`, `c ≤ n`, be independent
Bernoulli with parameters `p` or `1 - p`, and let `Ψ X = Ψ₀ + ∑ᵢ U i Z X i` be the phase of the
walk system. Suppose the block hypotheses of `le_abs_walkPhaseCoeff_fullBlock_sub` with
`0 ≤ δ`, that `n ≥ 1`, that the off-diagonal row sums are at most `q ≤ 1/4` with parts between
blocks at most `ε`, and that `|t l V l| ≤ β`. Then
`‖E e^{iΨ}‖ ≤ ((1 - (2 p (1 - p)) ^ n (1 - q')) ^ J e^{ε_int}) ^ (1 / 2 ^ n)` with
`q' = bernoulliCharBound p (δ / 2)` and `ε_int = 8 (n + 1) (2q) ^ (n - 1) ε β ∑ᵢ |U i|`. -/
theorem norm_blockExpect_exp_walk_phase_le {t U V : Fin J × Fin (n + 1) → ℝ}
    {K : Fin J × Fin (n + 1) → Fin J × Fin (n + 1) → ℝ} {τ₀ c₀ C₀ mU MU mV MV q ε β δ p : ℝ}
    (hn : 1 ≤ n) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (pr : Fin J → Fin (n + 1) → ℝ)
    (hpr : ∀ b c, pr b c = p ∨ pr b c = 1 - p)
    (hU : ∀ b, (∀ c, 0 ≤ U (b, c)) ∨ ∀ c, U (b, c) ≤ 0)
    (hV : ∀ b, (∀ c, 0 ≤ V (b, c)) ∨ ∀ c, V (b, c) ≤ 0)
    (hmU : 0 ≤ mU) (hUlo : ∀ i, mU ≤ |U i|) (hUhi : ∀ i, |U i| ≤ MU)
    (hmV : 0 ≤ mV) (hVlo : ∀ i, mV ≤ |V i|) (hVhi : ∀ i, |V i| ≤ MV) (hc₀ : 0 ≤ c₀)
    (hKlo : ∀ b c c', c ≠ c' → c₀ ≤ K (b, c) (b, c'))
    (hKhi : ∀ b c c', c ≠ c' → K (b, c) (b, c') ≤ C₀) (hτ₀ : 0 ≤ τ₀)
    (htlo : ∀ i, τ₀ ≤ |t i|) (hthi : ∀ i, |t i| ≤ 1) (hq : q ≤ 1 / 4)
    (hrow : ∀ i, ∑ j ∈ univ.erase i, |t i * K i j| ≤ q)
    (hinter : ∀ i, ∑ j with j.1 ≠ i.1, |t i * K i j| ≤ ε) (hβ : ∀ l, |t l * V l| ≤ β)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ((n + 1).factorial : ℝ) * (mU * mV) * τ₀ ^ (n + 1) * c₀ ^ n)
    (hπ : ((n + 1).factorial : ℝ) * (MU * MV) * C₀ ^ n ≤ π)
    (htail : (n + 1) * (MU * MV) * q ^ (n + 1) / (1 - q) ≤ δ / 2)
    (Z : (Fin J → Fin (n + 1) → Bool) → Fin J × Fin (n + 1) → ℝ)
    (hZ : ∀ X i, Z X i = t i * bitIndicator X i * (V i - ∑ j ∈ univ.erase i, K i j * Z X j))
    {Ψ : (Fin J → Fin (n + 1) → Bool) → ℝ} {Ψ₀ : ℝ} (hΨ : ∀ X, Ψ X = Ψ₀ + ∑ i, U i * Z X i) :
    ‖blockExpect pr fun X => Complex.exp (Ψ X * Complex.I)‖ ≤
      ((1 - (2 * p * (1 - p)) ^ n * (1 - bernoulliCharBound p (δ / 2))) ^ J *
        Real.exp (8 * (n + 1) * (2 * q) ^ (n - 1) * ε * β * ∑ i, |U i|)) ^
        ((1 : ℝ) / 2 ^ n) := by
  have hq1 : q < 1 := by linarith
  have h := norm_expect_exp_le_of_mixed (Nat.succ_pos n) hp₀ hp₁ pr hpr Ψ
    (walkPhaseCoeff Ψ₀ fun w => walkTerm t K U V w.2.1)
    (walk_phase_eq_sum_slotMonomial hq1 hrow Z hZ hΨ) (by linarith)
    (le_abs_walkPhaseCoeff_fullBlock_sub hU hV hmU hUlo hUhi hmV hVlo hVhi hc₀ hKlo hKhi hτ₀
      htlo hthi hq1 hrow hδ hπ htail Ψ₀)
    (sum_interactionSet_abs_walkPhaseCoeff_le (by omega) hq hrow hinter hβ Ψ₀)
  simp only [Nat.cast_add, Nat.cast_one, show n + 1 - 2 = n - 1 by omega] at h
  exact h

end Mixed

end SandpileBall
