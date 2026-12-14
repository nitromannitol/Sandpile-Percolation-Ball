import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset

/-!
# Recording sets and counting words

Words of length `J` on `q` letters are counted through recording sets: if every word `w` of a
family is determined, within the family, by its letters on a set `R(w)` of at most `N` positions,
then the family has at most `∑_{j ≤ N} (J choose j) q^j` words, since `w ↦ (R(w), w|_{R(w)})` is
injective (`card_le_sum_choose_mul_pow`).

For points `x₁, …, x_J` and weights `W ≥ 0` on them, the recording set `recordingSet x γ W`
consists of the positions `i` with `(1 + |x_i - x_j|)^(2γ) ≤ 1 + W_j` for some `j` of positive
weight. If at most `C_σ ρ^σ` points lie at distance `ρ - 1` from any point, then by concavity of
`s ↦ s^(σ/2γ)` its size is at most `C J (k/J)^(1 - σ/2γ)` as soon as at most `8k` weights are
nonzero, `k ≤ J`, and the weights sum to at most `4bJ` (`card_recordingSet_le_rpow`).
-/

open Finset

namespace SandpileBall

/-! ### Counting words through recording sets -/

/-- **Counting words.** If every word of a family `W` is determined within `W` by its letters on
a set of at most `N` positions, then `W` has at most `∑_{j ≤ N} (J choose j) q^j` elements. -/
theorem card_le_sum_choose_mul_pow {J q N : ℕ} (W : Finset (Fin J → Fin q))
    (R : (Fin J → Fin q) → Finset (Fin J)) (hR : ∀ w ∈ W, (R w).card ≤ N)
    (hdet : ∀ w ∈ W, ∀ w' ∈ W, (∀ i ∈ R w, w' i = w i) → w' = w) :
    W.card ≤ ∑ j ∈ range (N + 1), J.choose j * q ^ j := by
  classical
  let G : Finset (Fin J) → Finset (Fin J → Option (Fin q)) := fun A =>
    Fintype.piFinset fun i => if i ∈ A then univ.map Function.Embedding.some else {none}
  let T : Finset (Finset (Fin J) × (Fin J → Option (Fin q))) :=
    (range (N + 1)).biUnion fun m =>
      (powersetCard m univ).biUnion fun A => (G A).image fun g => (A, g)
  let φ : (Fin J → Fin q) → Finset (Fin J) × (Fin J → Option (Fin q)) :=
    fun w => (R w, fun i => if i ∈ R w then some (w i) else none)
  have hmaps : Set.MapsTo φ W T := by
    intro w hw
    simp only [T, mem_coe, mem_biUnion, mem_range, mem_powersetCard, mem_image]
    refine ⟨(R w).card, Nat.lt_succ_of_le (hR w hw), R w, ⟨subset_univ _, rfl⟩, _, ?_, rfl⟩
    simp only [G, Fintype.mem_piFinset]
    intro i
    split_ifs with hi <;> simp
  have hinj : Set.InjOn φ W := by
    intro w hw w' hw' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine (hdet w hw w' hw' fun i hi => ?_).symm
    have := congrFun h2 i
    have hi' : i ∈ R w' := h1 ▸ hi
    simp only [hi, hi', ↓reduceIte, Option.some.injEq] at this
    exact this.symm
  have hG : ∀ m, ∀ A ∈ powersetCard m (univ : Finset (Fin J)), (G A).card = q ^ m := by
    intro m A hA
    rw [mem_powersetCard] at hA
    simp only [G, Fintype.card_piFinset, apply_ite card, card_map, card_univ, Fintype.card_fin,
      card_singleton]
    rw [prod_ite_mem, univ_inter, prod_const, hA.2]
  calc W.card ≤ T.card := card_le_card_of_injOn φ hmaps hinj
    _ ≤ ∑ m ∈ range (N + 1), ∑ A ∈ powersetCard m univ, ((G A).image fun g => (A, g)).card :=
        card_biUnion_le.trans (sum_le_sum fun m _ => card_biUnion_le)
    _ ≤ ∑ m ∈ range (N + 1), ∑ A ∈ powersetCard m (univ : Finset (Fin J)), q ^ m :=
        sum_le_sum fun m _ => sum_le_sum fun A hA => card_image_le.trans (hG m A hA).le
    _ = ∑ m ∈ range (N + 1), J.choose m * q ^ m := by
        simp only [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### Scalar inequalities -/

/-- **Concavity of powers.** For `0 < p ≤ 1` and `g ≥ 0`,
`∑ᵢ gᵢ^p ≤ (#s)^(1-p) (∑ᵢ gᵢ)^p`. -/
theorem sum_rpow_le_card_rpow_mul {ι : Type*} (s : Finset ι) {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∑ i ∈ s, g i ^ p ≤ (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, g i) ^ p := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg s (f := fun i => g i ^ p) (p := p⁻¹)
    ((one_le_inv₀ hp0).2 hp1) fun i hi => Real.rpow_nonneg (hg i hi) p
  have hsimp : ∑ i ∈ s, (g i ^ p) ^ p⁻¹ = ∑ i ∈ s, g i :=
    sum_congr rfl fun i hi => Real.rpow_rpow_inv (hg i hi) hp0.ne'
  rw [hsimp] at h
  have hX : 0 ≤ ∑ i ∈ s, g i ^ p := sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) p
  calc ∑ i ∈ s, g i ^ p = ((∑ i ∈ s, g i ^ p) ^ p⁻¹) ^ p := (Real.rpow_inv_rpow hX hp0.ne').symm
    _ ≤ ((s.card : ℝ) ^ (p⁻¹ - 1) * ∑ i ∈ s, g i) ^ p :=
        Real.rpow_le_rpow (Real.rpow_nonneg hX _) h hp0.le
    _ = (s.card : ℝ) ^ (1 - p) * (∑ i ∈ s, g i) ^ p := by
        rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sum_nonneg hg),
          ← Real.rpow_mul (Nat.cast_nonneg _), sub_mul, inv_mul_cancel₀ hp0.ne', one_mul]

/-- The final bookkeeping of the size of a recording set. -/
theorem rpow_mul_rpow_le {m X k J B p : ℝ} (hm : 0 ≤ m) (hmk : m ≤ 8 * k) (hX : 0 ≤ X)
    (hXk : X ≤ 8 * k + B * J) (hB : 0 ≤ B) (hk : 0 ≤ k) (hkJ : k ≤ J) (hJ : 0 < J)
    (hp0 : 0 < p) (hp1 : p < 1) :
    m ^ (1 - p) * X ^ p ≤ 8 * (8 + B) * (J * (k / J) ^ (1 - p)) := by
  have hA : m ^ (1 - p) ≤ 8 * k ^ (1 - p) := by
    calc m ^ (1 - p) ≤ (8 * k) ^ (1 - p) := Real.rpow_le_rpow hm hmk (by linarith)
      _ = 8 ^ (1 - p) * k ^ (1 - p) := Real.mul_rpow (by norm_num) hk
      _ ≤ 8 * k ^ (1 - p) :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by linarith))
            (Real.rpow_nonneg hk _)
  have hXJ : X ≤ (8 + B) * J := by
    have : (8 + B) * J = 8 * J + B * J := by ring
    linarith
  have hC : X ^ p ≤ (8 + B) * J ^ p := by
    calc X ^ p ≤ ((8 + B) * J) ^ p := Real.rpow_le_rpow hX hXJ hp0.le
      _ = (8 + B) ^ p * J ^ p := Real.mul_rpow (by linarith) hJ.le
      _ ≤ (8 + B) * J ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) hp1.le)
            (Real.rpow_nonneg hJ.le _)
  have hJp : J ^ p * J ^ (1 - p) = J := by
    rw [← Real.rpow_add hJ, add_sub_cancel, Real.rpow_one]
  have hJpos : 0 < J ^ (1 - p) := Real.rpow_pos_of_pos hJ _
  have hD : J * (k / J) ^ (1 - p) = k ^ (1 - p) * J ^ p := by
    calc J * (k / J) ^ (1 - p) = (J ^ p * J ^ (1 - p)) * (k ^ (1 - p) / J ^ (1 - p)) := by
          rw [hJp, Real.div_rpow hk hJ.le]
      _ = k ^ (1 - p) * J ^ p * (J ^ (1 - p) / J ^ (1 - p)) := by ring
      _ = k ^ (1 - p) * J ^ p := by rw [div_self hJpos.ne', mul_one]
  calc m ^ (1 - p) * X ^ p ≤ (8 * k ^ (1 - p)) * ((8 + B) * J ^ p) :=
        mul_le_mul hA hC (Real.rpow_nonneg hX _) (by positivity)
    _ = 8 * (8 + B) * (k ^ (1 - p) * J ^ p) := by ring
    _ = 8 * (8 + B) * (J * (k / J) ^ (1 - p)) := by rw [hD]

/-- If `(1 + D)^(2γ) ≤ 1 + W` then `1 + D ≤ (1 + W)^((2γ)⁻¹)`. -/
private lemma one_add_le_rpow_inv {D W γ : ℝ} (hD : 0 ≤ D) (hγ : 0 < γ)
    (h : (1 + D) ^ (2 * γ) ≤ 1 + W) : 1 + D ≤ (1 + W) ^ (2 * γ)⁻¹ := by
  have h1 : 0 ≤ (1 + D) ^ (2 * γ) := Real.rpow_nonneg (by linarith) _
  calc 1 + D = ((1 + D) ^ (2 * γ)) ^ (2 * γ)⁻¹ :=
        (Real.rpow_rpow_inv (by linarith) (by positivity)).symm
    _ ≤ (1 + W) ^ (2 * γ)⁻¹ := Real.rpow_le_rpow h1 h (by positivity)

/-! ### Recording sets -/

/-- The recording set of weights `W` on points `x`: the positions `i` with
`(1 + |x_i - x_j|)^(2γ) ≤ 1 + W_j` for some `j` with `W_j ≠ 0`. -/
noncomputable def recordingSet {E : Type*} [PseudoMetricSpace E] {J : ℕ} (x : Fin J → E)
    (γ : ℝ) (W : Fin J → ℝ) : Finset (Fin J) :=
  (univ.filter fun j => W j ≠ 0).biUnion fun j =>
    univ.filter fun i => (1 + dist (x i) (x j)) ^ (2 * γ) ≤ 1 + W j

lemma mem_recordingSet {E : Type*} [PseudoMetricSpace E] {J : ℕ} {x : Fin J → E} {γ : ℝ}
    {W : Fin J → ℝ} {i : Fin J} :
    i ∈ recordingSet x γ W ↔ ∃ j, W j ≠ 0 ∧ (1 + dist (x i) (x j)) ^ (2 * γ) ≤ 1 + W j := by
  simp [recordingSet]

variable {E : Type*} [PseudoMetricSpace E] {J : ℕ} (x : Fin J → E)

/-- The recording set has at most `C_σ ∑_{W_j ≠ 0} (1 + W_j)^(σ/2γ)` elements. -/
theorem card_recordingSet_le {γ σ Cσ : ℝ} (hγ : 0 < γ)
    (hcount : ∀ (z : E) (ρ : ℝ), 0 ≤ ρ →
      ((univ.filter fun i => 1 + dist z (x i) ≤ ρ).card : ℝ) ≤ Cσ * ρ ^ σ)
    {W : Fin J → ℝ} (hW : ∀ j, 0 ≤ W j) :
    ((recordingSet x γ W).card : ℝ) ≤
      Cσ * ∑ j ∈ univ.filter (fun j => W j ≠ 0), (1 + W j) ^ (σ / (2 * γ)) := by
  rw [mul_sum]
  refine (Nat.cast_le.2 card_biUnion_le).trans ?_
  push_cast
  refine sum_le_sum fun j _ => ?_
  have hsub : (univ.filter fun i => (1 + dist (x i) (x j)) ^ (2 * γ) ≤ 1 + W j) ⊆
      univ.filter fun i => 1 + dist (x j) (x i) ≤ (1 + W j) ^ (2 * γ)⁻¹ := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    rw [dist_comm]
    exact one_add_le_rpow_inv dist_nonneg hγ hi
  calc (((univ.filter fun i => (1 + dist (x i) (x j)) ^ (2 * γ) ≤ 1 + W j).card : ℕ) : ℝ)
      ≤ ((univ.filter fun i => 1 + dist (x j) (x i) ≤ (1 + W j) ^ (2 * γ)⁻¹).card : ℝ) :=
        Nat.cast_le.2 (card_le_card hsub)
    _ ≤ Cσ * ((1 + W j) ^ (2 * γ)⁻¹) ^ σ :=
        hcount (x j) _ (Real.rpow_nonneg (by linarith [hW j]) _)
    _ = Cσ * (1 + W j) ^ (σ / (2 * γ)) := by
        rw [← Real.rpow_mul (by linarith [hW j]), inv_mul_eq_div]

/-- **Size of the recording set.** If at most `8k` weights are nonzero and they sum to at most
`4bJ`, the recording set has at most `C J (k/J)^(1 - σ/2γ)` elements, with
`C = max 1 (8 C_σ (8 + 4b))`. -/
theorem card_recordingSet_le_rpow {γ σ Cσ : ℝ} (hγ : 0 < γ) (hσ : 0 < σ) (hσγ : σ < 2 * γ)
    (hCσ : 0 ≤ Cσ)
    (hcount : ∀ (z : E) (ρ : ℝ), 0 ≤ ρ →
      ((univ.filter fun i => 1 + dist z (x i) ≤ ρ).card : ℝ) ≤ Cσ * ρ ^ σ)
    {b k : ℕ} {W : Fin J → ℝ} (hW : ∀ j, 0 ≤ W j)
    (hcard : (univ.filter fun j => W j ≠ 0).card ≤ 8 * k) (hsum : ∑ j, W j ≤ 4 * (J * b)) :
    ((recordingSet x γ W).card : ℝ) ≤
      max 1 (Cσ * (8 * (8 + 4 * b))) * J * ((k : ℝ) / J) ^ (1 - σ / (2 * γ)) := by
  set p := σ / (2 * γ) with hp
  have hp0 : 0 < p := div_pos hσ (by positivity)
  have hp1 : p < 1 := (div_lt_one (by positivity)).2 hσγ
  set C := max 1 (Cσ * (8 * (8 + 4 * b)))
  have hC1 : 1 ≤ C := le_max_left _ _
  rcases le_or_gt J k with hJk | hkJ
  · -- many weights: record everything
    have hcardJ : ((recordingSet x γ W).card : ℝ) ≤ J := by
      have := card_le_univ (recordingSet x γ W)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos J with hJ0 | hJ0
    · subst hJ0
      simpa using hcardJ
    have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ0
    have hratio : 1 ≤ ((k : ℝ) / J) ^ (1 - p) :=
      Real.one_le_rpow ((one_le_div hJpos).2 (by exact_mod_cast hJk)) (by linarith)
    calc ((recordingSet x γ W).card : ℝ) ≤ J := hcardJ
      _ = 1 * J * 1 := by ring
      _ ≤ C * J * ((k : ℝ) / J) ^ (1 - p) := by gcongr
  · have hJpos : (0 : ℝ) < J := by
      have : 0 < J := lt_of_le_of_lt (Nat.zero_le k) hkJ
      exact_mod_cast this
    set A := univ.filter fun j => W j ≠ 0
    have h1 := card_recordingSet_le x hγ hcount hW
    have h2 := sum_rpow_le_card_rpow_mul A (g := fun j => 1 + W j)
      (fun j _ => by linarith [hW j]) hp0 hp1.le
    have hAk : (A.card : ℝ) ≤ 8 * k := by exact_mod_cast hcard
    have hX : ∑ j ∈ A, (1 + W j) ≤ 8 * k + (4 * b) * J := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      have : ∑ j ∈ A, W j ≤ ∑ j, W j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hW j
      have h4 : (4 : ℝ) * b * J = 4 * (J * b) := by ring
      linarith
    have h3 := rpow_mul_rpow_le (Nat.cast_nonneg A.card) hAk
      (sum_nonneg fun j _ => by linarith [hW j]) hX (by positivity) (Nat.cast_nonneg k)
      (by exact_mod_cast hkJ.le) hJpos hp0 hp1
    have hJk : 0 ≤ (J : ℝ) * ((k : ℝ) / J) ^ (1 - p) :=
      mul_nonneg hJpos.le (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hJpos.le) _)
    calc ((recordingSet x γ W).card : ℝ) ≤ Cσ * ∑ j ∈ A, (1 + W j) ^ p := h1
      _ ≤ Cσ * ((A.card : ℝ) ^ (1 - p) * (∑ j ∈ A, (1 + W j)) ^ p) :=
          mul_le_mul_of_nonneg_left h2 hCσ
      _ ≤ Cσ * (8 * (8 + 4 * b) * (J * ((k : ℝ) / J) ^ (1 - p))) :=
          mul_le_mul_of_nonneg_left h3 hCσ
      _ = (Cσ * (8 * (8 + 4 * b))) * (J * ((k : ℝ) / J) ^ (1 - p)) := by ring
      _ ≤ C * (J * ((k : ℝ) / J) ^ (1 - p)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hJk
      _ = C * J * ((k : ℝ) / J) ^ (1 - p) := by ring

end SandpileBall
