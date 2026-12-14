import SandpilePercolationBall.Percolation.LayerSwitching
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Iterating conditional bounds over layers

Let `S_0, …, S_{K-1}` be finite sets of bonds and `F_0, …, F_{K-1}` measurable events such that
`F_j` does not depend on the states of the bonds of `S_k` whenever `j < k`. Write
`q_k(ω) = revealAverage p S_k 1_{F_k} ω` for the conditional probability of `F_k` given the
states outside `S_k`, and `A_k = F_0 ∩ ⋯ ∩ F_{k-1}`.

If `q_k ≤ ε` on `A_k` for every `k`, then `P(A_K) ≤ ε^K`. Indeed `A_k` does not depend on the
states of the bonds of `S_k`, so averaging over these states gives
`P(A_{k+1}) = P(A_k ∩ F_k) = E[1_{A_k} q_k] ≤ ε P(A_k)`. The sets `S_k` need not be disjoint.

The bound need only hold outside an exceptional event `G`: if `q_k ≤ ε` on `A_k \ G` for every
`k`, then `P(A_K) ≤ ε^K + P(G)`, with no relation between `G` and the sets `S_k`. Indeed `q_k`
depends neither on the states of the bonds of `S_k` nor, as `F_k` does not, on those of `S_l`,
`l > k`. Hence the event `B_k = A_k ∩ {q_k > ε}`, which is contained in `G`, does not depend on
the states of the bonds of `S_l`, `l ≥ k`. The events `F_k \ B_k` then satisfy the first
statement, and `A_K \ G ⊆ (F_0 \ B_0) ∩ ⋯ ∩ (F_{K-1} \ B_{K-1})`.

With `ε ≤ D^{-a}`, `a ≥ 0`, `D ≥ 1` and `K ≥ c log D` layers, `ε^K ≤ exp(-a c (log D)^2)`.

## Main statements

* `measureReal_biInter_range_le_pow`: `P(A_K) ≤ ε^K` when `q_k ≤ ε` on `A_k`.
* `measureReal_biInter_range_le_pow_of_forall`: the same when `q_k ≤ ε` everywhere.
* `measureReal_biInter_range_le_pow_add`: `P(A_K) ≤ ε^K + P(G)` when `q_k ≤ ε` on `A_k \ G`.
* `pow_le_exp_neg_mul_log_sq`, `rpow_neg_one_half_pow_le_exp`: `ε^K ≤ exp(-a c (log D)^2)`.
* `measureReal_biInter_range_le_exp_add`: with `ε = D^{-1/2}` and `K ≥ c log D` layers,
  `P(A_K) ≤ exp(-(c/2) (log D)^2) + P(G)`.
-/

open MeasureTheory Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Dependence on the states of a set of bonds -/

/-- A fixed finite set of bonds is a set of unrevealed bonds. -/
theorem isUnrevealedSet_const (S : Finset (Bond d)) : IsUnrevealedSet fun _ : Config d => S :=
  ⟨⟨S, fun _ => subset_rfl⟩, fun _ => MeasurableSet.const _, fun _ _ => rfl⟩

/-- An event which does not depend on the states of the bonds of `S` is not changed by
overwriting them. -/
theorem overwrite_mem_iff_of_dependsOn {A : Set (Config d)} {S : Finset (Bond d)}
    (hA : DependsOn (· ∈ A) (S : Set (Bond d))ᶜ) (ω : Config d) (x : S → Bool) :
    overwrite ω S x ∈ A ↔ ω ∈ A :=
  (hA fun _ hb => overwrite_apply_of_notMem x hb).to_iff

theorem dependsOn_mem_inter {A B : Set (Config d)} {U : Set (Bond d)}
    (hA : DependsOn (· ∈ A) U) (hB : DependsOn (· ∈ B) U) : DependsOn (· ∈ A ∩ B) U :=
  fun _ _ h => propext (and_congr (hA h).to_iff (hB h).to_iff)

theorem dependsOn_mem_diff {A B : Set (Config d)} {U : Set (Bond d)}
    (hA : DependsOn (· ∈ A) U) (hB : DependsOn (· ∈ B) U) : DependsOn (· ∈ A \ B) U :=
  fun _ _ h => propext (and_congr (hA h).to_iff (not_congr (hB h).to_iff))

theorem dependsOn_mem_biInter_range {F : ℕ → Set (Config d)} {k : ℕ} {U : Set (Bond d)}
    (hF : ∀ j < k, DependsOn (· ∈ F j) U) : DependsOn (· ∈ ⋂ j ∈ Finset.range k, F j) U := by
  intro ω ω' h
  simp only [Set.mem_iInter, mem_range]
  exact propext (forall_congr' fun j => forall_congr' fun hj => (hF j hj h).to_iff)

theorem dependsOn_indicator_one {F : Set (Config d)} {U : Set (Bond d)}
    (hF : DependsOn (· ∈ F) U) : DependsOn (F.indicator (1 : Config d → ℝ)) U := by
  intro ω ω' h
  have hω := (hF h).to_iff
  by_cases hF : ω ∈ F
  · rw [Set.indicator_of_mem hF, Set.indicator_of_mem (hω.1 hF), Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_notMem hF, Set.indicator_of_notMem (mt hω.2 hF)]

section RevealAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average over the states of the bonds of `S` of a function depending on the states of the
bonds of `U` depends on the states of the bonds of `U`. -/
theorem dependsOn_revealAverage (p : ℝ) (S : Finset (Bond d)) {G : Config d → E}
    {U : Set (Bond d)} (hG : DependsOn G U) : DependsOn (revealAverage p S G) U := by
  intro ω ω' h
  refine sum_congr rfl fun x _ => ?_
  rw [hG fun b hb => ?_]
  by_cases hbS : b ∈ S
  · simp [hbS]
  · simp [hbS, h b hb]

/-- The average over the states of the bonds of `S` does not depend on these states. -/
theorem dependsOn_compl_revealAverage (p : ℝ) (S : Finset (Bond d)) (G : Config d → E) :
    DependsOn (revealAverage p S G) (S : Set (Bond d))ᶜ := by
  intro ω ω' h
  simp only [revealAverage, overwrite_congr fun b hb => h b hb]

end RevealAverage

/-! ### Iterated conditional bounds -/

section Iterate

variable (p : unitInterval) {K : ℕ} {S : ℕ → Finset (Bond d)} {F : ℕ → Set (Config d)}

/-- **Iterated conditional bounds.** Let `F_j` not depend on the states of the bonds of `S_k`
for `j < k < K`. If, for every `k < K` and every `ω ∈ F_0 ∩ ⋯ ∩ F_{k-1}`, the conditional
probability of `F_k` given the states of `ω` outside `S_k` is at most `ε`, then
`P(F_0 ∩ ⋯ ∩ F_{K-1}) ≤ ε ^ K`. -/
theorem measureReal_biInter_range_le_pow (hF : ∀ k < K, MeasurableSet (F k))
    (hFS : ∀ j k, j < k → k < K → DependsOn (· ∈ F j) (S k : Set (Bond d))ᶜ) {ε : ℝ}
    (hε₀ : 0 ≤ ε)
    (hε : ∀ k < K, ∀ ω ∈ ⋂ j ∈ Finset.range k, F j,
      revealAverage p (S k) ((F k).indicator 1) ω ≤ ε) :
    (percolation d p).real (⋂ k ∈ Finset.range K, F k) ≤ ε ^ K := by
  suffices h : ∀ k ≤ K, (percolation d p).real (⋂ j ∈ Finset.range k, F j) ≤ ε ^ k from
    h K le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkK : k < K := hk
    have hA : MeasurableSet (⋂ j ∈ Finset.range k, F j) :=
      Finset.measurableSet_biInter _ fun j hj => hF j ((mem_range.1 hj).trans hkK)
    have hAR : ∀ ω (x : S k → Bool),
        overwrite ω (S k) x ∈ ⋂ j ∈ Finset.range k, F j ↔ ω ∈ ⋂ j ∈ Finset.range k, F j :=
      overwrite_mem_iff_of_dependsOn
        (dependsOn_mem_biInter_range fun j hj => hFS j k hj hkK)
    have h := (isUnrevealedSet_const (S k)).measureReal_inter_le hA hAR p (hF k hkK)
      (hε k hkK)
    rw [range_add_one, Finset.set_biInter_insert, Set.inter_comm, pow_succ']
    exact h.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk)) hε₀)

/-- **Iterated conditional bounds**, with the bound for every configuration. Let `F_j` not
depend on the states of the bonds of `S_k` for `j < k < K`. If, for every `k < K` and every `ω`,
the conditional probability of `F_k` given the states of `ω` outside `S_k` is at most `ε`, then
`P(F_0 ∩ ⋯ ∩ F_{K-1}) ≤ ε ^ K`. -/
theorem measureReal_biInter_range_le_pow_of_forall (hF : ∀ k < K, MeasurableSet (F k))
    (hFS : ∀ j k, j < k → k < K → DependsOn (· ∈ F j) (S k : Set (Bond d))ᶜ) {ε : ℝ}
    (hε : ∀ k < K, ∀ ω, revealAverage p (S k) ((F k).indicator 1) ω ≤ ε) :
    (percolation d p).real (⋂ k ∈ Finset.range K, F k) ≤ ε ^ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · exact measureReal_biInter_range_le_pow p hF hFS
      ((revealAverage_indicator_nonneg p.2.1 p.2.2 _ _ _).trans (hε 0 hK default))
      fun k hk ω _ => hε k hk ω

/-- **Iterated conditional bounds with an exceptional event.** Let `F_j` not depend on the
states of the bonds of `S_k` for `j < k < K`. If, for every `k < K` and every
`ω ∈ F_0 ∩ ⋯ ∩ F_{k-1}` outside `G`, the conditional probability of `F_k` given the states of
`ω` outside `S_k` is at most `ε`, then `P(F_0 ∩ ⋯ ∩ F_{K-1}) ≤ ε ^ K + P(G)`. -/
theorem measureReal_biInter_range_le_pow_add (hF : ∀ k < K, MeasurableSet (F k))
    (hFS : ∀ j k, j < k → k < K → DependsOn (· ∈ F j) (S k : Set (Bond d))ᶜ) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (G : Set (Config d))
    (hε : ∀ k < K, ∀ ω ∈ ⋂ j ∈ Finset.range k, F j, ω ∉ G →
      revealAverage p (S k) ((F k).indicator 1) ω ≤ ε) :
    (percolation d p).real (⋂ k ∈ Finset.range K, F k) ≤ ε ^ K + (percolation d p).real G := by
  -- the configurations of `A_k` at which the conditional bound fails
  set A : ℕ → Set (Config d) := fun k => ⋂ j ∈ Finset.range k, F j with hA_def
  set B : ℕ → Set (Config d) := fun k =>
    A k ∩ {ω | ε < revealAverage p (S k) ((F k).indicator 1) ω}
  have hBG : ∀ k < K, B k ⊆ G := fun k hk ω hω => by
    by_contra hG
    exact (hε k hk ω hω.1 hG).not_gt hω.2
  have hAdep : ∀ k l, k ≤ l → l < K → DependsOn (· ∈ A k) (S l : Set (Bond d))ᶜ :=
    fun k l hkl hl => dependsOn_mem_biInter_range fun j hj => hFS j l (hj.trans_le hkl) hl
  have hqdep : ∀ k l, k ≤ l → l < K →
      DependsOn (revealAverage p (S k) ((F k).indicator (1 : Config d → ℝ)))
        (S l : Set (Bond d))ᶜ := by
    intro k l hkl hl
    rcases hkl.lt_or_eq with hkl | rfl
    · exact dependsOn_revealAverage p (S k) (dependsOn_indicator_one (hFS k l hkl hl))
    · exact dependsOn_compl_revealAverage p (S k) _
  have hBdep : ∀ k l, k ≤ l → l < K → DependsOn (· ∈ B k) (S l : Set (Bond d))ᶜ :=
    fun k l hkl hl => dependsOn_mem_inter (hAdep k l hkl hl)
      fun ω ω' h => by simp only [Set.mem_ofPred_eq, hqdep k l hkl hl h]
  -- the events `F_k \ B_k` satisfy the conditional bound on their previous intersections
  have hF' : ∀ k < K, MeasurableSet (F k \ B k) := by
    intro k hk
    have hq : Measurable (revealAverage p (S k) ((F k).indicator (1 : Config d → ℝ))) :=
      (stronglyMeasurable_revealAverage p (S k)
        (stronglyMeasurable_one.indicator (hF k hk))).measurable
    exact (hF k hk).diff ((Finset.measurableSet_biInter _ fun j hj =>
      hF j ((mem_range.1 hj).trans hk)).inter (measurableSet_lt measurable_const hq))
  have hF'S : ∀ j k, j < k → k < K → DependsOn (· ∈ F j \ B j) (S k : Set (Bond d))ᶜ :=
    fun j k hjk hk => dependsOn_mem_diff (hFS j k hjk hk) (hBdep j k hjk.le hk)
  have hε' : ∀ k < K, ∀ ω ∈ ⋂ j ∈ Finset.range k, F j \ B j,
      revealAverage p (S k) ((F k \ B k).indicator 1) ω ≤ ε := by
    intro k hk ω hω
    by_cases hB : ω ∈ B k
    · rw [revealAverage_indicator_eq_zero p fun x hx =>
        hx.2 ((overwrite_mem_iff_of_dependsOn (hBdep k k le_rfl hk) ω x).2 hB)]
      exact hε₀
    · have hωA : ω ∈ A k := by
        simp only [hA_def, Set.mem_iInter, mem_range] at hω ⊢
        exact fun j hj => (hω j hj).1
      have hq : revealAverage p (S k) ((F k).indicator 1) ω ≤ ε :=
        not_lt.1 fun h => hB ⟨hωA, h⟩
      exact (revealAverage_indicator_mono p.2.1 p.2.2 (S k) Set.sdiff_subset ω).trans hq
  have h' := measureReal_biInter_range_le_pow p hF' hF'S hε₀ hε'
  -- outside `G`, the events `F_k` and `F_k \ B_k` agree on `A_K`
  have hsub : ⋂ k ∈ Finset.range K, F k ⊆ (⋂ k ∈ Finset.range K, F k \ B k) ∪ G := by
    intro ω hω
    by_cases hG : ω ∈ G
    · exact Or.inr hG
    · refine Or.inl ?_
      simp only [Set.mem_iInter, mem_range] at hω ⊢
      intro k hk
      refine ⟨hω k hk, fun hB => hG (hBG k hk hB)⟩
  calc (percolation d p).real (⋂ k ∈ Finset.range K, F k)
      ≤ (percolation d p).real ((⋂ k ∈ Finset.range K, F k \ B k) ∪ G) := measureReal_mono hsub
    _ ≤ (percolation d p).real (⋂ k ∈ Finset.range K, F k \ B k) + (percolation d p).real G :=
        measureReal_union_le _ _
    _ ≤ ε ^ K + (percolation d p).real G := by linarith

end Iterate

/-! ### Many layers with polynomially small conditional probabilities -/

/-- If `0 ≤ ε ≤ D ^ (-a)` with `a ≥ 0`, `D ≥ 1`, and `K ≥ c log D`, then
`ε ^ K ≤ exp (-(a c) (log D) ^ 2)`. -/
theorem pow_le_exp_neg_mul_log_sq {D a c ε : ℝ} (hD : 1 ≤ D) (ha : 0 ≤ a) (hε₀ : 0 ≤ ε)
    (hε : ε ≤ D ^ (-a)) {K : ℕ} (hK : c * Real.log D ≤ K) :
    ε ^ K ≤ Real.exp (-(a * c) * Real.log D ^ 2) := by
  have hlog : 0 ≤ Real.log D := Real.log_nonneg hD
  have hmul : a * Real.log D * (c * Real.log D) ≤ a * Real.log D * K :=
    mul_le_mul_of_nonneg_left hK (mul_nonneg ha hlog)
  calc ε ^ K ≤ (D ^ (-a)) ^ K := pow_le_pow_left₀ hε₀ hε K
    _ = Real.exp (K * (Real.log D * -a)) := by
        rw [Real.rpow_def_of_pos (by linarith), Real.exp_nat_mul]
    _ ≤ Real.exp (-(a * c) * Real.log D ^ 2) := Real.exp_le_exp.2 (by nlinarith)

/-- If `D ≥ 1` and `K ≥ c log D`, then `(D ^ (-1/2)) ^ K ≤ exp (-(c / 2) (log D) ^ 2)`. -/
theorem rpow_neg_one_half_pow_le_exp {D c : ℝ} (hD : 1 ≤ D) {K : ℕ} (hK : c * Real.log D ≤ K) :
    (D ^ (-(1 / 2 : ℝ))) ^ K ≤ Real.exp (-(c / 2) * Real.log D ^ 2) := by
  have h := pow_le_exp_neg_mul_log_sq hD (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (Real.rpow_nonneg (by linarith) _) le_rfl hK
  rwa [show 1 / 2 * c = c / 2 by ring] at h

/-- **All layers fail.** Let `F_j` not depend on the states of the bonds of `S_k` for
`j < k < K`, where `K ≥ c log D` and `D ≥ 1`. If, for every `k < K` and every
`ω ∈ F_0 ∩ ⋯ ∩ F_{k-1}` outside `G`, the conditional probability of `F_k` given the states of
`ω` outside `S_k` is at most `D ^ (-1/2)`, then
`P(F_0 ∩ ⋯ ∩ F_{K-1}) ≤ exp (-(c / 2) (log D) ^ 2) + P(G)`. -/
theorem measureReal_biInter_range_le_exp_add (p : unitInterval) {K : ℕ}
    {S : ℕ → Finset (Bond d)} {F : ℕ → Set (Config d)} (hF : ∀ k < K, MeasurableSet (F k))
    (hFS : ∀ j k, j < k → k < K → DependsOn (· ∈ F j) (S k : Set (Bond d))ᶜ) {D c : ℝ}
    (hD : 1 ≤ D) (hK : c * Real.log D ≤ K) (G : Set (Config d))
    (hε : ∀ k < K, ∀ ω ∈ ⋂ j ∈ Finset.range k, F j, ω ∉ G →
      revealAverage p (S k) ((F k).indicator 1) ω ≤ D ^ (-(1 / 2 : ℝ))) :
    (percolation d p).real (⋂ k ∈ Finset.range K, F k) ≤
      Real.exp (-(c / 2) * Real.log D ^ 2) + (percolation d p).real G := by
  have h := measureReal_biInter_range_le_pow_add p hF hFS
    (Real.rpow_nonneg (by linarith) _) G hε
  linarith [rpow_neg_one_half_pow_le_exp hD hK]

end SandpileBall
