import SandpilePercolationBall.Percolation.RevealOverwrite
import SandpilePercolationBall.Percolation.Density
import Mathlib.Logic.Function.DependsOn

/-!
# Retained candidate bonds

Fix a finite set `Cand` of *candidate* bonds and a length `B`. The bonds outside `Cand` are
revealed. A candidate `b = (x, i)` is *retained* in `ω` when its endpoints `x` and `x + eᵢ` are
joined by an open path of length at most `B` which uses no candidate bond; the other candidates
are revealed. Whether a candidate is retained only depends on the bonds outside `Cand`.

Changing the states of retained candidates changes no connectivity: the open path joining the
endpoints of a retained bond uses only non-candidate bonds, which keep their states. Hence the
open clusters, the infinite cluster `V`, and the set of retained candidates do not depend on the
states of the retained candidates. Finally the retained candidates with an endpoint outside `V`
are revealed too; the remaining ones, `retainedBondsInCluster`, have both endpoints in `V`, and
again this set does not depend on their states.

## Main definitions

* `retainedBonds Cand B ω`: the candidates whose endpoints are joined by an open path of length
  at most `B` avoiding `Cand`.
* `retainedBondsInCluster Cand B ω`: the retained candidates with an endpoint in the infinite
  cluster.

## Main statements

* `dependsOn_retainedBonds`: the retained candidates only depend on the non-candidate bonds.
* `measurableSet_mem_retainedBonds`, `measurableSet_mem_retainedBondsInCluster`.
* `infiniteCluster_overwrite_retainedBonds`, `retainedBonds_overwrite_retainedBonds`: the
  infinite cluster and the retained candidates do not depend on the states of the retained
  candidates.
* `infiniteCluster_overwrite_retainedBondsInCluster`,
  `retainedBondsInCluster_overwrite_retainedBondsInCluster`: the same for the retained candidates
  with an endpoint in the infinite cluster.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Walks of bounded length -/

lemma exists_walk_length_le_zero_iff {V : Type*} {G : SimpleGraph V} {x y : V} :
    (∃ w : G.Walk x y, w.length ≤ 0) ↔ x = y := by
  refine ⟨fun ⟨w, hw⟩ => w.eq_of_length_eq_zero (Nat.le_zero.1 hw), ?_⟩
  rintro rfl
  exact ⟨.nil, le_rfl⟩

lemma exists_walk_length_le_succ_iff {V : Type*} {G : SimpleGraph V} {x y : V} {n : ℕ} :
    (∃ w : G.Walk x y, w.length ≤ n + 1) ↔
      x = y ∨ ∃ z, G.Adj x z ∧ ∃ w : G.Walk z y, w.length ≤ n := by
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil => exact Or.inl rfl
    | cons h w => exact Or.inr ⟨_, h, w, by simpa using hw⟩
  · rintro (rfl | ⟨z, h, w, hw⟩)
    · exact ⟨.nil, by simp⟩
    · exact ⟨.cons h w, by simpa using hw⟩

/-- Adjacency in the open graph is a measurable event. -/
lemma measurableSet_openAdj (x y : Site d) : MeasurableSet {ω : Config d | OpenAdj ω x y} := by
  refine measurableSet_of_local (((Set.finite_singleton y).insert x).prod Set.finite_univ)
    fun ω ω' h => ?_
  have hx : ∀ i, ω (x, i) = ω' (x, i) := fun i => h _ ⟨Set.mem_insert _ _, Set.mem_univ _⟩
  have hy : ∀ i, ω (y, i) = ω' (y, i) := fun i =>
    h _ ⟨Set.mem_insert_of_mem _ rfl, Set.mem_univ _⟩
  simp only [Set.mem_ofPred_eq, OpenAdj, hx, hy]

/-- For a measurable family of configurations, joining two sites by an open path of length at
most `n` is a measurable event. -/
lemma measurableSet_exists_walk_length_le {g : Config d → Config d} (hg : Measurable g)
    (n : ℕ) (x y : Site d) :
    MeasurableSet {ω | ∃ w : (openGraph (g ω)).Walk x y, w.length ≤ n} := by
  induction n generalizing x with
  | zero =>
    simp only [exists_walk_length_le_zero_iff]
    exact MeasurableSet.const _
  | succ n ih =>
    have h : {ω | ∃ w : (openGraph (g ω)).Walk x y, w.length ≤ n + 1} =
        {_ω | x = y} ∪ ⋃ z, (g ⁻¹' {ω | OpenAdj ω x z}) ∩
          {ω | ∃ w : (openGraph (g ω)).Walk z y, w.length ≤ n} := by
      ext ω
      simp only [exists_walk_length_le_succ_iff, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_preimage, Set.mem_ofPred_eq]
      rfl
    rw [h]
    exact (MeasurableSet.const _).union
      (MeasurableSet.iUnion fun z => (hg (measurableSet_openAdj x z)).inter (ih z))

/-! ### Retained candidates -/

open Classical in
/-- The *retained* candidates: the bonds `b = (x, i)` of `Cand` whose endpoints `x` and
`x + eᵢ` are joined by an open path of length at most `B` using no bond of `Cand`. -/
noncomputable def retainedBonds (Cand : Finset (Bond d)) (B : ℕ) (ω : Config d) :
    Finset (Bond d) :=
  {b ∈ Cand | ∃ w : (openGraph (overwrite ω Cand fun _ => false)).Walk b.1 (b.1 + unitVec b.2),
    w.length ≤ B}

variable {Cand : Finset (Bond d)} {B : ℕ} {ω : Config d}

open Classical in
lemma mem_retainedBonds {b : Bond d} :
    b ∈ retainedBonds Cand B ω ↔ b ∈ Cand ∧
      ∃ w : (openGraph (overwrite ω Cand fun _ => false)).Walk b.1 (b.1 + unitVec b.2),
        w.length ≤ B := by
  unfold retainedBonds
  exact Finset.mem_filter

open Classical in
lemma retainedBonds_subset : retainedBonds Cand B ω ⊆ Cand :=
  Finset.filter_subset _ _

/-- The bonds of `ω` with the candidates closed are open in `ω`. -/
lemma apply_eq_true_of_overwrite_false {ω' : Config d} {b : Bond d}
    (h : overwrite ω Cand (fun _ => false) b = true) (h' : ∀ b ∉ Cand, ω b = ω' b) :
    ω' b = true := by
  by_cases hb : b ∈ Cand
  · simp [hb] at h
  · rw [overwrite_apply_of_notMem _ hb] at h
    rw [← h' b hb, h]

/-- The endpoints of a retained bond are joined by an open path avoiding the candidates. -/
lemma reachable_of_mem_retainedBonds {b : Bond d} (hb : b ∈ retainedBonds Cand B ω) :
    (openGraph (overwrite ω Cand fun _ => false)).Reachable b.1 (b.1 + unitVec b.2) :=
  let ⟨_, w, _⟩ := mem_retainedBonds.1 hb
  ⟨w⟩

/-- **The retained candidates only depend on the non-candidate bonds.** -/
theorem dependsOn_retainedBonds :
    DependsOn (retainedBonds Cand B) ((Cand : Set (Bond d))ᶜ) := by
  intro ω ω' h
  have : overwrite ω Cand (fun _ => false) = overwrite ω' Cand (fun _ => false) :=
    overwrite_congr (fun b hb => h b hb) _
  ext b
  rw [mem_retainedBonds, mem_retainedBonds, this]

theorem dependsOn_mem_retainedBonds (b : Bond d) :
    DependsOn (fun ω => b ∈ retainedBonds Cand B ω) ((Cand : Set (Bond d))ᶜ) :=
  fun _ _ h => by simp only [dependsOn_retainedBonds h]

theorem measurableSet_mem_retainedBonds (b : Bond d) :
    MeasurableSet {ω : Config d | b ∈ retainedBonds Cand B ω} := by
  by_cases hb : b ∈ Cand
  · simp only [mem_retainedBonds, hb, true_and]
    exact measurableSet_exists_walk_length_le (measurable_overwrite _ _) B _ _
  · simp only [mem_retainedBonds, hb, false_and, Set.ofPred_false, MeasurableSet.empty]

/-! ### Retained candidates do not matter for connectivity -/

section Subset

variable {S : Finset (Bond d)} (hS : S ⊆ retainedBonds Cand B ω) (x : S → Bool)
include hS

lemma notMem_of_subset_retainedBonds {b : Bond d} (hb : b ∉ Cand) : b ∉ S :=
  fun h => hb (retainedBonds_subset (hS h))

/-- Overwriting retained candidates does not change the retained candidates. -/
theorem retainedBonds_overwrite_of_subset :
    retainedBonds Cand B (overwrite ω S x) = retainedBonds Cand B ω :=
  dependsOn_retainedBonds fun _ hb =>
    overwrite_apply_of_notMem x (notMem_of_subset_retainedBonds hS hb)

/-- Overwriting retained candidates does not change the open clusters. -/
theorem cluster_overwrite_of_subset_retainedBonds (z : Site d) :
    cluster (overwrite ω S x) z = cluster ω z := by
  refine cluster_eq_of_bypass (ω₀ := overwrite ω Cand fun _ => false) (S := (S : Set (Bond d)))
    (fun b h => apply_eq_true_of_overwrite_false h fun b' hb' => ?_)
    (fun b h => apply_eq_true_of_overwrite_false h fun _ _ => rfl)
    (fun b hb => overwrite_apply_of_notMem x hb)
    (fun b hb => reachable_of_mem_retainedBonds (hS hb)) z
  exact (overwrite_apply_of_notMem x (notMem_of_subset_retainedBonds hS hb')).symm

/-- Overwriting retained candidates does not change the infinite cluster. -/
theorem infiniteCluster_overwrite_of_subset_retainedBonds :
    infiniteCluster (overwrite ω S x) = infiniteCluster ω := by
  ext z
  change (cluster _ z).Infinite ↔ (cluster ω z).Infinite
  rw [cluster_overwrite_of_subset_retainedBonds hS x z]

end Subset

/-- **The infinite cluster does not depend on the states of the retained candidates.** -/
theorem infiniteCluster_overwrite_retainedBonds (x : retainedBonds Cand B ω → Bool) :
    infiniteCluster (overwrite ω (retainedBonds Cand B ω) x) = infiniteCluster ω :=
  infiniteCluster_overwrite_of_subset_retainedBonds subset_rfl x

/-- **The retained candidates do not depend on their own states.** -/
theorem retainedBonds_overwrite_retainedBonds (x : retainedBonds Cand B ω → Bool) :
    retainedBonds Cand B (overwrite ω (retainedBonds Cand B ω) x) = retainedBonds Cand B ω :=
  retainedBonds_overwrite_of_subset subset_rfl x

/-- The endpoints of a retained bond lie in the same open cluster. -/
theorem mem_infiniteCluster_iff_of_mem_retainedBonds {b : Bond d}
    (hb : b ∈ retainedBonds Cand B ω) :
    b.1 ∈ infiniteCluster ω ↔ b.1 + unitVec b.2 ∈ infiniteCluster ω := by
  have h : (openGraph ω).Reachable b.1 (b.1 + unitVec b.2) :=
    (reachable_of_mem_retainedBonds hb).mono
      (openGraph_mono fun _ h => apply_eq_true_of_overwrite_false h fun _ _ => rfl)
  have hc : cluster ω b.1 = cluster ω (b.1 + unitVec b.2) := by
    ext z
    exact ⟨fun hz => h.symm.trans hz, fun hz => h.trans hz⟩
  change (cluster ω _).Infinite ↔ (cluster ω _).Infinite
  rw [hc]

/-! ### Retained candidates in the infinite cluster -/

open Classical in
/-- The retained candidates with an endpoint in the infinite cluster. The retained candidates
with no endpoint in the infinite cluster are revealed as well. -/
noncomputable def retainedBondsInCluster (Cand : Finset (Bond d)) (B : ℕ) (ω : Config d) :
    Finset (Bond d) :=
  {b ∈ retainedBonds Cand B ω |
    b.1 ∈ infiniteCluster ω ∨ b.1 + unitVec b.2 ∈ infiniteCluster ω}

open Classical in
lemma mem_retainedBondsInCluster {b : Bond d} :
    b ∈ retainedBondsInCluster Cand B ω ↔ b ∈ retainedBonds Cand B ω ∧
      (b.1 ∈ infiniteCluster ω ∨ b.1 + unitVec b.2 ∈ infiniteCluster ω) := by
  unfold retainedBondsInCluster
  exact Finset.mem_filter

open Classical in
lemma retainedBondsInCluster_subset_retainedBonds :
    retainedBondsInCluster Cand B ω ⊆ retainedBonds Cand B ω :=
  Finset.filter_subset _ _

lemma retainedBondsInCluster_subset : retainedBondsInCluster Cand B ω ⊆ Cand :=
  retainedBondsInCluster_subset_retainedBonds.trans retainedBonds_subset

/-- Both endpoints of a bond of `retainedBondsInCluster Cand B ω` lie in the infinite cluster. -/
theorem mem_infiniteCluster_of_mem_retainedBondsInCluster {b : Bond d}
    (hb : b ∈ retainedBondsInCluster Cand B ω) :
    b.1 ∈ infiniteCluster ω ∧ b.1 + unitVec b.2 ∈ infiniteCluster ω := by
  obtain ⟨hr, h | h⟩ := mem_retainedBondsInCluster.1 hb
  · exact ⟨h, (mem_infiniteCluster_iff_of_mem_retainedBonds hr).1 h⟩
  · exact ⟨(mem_infiniteCluster_iff_of_mem_retainedBonds hr).2 h, h⟩

theorem measurableSet_mem_retainedBondsInCluster (b : Bond d) :
    MeasurableSet {ω : Config d | b ∈ retainedBondsInCluster Cand B ω} := by
  simp only [mem_retainedBondsInCluster, Set.ofPred_and, Set.ofPred_or]
  exact (measurableSet_mem_retainedBonds b).inter
    ((measurableSet_mem_infiniteCluster _).union (measurableSet_mem_infiniteCluster _))

/-- Overwriting retained candidates does not change the retained candidates in the infinite
cluster. -/
theorem retainedBondsInCluster_overwrite_of_subset {S : Finset (Bond d)}
    (hS : S ⊆ retainedBonds Cand B ω) (x : S → Bool) :
    retainedBondsInCluster Cand B (overwrite ω S x) = retainedBondsInCluster Cand B ω := by
  ext b
  rw [mem_retainedBondsInCluster, mem_retainedBondsInCluster,
    retainedBonds_overwrite_of_subset hS x, infiniteCluster_overwrite_of_subset_retainedBonds hS x]

/-- **The infinite cluster does not depend on the states of the retained candidates in the
infinite cluster.** -/
theorem infiniteCluster_overwrite_retainedBondsInCluster
    (x : retainedBondsInCluster Cand B ω → Bool) :
    infiniteCluster (overwrite ω (retainedBondsInCluster Cand B ω) x) = infiniteCluster ω :=
  infiniteCluster_overwrite_of_subset_retainedBonds
    retainedBondsInCluster_subset_retainedBonds x

/-- **The retained candidates in the infinite cluster do not depend on their own states.** -/
theorem retainedBondsInCluster_overwrite_retainedBondsInCluster
    (x : retainedBondsInCluster Cand B ω → Bool) :
    retainedBondsInCluster Cand B (overwrite ω (retainedBondsInCluster Cand B ω) x) =
      retainedBondsInCluster Cand B ω :=
  retainedBondsInCluster_overwrite_of_subset retainedBondsInCluster_subset_retainedBonds x

/-- Overwriting the retained candidates in the infinite cluster does not change the retained
candidates. -/
theorem retainedBonds_overwrite_retainedBondsInCluster
    (x : retainedBondsInCluster Cand B ω → Bool) :
    retainedBonds Cand B (overwrite ω (retainedBondsInCluster Cand B ω) x) =
      retainedBonds Cand B ω :=
  retainedBonds_overwrite_of_subset retainedBondsInCluster_subset_retainedBonds x

end SandpileBall
