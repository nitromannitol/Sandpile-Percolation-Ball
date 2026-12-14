import SandpilePercolationBall.Percolation.CancelReveal

/-!
# Geometry of the unrevealed bonds of the reveal

Fix reveal data: a scale `D`, the mesh spacing `d₀ = ⌈D^{0.04}⌉`, a set `A' ⊆ Q_{D²}(o')`, a
direction `e`, a bypass length `B` and a reference configuration `ω₀`. The candidates are the
bonds `(x, e)` with `x ∈ A' ∩ d₀ ℤ^d`, and the unrevealed bonds are the candidates whose endpoints
are joined by an open path of length at most `B` avoiding the candidates, with lower endpoint in
the infinite cluster.

* Every unrevealed bond is a candidate `(x, e)` with `x ∈ A' ∩ d₀ ℤ^d`.
* Distinct unrevealed bonds have distinct lower endpoints in `d₀ ℤ^d`. These differ by a nonzero
  multiple of `d₀` in some coordinate, so their Euclidean distance is at least `d₀`.
* The lower endpoints of the unrevealed bonds lie in `Q_{D²}(o')`, so their mutual Euclidean
  distances are at most `√d · 2 D²`.
* The endpoints of an unrevealed bond `j` are joined by an open path of `ω₀` of length at most `B`
  avoiding the candidates, in particular avoiding `j`: a bypass of `j`.
* Conversely, let `x ∈ A' ∩ d₀ ℤ^d` lie in the infinite cluster, and let `(x, e)` have a bypass of
  length at most `B` in `ω₀`, with `B + 1 < d₀`. Every site of the bypass lies within sup-distance
  `B < d₀` of `x`, and `x` is the only mesh site there. So the only candidate the bypass could use
  is `(x, e)`, which it avoids, and `(x, e)` is unrevealed.

## Main statements

* `RevealData.dir_eq_and_mem_meshSites_of_mem_unrevealed`: unrevealed bonds are candidates.
* `RevealData.meshSpacing_le_dist`, `RevealData.dist_le_of_mem_unrevealed`: separation and
  diameter of the unrevealed bonds.
* `RevealData.exists_bypass_of_mem_unrevealed`, `RevealData.mem_unrevealed_of_hasBypass`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Mesh sites and open walks -/

/-- Two distinct sites of `m ℤ^d` differ by at least `m` in some coordinate. -/
private lemma exists_le_abs_sub_of_dvd {m : ℕ} {x y : Site d} (hx : ∀ i, (m : ℤ) ∣ x i)
    (hy : ∀ i, (m : ℤ) ∣ y i) (hne : x ≠ y) : ∃ i, (m : ℤ) ≤ |x i - y i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact ⟨i, Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 hi))
    ((dvd_abs _ _).2 (dvd_sub (hx i) (hy i)))⟩

/-- An open bond changes every coordinate by at most `1`. -/
private lemma abs_sub_apply_le_one_of_openAdj {ω : Config d} {x y : Site d} (h : OpenAdj ω x y)
    (j : Fin d) : |y j - x j| ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := h.exists_eq_add_or_eq_sub
  · simp only [Pi.add_apply, add_sub_cancel_left, unitVec, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [Pi.sub_apply, sub_sub_cancel_left, abs_neg, unitVec, Pi.single_apply]
    split_ifs <;> norm_num

/-- An open walk of length `n` started at `x` stays in the cube of center `x` and size `n`. -/
private lemma mem_latticeCube_of_mem_support_walk {ω : Config d} {x z w : Site d}
    (p : (openGraph ω).Walk x z) (hw : w ∈ p.support) : w ∈ latticeCube x p.length := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ center_mem_latticeCube _ _
  | cons h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact center_mem_latticeCube _ _
    · intro j
      have h₁ := ih hw j
      have h₂ := abs_sub_apply_le_one_of_openAdj h j
      rw [SimpleGraph.Walk.length_cons]
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      omega

namespace RevealData

variable (rd : RevealData d)

/-! ### The candidates -/

private lemma mem_candidates_iff {x : Site d} {i : Fin d} :
    (x, i) ∈ rd.candidates ↔ i = rd.dir ∧ x ∈ rd.A' ∧ ∀ k, (meshSpacing rd.D : ℤ) ∣ x k := by
  classical
  simp only [candidates, meshSites, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, hy⟩
    exact ⟨x, hy, rfl, rfl⟩

/-- Unrevealed bonds are candidates. -/
theorem dir_eq_and_mem_meshSites_of_mem_unrevealed {q : Bond d} (hq : q ∈ rd.unrevealed) :
    q.2 = rd.dir ∧ q.1 ∈ rd.A' ∧ ∀ i, (meshSpacing rd.D : ℤ) ∣ q.1 i :=
  (rd.mem_candidates_iff (x := q.1) (i := q.2)).1 (retainedBondsInCluster_subset hq)

/-! ### Separation and diameter -/

/-- Distinct unrevealed bonds have lower endpoints at Euclidean distance at least the mesh
spacing `d₀`. -/
theorem meshSpacing_le_dist {q q' : Bond d} (hq : q ∈ rd.unrevealed) (hq' : q' ∈ rd.unrevealed)
    (hne : q ≠ q') : (meshSpacing rd.D : ℝ) ≤ dist (toEuclidean q.1) (toEuclidean q'.1) := by
  obtain ⟨h₁, -, h₂⟩ := rd.dir_eq_and_mem_meshSites_of_mem_unrevealed hq
  obtain ⟨h₁', -, h₂'⟩ := rd.dir_eq_and_mem_meshSites_of_mem_unrevealed hq'
  have hne' : q.1 ≠ q'.1 := fun h => hne (Prod.ext h (h₁.trans h₁'.symm))
  obtain ⟨i, hi⟩ := exists_le_abs_sub_of_dvd h₂ h₂' hne'
  have hi' : (meshSpacing rd.D : ℝ) ≤ |(q.1 i : ℝ) - q'.1 i| := by exact_mod_cast hi
  exact hi'.trans (abs_sub_apply_le_dist _ _ i)

/-- The lower endpoints of two unrevealed bonds are at Euclidean distance at most `2 √d D²`. -/
theorem dist_le_of_mem_unrevealed {q q' : Bond d} (hq : q ∈ rd.unrevealed)
    (hq' : q' ∈ rd.unrevealed) :
    dist (toEuclidean q.1) (toEuclidean q'.1) ≤ 2 * √(d : ℝ) * (rd.D : ℝ) ^ 2 := by
  have h₁ := rd.subset_cube _ (rd.dir_eq_and_mem_meshSites_of_mem_unrevealed hq).2.1
  have h₂ := rd.subset_cube _ (rd.dir_eq_and_mem_meshSites_of_mem_unrevealed hq').2.1
  have h : q.1 ∈ latticeCube q'.1 (2 * rd.D ^ 2) := fun i => by
    have h₃ := abs_sub_le (q.1 i) (rd.o' i) (q'.1 i)
    have h₄ := h₁ i
    have h₅ := h₂ i
    rw [abs_sub_comm (rd.o' i)] at h₃
    push_cast at h₄ h₅ ⊢
    linarith
  refine (dist_toEuclidean_le_of_mem_latticeCube h).trans_eq ?_
  push_cast
  ring

/-! ### Bypasses -/

/-- The endpoints of an unrevealed bond are joined by an open walk of length at most `B` not using
the bond. -/
theorem exists_bypass_of_mem_unrevealed {j : Bond d} (hj : j ∈ rd.unrevealed) :
    ∃ p : (openGraph rd.ω₀).Walk j.1 (j.1 + unitVec j.2),
      s(j.1, j.1 + unitVec j.2) ∉ p.edges ∧ (p.length : ℝ) ≤ rd.B := by
  obtain ⟨hjC, w, hw⟩ := mem_retainedBonds.1 (retainedBondsInCluster_subset_retainedBonds hj)
  have h' : ∀ b, overwrite rd.ω₀ rd.candidates (fun _ => false) b = true → rd.ω₀ b = true :=
    fun b hb => apply_eq_true_of_overwrite_false hb fun _ _ => rfl
  refine ⟨w.mapLe (openGraph_mono h'), ?_, ?_⟩
  · rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
    intro hmem
    have hupd : ∀ b, overwrite rd.ω₀ rd.candidates (fun _ => false) b = true →
        Function.update rd.ω₀ j false b = true := by
      intro b hb
      by_cases hbj : b = j
      · subst hbj
        simp [hjC] at hb
      · rw [Function.update_of_ne hbj]
        exact h' b hb
    have hadj : OpenAdj (Function.update rd.ω₀ j false) j.1 (j.1 + unitVec j.2) :=
      openGraph_mono hupd (w.adj_of_mem_edges hmem)
    exact (openAdj_update_false_iff.1 hadj).2 rfl
  · rw [SimpleGraph.Walk.length_mapLe]
    exact_mod_cast hw

/-- A mesh bond of `A'` in the infinite cluster with a bypass of length at most `B` is
unrevealed, when the mesh spacing exceeds `B + 1`. -/
theorem mem_unrevealed_of_hasBypass {x : Site d} (hxA : x ∈ rd.A')
    (hmesh : ∀ i, (meshSpacing rd.D : ℤ) ∣ x i) (hV : x ∈ infiniteCluster rd.ω₀)
    (hbyp : HasBypass rd.ω₀ (x, rd.dir) rd.B) (hB : rd.B + 1 < meshSpacing rd.D) :
    (x, rd.dir) ∈ rd.unrevealed := by
  have hC : (x, rd.dir) ∈ rd.candidates := rd.mem_candidates_iff.2 ⟨rfl, hxA, hmesh⟩
  obtain ⟨q, hq, hlen⟩ := hbyp
  -- near `x`, the bonds other than `(x, dir)` are not candidates
  have key : ∀ u ∈ latticeCube x rd.B, ∀ i,
      Function.update rd.ω₀ (x, rd.dir) false (u, i) = true →
        overwrite rd.ω₀ rd.candidates (fun _ => false) (u, i) = true := by
    intro u hu i hui
    have hne : (u, i) ≠ (x, rd.dir) := by
      intro h
      rw [h, Function.update_self] at hui
      exact Bool.false_ne_true hui
    rw [Function.update_of_ne hne] at hui
    have hnot : (u, i) ∉ rd.candidates := by
      intro h
      obtain ⟨hi, -, hu'⟩ := rd.mem_candidates_iff.1 h
      have hux : u ≠ x := fun h' => hne (by rw [h', hi])
      obtain ⟨k, hk⟩ := exists_le_abs_sub_of_dvd hu' hmesh hux
      have := hk.trans (hu k)
      omega
    rwa [overwrite_apply_of_notMem _ hnot]
  have hsupp : ∀ w ∈ q.support, w ∈ latticeCube x rd.B := fun w hw =>
    latticeCube_mono hlen (mem_latticeCube_of_mem_support_walk q hw)
  have hedges : ∀ e ∈ q.edges,
      e ∈ (openGraph (overwrite rd.ω₀ rd.candidates fun _ => false)).edgeSet := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : OpenAdj (Function.update rd.ω₀ (x, rd.dir) false) a b :=
        openAdj_update_false_iff.2 ⟨q.adj_of_mem_edges he, fun h => hq (h ▸ he)⟩
      have ha := hsupp _ (q.fst_mem_support_of_mem_edges he)
      have hb := hsupp _ (q.snd_mem_support_of_mem_edges he)
      obtain ⟨i, ⟨hba, hi⟩ | ⟨hab, hi⟩⟩ := hab
      · exact ⟨i, Or.inl ⟨hba, key a ha i hi⟩⟩
      · exact ⟨i, Or.inr ⟨hab, key b hb i hi⟩⟩
  refine mem_retainedBondsInCluster.2
    ⟨mem_retainedBonds.2 ⟨hC, q.transfer _ hedges, ?_⟩, Or.inl hV⟩
  rw [SimpleGraph.Walk.length_transfer]
  exact hlen

end RevealData

end SandpileBall
