import SandpilePercolationBall.Percolation.Local
import SandpilePercolationBall.Percolation.Laplacian

/-!
# Bypasses of bonds

A *bypass* of length at most `B` of the bond `e = (x, i)` in the configuration `ω` is an open
path from `x` to `x + eᵢ` of length at most `B` that does not use the bond `e`.

* Having a bypass of length at most `B` is a local event: an open path of length at most `B`
  started at `x` stays in the cube of center `x` and size `B`, so the event only depends on the
  bonds with lower endpoint in that cube. The event is compatible with the shifts of
  configurations.
* Closing a bond with a bypass does not change which sites are joined by open paths, since every
  use of the closed bond can be replaced by the bypass. In particular the infinite cluster does
  not change. Conversely, if the endpoints of `e` stay joined after closing `e`, the open path
  joining them is a bypass.
* **Nonzero drops have a bypass.** Let `e` be an open bond of the infinite cluster `V`, and
  assume that after closing `e` any two sites of the infinite cluster are still joined by an
  open path. If `Φ` is harmonic on `V` and takes different values at the endpoints of `e`, then
  `e` has a bypass. Indeed, if the endpoints of `e` are not joined after closing `e`, the
  cluster of one of them after closing `e` is a finite set `F ⊆ V` which `e` is the only open
  bond to leave, and summing the Laplacian of `Φ` over `F` gives `0 = ±(Φ x - Φ (x + eᵢ))` by
  the flux identity.

## Main statements

* `HasBypass ω e B`, `measurableSet_hasBypass`, `hasBypass_shiftConfig`.
* `reachable_update_false_iff`, `infiniteCluster_update_false`, `exists_hasBypass_of_reachable`.
* `exists_hasBypass_of_ne`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Closing one bond -/

private lemma unitVec_add_unitVec_ne_zero (i k : Fin d) : unitVec i + unitVec k ≠ 0 := by
  intro h
  have := congrFun h i
  simp only [unitVec, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply, Pi.single_apply] at this
  split_ifs at this <;> omega

/-- The edge joining the endpoints of a bond determines the bond. -/
private lemma bond_eq_of_edge_eq {x y : Site d} {i k : Fin d}
    (h : s(x, x + unitVec i) = s(y, y + unitVec k)) : (x, i) = (y, k) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
  · refine Prod.ext rfl ?_
    by_contra hik
    have := congrFun (add_left_cancel h') i
    simp [unitVec, hik] at this
  · refine absurd ?_ (unitVec_add_unitVec_ne_zero k i)
    simpa [add_assoc] using h'

private lemma update_false_eq_true_iff {ω : Config d} {e : Bond d} {u : Site d} {k : Fin d} :
    Function.update ω e false (u, k) = true ↔
      ω (u, k) = true ∧ s(u, u + unitVec k) ≠ s(e.1, e.1 + unitVec e.2) := by
  by_cases h : (u, k) = e
  · subst h
    simp
  · rw [Function.update_of_ne h]
    exact ⟨fun hb => ⟨hb, fun hs => h (bond_eq_of_edge_eq hs)⟩, fun hb => hb.1⟩

/-- After closing the bond `e`, two sites are joined by an open bond exactly when they are joined
by an open bond other than `e`. -/
theorem openAdj_update_false_iff {ω : Config d} {e : Bond d} {u v : Site d} :
    OpenAdj (Function.update ω e false) u v ↔
      OpenAdj ω u v ∧ s(u, v) ≠ s(e.1, e.1 + unitVec e.2) := by
  simp only [OpenAdj, update_false_eq_true_iff]
  constructor
  · rintro ⟨k, ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩⟩
    · exact ⟨⟨k, Or.inl ⟨rfl, h₁⟩⟩, h₂⟩
    · exact ⟨⟨k, Or.inr ⟨rfl, h₁⟩⟩, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨⟨k, ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩⟩, h₂⟩
    · exact ⟨k, Or.inl ⟨rfl, h₁, h₂⟩⟩
    · exact ⟨k, Or.inr ⟨rfl, h₁, by rwa [Sym2.eq_swap] at h₂⟩⟩

private lemma openGraph_update_false_le (ω : Config d) (e : Bond d) :
    openGraph (Function.update ω e false) ≤ openGraph ω :=
  fun _ _ h => (openAdj_update_false_iff.1 h).1

/-! ### Bypasses -/

/-- A bypass of length at most `B` of the bond `e = (x, i)`: an open walk from `x` to `x + eᵢ`
of length at most `B` that does not use the bond `e`. -/
def HasBypass (ω : Config d) (e : Bond d) (B : ℕ) : Prop :=
  ∃ q : (openGraph ω).Walk e.1 (e.1 + unitVec e.2),
    s(e.1, e.1 + unitVec e.2) ∉ q.edges ∧ q.length ≤ B

/-- A bypass of length at most `B` has length at most `B'` for every `B' ≥ B`. -/
theorem HasBypass.mono {ω : Config d} {e : Bond d} {B B' : ℕ} (h : HasBypass ω e B)
    (hB : B ≤ B') : HasBypass ω e B' := by
  obtain ⟨q, hq, hlen⟩ := h
  exact ⟨q, hq, hlen.trans hB⟩

private lemma bypass_abs_sub_le_one {ω : Config d} {x y : Site d} (h : OpenAdj ω x y)
    (j : Fin d) : |y j - x j| ≤ 1 := by
  obtain ⟨k, rfl | rfl⟩ := h.exists_eq_add_or_eq_sub
  · simp only [Pi.add_apply, add_sub_cancel_left, unitVec, Pi.single_apply]
    split_ifs <;> norm_num
  · simp only [Pi.sub_apply, sub_sub_cancel_left, abs_neg, unitVec, Pi.single_apply]
    split_ifs <;> norm_num

/-- An open walk of length `n` started at `x` stays in the cube of center `x` and size `n`. -/
private lemma mem_latticeCube_of_mem_support {ω : Config d} {x z w : Site d}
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
      have h₂ := bypass_abs_sub_le_one h j
      rw [SimpleGraph.Walk.length_cons]
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      omega

/-- Having a bypass of length at most `B` is a local event: it only depends on the bonds whose
lower endpoint lies within sup-distance `B` of the lower endpoint of `e`. -/
theorem measurableSet_hasBypass (e : Bond d) (B : ℕ) :
    MeasurableSet {ω : Config d | HasBypass ω e B} := by
  have key : ∀ ω₁ ω₂ : Config d,
      (∀ b ∈ latticeCube e.1 B ×ˢ (Set.univ : Set (Fin d)), ω₁ b = ω₂ b) →
      HasBypass ω₁ e B → HasBypass ω₂ e B := by
    rintro ω₁ ω₂ h ⟨q, hq, hlen⟩
    have hQ : ∀ z ∈ q.support, z ∈ latticeCube e.1 B := fun z hz =>
      latticeCube_mono hlen (mem_latticeCube_of_mem_support q hz)
    have hcongr := openGraphIn_congr (Q := latticeCube e.1 B) fun z hz k =>
      h (z, k) ⟨hz, Set.mem_univ k⟩
    refine ⟨q.transfer (openGraph ω₂) fun s hs => ?_, by rwa [SimpleGraph.Walk.edges_transfer],
      by rwa [SimpleGraph.Walk.length_transfer]⟩
    induction s using Sym2.ind with
    | h a b =>
      have hab : (openGraphIn ω₂ (latticeCube e.1 B)).Adj a b := by
        rw [← hcongr]
        exact ⟨q.edges_subset_edgeSet hs, hQ a (q.fst_mem_support_of_mem_edges hs),
          hQ b (q.snd_mem_support_of_mem_edges hs)⟩
      exact hab.1
  exact measurableSet_of_local ((finite_latticeCube e.1 B).prod Set.finite_univ)
    fun ω₁ ω₂ h => ⟨key ω₁ ω₂ h, key ω₂ ω₁ fun b hb => (h b hb).symm⟩

private lemma HasBypass.of_shiftConfig {v : Site d} {ω : Config d} {e : Bond d} {B : ℕ}
    (h : HasBypass (shiftConfig v ω) e B) : HasBypass ω (e.1 + v, e.2) B := by
  obtain ⟨x, i⟩ := e
  obtain ⟨q, hq, hlen⟩ := h
  let φ := openGraphShiftIso v ω
  have h₁ : φ.toHom x = x + v := rfl
  have h₂ : φ.toHom (x + unitVec i) = x + v + unitVec i := add_right_comm _ _ _
  refine ⟨(q.map φ.toHom).copy h₁ h₂, ?_, ?_⟩
  · rw [SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map, List.mem_map]
    rintro ⟨s, hs, hsE⟩
    have hE : Sym2.map φ.toHom s(x, x + unitVec i) = s(x + v, x + v + unitVec i) := by
      rw [Sym2.map_mk, h₁, h₂]
    have hinj : Function.Injective φ.toHom := fun a b hab => add_right_cancel hab
    rw [← hE] at hsE
    exact hq (Sym2.map.injective hinj hsE ▸ hs)
  · rwa [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_map]

/-- Bypasses are compatible with the shifts of configurations. -/
theorem hasBypass_shiftConfig {v : Site d} {ω : Config d} {e : Bond d} {B : ℕ} :
    HasBypass (shiftConfig v ω) e B ↔ HasBypass ω (e.1 + v, e.2) B := by
  refine ⟨HasBypass.of_shiftConfig, fun h => ?_⟩
  have hω : shiftConfig (-v) (shiftConfig v ω) = ω := by
    funext b
    simp [shiftConfig]
  rw [← hω] at h
  simpa using h.of_shiftConfig

/-! ### Closing a bond with a bypass -/

/-- Closing a bond with a bypass does not change reachability. -/
theorem reachable_update_false_iff {ω : Config d} {e : Bond d} {B : ℕ} (hB : HasBypass ω e B)
    {x y : Site d} :
    (openGraph (Function.update ω e false)).Reachable x y ↔ (openGraph ω).Reachable x y := by
  obtain ⟨q, hq, -⟩ := hB
  refine ⟨fun h => h.mono (openGraph_update_false_le ω e), ?_⟩
  rintro ⟨p⟩
  have hq' : (openGraph (Function.update ω e false)).Reachable e.1 (e.1 + unitVec e.2) := by
    refine ⟨q.transfer _ fun s hs => ?_⟩
    induction s using Sym2.ind with
    | h a b =>
      exact openAdj_update_false_iff.2 ⟨q.edges_subset_edgeSet hs, fun h => hq (h ▸ hs)⟩
  have hadj : ∀ a b, OpenAdj ω a b →
      (openGraph (Function.update ω e false)).Reachable a b := by
    intro a b hab
    by_cases hs : s(a, b) = s(e.1, e.1 + unitVec e.2)
    · rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hq'
      · exact hq'.symm
    · exact SimpleGraph.Adj.reachable (openAdj_update_false_iff.2 ⟨hab, hs⟩)
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | cons h _ ih => exact (hadj _ _ h).trans ih

/-- Closing a bond with a bypass does not change the infinite cluster. -/
theorem infiniteCluster_update_false {ω : Config d} {e : Bond d} {B : ℕ}
    (hB : HasBypass ω e B) :
    infiniteCluster (Function.update ω e false) = infiniteCluster ω := by
  have h : ∀ z, cluster (Function.update ω e false) z = cluster ω z := fun z =>
    Set.ext fun _ => reachable_update_false_iff hB
  ext z
  change (cluster _ z).Infinite ↔ (cluster ω z).Infinite
  rw [h]

/-- If the endpoints of `e` are joined after closing `e`, then `e` has a bypass. -/
theorem exists_hasBypass_of_reachable {ω : Config d} {e : Bond d}
    (h : (openGraph (Function.update ω e false)).Reachable e.1 (e.1 + unitVec e.2)) :
    ∃ B : ℕ, HasBypass ω e B := by
  obtain ⟨p⟩ := h
  refine ⟨p.length, p.mapLe (openGraph_update_false_le ω e), ?_,
    (SimpleGraph.Walk.length_mapLe _ _).le⟩
  rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
  exact fun hp => (openAdj_update_false_iff.1 (p.edges_subset_edgeSet hp)).2 rfl

/-! ### Nonzero drops have a bypass -/

/-- After closing `e`, an open bond other than `e` has either both endpoints or no endpoint in
the cluster of `u`. -/
private lemma mem_cluster_update_iff {ω : Config d} {e b : Bond d} {u : Site d}
    (hb : ω b = true) (hne : b ≠ e) :
    b.1 ∈ cluster (Function.update ω e false) u ↔
      b.1 + unitVec b.2 ∈ cluster (Function.update ω e false) u := by
  have hadj : OpenAdj (Function.update ω e false) b.1 (b.1 + unitVec b.2) :=
    ⟨b.2, Or.inl ⟨rfl, (Function.update_of_ne hne false ω).trans hb⟩⟩
  exact ⟨fun h => SimpleGraph.Reachable.trans h (SimpleGraph.Adj.reachable hadj),
    fun h => SimpleGraph.Reachable.trans h (SimpleGraph.Adj.reachable hadj.symm)⟩

/-- The double sum of `f` over `s × Fin d` reduces to a single term `f a j` when this is the
only possibly nonzero term. -/
private lemma sum_sum_eq_single {G : Type*} [AddCommGroup G] {s : Finset (Site d)}
    {f : Site d → Fin d → G} (a : Site d) (j : Fin d)
    (h : ∀ w ∈ s, ∀ k, f w k ≠ 0 → w = a ∧ k = j) (ha : a ∉ s → f a j = 0) :
    ∑ w ∈ s, ∑ k, f w k = f a j := by
  rw [← Finset.sum_product']
  refine Finset.sum_eq_single (a, j) (fun b hb hne => ?_) fun hn => ha fun has =>
    hn (Finset.mem_product.2 ⟨has, Finset.mem_univ _⟩)
  by_contra hf
  exact hne (Prod.ext_iff.2 (h b.1 (Finset.mem_product.1 hb).1 b.2 hf))

/-- **Flux through a finite set crossed by a single bond.** If the open bond `(x, i)` is the only
open bond joining the finite set `C` to its complement, and `Φ` is harmonic on `C`, then
`Φ x = Φ (x + eᵢ)`. -/
private theorem eq_of_flux {G : Type*} [AddCommGroup G] {ω : Config d} {x : Site d} {i : Fin d}
    (he : ω (x, i) = true) {C : Finset (Site d)} (hxy : x ∈ C ↔ x + unitVec i ∉ C)
    (hC : ∀ b : Bond d, ω b = true → b ≠ (x, i) → (b.1 ∈ C ↔ b.1 + unitVec b.2 ∈ C))
    {Φ : Site d → G} (hΦ : ∀ z ∈ C, laplacian ω Φ z = 0) : Φ x = Φ (x + unitVec i) := by
  have hsum := sum_laplacian_eq_sum_boundary ω C Φ
  rw [Finset.sum_eq_zero hΦ] at hsum
  simp only [Finset.sum_add_distrib] at hsum
  rw [sum_sum_eq_single x i ?_ ?_, sum_sum_eq_single (x + unitVec i) i ?_ ?_] at hsum
  · simp only [add_sub_cancel_right, he, true_and] at hsum
    by_cases hx : x ∈ C
    · have hy := hxy.1 hx
      simp only [hx, hy, not_true_eq_false, not_false_eq_true, ↓reduceIte, add_zero] at hsum
      exact sub_eq_zero.1 hsum.symm
    · have hy : x + unitVec i ∈ C := by
        by_contra hy
        exact hx (hxy.2 hy)
      simp only [hx, hy, not_true_eq_false, not_false_eq_true, ↓reduceIte, zero_add] at hsum
      exact (sub_eq_zero.1 hsum.symm).symm
  · intro w hw k hk
    by_contra hne
    refine hk (ite_eq_right_iff.2 fun ⟨hb, hn⟩ => ?_)
    by_cases hb' : (w - unitVec k, k) = (x, i)
    · obtain ⟨h₁, rfl⟩ := Prod.mk_inj.1 hb'
      exact absurd ⟨by rw [← h₁, sub_add_cancel], rfl⟩ hne
    · exact absurd ((hC _ hb hb').2 (by simpa only [sub_add_cancel] using hw)) hn
  · intro hy
    refine ite_eq_right_iff.2 fun ⟨_, hn⟩ => absurd (hxy.2 hy) ?_
    simpa only [add_sub_cancel_right] using hn
  · intro w hw k hk
    by_contra hne
    refine hk (ite_eq_right_iff.2 fun ⟨hb, hn⟩ => ?_)
    exact absurd ((hC (w, k) hb fun h => hne (Prod.mk_inj.1 h)).1 hw) hn
  · intro hx
    exact ite_eq_right_iff.2 fun ⟨_, hn⟩ => absurd (hxy.2 hn) hx

/-- **Nonzero drops have a bypass.** Let `e = (x, i)` be an open bond with `x` in the infinite
cluster `V`, and suppose that after closing `e` any two sites of the infinite cluster are joined
by an open path. If `Φ` is harmonic on `V` and `Φ x ≠ Φ (x + eᵢ)`, then `e` has a bypass. -/
theorem exists_hasBypass_of_ne {G : Type*} [AddCommGroup G] {ω : Config d} {e : Bond d}
    (he : ω e = true) (hx : e.1 ∈ infiniteCluster ω)
    (hreach : ∀ x ∈ infiniteCluster (Function.update ω e false),
      ∀ y ∈ infiniteCluster (Function.update ω e false),
        (openGraph (Function.update ω e false)).Reachable x y)
    {Φ : Site d → G} (hΦ : ∀ x ∈ infiniteCluster ω, laplacian ω Φ x = 0)
    (hne : Φ e.1 ≠ Φ (e.1 + unitVec e.2)) : ∃ B : ℕ, HasBypass ω e B := by
  by_cases hr : (openGraph (Function.update ω e false)).Reachable e.1 (e.1 + unitVec e.2)
  · exact exists_hasBypass_of_reachable hr
  refine absurd ?_ hne
  -- One of the two clusters of the endpoints of `e` after closing `e` is finite.
  obtain ⟨u, hu, hfin⟩ : ∃ u, (u = e.1 ∨ u = e.1 + unitVec e.2) ∧
      (cluster (Function.update ω e false) u).Finite := by
    by_contra h
    push Not at h
    exact hr (hreach _ (h _ (Or.inl rfl)) _ (h _ (Or.inr rfl)))
  have hxu : (openGraph ω).Reachable e.1 u := by
    rcases hu with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (openAdj_add_unitVec he)
  refine eq_of_flux (C := hfin.toFinset) he ?_ (fun b hb hne => ?_) fun z hz => hΦ z ?_
  · simp only [Set.Finite.mem_toFinset]
    refine ⟨fun h₁ h₂ => hr ((SimpleGraph.Reachable.symm h₁).trans h₂), fun h => ?_⟩
    rcases hu with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact absurd (SimpleGraph.Reachable.refl _) h
  · simp only [Set.Finite.mem_toFinset]
    exact mem_cluster_update_iff hb hne
  · rw [Set.Finite.mem_toFinset] at hz
    have hz : (openGraph ω).Reachable e.1 z :=
      hxu.trans (SimpleGraph.Reachable.mono (openGraph_update_false_le ω e) hz)
    exact Set.Infinite.mono (fun w hw => SimpleGraph.Reachable.trans hz.symm hw) hx

end SandpileBall
