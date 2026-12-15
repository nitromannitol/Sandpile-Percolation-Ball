import SandpilePercolationBall.Percolation.Uniqueness

/-!
# Connectivity of the infinite cluster from pre-good cubes

Deterministic consequences of the pre-good property of cubes (Dario and Gu, Definition 2.1) for
the infinite cluster `C∞`. The cube `Q_N(z)` of center `z` and size `N` is pre-good when some
cluster of open bonds of the cube, the crossing cluster, meets all faces, and every other cluster
has Euclidean diameter less than `N / 10`. The results are the steps behind forms of
Lemma 2.1(a) and (b), once a minimal scale makes the cubes pre-good (see `ConnectivityThreshold`).

* Linking. If `Q ⊆ Q'` are pre-good cubes of sizes `N` and `N' ≤ 10 N`, the crossing cluster of `Q`
  has diameter at least `2N ≥ N' / 5`, so it lies in the crossing cluster of `Q'`.
* Crossings link to infinity. If the cubes `Q_{M k}(z)` are pre-good for an unbounded sequence of
  sizes with `M k ≤ M (k + 1) ≤ 10 M k`, the crossing clusters of all of them are joined and lie
  in `C∞`.
* Path criterion. In a pre-good cube, a cluster of diameter at least `N / 10` is the crossing
  cluster. Hence a vertex `x` with `10 |x - z|_∞ ≤ 9N` that is joined by an open path to a vertex
  outside `Q_N(z)` belongs to `C∞`. If `z ∉ C∞`, its open cluster lies in `Q_N(z)` and has
  Euclidean radius less than `N / 10` about `z`.
* Connectivity. Two vertices of `C∞` with `10 |x - z|_∞ ≤ 9N` are joined by an open path in
  `Q_N(z)` once this cube is pre-good. Two vertices of `C∞ ∩ Q_N(z)` are joined in `Q_{2N}(z)`.
-/

open Filter

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The crossing cluster -/

/-- The vertex `c` lies in the crossing cluster of the cube of center `z` and size `N`: its cluster
of open bonds of the cube meets all `2d` faces, and every other such cluster has Euclidean
diameter less than `N / 10`. -/
def IsCrossingWitness (ω : Config d) (z : Site d) (N : ℕ) (c : Site d) : Prop :=
  c ∈ latticeCube z N ∧
    (∀ (i : Fin d) (s : ℤ), (s = 1 ∨ s = -1) →
      ∃ y ∈ latticeCube z N, (openGraphIn ω (latticeCube z N)).Reachable c y ∧
        y i = z i + s * N) ∧
    ∀ x ∈ latticeCube z N, ¬ (openGraphIn ω (latticeCube z N)).Reachable c x →
      ∀ y, (openGraphIn ω (latticeCube z N)).Reachable x y →
        dist (toEuclidean x) (toEuclidean y) < (N : ℝ) / 10

/-- A cube is pre-good exactly when it has a crossing cluster. -/
lemma isPreGoodCube_iff_exists_isCrossingWitness {z : Site d} {N : ℕ} :
    IsPreGoodCube ω z N ↔ ∃ c, IsCrossingWitness ω z N c :=
  Iff.rfl

/-- A vertex joined by an open path to a vertex of the infinite cluster is in the infinite
cluster. -/
lemma mem_infiniteCluster_of_reachable {x y : Site d} (h : (openGraph ω).Reachable x y)
    (hy : y ∈ infiniteCluster ω) : x ∈ infiniteCluster ω :=
  Set.Infinite.mono (fun _ hw => h.trans hw) hy

/-- In a pre-good cube, a cluster of open bonds of Euclidean diameter at least `N / 10` is the
crossing cluster. -/
lemma IsCrossingWitness.reachable_of_le_dist {z c x w : Site d} {N : ℕ}
    (hc : IsCrossingWitness ω z N c) (hx : x ∈ latticeCube z N)
    (hxw : (openGraphIn ω (latticeCube z N)).Reachable x w)
    (hdist : (N : ℝ) / 10 ≤ dist (toEuclidean x) (toEuclidean w)) :
    (openGraphIn ω (latticeCube z N)).Reachable c x := by
  by_contra h
  exact lt_irrefl _ (hdist.trans_lt (hc.2.2 x hx h w hxw))

/-- **Linking.** Let `Q ⊆ Q'` be cubes of sizes `N` and `N' ≤ 10 N` with crossing clusters
containing `c` and `c'`. Then `c` and `c'` are joined by an open path in `Q'`. The cluster of `c`
in `Q` meets two opposite faces of `Q`, so its diameter is at least `2N ≥ N' / 5`. -/
lemma IsCrossingWitness.reachable_of_subset (hd : 1 ≤ d) {z z' c c' : Site d} {N N' : ℕ}
    (hc : IsCrossingWitness ω z N c) (hc' : IsCrossingWitness ω z' N' c')
    (hsub : latticeCube z N ⊆ latticeCube z' N') (hN : N' ≤ 10 * N) :
    (openGraphIn ω (latticeCube z' N')).Reachable c' c := by
  obtain ⟨hcQ, hcross, -⟩ := hc
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨y₁, -, hcy₁, hy₁⟩ := hcross i₀ 1 (Or.inl rfl)
  obtain ⟨y₂, -, hcy₂, hy₂⟩ := hcross i₀ (-1) (Or.inr rfl)
  have hle := openGraphIn_mono ω hsub
  by_contra hne
  have d₁ := hc'.2.2 c (hsub hcQ) hne y₁ (hcy₁.mono hle)
  have d₂ := hc'.2.2 c (hsub hcQ) hne y₂ (hcy₂.mono hle)
  have d₃ := abs_sub_apply_le_dist y₁ y₂ i₀
  have d₄ := dist_triangle_left (toEuclidean y₁) (toEuclidean y₂) (toEuclidean c)
  have d₅ := le_abs_self ((y₁ i₀ : ℝ) - y₂ i₀)
  have e : (y₁ i₀ : ℝ) - y₂ i₀ = 2 * N := by
    rw [hy₁, hy₂]
    push_cast
    ring
  have hN' : (N' : ℝ) ≤ 10 * N := by exact_mod_cast hN
  linarith

/-- **The crossing clusters link to infinity.** Let `M` be an unbounded sequence of sizes with
`M k ≤ M (k + 1) ≤ 10 M k` such that the cubes of center `z` and sizes `M k` are pre-good. Then
the crossing cluster of the cube of size `M 0` lies in the infinite cluster. -/
theorem IsCrossingWitness.mem_infiniteCluster_of_seq (hd : 1 ≤ d) {z c : Site d} {M : ℕ → ℕ}
    (hM : ∀ k, IsPreGoodCube ω z (M k)) (hmono : ∀ k, M k ≤ M (k + 1))
    (hratio : ∀ k, M (k + 1) ≤ 10 * M k) (hunb : ∀ B : ℕ, ∃ k, B ≤ M k)
    (hc : IsCrossingWitness ω z (M 0) c) : c ∈ infiniteCluster ω := by
  choose c' hc' using fun k => isPreGoodCube_iff_exists_isCrossingWitness.1 (hM k)
  let i₀ : Fin d := ⟨0, hd⟩
  have hstep : ∀ k, (openGraph ω).Reachable (c' k) (c' (k + 1)) := fun k =>
    ((hc' k).reachable_of_subset hd (hc' (k + 1)) (latticeCube_mono (hmono k))
      (hratio k)).symm.mono (openGraphIn_le_openGraph ω _)
  have h₀ : (openGraph ω).Reachable c (c' 0) :=
    (hc.reachable_of_subset hd (hc' 0) subset_rfl (by omega)).symm.mono
      (openGraphIn_le_openGraph ω _)
  have hreach : ∀ k, (openGraph ω).Reachable c (c' k) := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => exact ih.trans (hstep k)
  intro hfin
  obtain ⟨B, hB⟩ := (hfin.image fun y => y i₀).bddAbove
  obtain ⟨k, hk⟩ := hunb ((B - z i₀).toNat + 1)
  obtain ⟨y, -, hcy, hy⟩ := (hc' k).2.1 i₀ 1 (Or.inl rfl)
  have hmem : y ∈ cluster ω c := (hreach k).trans (hcy.mono (openGraphIn_le_openGraph ω _))
  have hyB : y i₀ ≤ B := hB ⟨y, hmem, rfl⟩
  have h₁ := Int.self_le_toNat (B - z i₀)
  have h₂ : (((B - z i₀).toNat + 1 : ℕ) : ℤ) ≤ M k := by exact_mod_cast hk
  rw [one_mul] at hy
  push_cast at h₂
  omega

/-- **The crossing clusters link to infinity.** If the cubes of center `z` and all sizes
`N' ≥ N ≥ 1` are pre-good, the crossing cluster of the cube of size `N` lies in the infinite
cluster. -/
theorem IsCrossingWitness.mem_infiniteCluster (hd : 1 ≤ d) {z c : Site d} {N : ℕ} (hN : 1 ≤ N)
    (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N') (hc : IsCrossingWitness ω z N c) :
    c ∈ infiniteCluster ω :=
  hc.mem_infiniteCluster_of_seq (M := fun k => N + k) hd (fun k => hgood _ (by omega))
    (fun k => by omega) (fun k => by omega) (fun B => ⟨B, by omega⟩)

/-- **The crossing clusters link to infinity**, for concentric cubes of doubled sizes. If the
cubes of center `z` and sizes `2^k N` are pre-good for all `k`, with `N ≥ 1`, the crossing cluster
of the cube of size `N` lies in the infinite cluster. -/
theorem IsCrossingWitness.mem_infiniteCluster_of_dyadic (hd : 1 ≤ d) {z c : Site d} {N : ℕ}
    (hN : 1 ≤ N) (hgood : ∀ k : ℕ, IsPreGoodCube ω z (2 ^ k * N))
    (hc : IsCrossingWitness ω z N c) : c ∈ infiniteCluster ω := by
  have hc₀ : IsCrossingWitness ω z (2 ^ 0 * N) c := by rwa [pow_zero, one_mul]
  refine hc₀.mem_infiniteCluster_of_seq (M := fun k => 2 ^ k * N) hd hgood (fun k => ?_)
    (fun k => ?_) (fun B => ⟨B, ?_⟩)
  · rw [pow_succ]
    exact Nat.mul_le_mul_right N (Nat.le_mul_of_pos_right _ (by norm_num))
  · have h := Nat.zero_le (2 ^ k * N)
    rw [pow_succ]
    linarith
  · exact (Nat.lt_two_pow_self).le.trans (Nat.le_mul_of_pos_right _ hN)

/-- If the cubes of center `z` and all sizes `N' ≥ N ≥ 1` are pre-good, every vertex joined by an
open path to the crossing cluster of the cube of size `N` is in the infinite cluster. -/
theorem IsCrossingWitness.mem_infiniteCluster_of_reachable (hd : 1 ≤ d) {z c x : Site d}
    {N : ℕ} (hN : 1 ≤ N) (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N')
    (hc : IsCrossingWitness ω z N c) (hcx : (openGraph ω).Reachable c x) :
    x ∈ infiniteCluster ω :=
  SandpileBall.mem_infiniteCluster_of_reachable hcx.symm (hc.mem_infiniteCluster hd hN hgood)

/-! ### The path criterion -/

/-- **Path criterion.** If the cubes of center `z` and all sizes `N' ≥ N ≥ 1` are pre-good, a
vertex `x` of the cube of size `N` joined by an open path in this cube to a vertex at Euclidean
distance at least `N / 10` from `x` is in the infinite cluster. -/
theorem mem_infiniteCluster_of_le_dist (hd : 1 ≤ d) {z x w : Site d} {N : ℕ} (hN : 1 ≤ N)
    (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N') (hx : x ∈ latticeCube z N)
    (hxw : (openGraphIn ω (latticeCube z N)).Reachable x w)
    (hdist : (N : ℝ) / 10 ≤ dist (toEuclidean x) (toEuclidean w)) :
    x ∈ infiniteCluster ω := by
  obtain ⟨c, hc⟩ := isPreGoodCube_iff_exists_isCrossingWitness.1 (hgood N le_rfl)
  exact hc.mem_infiniteCluster_of_reachable hd hN hgood
    ((hc.reachable_of_le_dist hx hxw hdist).mono (openGraphIn_le_openGraph ω _))

/-- An open path from a vertex `x` with `10 |x - z|_∞ ≤ 9N` to a vertex outside the cube of
center `z` and size `N` has an initial part in the cube reaching Euclidean distance `N / 10` from
`x`. -/
lemma exists_reachable_le_dist_of_reachable_notMem {z x u : Site d} {N : ℕ}
    (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N) (hu : u ∉ latticeCube z N)
    (hxu : (openGraph ω).Reachable x u) :
    ∃ w, (openGraphIn ω (latticeCube z N)).Reachable x w ∧
      (N : ℝ) / 10 ≤ dist (toEuclidean x) (toEuclidean w) := by
  have hxQ : x ∈ latticeCube z N := fun k => by have := hxz k; omega
  obtain ⟨w, -, hxw, w', hw'Q, hww'⟩ := exists_exit_of_reachable hxQ hu hxu
  refine ⟨w, hxw, ?_⟩
  simp only [latticeCube, Set.mem_ofPred_eq, not_forall, not_le] at hw'Q
  obtain ⟨k, hk⟩ := hw'Q
  have h₁ := abs_sub_abs_le_abs_sub (w' k - z k) (w k - z k)
  have h₂ := abs_sub_abs_le_abs_sub (w k - z k) (x k - z k)
  rw [sub_sub_sub_cancel_right] at h₁ h₂
  have h₃ := hww'.abs_sub_apply_le k
  have h₄ := hxz k
  have hN : (N : ℤ) ≤ 10 * |x k - w k| := by
    rw [abs_sub_comm]
    linarith
  have hN' : (N : ℝ) ≤ 10 * |(x k : ℝ) - w k| := by exact_mod_cast hN
  linarith [abs_sub_apply_le_dist x w k]

/-- **Path criterion.** If the cubes of center `z` and all sizes `N' ≥ N ≥ 1` are pre-good, a
vertex `x` with `10 |x - z|_∞ ≤ 9N` joined by an open path to a vertex outside the cube of size
`N` is in the infinite cluster. -/
theorem mem_infiniteCluster_of_reachable_notMem (hd : 1 ≤ d) {z x u : Site d} {N : ℕ}
    (hN : 1 ≤ N) (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N') (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N)
    (hu : u ∉ latticeCube z N) (hxu : (openGraph ω).Reachable x u) :
    x ∈ infiniteCluster ω := by
  obtain ⟨w, hxw, hdist⟩ := exists_reachable_le_dist_of_reachable_notMem hxz hu hxu
  exact mem_infiniteCluster_of_le_dist hd hN hgood (fun k => by have := hxz k; omega) hxw hdist

/-- **Radius of a finite cluster.** If the cubes of center `z` and all sizes `N' ≥ N ≥ 1` are
pre-good, the open cluster of a vertex `x ∉ C∞` with `10 |x - z|_∞ ≤ 9N` lies in the cube of
size `N`. -/
theorem cluster_subset_latticeCube (hd : 1 ≤ d) {z x : Site d} {N : ℕ} (hN : 1 ≤ N)
    (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N') (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N)
    (hx : x ∉ infiniteCluster ω) : cluster ω x ⊆ latticeCube z N := fun u hu => by
  by_contra h
  exact hx (mem_infiniteCluster_of_reachable_notMem hd hN hgood hxz h hu)

/-- If the open cluster of `x` lies in `Q`, every vertex of the cluster is joined to `x` by an
open path in `Q`. -/
lemma reachable_openGraphIn_of_cluster_subset {Q : Set (Site d)} {x u : Site d}
    (hQ : cluster ω x ⊆ Q) (hu : u ∈ cluster ω x) : (openGraphIn ω Q).Reachable x u := by
  suffices h : ∀ a, (openGraph ω).Reachable x a → ∀ p : (openGraph ω).Walk a u,
      (openGraphIn ω Q).Reachable a u by
    obtain ⟨p⟩ := hu
    exact h x (.refl x) p
  clear hu
  intro a ha p
  induction p with
  | nil => exact .refl _
  | @cons a b c hab p ih =>
    have hb : (openGraph ω).Reachable x b := ha.trans hab.reachable
    exact (SimpleGraph.Adj.reachable (G := openGraphIn ω Q) ⟨hab, hQ ha, hQ hb⟩).trans (ih hb)

/-- **Radius of a finite cluster.** If the cubes of center `z` and all sizes `N' ≥ N ≥ 1` are
pre-good, every vertex of the open cluster of `z ∉ C∞` is at Euclidean distance less than
`N / 10` from `z`. -/
theorem dist_lt_of_mem_cluster (hd : 1 ≤ d) {z u : Site d} {N : ℕ} (hN : 1 ≤ N)
    (hgood : ∀ N' ≥ N, IsPreGoodCube ω z N') (hz : z ∉ infiniteCluster ω)
    (hu : u ∈ cluster ω z) : dist (toEuclidean u) (toEuclidean z) < (N : ℝ) / 10 := by
  have hsub := cluster_subset_latticeCube hd hN hgood
    (fun k => by rw [sub_self, abs_zero, mul_zero]; positivity) hz
  by_contra h
  rw [not_lt, dist_comm] at h
  exact hz (mem_infiniteCluster_of_le_dist hd hN hgood (center_mem_latticeCube z N)
    (reachable_openGraphIn_of_cluster_subset hsub hu) h)

/-! ### Connectivity -/

/-- **Connectivity.** If the cube of center `z` and size `N` is pre-good, two vertices `x, y` of
the infinite cluster with `10 |x - z|_∞ ≤ 9N` and `10 |y - z|_∞ ≤ 9N` are joined by an open path
in the cube. -/
theorem reachable_of_mem_infiniteCluster_of_isPreGoodCube {z x y : Site d} {N : ℕ}
    (hgood : IsPreGoodCube ω z N) (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N) (hyz : ∀ k, 10 * |y k - z k| ≤ 9 * N) :
    (openGraphIn ω (latticeCube z N)).Reachable x y := by
  obtain ⟨c, -, -, hsmall⟩ := hgood
  exact (reachable_of_mem_infiniteCluster hsmall hx hxz).symm.trans
    (reachable_of_mem_infiniteCluster hsmall hy hyz)

/-- **Connectivity.** If the cube of center `z` and size `2N` is pre-good, two vertices of the
infinite cluster in the cube of size `N` are joined by an open path in the cube of size `2N`. -/
theorem reachable_two_mul_of_mem_infiniteCluster {z x y : Site d} {N : ℕ}
    (hgood : IsPreGoodCube ω z (2 * N)) (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxQ : x ∈ latticeCube z N) (hyQ : y ∈ latticeCube z N) :
    (openGraphIn ω (latticeCube z (2 * N))).Reachable x y :=
  reachable_of_mem_infiniteCluster_of_isPreGoodCube hgood hx hy
    (fun k => by have := hxQ k; push_cast; omega) (fun k => by have := hyQ k; push_cast; omega)

/-! ### Cubes and Euclidean balls -/

/-- The cube of center `z` and size `N` lies in the closed Euclidean ball of radius `√d N`. -/
lemma dist_toEuclidean_le_of_mem_latticeCube {z w : Site d} {N : ℕ}
    (hw : w ∈ latticeCube z N) :
    dist (toEuclidean w) (toEuclidean z) ≤ Real.sqrt d * N := by
  rw [EuclideanSpace.dist_eq]
  have h : ∑ i, dist (toEuclidean w i) (toEuclidean z i) ^ 2 ≤ (Real.sqrt d * N) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i, dist (toEuclidean w i) (toEuclidean z i) ^ 2 ≤ ∑ _i : Fin d, (N : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [toEuclidean_apply, toEuclidean_apply, Real.dist_eq]
          have hi : |(w i : ℝ) - z i| ≤ N := by exact_mod_cast hw i
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = d * (N : ℝ) ^ 2 := by simp
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (by positivity))

/-- A vertex at Euclidean distance more than `√d N` from `z` is outside the cube of center `z`
and size `N`. -/
lemma notMem_latticeCube_of_lt_dist {z u : Site d} {N : ℕ}
    (hu : Real.sqrt d * N < dist (toEuclidean u) (toEuclidean z)) : u ∉ latticeCube z N :=
  fun h => (dist_toEuclidean_le_of_mem_latticeCube h).not_gt hu

end SandpileBall
