import SandpilePercolationBall.Percolation.Local

/-!
# Existence and uniqueness of the infinite cluster

Assume the good-cube estimate of Dario and Gu. Almost surely the cubes `Q_N` of center `0` and
size `N` are pre-good for all large `N` (`ae_eventually_isGoodCube`).

* Uniqueness. Let `x` be a site of the infinite cluster with `10 |x|_∞ ≤ 9N`. An open path from
  `x` leaves the finite cube `Q_N`; its part before the exit is a path of open edges of `Q_N`
  from `x` to a site `w` with some coordinate `±N`, so `|x - w| ≥ N / 10`. Hence the cluster of
  `x` in `Q_N` is the crossing cluster. Two sites of the infinite cluster thus both lie in the
  crossing cluster of `Q_N` for `N` large, and are joined by an open path.
* Existence. If `Q_N` and `Q_{N+1}` are pre-good with `N ≥ 1`, the crossing cluster of `Q_N`
  meets two opposite faces, so it has diameter `≥ 2N ≥ (N + 1) / 10` and lies in the crossing
  cluster of `Q_{N+1}`. The crossing witnesses of all large cubes are therefore in one open
  cluster, which reaches every face of every large cube and is infinite.
* Positivity. By translation invariance `ℙ_p(x ∈ C∞) = θ(p)` for every `x`; if `θ(p) = 0`, the
  countable union `{C∞ ≠ ∅} = ⋃ₓ {x ∈ C∞}` would be null.

## Main statements

* `ae_reachable_of_mem_infiniteCluster`: almost surely any two sites of the infinite cluster are
  joined by an open path.
* `ae_infiniteCluster_nonempty`: almost surely the infinite cluster is nonempty.
* `percolationProbability_pos`: `0 < θ(p)`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace SandpileBall

variable {d : ℕ}

lemma abs_unitVec_apply_le (i k : Fin d) : |unitVec i k| ≤ 1 := by
  rw [unitVec, Pi.single_apply]
  split_ifs <;> simp

lemma OpenAdj.abs_sub_apply_le {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) (k : Fin d) :
    |y k - x k| ≤ 1 := by
  obtain ⟨i, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := h
  · simpa using abs_unitVec_apply_le i k
  · simpa using abs_unitVec_apply_le i k

lemma abs_sub_apply_le_dist (x y : Site d) (k : Fin d) :
    |(x k : ℝ) - y k| ≤ dist (toEuclidean x) (toEuclidean y) := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le (toEuclidean x) (toEuclidean y) k

/-- An open path from a site of `Q` to a site outside `Q` first exits `Q` through an open bond
`w ∼ w'` with `w ∈ Q`, `w' ∉ Q`, and `w` is joined to the starting point inside `Q`. -/
lemma exists_exit_of_reachable {ω : Config d} {Q : Set (Site d)} {x u : Site d} (hx : x ∈ Q)
    (hu : u ∉ Q) (h : (openGraph ω).Reachable x u) :
    ∃ w ∈ Q, (openGraphIn ω Q).Reachable x w ∧ ∃ w' ∉ Q, OpenAdj ω w w' := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact absurd hx hu
  | @cons a b c hab p ih =>
    by_cases hb : b ∈ Q
    · obtain ⟨w, hwQ, hbw, hw'⟩ := ih hb hu
      exact ⟨w, hwQ, (SimpleGraph.Adj.reachable (G := openGraphIn ω Q) ⟨hab, hx, hb⟩).trans hbw,
        hw'⟩
    · exact ⟨a, hx, .refl a, b, hb, hab⟩

/-- Let `c` be a site of the cube of center `z` and size `N` such that every cluster of open
edges of the cube not containing `c` has diameter `< N / 10`. Then every site `x` of the infinite
cluster with `10 |x - z|_∞ ≤ 9N` is in the cluster of `c`. -/
lemma reachable_of_mem_infiniteCluster {ω : Config d} {z c x : Site d} {N : ℕ}
    (hsmall : ∀ x ∈ latticeCube z N, ¬ (openGraphIn ω (latticeCube z N)).Reachable c x →
      ∀ y, (openGraphIn ω (latticeCube z N)).Reachable x y →
        dist (toEuclidean x) (toEuclidean y) < (N : ℝ) / 10)
    (hx : x ∈ infiniteCluster ω) (hxz : ∀ k, 10 * |x k - z k| ≤ 9 * N) :
    (openGraphIn ω (latticeCube z N)).Reachable c x := by
  have hxQ : x ∈ latticeCube z N := fun k => by have := hxz k; omega
  by_contra hcx
  obtain ⟨u, hu, huQ⟩ := (Set.Infinite.sdiff hx (finite_latticeCube z N)).nonempty
  obtain ⟨w, -, hxw, w', hw'Q, hww'⟩ := exists_exit_of_reachable hxQ huQ hu
  have hlt := hsmall x hxQ hcx w hxw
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

/-- For each site `x` and center `z`, eventually `10 |x - z|_∞ ≤ 9N`. -/
lemma eventually_forall_ten_mul_abs_le (x z : Site d) :
    ∀ᶠ N : ℕ in atTop, ∀ k, 10 * |x k - z k| ≤ 9 * (N : ℤ) := by
  rw [eventually_all]
  intro k
  filter_upwards [eventually_ge_atTop (10 * |x k - z k|).toNat] with N hN
  have h₁ := Int.self_le_toNat (10 * |x k - z k|)
  have h₂ : ((10 * |x k - z k|).toNat : ℤ) ≤ N := by exact_mod_cast hN
  omega

/-- **Uniqueness of the infinite cluster.** Under the good-cube estimate, almost surely any two
sites of the infinite cluster are joined by an open path. -/
theorem ae_reachable_of_mem_infiniteCluster {p : unitInterval} (hp : GoodCubeEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω,
      (openGraph ω).Reachable x y := by
  filter_upwards [ae_eventually_isGoodCube hp 0] with ω hω x hx y hy
  obtain ⟨N, hN, hxN, hyN⟩ := (hω.and ((eventually_forall_ten_mul_abs_le x 0).and
    (eventually_forall_ten_mul_abs_le y 0))).exists
  obtain ⟨c, -, -, hsmall⟩ := hN.1
  have hcx := reachable_of_mem_infiniteCluster hsmall hx hxN
  have hcy := reachable_of_mem_infiniteCluster hsmall hy hyN
  exact (hcx.symm.trans hcy).mono (openGraphIn_le_openGraph ω _)

/-- If the cubes of center `0` and sizes `n + M` are pre-good for all `n`, with `M ≥ 1`, then the
infinite cluster is nonempty. -/
lemma infiniteCluster_nonempty_of_isPreGoodCube {ω : Config d} (hd : 1 ≤ d) {M : ℕ}
    (hM : 1 ≤ M) (h : ∀ n : ℕ, IsPreGoodCube ω 0 (n + M)) : (infiniteCluster ω).Nonempty := by
  choose c hcQ hcross hsmall using h
  let i₀ : Fin d := ⟨0, hd⟩
  have hstep : ∀ n, (openGraph ω).Reachable (c n) (c (n + 1)) := by
    intro n
    obtain ⟨y₁, -, hcy₁, hy₁⟩ := hcross n i₀ 1 (Or.inl rfl)
    obtain ⟨y₂, -, hcy₂, hy₂⟩ := hcross n i₀ (-1) (Or.inr rfl)
    have hsub : latticeCube (0 : Site d) (n + M) ⊆ latticeCube 0 (n + 1 + M) :=
      latticeCube_mono (by omega)
    have hle := openGraphIn_mono ω hsub
    by_contra hne
    have hne' : ¬ (openGraphIn ω (latticeCube 0 (n + 1 + M))).Reachable (c (n + 1)) (c n) :=
      fun h => hne (h.symm.mono (openGraphIn_le_openGraph ω _))
    have d₁ := hsmall (n + 1) (c n) (hsub (hcQ n)) hne' y₁ (hcy₁.mono hle)
    have d₂ := hsmall (n + 1) (c n) (hsub (hcQ n)) hne' y₂ (hcy₂.mono hle)
    have d₃ := abs_sub_apply_le_dist y₁ y₂ i₀
    have d₄ := dist_triangle_left (toEuclidean y₁) (toEuclidean y₂) (toEuclidean (c n))
    have d₅ := le_abs_self ((y₁ i₀ : ℝ) - y₂ i₀)
    have e₁ : (y₁ i₀ : ℝ) = n + M := by rw [hy₁, Pi.zero_apply]; push_cast; ring
    have e₂ : (y₂ i₀ : ℝ) = -(n + M) := by rw [hy₂, Pi.zero_apply]; push_cast; ring
    have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast at d₁ d₂
    linarith
  have hreach : ∀ n, (openGraph ω).Reachable (c 0) (c n) := by
    intro n
    induction n with
    | zero => exact .refl _
    | succ n ih => exact ih.trans (hstep n)
  refine ⟨c 0, fun hfin => ?_⟩
  obtain ⟨B, hB⟩ := (hfin.image fun y => y i₀).bddAbove
  obtain ⟨y, -, hcy, hy⟩ := hcross B.toNat i₀ 1 (Or.inl rfl)
  have hmem : y ∈ cluster ω (c 0) :=
    (hreach B.toNat).trans (hcy.mono (openGraphIn_le_openGraph ω _))
  have hyB : y i₀ ≤ B := hB ⟨y, hmem, rfl⟩
  have := Int.self_le_toNat B
  simp only [Pi.zero_apply, one_mul, zero_add] at hy
  omega

/-- **Existence of the infinite cluster.** Under the good-cube estimate, almost surely the
infinite cluster is nonempty. -/
theorem ae_infiniteCluster_nonempty {p : unitInterval} (hd : 1 ≤ d)
    (hp : GoodCubeEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), (infiniteCluster ω).Nonempty := by
  filter_upwards [ae_eventually_isGoodCube hp 0] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hω
  exact infiniteCluster_nonempty_of_isPreGoodCube hd (M := N₀ + 1) (by omega)
    fun n => (hN₀ (n + (N₀ + 1)) (by omega)).1

/-- Under the good-cube estimate, the percolation probability is positive. -/
theorem percolationProbability_pos {p : unitInterval} (hd : 1 ≤ d)
    (hp : GoodCubeEstimate d p) : 0 < percolationProbability d p := by
  refine lt_of_le_of_ne measureReal_nonneg fun h₀ => ?_
  have hnull : ∀ x : Site d, ∀ᵐ ω ∂(percolation d p), x ∉ infiniteCluster ω := by
    intro x
    have h : (percolation d p).real {ω | x ∈ infiniteCluster ω} = 0 := by
      rw [measureReal_mem_infiniteCluster, ← h₀]
    exact measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff (measure_ne_top _ _)).1 h)
  obtain ⟨ω, ⟨x, hx⟩, hω⟩ :=
    ((ae_infiniteCluster_nonempty hd hp).and (ae_all_iff.2 hnull)).exists
  exact hω x hx

end SandpileBall
