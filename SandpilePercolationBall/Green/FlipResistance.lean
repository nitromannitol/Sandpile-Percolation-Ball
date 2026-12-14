import SandpilePercolationBall.Green.Flip

/-!
# Effective resistances across bonds with a short bypass

For two sites `x` and `y` and an inverse `G` of the Laplacian of the open bonds, the quantity
`(δ_x - δ_y)ᵀ G (δ_x - δ_y) = u x - u y`, with `u = G (δ_x - δ_y)`, is the effective resistance
between `x` and `y` (unit conductances on the open bonds). For a bond `j`, this is the diagonal
coefficient `K_jj = b_jᵀ G b_j = D_j G b_j` of the flip formula. We bound it by the length of an
open path joining `x` and `y`, and by `B / (1 + B)` for an open bond with an open bypass of length
at most `B` (resistances in parallel).

*Killed inverse.* Let `D` be a finite set of sites of the infinite cluster containing `x` and `y`,
and `u = G_D (δ_x - δ_y)`. Summation by parts gives `u x - u y = E(u)`, the energy of `u`. For a
simple open path from `x` to `y` in `D` with `L` steps, the Cauchy–Schwarz inequality gives
`(u x - u y)^2 ≤ L ∑_e |∇_e u|^2 ≤ L E(u)`, the sum running over the steps of the path. Hence
`u x - u y ≤ L`. If `y = x + eᵢ` and the bond `(x, i)` is open but not used by the path, its term
`(u x - u y)^2` adds to the energy, so `(u x - u y)^2 (1 + 1 / L) ≤ u x - u y`, which gives
`u x - u y ≤ L / (1 + L)`.

*Potentials tending to zero at infinity.* If `L u = δ_x - δ_y` on the infinite cluster and `u`
tends to zero at infinity, then `u` is the limit of the killed potentials on large balls, which
eventually contain the path; the bounds pass to the limit.

## Main results

* `killedPotential_dipole_sub_eq_energy`: `u x - u y = E(u)` for `u = G_D (δ_x - δ_y)`.
* `killedPotential_dipole_sub_le_of_walk`: `u x - u y` is at most the length of any open walk
  from `x` to `y` in `D`.
* `effResistance_le_of_bypass`, `effResistance_le_of_open_bypass`: for the killed inverse,
  `D_j G_D b_j ≤ B` if the endpoints of `j` are joined by an open walk in `D` of length at most
  `B`, and `D_j G_D b_j ≤ B / (1 + B)` if moreover `j` is open and the walk does not use `j`.
* `effResistance_le_of_bypass_of_tendsto_zero`, `effResistance_le_of_open_bypass_of_tendsto_zero`:
  the same bounds for the potential `G b_j` tending to zero at infinity.
* `IsNormalizedGreenFunction.effResistance_le_of_bypass`,
  `IsNormalizedGreenFunction.effResistance_le_of_open_bypass`: the same bounds for
  `b_jᵀ G b_j = g(x, x) - g(x, y) - g(y, x) + g(y, y)`, `g` a normalized Green function, in
  dimension `d ≥ 2`.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Edges of the open graph and bonds -/

/-- The edge `{x, x + eᵢ}` of the lattice carried by the bond `(x, i)`. -/
private def bondEdge (j : Bond d) : Sym2 (Site d) := s(j.1, j.1 + unitVec j.2)

/-- Distinct bonds carry distinct edges. -/
private theorem bondEdge_injective : Function.Injective (bondEdge (d := d)) := by
  rintro ⟨x, i⟩ ⟨x', i'⟩ h
  simp only [bondEdge, Sym2.eq_iff] at h
  rcases h with ⟨rfl, h⟩ | ⟨h₁, rfl⟩
  · by_cases hii : i = i'
    · rw [hii]
    · have := congrFun (add_left_cancel h) i
      simp [unitVec, hii] at this
  · exfalso
    have := congrFun h₁ i
    simp only [Pi.add_apply, unitVec, Pi.single_apply] at this
    split_ifs at this <;> omega

/-- The absolute increment `|u a - u b|` of `u` along the edge `{a, b}`. -/
private noncomputable def edgeIncr (u : Site d → ℝ) : Sym2 (Site d) → ℝ :=
  Sym2.lift ⟨fun a b => |u a - u b|, fun _ _ => abs_sub_comm _ _⟩

/-- The drop of `u` along a walk is at most the sum of the absolute increments along its steps. -/
private theorem abs_sub_le_sum_edgeIncr (u : Site d → ℝ) {x y : Site d}
    (p : (openGraph ω).Walk x y) : |u x - u y| ≤ (p.edges.map (edgeIncr u)).sum := by
  induction p with
  | nil => simp
  | @cons a b c _ p ih =>
    rw [SimpleGraph.Walk.edges_cons, List.map_cons, List.sum_cons]
    have : edgeIncr u s(a, b) = |u a - u b| := Sym2.lift_mk _ _ _
    rw [this]
    exact (abs_sub_le _ _ _).trans (add_le_add_right ih _)

/-- **Cauchy–Schwarz along a path.** The square of the drop of `u` along a simple path is at
most its length times the sum of the squared increments along its steps. -/
private theorem sq_sub_le_length_mul_sum {x y : Site d} {p : (openGraph ω).Walk x y}
    (hp : p.IsPath) (u : Site d → ℝ) :
    (u x - u y) ^ 2 ≤ p.length * ∑ e ∈ p.edges.toFinset, edgeIncr u e ^ 2 := by
  have hnd := hp.isTrail.edges_nodup
  have h₁ : |u x - u y| ≤ ∑ e ∈ p.edges.toFinset, edgeIncr u e := by
    rw [List.sum_toFinset _ hnd]
    exact abs_sub_le_sum_edgeIncr u p
  have h₂ := sum_mul_sq_le_sq_mul_sq p.edges.toFinset (edgeIncr u) fun _ => 1
  simp only [mul_one, one_pow, sum_const, List.toFinset_card_of_nodup hnd,
    SimpleGraph.Walk.length_edges, nsmul_eq_mul] at h₂
  calc (u x - u y) ^ 2 = |u x - u y| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ e ∈ p.edges.toFinset, edgeIncr u e) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    _ ≤ _ := by linarith

/-- The squared increments of `u` along a finite set of edges of the open graph whose endpoints
lie in `A` sum to at most the energy of `u` over the open bonds with lower endpoint in `A`. -/
private theorem sum_edgeIncr_sq_le_energy {A : Finset (Site d)} {E : Finset (Sym2 (Site d))}
    (hE : ∀ a b, s(a, b) ∈ E → OpenAdj ω a b ∧ a ∈ A) (u : Site d → ℝ) :
    ∑ e ∈ E, edgeIncr u e ^ 2 ≤ energy ω A u := by
  classical
  set P : Finset (Bond d) := (A ×ˢ univ).filter fun j => ω j = true with hP
  have hsub : E ⊆ P.image bondEdge := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      obtain ⟨⟨i, ⟨rfl, hω⟩ | ⟨rfl, hω⟩⟩, ha⟩ := hE a b he
      · exact mem_image.2 ⟨(a, i), mem_filter.2 ⟨mem_product.2 ⟨ha, mem_univ _⟩, hω⟩, rfl⟩
      · have hb := (hE _ _ (Sym2.eq_swap ▸ he)).2
        exact mem_image.2 ⟨(b, i), mem_filter.2 ⟨mem_product.2 ⟨hb, mem_univ _⟩, hω⟩,
          Sym2.eq_swap⟩
  calc ∑ e ∈ E, edgeIncr u e ^ 2 ≤ ∑ e ∈ P.image bondEdge, edgeIncr u e ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ j ∈ P, (u j.1 - u (j.1 + unitVec j.2)) ^ 2 := by
        rw [sum_image fun j _ j' _ h => bondEdge_injective h]
        refine sum_congr rfl fun j _ => ?_
        simp only [bondEdge, edgeIncr, Sym2.lift_mk, sq_abs]
    _ = energy ω A u := by
        rw [hP, sum_filter, energy, bondForm, sum_product]
        refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
        split_ifs <;> simp [sq]

/-- Every site of an open walk starting in the infinite cluster lies in the infinite cluster. -/
theorem mem_infiniteCluster_of_mem_support {x y : Site d} (p : (openGraph ω).Walk x y)
    (hx : x ∈ infiniteCluster ω) : ∀ z ∈ p.support, z ∈ infiniteCluster ω := by
  induction p with
  | nil => simpa using hx
  | cons h p ih =>
    intro z hz
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (mem_infiniteCluster_of_openAdj hx h) z hz

/-! ### The killed inverse -/

section Killed

variable {D : Finset (Site d)}

/-- **Energy identity.** For sites `x, y` of a finite set `D` of sites of the infinite cluster,
the drop of `u = G_D (δ_x - δ_y)` from `x` to `y` is the energy of `u`. -/
theorem killedPotential_dipole_sub_eq_energy (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {x y : Site d} (hx : x ∈ D) (hy : y ∈ D) :
    killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y =
      energy ω (D ∪ exitSet ω D) (killedPotential ω D (dipole x y)) := by
  set u := killedPotential ω D (dipole x y) with hudef
  have hu : ∀ z, z ∉ D → u z = 0 := fun z hz => killedPotential_eq_zero_of_notMem _ hz
  have hDA : D ⊆ D ∪ exitSet ω D := subset_union_left
  have hA : ∀ z i, ω (z, i) = true → u (z + unitVec i) ≠ 0 → z ∈ D ∪ exitSet ω D := by
    intro z i hω hne
    have hzi : z + unitVec i ∈ D := by
      by_contra h
      exact hne (hu _ h)
    by_cases hz : z ∈ D
    · exact mem_union_left _ hz
    · exact mem_union_right _ (mem_exitSet_of_openAdj hzi ⟨i, Or.inr ⟨rfl, hω⟩⟩ hz)
  rw [energy, ← sum_mul_laplacian_eq_bondForm (fun z hz => hu z fun h => hz (hDA h)) hA u,
    ← sum_subset hDA fun z _ hz => by rw [hu z hz, zero_mul], ← sum_mul_dipole hx hy u]
  refine sum_congr rfl fun z hz => ?_
  rw [hudef, laplacian_killedPotential hD _ hz]

/-- The effective resistance between two sites of `D` for the killed inverse is nonnegative. -/
theorem killedPotential_dipole_sub_nonneg (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {x y : Site d} (hx : x ∈ D) (hy : y ∈ D) :
    0 ≤ killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y := by
  rw [killedPotential_dipole_sub_eq_energy hD hx hy]
  exact energy_nonneg _ _

/-- The two bounds for the killed inverse. With `u = G_D (δ_x - δ_y)`, if `x` and `y` are joined
by an open walk `p` in `D`, then `(u x - u y)^2 ≤ p.length * S` and `S ≤ u x - u y`, where `S`
is the sum of the squared increments of `u` along the steps of a simple path extracted from `p`;
moreover `(u x - u y)^2 + S ≤ u x - u y` if `y = x + eᵢ` with `(x, i)` open and unused by `p`. -/
private theorem exists_sum_le_of_walk (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {x y : Site d} (p : (openGraph ω).Walk x y) (hp : ∀ z ∈ p.support, z ∈ D) :
    ∃ S : ℝ, 0 ≤ S ∧
      (killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y) ^ 2 ≤
        p.length * S ∧
      S ≤ killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y ∧
      ∀ i : Fin d, y = x + unitVec i → ω (x, i) = true → s(x, y) ∉ p.edges →
        (killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y) ^ 2 + S ≤
          killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y := by
  classical
  set u := killedPotential ω D (dipole x y)
  set q := p.bypass
  have hq : q.IsPath := p.bypass_isPath
  have hx : x ∈ D := hp x p.start_mem_support
  have hy : y ∈ D := hp y p.end_mem_support
  have hE : ∀ a b, s(a, b) ∈ q.edges.toFinset → OpenAdj ω a b ∧ a ∈ D ∪ exitSet ω D := by
    intro a b hab
    have hab := List.mem_toFinset.1 hab
    refine ⟨q.edges_subset_edgeSet hab, mem_union_left _ (hp a ?_)⟩
    exact p.support_bypass_subset_support (q.fst_mem_support_of_mem_edges hab)
  have henergy := killedPotential_dipole_sub_eq_energy hD hx hy
  refine ⟨∑ e ∈ q.edges.toFinset, edgeIncr u e ^ 2, sum_nonneg fun _ _ => sq_nonneg _,
    ?_, ?_, ?_⟩
  · refine (sq_sub_le_length_mul_sum hq u).trans ?_
    have hlen : (q.length : ℝ) ≤ p.length := by exact_mod_cast p.length_bypass_le_length
    exact mul_le_mul_of_nonneg_right hlen (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [henergy]
    exact sum_edgeIncr_sq_le_energy hE u
  · intro i hyx hω hpj
    have hnot : s(x, y) ∉ q.edges.toFinset := fun h =>
      hpj (p.edges_bypass_subset_edges (List.mem_toFinset.1 h))
    have hE' : ∀ a b, s(a, b) ∈ insert s(x, y) q.edges.toFinset →
        OpenAdj ω a b ∧ a ∈ D ∪ exitSet ω D := by
      intro a b hab
      rcases mem_insert.1 hab with hab | hab
      · rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨i, Or.inl ⟨hyx, hω⟩⟩, mem_union_left _ hx⟩
        · exact ⟨⟨i, Or.inr ⟨hyx, hω⟩⟩, mem_union_left _ hy⟩
      · exact hE a b hab
    have := sum_edgeIncr_sq_le_energy hE' u
    rw [sum_insert hnot, ← henergy] at this
    have hxy : edgeIncr u s(x, y) ^ 2 = (u x - u y) ^ 2 := by
      rw [show edgeIncr u s(x, y) = |u x - u y| from Sym2.lift_mk _ _ _, sq_abs]
    linarith

/-- **Effective resistance and chemical distance.** For sites `x` and `y` joined by an open walk
`p` inside a finite set `D` of sites of the infinite cluster, the effective resistance
`u x - u y`, `u = G_D (δ_x - δ_y)`, is at most the length of `p`. -/
theorem killedPotential_dipole_sub_le_of_walk (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {x y : Site d} (p : (openGraph ω).Walk x y) (hp : ∀ z ∈ p.support, z ∈ D) :
    killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y ≤ p.length := by
  obtain ⟨S, hS, h₁, h₂, -⟩ := exists_sum_le_of_walk hD p hp
  set a := killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y
  have hL : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
  rcases (hS.trans h₂).eq_or_lt with ha | ha
  · rw [← ha]
    exact hL
  · have : a * a ≤ p.length * a := by nlinarith
    exact le_of_mul_le_mul_right this ha

/-- The bound for an open bond `(x, i)` whose endpoints are also joined by an open walk `p`
inside `D` not using it: the effective resistance is at most `B / (1 + B)` for every `B` at
least the length of `p`. -/
theorem killedPotential_dipole_sub_le_of_walk_of_open
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {x : Site d} {i : Fin d}
    (hω : ω (x, i) = true) (p : (openGraph ω).Walk x (x + unitVec i))
    (hpj : s(x, x + unitVec i) ∉ p.edges) (hp : ∀ z ∈ p.support, z ∈ D) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) :
    killedPotential ω D (dipole x (x + unitVec i)) x -
        killedPotential ω D (dipole x (x + unitVec i)) (x + unitVec i) ≤ B / (1 + B) := by
  obtain ⟨S, hS, h₁, -, h₃⟩ := exists_sum_le_of_walk hD p hp
  have h₃ := h₃ i rfl hω hpj
  set a := killedPotential ω D (dipole x (x + unitVec i)) x -
    killedPotential ω D (dipole x (x + unitVec i)) (x + unitVec i)
  have hL : (0 : ℝ) ≤ p.length := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := hL.trans hB
  have ha0 : 0 ≤ a := by nlinarith [sq_nonneg a]
  rw [le_div_iff₀ (by positivity)]
  rcases ha0.eq_or_lt with ha | ha
  · rw [← ha, zero_mul]
    exact hB0
  · -- `a^2 ≤ L S ≤ L (a - a^2)`, so `a (1 + L) ≤ L`, and in particular `a ≤ 1`.
    have h₄ : a * (1 + p.length) ≤ p.length := by
      have : a * (a * (1 + p.length)) ≤ a * p.length := by nlinarith
      exact le_of_mul_le_mul_left this ha
    have h₅ : a ≤ 1 := by nlinarith
    nlinarith

/-- **Effective resistance across a bond with a bypass, killed inverse.** If the endpoints of the
bond `j` are joined by an open walk of length at most `B` inside a finite set `D` of sites of the
infinite cluster, then `K_jj = D_j G_D b_j ≤ B`. -/
theorem effResistance_le_of_bypass (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {j : Bond d}
    (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2)) (hp : ∀ z ∈ p.support, z ∈ D) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) :
    bondDiff (killedPotential ω D (bondDipole j)) j ≤ B :=
  (killedPotential_dipole_sub_le_of_walk hD p hp).trans hB

/-- **Effective resistance across an open bond with a bypass, killed inverse.** If the bond `j`
is open and its endpoints are also joined by an open walk of length at most `B` inside a finite
set `D` of sites of the infinite cluster, not using `j`, then `K_jj = D_j G_D b_j ≤ B / (1 + B)`:
the bond and the bypass act as resistances `1` and at most `B` in parallel. -/
theorem effResistance_le_of_open_bypass (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {j : Bond d} (hj : ω j = true) (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2))
    (hpj : s(j.1, j.1 + unitVec j.2) ∉ p.edges) (hp : ∀ z ∈ p.support, z ∈ D) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) :
    bondDiff (killedPotential ω D (bondDipole j)) j ≤ B / (1 + B) :=
  killedPotential_dipole_sub_le_of_walk_of_open hD hj p hpj hp hB

end Killed

/-! ### Potentials tending to zero at infinity -/

section Decaying

/-- A bound on the effective resistances `G_D (δ_x - δ_y) x - G_D (δ_x - δ_y) y` of all finite
sets `D` of sites of the infinite cluster containing a given finite set `T` passes to the
potential of `δ_x - δ_y` tending to zero at infinity. -/
private theorem sub_le_of_killed_le {u : Site d → ℝ} {x y : Site d}
    (hu : ∀ z ∈ infiniteCluster ω, laplacian ω u z = dipole x y z)
    (hu0 : Tendsto (fun z : infiniteCluster ω => u z) cofinite (𝓝 0))
    (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) {T : Finset (Site d)}
    (hT : (T : Set (Site d)) ⊆ infiniteCluster ω) {B : ℝ}
    (hbound : ∀ D : Finset (Site d), (D : Set (Site d)) ⊆ infiniteCluster ω → T ⊆ D →
      killedPotential ω D (dipole x y) x - killedPotential ω D (dipole x y) y ≤ B) :
    u x - u y ≤ B := by
  have hlim := (tendsto_killedPotential_clusterBall hu hu0 0 hx).sub
    (tendsto_killedPotential_clusterBall hu hu0 0 hy)
  have hball : ∀ᶠ R : ℝ in atTop, T ⊆ clusterBall ω 0 R := by
    have : ∀ z ∈ T, ∀ᶠ R : ℝ in atTop, z ∈ clusterBall ω 0 R := fun z hz =>
      (eventually_gt_atTop (dist (toEuclidean z) (toEuclidean 0))).mono fun R hR =>
        mem_clusterBall.2 ⟨hT hz, hR⟩
    exact ((eventually_all_finset T).2 this).mono fun R hR z hz => hR z hz
  exact le_of_tendsto hlim (hball.mono fun R hR => hbound _ (coe_clusterBall_subset 0 R) hR)

/-- The sites of an open walk from a site of the infinite cluster form a finite set of sites of
the infinite cluster. -/
private theorem coe_support_toFinset_subset {x y : Site d} (p : (openGraph ω).Walk x y)
    (hx : x ∈ infiniteCluster ω) :
    ((p.support.toFinset : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω := fun z hz =>
  mem_infiniteCluster_of_mem_support p hx z (List.mem_toFinset.1 hz)

/-- **Effective resistance and chemical distance, decaying potentials.** Let `L u = δ_x - δ_y`
on the infinite cluster, with `u` tending to zero at infinity along it. If `x` lies in the
infinite cluster and is joined to `y` by an open walk `p`, then `u x - u y ≤ p.length`. -/
theorem sub_le_of_walk_of_tendsto_zero {u : Site d → ℝ} {x y : Site d}
    (hu : ∀ z ∈ infiniteCluster ω, laplacian ω u z = dipole x y z)
    (hu0 : Tendsto (fun z : infiniteCluster ω => u z) cofinite (𝓝 0))
    (hx : x ∈ infiniteCluster ω) (p : (openGraph ω).Walk x y) : u x - u y ≤ p.length := by
  classical
  refine sub_le_of_killed_le hu hu0 hx
    (mem_infiniteCluster_of_mem_support p hx y p.end_mem_support)
    (coe_support_toFinset_subset p hx) fun D hD hTD => ?_
  exact killedPotential_dipole_sub_le_of_walk hD p fun z hz => hTD (List.mem_toFinset.2 hz)

/-- **Effective resistance across a bond with a bypass, decaying potentials.** Let
`L (G b_j) = b_j` on the infinite cluster, with `G b_j` tending to zero at infinity along it. If
the lower endpoint of `j` lies in the infinite cluster and the endpoints of `j` are joined by an
open walk of length at most `B`, then `K_jj = D_j G b_j ≤ B`. -/
theorem effResistance_le_of_bypass_of_tendsto_zero {j : Bond d} {U : Site d → ℝ}
    (hU : ∀ z ∈ infiniteCluster ω, laplacian ω U z = bondDipole j z)
    (hU0 : Tendsto (fun z : infiniteCluster ω => U z) cofinite (𝓝 0))
    (hj : j.1 ∈ infiniteCluster ω) (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2)) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) : bondDiff U j ≤ B :=
  (sub_le_of_walk_of_tendsto_zero hU hU0 hj p).trans hB

/-- **Effective resistance across an open bond with a bypass, decaying potentials.** Let
`L (G b_j) = b_j` on the infinite cluster, with `G b_j` tending to zero at infinity along it. If
the bond `j` is open, its lower endpoint lies in the infinite cluster, and its endpoints are
joined by an open walk of length at most `B` not using `j`, then `K_jj = D_j G b_j ≤ B / (1 + B)`.
-/
theorem effResistance_le_of_open_bypass_of_tendsto_zero {j : Bond d} {U : Site d → ℝ}
    (hU : ∀ z ∈ infiniteCluster ω, laplacian ω U z = bondDipole j z)
    (hU0 : Tendsto (fun z : infiniteCluster ω => U z) cofinite (𝓝 0))
    (hj : j.1 ∈ infiniteCluster ω) (hjω : ω j = true)
    (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2)) (hpj : s(j.1, j.1 + unitVec j.2) ∉ p.edges)
    {B : ℝ} (hB : (p.length : ℝ) ≤ B) : bondDiff U j ≤ B / (1 + B) := by
  classical
  refine sub_le_of_killed_le hU hU0 hj
    (mem_infiniteCluster_of_mem_support p hj _ p.end_mem_support)
    (coe_support_toFinset_subset p hj) fun D hD hTD => ?_
  exact killedPotential_dipole_sub_le_of_walk_of_open hD hjω p hpj
    (fun z hz => hTD (List.mem_toFinset.2 hz)) hB

/-- **Effective resistance across a bond with a bypass, normalized Green function.** In dimension
`d ≥ 2`, let `g` be a normalized Green function. If the lower endpoint `x` of the bond `j`, with
upper endpoint `y`, lies in the infinite cluster, and `x` and `y` are joined by an open walk of
length at most `B`, then `K_jj = g(x, x) - g(x, y) - (g(y, x) - g(y, y)) ≤ B`. -/
theorem IsNormalizedGreenFunction.effResistance_le_of_bypass (hd : 2 ≤ d) {a : ℝ}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {j : Bond d}
    (hj : j.1 ∈ infiniteCluster ω) (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2)) {B : ℝ}
    (hB : (p.length : ℝ) ≤ B) :
    bondDiff (fun z => g z j.1 - g z (j.1 + unitVec j.2)) j ≤ B := by
  have hj' := mem_infiniteCluster_of_mem_support p hj _ p.end_mem_support
  refine effResistance_le_of_bypass_of_tendsto_zero (fun z hz => ?_)
    (hg.tendsto_sub hd hj hj') hj p hB
  rw [laplacian_sub_apply, (hg _ hj).1 z hz, (hg _ hj').1 z hz]
  rfl

/-- **Effective resistance across an open bond with a bypass, normalized Green function.** In
dimension `d ≥ 2`, let `g` be a normalized Green function. If the bond `j`, from `x` to `y`, is
open, `x` lies in the infinite cluster, and `x` and `y` are joined by an open walk of length at
most `B` not using `j`, then `K_jj = g(x, x) - g(x, y) - (g(y, x) - g(y, y)) ≤ B / (1 + B)`. -/
theorem IsNormalizedGreenFunction.effResistance_le_of_open_bypass (hd : 2 ≤ d) {a : ℝ}
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {j : Bond d}
    (hj : j.1 ∈ infiniteCluster ω) (hjω : ω j = true)
    (p : (openGraph ω).Walk j.1 (j.1 + unitVec j.2)) (hpj : s(j.1, j.1 + unitVec j.2) ∉ p.edges)
    {B : ℝ} (hB : (p.length : ℝ) ≤ B) :
    bondDiff (fun z => g z j.1 - g z (j.1 + unitVec j.2)) j ≤ B / (1 + B) := by
  have hj' := mem_infiniteCluster_of_mem_support p hj _ p.end_mem_support
  refine effResistance_le_of_open_bypass_of_tendsto_zero (fun z hz => ?_)
    (hg.tendsto_sub hd hj hj') hj hjω p hpj hB
  rw [laplacian_sub_apply, (hg _ hj).1 z hz, (hg _ hj').1 z hz]
  rfl

end Decaying

end SandpileBall
