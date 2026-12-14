import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Percolation.ErgodicMaximal
import SandpilePercolationBall.Sandpile.Torsion

/-!
# Exterior maximum principles and lattice shells

Let `V = infiniteCluster ω` and `L = laplacian ω`, with the convention
`L h x = ∑_{y ∼ x} (h x - h y)`, so that `L h ≤ 0` means that `h` is subharmonic.

*Exterior maximum principle.* Let `E ⊆ V` be any set of sites, possibly infinite, and `h`
subharmonic on `E`. If `h ≤ M` at the open neighbours of `E` outside `E`, and `limsup h ≤ M` at
infinity along `V`, then `h ≤ M` on `E`. The function equal to `max (h - M) 0` on `E` and to `0`
elsewhere is subharmonic on `V` and tends to zero at infinity, so it vanishes by the maximum
principle on `V`. The condition at infinity holds when `h → 0` and `M ≥ 0`, and when `h → -∞`.

*Shells.* For a centre `z` and a radius `t`, the shell `S_t(z) = V ∩ {x : |x - z|_∞ = t}`
separates the cube `Q_t(z) = {x : |x - z|_∞ ≤ t}` from infinity: an open neighbour inside
`Q_t(z)` of a site of `V` outside `Q_t(z)` lies on the shell, since coordinates change by at most
one along a bond. Hence a function harmonic on `V ∖ Q_t(z)` and tending to zero at infinity
satisfies `M(t) = sup_{V ∖ Q_t(z)} |u| ≤ max_{S_t(z)} |u|`. In particular `M(t)` is attained on
the shell `S_{t+1}(z)` when `u` is harmonic outside `Q_{t+1}(z)`.

## Main definitions

* `shellSites ω z t`: the shell `S_t(z) = V ∩ {x : |x - z|_∞ = t}`.
* `exteriorSup ω z t u`: `M(t) = sup_{V ∖ Q_t(z)} |u|`.

## Main statements

* `le_of_laplacian_nonpos_of_forall_eventually_lt`, `le_of_laplacian_nonpos_of_tendsto_zero`,
  `le_of_laplacian_nonpos_of_tendsto_atBot`: the exterior maximum principle.
* `mem_shellSites_of_openAdj`: shells separate cubes from infinity.
* `le_of_forall_shellSites_le`, `abs_le_of_forall_shellSites_abs_le`,
  `exteriorSup_le_of_forall_shellSites_abs_le`: the exterior maximum principle on a shell.
* `exteriorSup_antitone`: `M(t)` is antitone in `t` when `u` tends to zero at infinity.
* `exists_mem_shellSites_exteriorSup_le`, `exists_mem_shellSites_succ_exteriorSup_le`: `M(t)` is
  bounded by `|u|` at a site of the shell `S_t(z)`, and at a site of the shell `S_{t+1}(z)`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The exterior maximum principle -/

section Exterior

/-- If `φ` touches `ψ` from above at `x`, that is `φ x = ψ x` and `ψ ≤ φ` at the open neighbours
of `x`, then `L φ x ≤ L ψ x`. -/
theorem laplacian_le_of_eq_of_le {φ ψ : Site d → ℝ} {x : Site d} (hx : φ x = ψ x)
    (h : ∀ y, OpenAdj ω x y → ψ y ≤ φ y) : laplacian ω φ x ≤ laplacian ω ψ x := by
  have := laplacian_apply_nonpos_of_le (ω := ω) (f := fun z => φ z - ψ z) (x := x)
    fun y hy => by
      simp only [hx, sub_self, sub_nonneg]
      exact h y hy
  rw [laplacian_sub_apply] at this
  linarith

/-- **Exterior maximum principle.** Let `E` be a set of sites of the infinite cluster, possibly
infinite, and `h` subharmonic on `E` (`L h ≤ 0`). Assume that `h ≤ M` at every open neighbour of
`E` outside `E`, and that `limsup h ≤ M` at infinity along the infinite cluster: for every
`δ > 0`, `h < M + δ` at all but finitely many sites of the infinite cluster. Then `h ≤ M` on `E`.

The function equal to `max (h - M) 0` on `E` and to `0` elsewhere is subharmonic on the infinite
cluster and tends to zero at infinity, hence it is nonpositive. -/
theorem le_of_laplacian_nonpos_of_forall_eventually_lt {E : Set (Site d)}
    (hE : E ⊆ infiniteCluster ω) {h : Site d → ℝ} {M : ℝ}
    (hL : ∀ x ∈ E, laplacian ω h x ≤ 0) (hbd : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → h y ≤ M)
    (hlim : ∀ δ > 0, ∀ᶠ x : infiniteCluster ω in cofinite, h x < M + δ) :
    ∀ x ∈ E, h x ≤ M := by
  classical
  set φ : Site d → ℝ := fun x => if x ∈ E then max (h x - M) 0 else 0 with hφ
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by
    simp only [hφ]
    split_ifs
    · exact le_max_right _ _
    · exact le_rfl
  -- `h - M ≤ φ` at every open neighbour of a site of `E`.
  have hφge : ∀ x ∈ E, ∀ y, OpenAdj ω x y → h y - M ≤ φ y := by
    intro x hx y hxy
    by_cases hy : y ∈ E
    · simp only [hφ, hy, ↓reduceIte]
      exact le_max_left _ _
    · simp only [hφ, hy, ↓reduceIte]
      linarith [hbd x hx y hxy hy]
  have hsub : ∀ x ∈ infiniteCluster ω, laplacian ω φ x ≤ 0 := by
    intro x _
    by_cases hx : x ∈ E ∧ M < h x
    · have hφx : φ x = h x - M := by
        simp only [hφ, hx.1, ↓reduceIte]
        exact max_eq_left (by linarith [hx.2])
      have := laplacian_le_of_eq_of_le (ω := ω) (ψ := fun z => h z - M) hφx
        (hφge x hx.1)
      rw [laplacian_sub_apply, laplacian_const, sub_zero] at this
      exact this.trans (hL x hx.1)
    · have hφx : φ x = 0 := by
        by_cases hxE : x ∈ E
        · simp only [hφ, hxE, ↓reduceIte]
          exact max_eq_right (by linarith [not_lt.1 fun h' => hx ⟨hxE, h'⟩])
        · simp only [hφ, hxE, ↓reduceIte]
      exact laplacian_apply_nonpos_of_le fun y _ => hφx ▸ hφ0 y
  have hlimφ : Tendsto (fun x : infiniteCluster ω => φ x) cofinite (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hlim δ hδ] with x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ0 x)]
    simp only [hφ]
    split_ifs
    · exact max_lt (by linarith) hδ
    · exact hδ
  intro x hx
  have := nonpos_of_laplacian_nonpos_of_tendsto_zero hsub hlimφ x (hE hx)
  simp only [hφ, hx, ↓reduceIte] at this
  linarith [le_max_left (h x - M) 0]

/-- **Exterior maximum principle with decay.** Let `E` be a set of sites of the infinite cluster
and `h` subharmonic on `E` and tending to zero at infinity along the infinite cluster. If
`h ≤ M` at the open neighbours of `E` outside `E`, with `M ≥ 0`, then `h ≤ M` on `E`. -/
theorem le_of_laplacian_nonpos_of_tendsto_zero {E : Set (Site d)}
    (hE : E ⊆ infiniteCluster ω) {h : Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ x ∈ E, laplacian ω h x ≤ 0) (hbd : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → h y ≤ M)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite (𝓝 0)) :
    ∀ x ∈ E, h x ≤ M :=
  le_of_laplacian_nonpos_of_forall_eventually_lt hE hL hbd fun δ hδ =>
    hlim.eventually (gt_mem_nhds (by linarith))

/-- **Exterior maximum principle, divergent case.** Let `E` be a set of sites of the infinite
cluster and `h` subharmonic on `E` with `h → -∞` at infinity along the infinite cluster. If
`h ≤ M` at the open neighbours of `E` outside `E`, then `h ≤ M` on `E`. -/
theorem le_of_laplacian_nonpos_of_tendsto_atBot {E : Set (Site d)}
    (hE : E ⊆ infiniteCluster ω) {h : Site d → ℝ} {M : ℝ}
    (hL : ∀ x ∈ E, laplacian ω h x ≤ 0) (hbd : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → h y ≤ M)
    (hlim : Tendsto (fun x : infiniteCluster ω => h x) cofinite atBot) :
    ∀ x ∈ E, h x ≤ M :=
  le_of_laplacian_nonpos_of_forall_eventually_lt hE hL hbd fun δ _ =>
    hlim.eventually (eventually_lt_atBot (M + δ))

end Exterior

/-! ### Shells -/

section Shells

variable {x y z : Site d} {t : ℕ}

/-- Along an open bond, every coordinate changes by at most one. -/
theorem OpenAdj.abs_sub_apply_le_one (h : OpenAdj ω x y) (i : Fin d) : |y i - x i| ≤ 1 := by
  obtain ⟨j, rfl | rfl⟩ := h.exists_eq_add_or_eq_sub <;>
  · simp only [Pi.add_apply, Pi.sub_apply, add_sub_cancel_left, sub_sub_cancel_left, abs_neg,
      unitVec, Pi.single_apply]
    split_ifs <;> simp

open Classical in
/-- The shell `S_t(z) = V ∩ {x : |x - z|_∞ = t}`: the sites of the infinite cluster on the
boundary of the closed cube `Q_t(z)` of sup radius `t` about `z`. -/
noncomputable def shellSites (ω : Config d) (z : Site d) (t : ℕ) : Finset (Site d) :=
  (siteCubeAt z t).filter fun x => x ∈ infiniteCluster ω ∧ ∃ i, |x i - z i| = t

theorem mem_shellSites :
    x ∈ shellSites ω z t ↔
      x ∈ infiniteCluster ω ∧ x ∈ latticeCube z t ∧ ∃ i, |x i - z i| = t := by
  classical
  simp only [shellSites, Finset.mem_filter, mem_siteCubeAt]
  exact ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₂, h₁, h₃⟩⟩

theorem coe_shellSites_subset (ω : Config d) (z : Site d) (t : ℕ) :
    (shellSites ω z t : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hx => (mem_shellSites.1 hx).1

/-- A site of the shell `S_t(z)` lies in the cube `Q_t(z)`. -/
theorem mem_latticeCube_of_mem_shellSites (hx : x ∈ shellSites ω z t) : x ∈ latticeCube z t :=
  (mem_shellSites.1 hx).2.1

/-- A site of the shell `S_{t+1}(z)` lies outside the cube `Q_t(z)`. -/
theorem notMem_latticeCube_of_mem_shellSites_succ (hx : x ∈ shellSites ω z (t + 1)) :
    x ∉ latticeCube z t := by
  obtain ⟨-, -, i, hi⟩ := mem_shellSites.1 hx
  intro hxt
  have := hxt i
  push_cast at hi
  omega

/-- A site of the infinite cluster in `Q_{t+1}(z) ∖ Q_t(z)` lies on the shell `S_{t+1}(z)`. -/
theorem mem_shellSites_succ (hx : x ∈ infiniteCluster ω) (hxt : x ∈ latticeCube z (t + 1))
    (hxt' : x ∉ latticeCube z t) : x ∈ shellSites ω z (t + 1) := by
  refine mem_shellSites.2 ⟨hx, hxt, ?_⟩
  change ¬∀ i, |x i - z i| ≤ (t : ℤ) at hxt'
  push Not at hxt'
  obtain ⟨i, hi⟩ := hxt'
  refine ⟨i, le_antisymm (hxt i) ?_⟩
  push_cast
  omega

/-- **Shells separate cubes from infinity.** An open neighbour inside `Q_t(z)` of a site of the
infinite cluster outside `Q_t(z)` lies on the shell `S_t(z)`. -/
theorem mem_shellSites_of_openAdj (hx : x ∈ infiniteCluster ω) (hxt : x ∉ latticeCube z t)
    (hxy : OpenAdj ω x y) (hyt : y ∈ latticeCube z t) : y ∈ shellSites ω z t := by
  refine mem_shellSites.2 ⟨mem_infiniteCluster_of_openAdj hx hxy, hyt, ?_⟩
  change ¬∀ i, |x i - z i| ≤ (t : ℤ) at hxt
  push Not at hxt
  obtain ⟨i, hi⟩ := hxt
  refine ⟨i, le_antisymm (hyt i) ?_⟩
  have h₁ := hxy.abs_sub_apply_le_one i
  have h₂ := hyt i
  rw [abs_le] at h₁ h₂
  rcases abs_cases (x i - z i) with ⟨h, h₀⟩ | ⟨h, h₀⟩ <;>
    rcases abs_cases (y i - z i) with ⟨h', h₀'⟩ | ⟨h', h₀'⟩ <;> omega

/-- The sites of the infinite cluster outside `Q_t(z)` form a cofinite set along the infinite
cluster. -/
theorem eventually_notMem_latticeCube (ω : Config d) (z : Site d) (t : ℕ) :
    ∀ᶠ x : infiniteCluster ω in cofinite, (x : Site d) ∉ latticeCube z t := by
  rw [eventually_cofinite]
  simp only [not_not]
  exact (finite_latticeCube z t).preimage Subtype.val_injective.injOn

end Shells

/-! ### The exterior maximum principle on a shell -/

section ShellPrinciple

variable {z : Site d} {t : ℕ} {u : Site d → ℝ}

/-- **Exterior maximum principle on a shell.** Let `h` be subharmonic on the sites of the
infinite cluster outside `Q_t(z)`, with `limsup h ≤ M` at infinity along the infinite cluster. If
`h ≤ M` on the shell `S_t(z)`, then `h ≤ M` on the sites of the infinite cluster outside
`Q_t(z)`. -/
theorem le_of_forall_shellSites_le {h : Site d → ℝ} {M : ℝ}
    (hL : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω h x ≤ 0)
    (hshell : ∀ y ∈ shellSites ω z t, h y ≤ M)
    (hlim : ∀ δ > 0, ∀ᶠ x : infiniteCluster ω in cofinite, h x < M + δ) {x : Site d}
    (hx : x ∈ infiniteCluster ω) (hxt : x ∉ latticeCube z t) : h x ≤ M :=
  le_of_laplacian_nonpos_of_forall_eventually_lt (E := {x | x ∈ infiniteCluster ω ∧
      x ∉ latticeCube z t}) (fun _ hx => hx.1) (fun x hx => hL x hx.1 hx.2)
    (fun x hx y hxy hy => hshell y <| mem_shellSites_of_openAdj hx.1 hx.2 hxy <| by
      by_contra hyt
      exact hy ⟨mem_infiniteCluster_of_openAdj hx.1 hxy, hyt⟩)
    hlim x ⟨hx, hxt⟩

/-- **Exterior maximum principle on a shell, with decay.** Let `u` be harmonic on the sites of
the infinite cluster outside `Q_t(z)` and tend to zero at infinity along the infinite cluster.
If `|u| ≤ m` on the shell `S_t(z)`, with `m ≥ 0`, then `|u| ≤ m` on the sites of the infinite
cluster outside `Q_t(z)`. -/
theorem abs_le_of_forall_shellSites_abs_le
    (hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω u x = 0)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {m : ℝ} (hm : 0 ≤ m)
    (hshell : ∀ y ∈ shellSites ω z t, |u y| ≤ m) {x : Site d} (hx : x ∈ infiniteCluster ω)
    (hxt : x ∉ latticeCube z t) : |u x| ≤ m := by
  have hlim : ∀ (v : Site d → ℝ), Tendsto (fun x : infiniteCluster ω => v x) cofinite (𝓝 0) →
      ∀ δ > 0, ∀ᶠ x : infiniteCluster ω in cofinite, v x < m + δ := fun v hv δ hδ =>
    hv.eventually (gt_mem_nhds (by linarith))
  refine abs_le.2 ⟨?_, ?_⟩
  · have := le_of_forall_shellSites_le (h := fun x => -u x)
      (fun x hx hxt => by rw [laplacian_neg_apply, hharm x hx hxt, neg_zero])
      (fun y hy => (neg_le_abs (u y)).trans (hshell y hy))
      (hlim (fun x => -u x) (by simpa using hu0.neg)) hx hxt
    linarith
  · exact le_of_forall_shellSites_le (fun x hx hxt => (hharm x hx hxt).le)
      (fun y hy => (le_abs_self _).trans (hshell y hy)) (hlim _ hu0) hx hxt

/-! ### The exterior supremum -/

/-- `M(t) = sup_{V ∖ Q_t(z)} |u|`: the supremum of `|u|` over the sites of the infinite cluster
outside the closed cube `Q_t(z)` of sup radius `t` about `z`. It is `0` if there are no such
sites, and it is the least upper bound when `|u|` is bounded there, for instance when `u` tends
to zero at infinity (`abs_le_exteriorSup`). -/
noncomputable def exteriorSup (ω : Config d) (z : Site d) (t : ℕ) (u : Site d → ℝ) : ℝ :=
  ⨆ x : {x : Site d // x ∈ infiniteCluster ω ∧ x ∉ latticeCube z t}, |u x|

theorem exteriorSup_nonneg (ω : Config d) (z : Site d) (t : ℕ) (u : Site d → ℝ) :
    0 ≤ exteriorSup ω z t u :=
  Real.iSup_nonneg fun _ => abs_nonneg _

/-- If `|u| ≤ m` at the sites of the infinite cluster outside `Q_t(z)`, with `m ≥ 0`, then
`M(t) ≤ m`. -/
theorem exteriorSup_le {m : ℝ} (hm : 0 ≤ m)
    (h : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → |u x| ≤ m) :
    exteriorSup ω z t u ≤ m :=
  Real.iSup_le (fun x => h x.1 x.2.1 x.2.2) hm

/-- If `u` tends to zero at infinity along the infinite cluster, then `|u x| ≤ M(t)` at every
site `x` of the infinite cluster outside `Q_t(z)`. -/
theorem abs_le_exteriorSup (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    {x : Site d} (hx : x ∈ infiniteCluster ω) (hxt : x ∉ latticeCube z t) :
    |u x| ≤ exteriorSup ω z t u := by
  have hbdd : BddAbove (Set.range fun x : infiniteCluster ω => |u x|) :=
    hu0.abs.bddAbove_range_of_cofinite
  refine le_ciSup (f := fun x : {x : Site d // x ∈ infiniteCluster ω ∧ x ∉ latticeCube z t} =>
    |u x|) (hbdd.mono ?_) ⟨x, hx, hxt⟩
  rintro _ ⟨y, rfl⟩
  exact ⟨⟨y.1, y.2.1⟩, rfl⟩

/-- If `u` tends to zero at infinity along the infinite cluster, then `M(t)` is antitone in
`t`. -/
theorem exteriorSup_antitone (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) :
    Antitone fun t => exteriorSup ω z t u :=
  fun t _ htt' => exteriorSup_le (exteriorSup_nonneg ω z t u) fun _ hx hxt' =>
    abs_le_exteriorSup hu0 hx fun hxt => hxt' (latticeCube_mono htt' hxt)

/-- **Exterior maximum principle for `M(t)`.** Let `u` be harmonic on the sites of the infinite
cluster outside `Q_t(z)` and tend to zero at infinity along the infinite cluster. If `|u| ≤ m`
on the shell `S_t(z)`, with `m ≥ 0`, then `M(t) ≤ m`. -/
theorem exteriorSup_le_of_forall_shellSites_abs_le
    (hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω u x = 0)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {m : ℝ} (hm : 0 ≤ m)
    (hshell : ∀ y ∈ shellSites ω z t, |u y| ≤ m) : exteriorSup ω z t u ≤ m :=
  exteriorSup_le hm fun _ hx hxt => abs_le_of_forall_shellSites_abs_le hharm hu0 hm hshell hx hxt

/-- **`M(t)` is attained on the shell.** Let `u` be harmonic on the sites of the infinite cluster
outside `Q_t(z)` and tend to zero at infinity. If the shell `S_t(z)` is nonempty, then
`M(t) ≤ |u y|` at some site `y` of the shell. -/
theorem exists_mem_shellSites_exteriorSup_le
    (hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z t → laplacian ω u x = 0)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hne : (shellSites ω z t).Nonempty) :
    ∃ y ∈ shellSites ω z t, exteriorSup ω z t u ≤ |u y| := by
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (fun y => |u y|) hne
  exact ⟨y, hy, exteriorSup_le_of_forall_shellSites_abs_le hharm hu0 (abs_nonneg _) hmax⟩

/-- **`M(t)` is attained on the next shell.** Let `u` be harmonic on the sites of the infinite
cluster outside `Q_{t+1}(z)` and tend to zero at infinity. If `M(t) > 0`, then
`M(t) ≤ |u y|` at some site `y` of the shell `S_{t+1}(z)`, which lies outside `Q_t(z)`. -/
theorem exists_mem_shellSites_succ_exteriorSup_le
    (hharm : ∀ x ∈ infiniteCluster ω, x ∉ latticeCube z (t + 1) → laplacian ω u x = 0)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0))
    (hpos : 0 < exteriorSup ω z t u) :
    ∃ y ∈ shellSites ω z (t + 1), exteriorSup ω z t u ≤ |u y| := by
  -- A bound for `|u|` on the shell `S_{t+1}(z)` bounds `M(t)`.
  have key : ∀ m, 0 ≤ m → (∀ y ∈ shellSites ω z (t + 1), |u y| ≤ m) →
      exteriorSup ω z t u ≤ m := by
    intro m hm hshell
    refine exteriorSup_le hm fun x hx hxt => ?_
    by_cases hxt' : x ∈ latticeCube z (t + 1)
    · exact hshell x (mem_shellSites_succ hx hxt' hxt)
    · exact abs_le_of_forall_shellSites_abs_le hharm hu0 hm hshell hx hxt'
  by_cases hne : (shellSites ω z (t + 1)).Nonempty
  · obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image _ (fun y => |u y|) hne
    exact ⟨y, hy, key _ (abs_nonneg _) hmax⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have := key 0 le_rfl fun y hy => by simp [hne] at hy
    linarith

end ShellPrinciple

end SandpileBall
