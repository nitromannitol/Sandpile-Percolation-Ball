import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.LocalDensity.AnnealedProductLocal
import SandpilePercolationBall.Percolation.RegularTileHarmonic
import SandpilePercolationBall.Percolation.PatternTestLocal
import SandpilePercolationBall.Percolation.RevealOverwrite

/-!
# Sites joined inside a cube, and locality of killed potentials

For a cube `Q_n(c)` and a finite set `S` of sites, `reachSites ω c n S` is the set of sites of
`Q_n(c)` joined inside `Q_n(c)` to a site of `S` by an open path. It only depends on the bonds
with base point in `Q_n(c)` (`reachSites_congr`), and closing a bond whose endpoints are joined
inside `Q_n(c)` by an open path avoiding it does not change it (`reachSites_closeBond`). When `S`
lies in the infinite cluster, so does `reachSites ω c n S`.

*Locality.* If two configurations agree on the bonds with base point in `Q_{n+1}(c)`, they have
the same Laplacian of every function vanishing off `Q_n(c)` (`laplacian_eq_of_eqOn_bondsNear`),
hence the same killed potentials on finite sets of sites of `Q_n(c)` lying in both infinite
clusters (`killedPotential_congr_config`).

*Killed potentials with poles.* Let `f` vanish off a finite set `S` of sites of `V ∩ Q_n(c)`.
The killed potential of `f` on `V ∩ Q_n(c)` is the killed potential of `f` on the sites joined
inside `Q_n(c)` to the poles (`killedPotential_cubeSites_eq_reachSites`): on the other sites of
`V ∩ Q_n(c)` the latter vanishes, and so does its Laplacian, since such a site has no open
neighbour joined to the poles inside the cube.

## Main definitions

* `reachSites ω c n S`: the sites of `Q_n(c)` joined inside `Q_n(c)` to `S`.

## Main statements

* `reachSites_congr`, `reachSites_closeBond`: locality and bypasses.
* `exists_openAdj_of_laplacian_ne_zero`: a nonzero Laplacian off the support needs a neighbour in
  the support.
* `laplacian_eq_of_eqOn_bondsNear`, `killedPotential_congr_config`: locality of the Laplacian and
  of killed potentials.
* `killedPotential_cubeSites_eq_reachSites`: killed potentials with poles.
-/

namespace SandpileBall

variable {d : ℕ} {ω ω' : Config d}

open Classical in
/-- The sites of the cube `Q_n(c)` joined inside `Q_n(c)` to a site of `S` by an open path. -/
noncomputable def reachSites (ω : Config d) (c : Site d) (n : ℕ) (S : Finset (Site d)) :
    Finset (Site d) :=
  (siteCubeAt c n).filter fun x => ∃ y ∈ S, (openGraphIn ω (latticeCube c n)).Reachable y x

section ReachSites

variable {c x : Site d} {n : ℕ} {S : Finset (Site d)}

theorem mem_reachSites : x ∈ reachSites ω c n S ↔
    x ∈ latticeCube c n ∧ ∃ y ∈ S, (openGraphIn ω (latticeCube c n)).Reachable y x := by
  classical
  simp only [reachSites, Finset.mem_filter, mem_siteCubeAt]
  exact Iff.rfl

theorem reachSites_subset_latticeCube :
    (reachSites ω c n S : Set (Site d)) ⊆ latticeCube c n :=
  fun _ hx => (mem_reachSites.1 hx).1

/-- The sites joined to sites of the infinite cluster lie in the infinite cluster. -/
theorem coe_reachSites_subset_infiniteCluster (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) :
    (reachSites ω c n S : Set (Site d)) ⊆ infiniteCluster ω := by
  intro x hx
  obtain ⟨-, y, hy, hyx⟩ := mem_reachSites.1 hx
  exact mem_infiniteCluster_of_reachable (hyx.mono (openGraphIn_le_openGraph ω _)).symm (hS hy)

theorem mem_reachSites_of_mem (hx : x ∈ S) (hxc : x ∈ latticeCube c n) :
    x ∈ reachSites ω c n S :=
  mem_reachSites.2 ⟨hxc, x, hx, SimpleGraph.Reachable.refl _⟩

/-- An open neighbour inside the cube of a site of `reachSites ω c n S` lies in it. -/
theorem mem_reachSites_of_openAdj {y : Site d} (hx : x ∈ reachSites ω c n S)
    (hxy : OpenAdj ω x y) (hy : y ∈ latticeCube c n) : y ∈ reachSites ω c n S := by
  obtain ⟨hxc, s, hs, hsx⟩ := mem_reachSites.1 hx
  exact mem_reachSites.2 ⟨hy, s, hs, hsx.trans (SimpleGraph.Adj.reachable ⟨hxy, hxc, hy⟩)⟩

/-- **Locality.** `reachSites ω c n S` only depends on the bonds with base point in `Q_n(c)`. -/
theorem reachSites_congr (h : ∀ b ∈ bondsNear c (n : ℝ), ω b = ω' b) :
    reachSites ω c n S = reachSites ω' c n S := by
  have hG : openGraphIn ω (latticeCube c n) = openGraphIn ω' (latticeCube c n) :=
    openGraphIn_congr fun x hx i => h (x, i) (mem_bondsNear_natCast_iff.2 hx)
  ext x
  rw [mem_reachSites, mem_reachSites, hG]

/-- Closing a bond does not open bonds. -/
theorem closeBond_le (j : Bond d) (ω : Config d) :
    ∀ b, closeBond j ω b = true → ω b = true := by
  intro b hb
  by_cases hbj : b = j
  · subst hbj
    simp [closeBond] at hb
  · rwa [closeBond_apply_of_ne hbj] at hb

/-- **Bypasses inside a set.** If the endpoints of `j` are joined inside `Q` by an open path of
`ω` with `j` closed, then closing `j` does not change connectivity inside `Q`. -/
theorem reachable_openGraphIn_closeBond_iff {Q : Set (Site d)} {j : Bond d}
    (hbyp : (openGraphIn (closeBond j ω) Q).Reachable j.1 (j.1 + unitVec j.2)) {x y : Site d} :
    (openGraphIn (closeBond j ω) Q).Reachable x y ↔ (openGraphIn ω Q).Reachable x y := by
  have key : ∀ u v, (openGraphIn ω Q).Adj u v → (openGraphIn (closeBond j ω) Q).Reachable u v := by
    rintro u v ⟨⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩, hu, hv⟩
    · by_cases hj : (u, i) = j
      · subst hj
        exact hbyp
      · refine SimpleGraph.Adj.reachable ⟨⟨i, Or.inl ⟨rfl, ?_⟩⟩, hu, hv⟩
        rwa [closeBond_apply_of_ne hj]
    · by_cases hj : (v, i) = j
      · subst hj
        exact hbyp.symm
      · refine SimpleGraph.Adj.reachable ⟨⟨i, Or.inr ⟨rfl, ?_⟩⟩, hu, hv⟩
        rwa [closeBond_apply_of_ne hj]
  have hle : openGraphIn (closeBond j ω) Q ≤ openGraphIn ω Q := fun u v huv =>
    ⟨openGraph_mono (closeBond_le j ω) huv.1, huv.2⟩
  constructor
  · exact fun h => h.mono hle
  · rintro ⟨w⟩
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih => exact (key _ _ hadj).trans ih

/-- **Bypasses.** Closing a bond whose endpoints are joined inside `Q_n(c)` by an open path
avoiding it does not change `reachSites ω c n S`. -/
theorem reachSites_closeBond {j : Bond d}
    (hbyp : (openGraphIn (closeBond j ω) (latticeCube c n)).Reachable j.1 (j.1 + unitVec j.2)) :
    reachSites (closeBond j ω) c n S = reachSites ω c n S := by
  ext x
  rw [mem_reachSites, mem_reachSites]
  simp only [reachable_openGraphIn_closeBond_iff hbyp]

end ReachSites

/-! ### Locality of the Laplacian and of killed potentials -/

section Locality

variable {c x : Site d} {n : ℕ}

/-- If `w` vanishes off `D` and `L_ω w (x) ≠ 0` at a site `x ∉ D`, then `x` has an open neighbour
in `D`. -/
theorem exists_openAdj_of_laplacian_ne_zero {D : Finset (Site d)} {w : Site d → ℝ}
    (hw : ∀ y, y ∉ D → w y = 0) (hx : x ∉ D) (hL : laplacian ω w x ≠ 0) :
    ∃ y ∈ D, OpenAdj ω x y := by
  by_contra h
  push Not at h
  refine hL ((laplacian_congr (g := fun _ => (0 : ℝ)) (hw x hx) fun y hxy =>
    hw y fun hy => h y hy hxy).trans (laplacian_const ω 0 x))

/-- **Locality of the Laplacian.** Two configurations agreeing on the bonds with base point in
`Q_{n+1}(c)` have the same Laplacian of a function vanishing off `Q_n(c)`. -/
theorem laplacian_eq_of_eqOn_bondsNear {G : Type*} [AddCommGroup G] {w : Site d → G}
    (h : ∀ b ∈ bondsNear c ((n + 1 : ℕ) : ℝ), ω b = ω' b)
    (hw : ∀ y, y ∉ latticeCube c n → w y = 0) (x : Site d) :
    laplacian ω w x = laplacian ω' w x := by
  by_cases hx : x ∈ latticeCube c n
  · exact laplacian_congr_config w fun i =>
      ⟨h _ (mem_bondsNear_of_mem_latticeCube hx i).1, h _ (mem_bondsNear_of_mem_latticeCube hx i).2⟩
  · have hx0 : w x = 0 := hw x hx
    unfold laplacian
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · by_cases hy : x + unitVec i ∈ latticeCube c n
      · have hb : (x, i) ∈ bondsNear c ((n + 1 : ℕ) : ℝ) :=
          mem_bondsNear_natCast_iff.2 (by simpa using sub_unitVec_mem_latticeCube hy i)
        rw [h _ hb]
      · simp only [hx0, hw _ hy, sub_self, ite_self]
    · by_cases hy : x - unitVec i ∈ latticeCube c n
      · have hb : (x - unitVec i, i) ∈ bondsNear c ((n + 1 : ℕ) : ℝ) :=
          mem_bondsNear_natCast_iff.2 (latticeCube_mono (Nat.le_succ n) hy)
        rw [h _ hb]
      · simp only [hx0, hw _ hy, sub_self, ite_self]

/-- **Locality of killed potentials.** Let `D` be a finite set of sites of `Q_n(c)` in the
infinite clusters of `ω` and `ω'`, which agree on the bonds with base point in `Q_{n+1}(c)`.
Then `G^ω_D f = G^{ω'}_D f`. -/
theorem killedPotential_congr_config {D : Finset (Site d)}
    (hDc : (D : Set (Site d)) ⊆ latticeCube c n) (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (hD' : (D : Set (Site d)) ⊆ infiniteCluster ω')
    (h : ∀ b ∈ bondsNear c ((n + 1 : ℕ) : ℝ), ω b = ω' b) (f : Site d → ℝ) :
    killedPotential ω D f = killedPotential ω' D f :=
  eq_killedPotential hD' (fun _ hx => killedPotential_eq_zero_of_notMem f hx) fun x hx => by
    rw [← laplacian_eq_of_eqOn_bondsNear h (fun y hy =>
      killedPotential_eq_zero_of_notMem f fun hyD => hy (hDc hyD)) x,
      laplacian_killedPotential hD f hx]

/-- The killed potential on `D` only depends on the charge on `D`. -/
theorem killedPotential_congr_charge {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {f g : Site d → ℝ}
    (hfg : ∀ x ∈ D, f x = g x) : killedPotential ω D f = killedPotential ω D g :=
  eq_killedPotential hD (fun _ hx => killedPotential_eq_zero_of_notMem f hx) fun x hx => by
    rw [laplacian_killedPotential hD f hx, hfg x hx]

/-- **Killed potentials with poles.** Let `f` vanish off a finite set `S` of sites of
`V ∩ Q_n(c)`. The killed potential of `f` on `V ∩ Q_n(c)` is its killed potential on the sites
joined inside `Q_n(c)` to `S`. -/
theorem killedPotential_cubeSites_eq_reachSites {S : Finset (Site d)}
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hSc : (S : Set (Site d)) ⊆ latticeCube c n)
    {f : Site d → ℝ} (hf : ∀ x, x ∉ S → f x = 0) :
    killedPotential ω (cubeSites ω c n) f = killedPotential ω (reachSites ω c n S) f := by
  have hR := coe_reachSites_subset_infiniteCluster (c := c) (n := n) hSV
  refine (eq_killedPotential (coe_cubeSites_subset ω c n) (fun x hx =>
    killedPotential_eq_zero_of_notMem f fun hxR =>
      hx (mem_cubeSites.2 ⟨reachSites_subset_latticeCube hxR, hR hxR⟩)) fun x hx => ?_).symm
  by_cases hxR : x ∈ reachSites ω c n S
  · exact laplacian_killedPotential hR f hxR
  · have hxS : x ∉ S := fun hxS => hxR (mem_reachSites_of_mem hxS (hSc hxS))
    rw [hf x hxS]
    by_contra hL
    obtain ⟨y, hy, hxy⟩ := exists_openAdj_of_laplacian_ne_zero
      (fun y hy => killedPotential_eq_zero_of_notMem f hy) hxR hL
    exact hxR (mem_reachSites_of_openAdj hy hxy.symm (mem_cubeSites.1 hx).1)

end Locality

end SandpileBall
