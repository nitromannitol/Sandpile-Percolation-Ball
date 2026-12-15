import SandpilePercolationBall.LocalDensity.ReachSites
import SandpilePercolationBall.Green.DeletionDrop

/-!
# Local harmonic extensions of the coordinates

Fix a vertex `x` of the infinite cluster `V`, a radius `n`, and let `D` be the set of sites of
the cube `Q_n(x)` joined to `x` inside it by an open path. For a coordinate `l`, the local
extension `H` is the function equal to `X_l(y) = y_l` off `D` and harmonic on `D`. It depends only
on the bonds with base point in `Q_{n+1}(x)` (`localExtension_congr`).

If `e = (x, i)` is an open bond whose endpoints are joined inside `Q_n(x)` by an open path not
using `e`, then closing `e` does not decrease the drop of `H` across `e`
(`abs_bondDiff_localExtension_le`). This is the argument in the proof of Lemma 6.9(c).
-/

namespace SandpileBall

variable {d : ℕ} {ω ω' : Config d}

/-- The function equal to the coordinate `X_l(y) = y_l` off the set `D` of sites of `Q_n(x)`
joined to `x` inside `Q_n(x)`, and harmonic on `D`. -/
noncomputable def localExtension (ω : Config d) (x : Site d) (n : ℕ) (l : Fin d) :
    Site d → ℝ :=
  fun y => (y l : ℝ) -
    killedPotential ω (reachSites ω x n {x}) (laplacian ω fun y => (y l : ℝ)) y

variable {x y : Site d} {n : ℕ} {l : Fin d}

/-- The local extension is the coordinate off the component. -/
theorem localExtension_eq_of_notMem (hy : y ∉ reachSites ω x n {x}) :
    localExtension ω x n l y = y l := by
  simp only [localExtension, killedPotential_eq_zero_of_notMem _ hy, sub_zero]

/-- The component of a site of the infinite cluster lies in the infinite cluster. -/
theorem coe_reachSites_singleton_subset (hx : x ∈ infiniteCluster ω) :
    (reachSites ω x n {x} : Set (Site d)) ⊆ infiniteCluster ω :=
  coe_reachSites_subset_infiniteCluster (by simpa using hx)

/-- The local extension is harmonic on the component. -/
theorem laplacian_localExtension (hx : x ∈ infiniteCluster ω) (hy : y ∈ reachSites ω x n {x}) :
    laplacian ω (localExtension ω x n l) y = 0 := by
  have h := laplacian_sub_apply ω (fun y => (y l : ℝ))
    (killedPotential ω (reachSites ω x n {x}) (laplacian ω fun y => (y l : ℝ))) y
  rw [laplacian_killedPotential (coe_reachSites_singleton_subset hx) _ hy, sub_self] at h
  exact h

/-- **Locality.** If `x` lies in the infinite clusters of `ω` and `ω'`, which agree on the bonds
with base point in `Q_{n+1}(x)`, the local extensions agree. -/
theorem localExtension_congr (hx : x ∈ infiniteCluster ω) (hx' : x ∈ infiniteCluster ω')
    (h : ∀ b ∈ bondsNear x ((n + 1 : ℕ) : ℝ), ω b = ω' b) :
    localExtension ω x n l = localExtension ω' x n l := by
  have hR : reachSites ω x n {x} = reachSites ω' x n {x} := reachSites_congr fun b hb =>
    h b (mem_bondsNear_natCast_iff.2 (latticeCube_mono (Nat.le_succ n)
      (mem_bondsNear_natCast_iff.1 hb)))
  have hD := coe_reachSites_singleton_subset (n := n) hx
  have hD' := coe_reachSites_singleton_subset (n := n) hx'
  rw [hR] at hD
  have hK : killedPotential ω (reachSites ω x n {x}) (laplacian ω fun y => (y l : ℝ)) =
      killedPotential ω' (reachSites ω' x n {x}) (laplacian ω' fun y => (y l : ℝ)) := by
    rw [hR, killedPotential_congr_config (reachSites_subset_latticeCube) hD hD' h]
    refine killedPotential_congr_charge hD' fun y hy => ?_
    have hyc := reachSites_subset_latticeCube hy
    exact laplacian_congr_config _ fun i =>
      ⟨h _ (mem_bondsNear_of_mem_latticeCube hyc i).1,
        h _ (mem_bondsNear_of_mem_latticeCube hyc i).2⟩
  funext y
  simp only [localExtension, hK]

/-- **Closing a bond does not decrease the drop of the local extension.** Let `e = (x, i)` be an
open bond of `ω` with `x` in the infinite cluster, `n ≥ 1`, and let the endpoints of `e` be joined
inside `Q_n(x)` by an open path of `ω` with `e` closed. If `x` lies in the infinite cluster of
`ω'`, and `ω'` agrees with `ω` with `e` closed on the bonds with base point in `Q_{n+1}(x)`, then
`|D_e H^ω| ≤ |D_e H^{ω'}|` for the local extensions of each coordinate. -/
theorem abs_bondDiff_localExtension_le {e : Bond d} (hx : e.1 ∈ infiniteCluster ω)
    (he : ω e = true) (hn : 1 ≤ n)
    (hbyp : (openGraphIn (closeBond e ω) (latticeCube e.1 n)).Reachable e.1 (e.1 + unitVec e.2))
    (hx' : e.1 ∈ infiniteCluster ω')
    (h : ∀ b ∈ bondsNear e.1 ((n + 1 : ℕ) : ℝ), ω' b = closeBond e ω b) (l : Fin d) :
    |bondDiff (localExtension ω e.1 n l) e| ≤ |bondDiff (localExtension ω' e.1 n l) e| := by
  have hV : infiniteCluster (closeBond e ω) = infiniteCluster ω :=
    infiniteCluster_eq_of_bypass (ω₀ := closeBond e ω) (S := {e}) (fun _ hb => hb)
      (closeBond_le e ω) (fun b hb => closeBond_apply_of_ne hb ω) fun b hb => by
        rw [Set.mem_singleton_iff.1 hb]
        exact hbyp.mono (openGraphIn_le_openGraph _ _)
  have hx'' : e.1 ∈ infiniteCluster (closeBond e ω) := hV ▸ hx
  rw [localExtension_congr hx' hx'' h]
  have hR : reachSites (closeBond e ω) e.1 n {e.1} = reachSites ω e.1 n {e.1} :=
    reachSites_closeBond hbyp
  have hDV := coe_reachSites_singleton_subset (n := n) hx
  have he₁ : e.1 ∈ reachSites ω e.1 n {e.1} :=
    mem_reachSites_of_mem (Finset.mem_singleton_self _) (center_mem_latticeCube _ _)
  have he₂ : e.1 + unitVec e.2 ∈ reachSites ω e.1 n {e.1} :=
    mem_reachSites_of_openAdj he₁ ⟨e.2, Or.inl ⟨rfl, he⟩⟩
      (latticeCube_mono hn (add_unitVec_mem_latticeCube (center_mem_latticeCube e.1 0) e.2))
  refine deletion_drop_ge hDV he₁ he₂ he (by simp [closeBond])
    (fun j hj => closeBond_apply_of_ne hj ω) (fun y hy => ?_) fun y hy => ?_
  · rw [localExtension_eq_of_notMem (hR ▸ hy), localExtension_eq_of_notMem hy]
  · rw [laplacian_localExtension hx'' (hR ▸ hy), laplacian_localExtension hx hy]

end SandpileBall
