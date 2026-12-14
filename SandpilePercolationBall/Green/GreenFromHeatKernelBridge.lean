import SandpilePercolationBall.Percolation.DarioGu
import SandpilePercolationBall.Percolation.GoodCubeBridge
import SandpilePercolationBall.Percolation.Laplacian
import Rigidity.Proofs.Partition.Uniqueness
import PercolationClusterHomogenization.Proofs.Lattice.Divergence

/-!
# Green columns of the vendored formalizations as Green functions of Dario and Gu

Through the encoding `toLatticeConfig` of `Percolation/GoodCubeBridge.lean`, a Green column of the
vendored formalizations (`LatticeProb.Percolation.IsGreenColumn`), a function on the unique
infinite open component, gives, once extended by zero to `ℤ^d`, a Green function of Dario and Gu
in the sense of `IsDarioGuGreenFunction` (`green_isDarioGuGreenFunction_extend`).

* **The cluster.** Under `toLatticeConfig ω`, the unique infinite open component is the infinite
  cluster `infiniteCluster ω` (`green_mem_uniqueInfiniteComponent_iff`), and it exists almost
  surely in the supercritical regime (`green_ae_hasUniqueInfiniteOpenComponent`).
* **The operator.** On the component, the Laplacian `laplacian ω` of the extension is minus the
  neighbour sum `componentLaplacian` (`green_laplacian_extend`): both sum over the open bonds at
  the site, with opposite signs.
* **Infinity.** The conditions at infinity of a Green column (`|g(x)| ≤ ε |x|`, respectively
  `|g(x)| ≤ ε`, for `|x| ≥ R`) give the cofinite limits of `IsDarioGuGreenFunction`, since a
  Euclidean ball contains finitely many sites (`green_finite_norm_lt`).
-/

namespace SandpileBall

open MeasureTheory Filter Topology

variable {d : ℕ}

/-! ### Open bonds at a site -/

/-- `x` and `x + eᵢ` are joined by an open bond exactly when the bond `(x, i)` is open. -/
theorem green_openAdj_add_unitVec_iff {ω : Config d} {x : Site d} {i : Fin d} :
    OpenAdj ω x (x + unitVec i) ↔ ω (x, i) = true := by
  refine ⟨fun h => ?_, openAdj_add_unitVec⟩
  obtain ⟨j, ⟨h1, h2⟩ | ⟨h1, -⟩⟩ := h
  · have hi := congrFun h1 i
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same, Pi.single_apply, add_right_inj] at hi
    split_ifs at hi with hij
    · rw [hij]
      exact h2
    · exact absurd hi one_ne_zero
  · have hi := congrFun h1 i
    simp only [Pi.add_apply, unitVec, Pi.single_eq_same, Pi.single_apply] at hi
    split_ifs at hi <;> omega

/-- `x` and `x - eᵢ` are joined by an open bond exactly when the bond `(x - eᵢ, i)` is open. -/
theorem green_openAdj_sub_unitVec_iff {ω : Config d} {x : Site d} {i : Fin d} :
    OpenAdj ω x (x - unitVec i) ↔ ω (x - unitVec i, i) = true := by
  refine ⟨fun h => ?_, openAdj_sub_unitVec⟩
  obtain ⟨j, ⟨h1, -⟩ | ⟨h1, h2⟩⟩ := h
  · have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same, Pi.single_apply] at hi
    split_ifs at hi <;> omega
  · have hi := congrFun h1 i
    simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same, Pi.single_apply] at hi
    split_ifs at hi with hij
    · subst hij
      exact h2
    · omega

/-! ### The Laplacian on the component -/

/-- On an open component of the transported configuration, the Laplacian of the extension by zero
of `g` is minus the neighbour sum of `g`. -/
theorem green_laplacian_extend [NeZero d] {ω : Config d}
    (C : LatticeProb.Percolation.OpenComponent (toLatticeConfig ω)) (g : C → ℝ) {x : Site d}
    (hx : x ∈ C.supp) :
    laplacian ω (Rigidity.Section3.extend C g) x =
      -LatticeProb.Percolation.componentLaplacian C g ⟨x, hx⟩ := by
  rw [Rigidity.Proofs.S3.componentLaplacian_eq_sum_lattice C g x hx,
    Rigidity.Proofs.S3.sum_lattice_neighborFinset_eq_nbrSum, LatticeProb.nbrSum, laplacian,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).Adj x
      (x + LatticeProb.unit i) ↔ ω (x, i) = true :=
    (latticeOpenGraph_adj_toLatticeConfig_iff ω _ _).trans green_openAdj_add_unitVec_iff
  have h2 : (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).Adj x
      (x - LatticeProb.unit i) ↔ ω (x - unitVec i, i) = true :=
    (latticeOpenGraph_adj_toLatticeConfig_iff ω _ _).trans green_openAdj_sub_unitVec_iff
  have hu : LatticeProb.unit i = unitVec i := rfl
  simp only [h1, h2]
  by_cases ha : ω (x, i) = true <;> by_cases hb : ω (x - unitVec i, i) = true <;>
    simp only [ha, hb, hu, Bool.false_eq_true, ↓reduceIte] <;> ring

/-! ### The cluster -/

/-- Under the encoding, the unique infinite open component is the infinite cluster. -/
theorem green_mem_uniqueInfiniteComponent_iff {ω : Config d}
    (h : LatticeProb.Percolation.HasUniqueInfiniteOpenComponent (toLatticeConfig ω)) (x : Site d) :
    x ∈ (LatticeProb.Percolation.uniqueInfiniteComponent h).supp ↔ x ∈ infiniteCluster ω := by
  have hsupp : ((openGraph ω).connectedComponentMk x).supp = cluster ω x := by
    ext y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact SimpleGraph.reachable_comm
  rw [LatticeProb.Percolation.mem_uniqueInfiniteComponent_iff]
  simp only [LatticeProb.Percolation.infiniteComponentEvent, Set.mem_ofPred_eq, infiniteCluster]
  rw [latticeOpenGraph_toLatticeConfig, hsupp]

/-- **Uniqueness of the infinite cluster**, in our encoding: in the supercritical regime, the
transported configuration almost surely has a unique infinite open component. -/
theorem green_ae_hasUniqueInfiniteOpenComponent [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) :
    ∀ᵐ ω ∂percolation d p,
      LatticeProb.Percolation.HasUniqueInfiniteOpenComponent (toLatticeConfig ω) := by
  have h := Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent hd (lpCriticalProbability_lt hpc)
  rw [← map_toLatticeConfig_percolation] at h
  exact ae_of_ae_map toLatticeConfig.measurable.aemeasurable h

/-! ### Euclidean balls -/

/-- The embedding of the vendored formalizations is `toEuclidean`. -/
theorem green_latticeEuclideanEmbedding_eq (x : Site d) :
    LatticeProb.Percolation.latticeEuclideanEmbedding x = toEuclidean x := rfl

/-- A Euclidean ball contains finitely many sites. -/
theorem green_finite_norm_lt (R : ℝ) : {x : Site d | ‖toEuclidean x‖ < R}.Finite := by
  refine (LatticeProb.Percolation.finite_latticeEuclideanBall 0 R).subset fun x hx => ?_
  simp only [Set.mem_ofPred_eq, green_latticeEuclideanEmbedding_eq, toEuclidean_zero,
    dist_zero_right] at hx ⊢
  exact hx

/-- If `f` is eventually small outside Euclidean balls, it tends to `0` along the cofinite filter
on a set of sites. -/
theorem green_tendsto_cofinite_of_forall {S : Set (Site d)} {f : S → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : S, R ≤ ‖toEuclidean (x : Site d)‖ → |f x| ≤ ε) :
    Tendsto f cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
  refine Filter.eventually_cofinite.2 (((green_finite_norm_lt R).preimage
    Subtype.val_injective.injOn).subset fun x hx => ?_)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hx
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_contra hR'
  linarith [hR x (not_lt.1 hR')]

/-! ### Green columns -/

/-- **A Green column is a Green function of Dario and Gu.** Extended by zero to `ℤ^d`, a Green
column with pole `y` on an open component of the transported configuration whose sites are those
of the infinite cluster is a Green function of Dario and Gu with pole `y`. -/
theorem green_isDarioGuGreenFunction_extend [NeZero d] (hd : 2 ≤ d) {ω : Config d}
    {C : LatticeProb.Percolation.OpenComponent (toLatticeConfig ω)}
    (hC : ∀ x, x ∈ C.supp ↔ x ∈ infiniteCluster ω) {y : Site d} (hy : y ∈ C.supp) {g : C → ℝ}
    (hg : LatticeProb.Percolation.IsGreenColumn d hd C ⟨y, hy⟩ g) :
    IsDarioGuGreenFunction ω y (Rigidity.Section3.extend C g) := by
  have hext : ∀ (x : Site d) (hx : x ∈ C.supp), Rigidity.Section3.extend C g x = g ⟨x, hx⟩ :=
    fun x hx => by simp only [Rigidity.Section3.extend, hx, ↓reduceDIte]
  have hmem : ∀ x : infiniteCluster ω, (x : Site d) ∈ C.supp := fun x => (hC x).2 x.2
  refine ⟨fun x hx => ?_, ?_⟩
  · have hxC := (hC x).2 hx
    rw [green_laplacian_extend C g hxC, hg.1 ⟨x, hxC⟩]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp [hxy]
  split_ifs with hd2
  · obtain ⟨hgy, hsub⟩ := hg.2.1 hd2
    refine ⟨(hext y hy).trans hgy, green_tendsto_cofinite_of_forall fun ε hε => ?_⟩
    obtain ⟨R, hR, hgR⟩ := hsub ε hε
    refine ⟨R, fun x hx => ?_⟩
    have hx0 : 0 < ‖toEuclidean (x : Site d)‖ := hR.trans_le hx
    rw [hext x (hmem x), abs_div, abs_norm, div_le_iff₀ hx0]
    exact hgR ⟨x, hmem x⟩ hx
  · refine green_tendsto_cofinite_of_forall fun ε hε => ?_
    obtain ⟨R, -, hgR⟩ := hg.2.2 (by omega) ε hε
    refine ⟨R, fun x hx => ?_⟩
    rw [hext x (hmem x)]
    exact hgR ⟨x, hmem x⟩ hx

end SandpileBall
