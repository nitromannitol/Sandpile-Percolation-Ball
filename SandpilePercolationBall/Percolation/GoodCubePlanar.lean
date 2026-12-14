import SandpilePercolationBall.Percolation.GoodCubeRooted
import Rigidity.Proofs.Percolation.PlanarBoxCluster
import Rigidity.Proofs.Percolation.PlanarMesh
import Rigidity.Proofs.Percolation.PlanarMeshProbability

/-!
# Rooted planar cubes with an exponential tail

In supercritical bond percolation on `ℤ²`, in the encoding of Lattice-Probability, the cube
`z + [-N, N]²` is rooted at displacement `a = ⌊N/30⌋` (`IsRootedCubeLP`) outside an event of
probability at most `A (N + 1)² exp(-κ N)` (`exists_rootedCubeLP_bound_two`).

The root is a site of the crossing cluster of the cube. Two events fail with exponentially small
probability, by Kesten's rectangle crossing estimate: the cube has a unique crossing cluster
(`Rigidity.Percolation.unique_crossing_cluster_failure_bound`), and every strip of width `⌊N/30⌋`
of the cube has an open crossing in each direction
(`Rigidity.Percolation.stripCrossings_failure_bound`). On both events, an open path of the cube
whose endpoints differ by more than the strip width in some coordinate crosses a strip
transversally, and so joins the crossing cluster
(`Rigidity.Percolation.mem_crossingCluster_of_displacement`). The width of the strips is
proportional to `N`, so the rate is exponential in `N`.
-/

namespace SandpileBall

/-- If every strip of width `w` of the planar cube `z + [-N, N]²` has an open crossing in each
direction, and some open cluster of the cube crosses it, then the cube is rooted at
displacement `w`. -/
theorem isRootedCubeLP_of_stripCrossings {ω : LatticeProb.Percolation.Configuration 2}
    {z : LatticeProb.Percolation.Vertex 2} {N w : ℕ}
    (hmesh : Rigidity.Percolation.HasStripCrossings ω z N w)
    (hV : ∃ V, Rigidity.Percolation.IsCrossingCluster ω z N V) :
    IsRootedCubeLP ω z N w := by
  obtain ⟨V, hV⟩ := hV
  obtain ⟨⟨c, hc, rfl⟩, hcross⟩ := id hV
  refine ⟨c, hc, fun i => ?_, fun i => ?_, fun x hx y hxy k hk => ?_⟩
  · obtain ⟨y, hy, hyi⟩ := (hcross i).1
    exact ⟨y, (Rigidity.Percolation.reachIn_of_reachable_openIn hc hy).end_mem, hy, hyi⟩
  · obtain ⟨y, hy, hyi⟩ := (hcross i).2
    exact ⟨y, (Rigidity.Percolation.reachIn_of_reachable_openIn hc hy).end_mem, hy, hyi⟩
  · rw [abs_sub_comm] at hk
    exact Rigidity.Percolation.mem_crossingCluster_of_displacement hmesh hV
      (Rigidity.Percolation.reachIn_of_reachable_openIn hx hxy) hk

/-- **Rooted planar cubes.** In supercritical bond percolation on `ℤ²`, the cube `z + [-N, N]²`
fails to be rooted at displacement `a = ⌊N/30⌋` with probability at most
`A (N + 1)^k exp(-κ N)`, uniformly in `z`. -/
theorem exists_rootedCubeLP_bound_two {p : unitInterval}
    (hpc : LatticeProb.Percolation.criticalProbability 2 < (p : ℝ)) :
    ∃ (A κ : ℝ) (k N₀ : ℕ), 0 ≤ A ∧ 0 < κ ∧
      ∀ (z : LatticeProb.Percolation.Vertex 2) (N : ℕ), N₀ ≤ N →
        ∃ a : ℤ, 0 ≤ a ∧ 10 * (2 : ℤ) * a < N ∧
          LatticeProb.Percolation.latticeBondLaw 2 p {ω | ¬ IsRootedCubeLP ω z N a} ≤
            ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N))) := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hmesh⟩ := Rigidity.Percolation.stripCrossings_failure_bound p hpc
  obtain ⟨C₂, c₂, hC₂, hc₂, hclust⟩ :=
    Rigidity.Percolation.unique_crossing_cluster_failure_bound p hpc
  obtain ⟨κ, hκ, hκ₁, hκ₂⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ c₁ / 30 ∧ κ ≤ c₂ :=
    ⟨min (c₁ / 30) c₂, lt_min (by positivity) hc₂, min_le_left _ _, min_le_right _ _⟩
  refine ⟨8 * C₁ * Real.exp c₁ + 2 * C₂, κ, 2, 1, by positivity, hκ,
    fun z N hN => ⟨((N / 30 : ℕ) : ℤ), by positivity, by omega, ?_⟩⟩
  have hsub : {ω | ¬ IsRootedCubeLP ω z N ((N / 30 : ℕ) : ℤ)} ⊆
      {ω | ¬ Rigidity.Percolation.HasStripCrossings ω z N (N / 30)} ∪
        {ω | ¬ ∃! V, Rigidity.Percolation.IsCrossingCluster ω z N V} := by
    intro ω hω
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hω (isRootedCubeLP_of_stripCrossings h.1 h.2.exists)
  refine (MeasureTheory.measure_mono hsub).trans <| (MeasureTheory.measure_union_le _ _).trans <|
    (add_le_add (hmesh z N (N / 30)) (hclust z N)).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcast₁ : ((2 * (2 * N + 1) : ℕ) : ℝ) = 2 * (2 * (N : ℝ) + 1) := by push_cast; ring
  have hcast₂ : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
  rw [hcast₁, hcast₂]
  have hX : (0 : ℝ) ≤ N := N.cast_nonneg
  have hN30 : (N : ℝ) ≤ 30 * ((N / 30 : ℕ) : ℝ) + 30 := by
    have h : N ≤ 30 * (N / 30) + 30 := by omega
    exact_mod_cast h
  have hrate₁ : κ * N ≤ c₁ * ((N / 30 : ℕ) : ℝ) + c₁ :=
    calc κ * N ≤ c₁ / 30 * N := mul_le_mul_of_nonneg_right hκ₁ hX
      _ ≤ c₁ / 30 * (30 * ((N / 30 : ℕ) : ℝ) + 30) :=
        mul_le_mul_of_nonneg_left hN30 (by positivity)
      _ = c₁ * ((N / 30 : ℕ) : ℝ) + c₁ := by ring
  have hrate₂ : κ * N ≤ c₂ * (2 * N) := by nlinarith
  have he₁ : Real.exp (-(c₁ * ((N / 30 : ℕ) : ℝ))) ≤ Real.exp c₁ * Real.exp (-(κ * N)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have he₂ : Real.exp (-(c₂ * (2 * N))) ≤ Real.exp (-(κ * N)) :=
    Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ 2 * (2 * (N : ℝ) + 1) * (C₁ * (2 * N + 1) * (Real.exp c₁ * Real.exp (-(κ * N)))) +
          C₂ * (2 * N + 1) * Real.exp (-(κ * N)) := by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left he₂ (by positivity))
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he₁ (by positivity))
          (by positivity)
    _ = 2 * (2 * (N : ℝ) + 1) * (2 * N + 1) * (C₁ * Real.exp c₁ * Real.exp (-(κ * N))) +
          (2 * N + 1) * (C₂ * Real.exp (-(κ * N))) := by ring
    _ ≤ 8 * ((N : ℝ) + 1) ^ 2 * (C₁ * Real.exp c₁ * Real.exp (-(κ * N))) +
          2 * ((N : ℝ) + 1) ^ 2 * (C₂ * Real.exp (-(κ * N))) := by
        refine add_le_add (mul_le_mul_of_nonneg_right ?_ (by positivity))
          (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> nlinarith
    _ = _ := by ring

end SandpileBall
