import SandpilePercolationBall.LocalDensity.MedianClaimLiftMeas
import SandpilePercolationBall.LocalDensity.MedianClaimBounds
import SandpilePercolationBall.LocalDensity.AssemblyTangent
import SandpilePercolationBall.LocalDensity.ChildComparisonHarmonic

/-!
# The good configurations of the median claim

Fix a cube `J = cube b L`, a scale `k`, a direction `j`, a finite net `𝒩` of smooth functions,
a label scale `τ`, a label bound `B` and tolerances `ε₄, δ > 0`. At the parent radius `l`:

* `liftGood`: for every harmonic polynomial `H` of a cell (net member `G ∈ 𝒩`, cell centre `X`,
  labels `|λ| ≤ B`), the solution of `L u = 0` on `V ∩ B_{(d+3) l}` with exterior values
  `l² H(· / l)` (`tangentSolution`) is within `ε₄ l²` of `l² H(· / l)` everywhere. It is harmonic
  at the cluster sites of norm less than `(d + 3) l`
  (`laplacian_tangentSolution_zero_of_norm_lt`).
* `anchorGood`: every child centre `z` of every row in the direction `j` has a site of the
  infinite cluster within distance `δ l`.

Both events are measurable (`measurable_tangentSolution`, `measurableSet_mem_infiniteCluster`).
Under the Green function and density inputs, almost surely both hold for all large `l`: the first
by the comparison with the lifts of harmonic polynomials at the origin
(`eventually_abs_tangentSolution_sub_sub_mul_torsion_le` with `t = 0`; off the domain the solution
equals its exterior values), the second by the density of the cluster at linear scale.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- The solution of `L u = 0` on `V ∩ B_{R ρ}` with exterior values `R² P(· / R)` is harmonic at
the cluster sites of norm less than `R ρ`. -/
theorem laplacian_tangentSolution_zero_of_norm_lt {ω : Config d} {ρ R : ℝ} {P : Space d → ℝ}
    {x : Site d} (hx : x ∈ infiniteCluster ω) (hxR : ‖toEuclidean x‖ < R * ρ) :
    laplacian ω (tangentSolution ω 0 ρ P 0 R) x = 0 := by
  have hmem : x ∈ clusterBallAt ω (R • (0 : Space d)) (R * ρ) :=
    mem_clusterBallAt.2 ⟨by rwa [smul_zero, dist_zero_right], hx⟩
  exact laplacian_dirichletSolution (clusterBallAt_subset ω _ _) _ _ hmem

/-- The event that the solutions with exterior values `l² H(· / l)` of all harmonic polynomials
`H` of the cells are within `ε₄ l²` of `l² H(· / l)`. -/
def liftGood (𝒩 : Finset (Space d → ℝ)) (b : Fin d → ℝ) (L : ℝ) (k : ℕ) (τ : ℝ) (B : ℕ)
    (ε₄ : ℝ) (l : ℕ) : Set (Config d) :=
  {ω | ∀ G ∈ 𝒩, ∀ (i : Fin d → Fin (cellCount L k)) (lab : Fin d → ℤ), (∀ t, |lab t| ≤ B) →
    ∀ x : Site d, |tangentSolution ω 0 (d + 3) (cellHarmonic G (cellCenter b k i) τ lab) 0 l x -
      (l : ℝ) ^ 2 * cellHarmonic G (cellCenter b k i) τ lab ((l : ℝ)⁻¹ • toEuclidean x)| ≤
        ε₄ * (l : ℝ) ^ 2}

/-- The event that every child centre has a site of the infinite cluster within `δ l`. -/
def anchorGood (b : Fin d → ℝ) (L : ℝ) (k : ℕ) (j : Fin d) (δ : ℝ) (l : ℕ) : Set (Config d) :=
  {ω | ∀ (row : {i : Fin d // i ≠ j} → Fin (cellCount L k)) (t : Fin (cellCount L k)),
    ∃ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean (childCentre b k j row l t)) ≤
      δ * l}

theorem measurableSet_liftGood (𝒩 : Finset (Space d → ℝ)) (b : Fin d → ℝ) (L : ℝ) (k : ℕ)
    (τ : ℝ) (B : ℕ) (ε₄ : ℝ) (l : ℕ) : MeasurableSet (liftGood 𝒩 b L k τ B ε₄ l) := by
  have e : liftGood 𝒩 b L k τ B ε₄ l = ⋂ G ∈ 𝒩, ⋂ (i : Fin d → Fin (cellCount L k)),
      ⋂ (lab : Fin d → ℤ), ⋂ (_ : ∀ t, |lab t| ≤ B), ⋂ x : Site d,
        {ω | |tangentSolution ω 0 (d + 3) (cellHarmonic G (cellCenter b k i) τ lab) 0 l x -
          (l : ℝ) ^ 2 * cellHarmonic G (cellCenter b k i) τ lab ((l : ℝ)⁻¹ • toEuclidean x)| ≤
            ε₄ * (l : ℝ) ^ 2} := by
    ext ω
    simp only [liftGood, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  refine Finset.measurableSet_biInter _ fun G _ => .iInter fun i => .iInter fun lab =>
    .iInter fun _ => .iInter fun x => measurableSet_le ?_ measurable_const
  exact continuous_abs.measurable.comp ((measurable_tangentSolution _ _ _ _ _ x).sub
    measurable_const)

theorem measurableSet_anchorGood (b : Fin d → ℝ) (L : ℝ) (k : ℕ) (j : Fin d) (δ : ℝ) (l : ℕ) :
    MeasurableSet (anchorGood b L k j δ l) := by
  have e : anchorGood b L k j δ l = ⋂ (row : {i : Fin d // i ≠ j} → Fin (cellCount L k)),
      ⋂ (t : Fin (cellCount L k)), ⋃ y : Site d, ({ω : Config d | y ∈ infiniteCluster ω} ∩
        {_ω | dist (toEuclidean y) (toEuclidean (childCentre b k j row l t)) ≤ δ * l}) := by
    ext ω
    simp only [anchorGood, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_inter_iff]
  rw [e]
  exact .iInter fun row => .iInter fun t => .iUnion fun y =>
    (measurableSet_mem_infiniteCluster y).inter (MeasurableSet.const _)

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)

include hd hθ hκ hgreen hdens in
/-- **The lifts are good for all large radii**, almost surely. -/
theorem ae_eventually_mem_liftGood {𝒩 : Finset (Space d → ℝ)}
    (h𝒩 : ∀ G ∈ 𝒩, ContDiff ℝ 2 G) (b : Fin d → ℝ) (L : ℝ) (k : ℕ) (τ : ℝ) (B : ℕ) {ε₄ : ℝ}
    (hε₄ : 0 < ε₄) :
    ∀ᵐ ω ∂percolation d p, ∀ᶠ l in atTop, ω ∈ liftGood 𝒩 b L k τ B ε₄ l := by
  filter_upwards [hgreen, hdens] with ω hg hd'
  set labs : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B
  have key : ∀ q ∈ 𝒩 ×ˢ ((Finset.univ : Finset (Fin d → Fin (cellCount L k))) ×ˢ labs),
      ∀ᶠ l : ℕ in atTop, ∀ x : Site d,
        |tangentSolution ω 0 (d + 3) (cellHarmonic q.1 (cellCenter b k q.2.1) τ q.2.2) 0 l x -
          (l : ℝ) ^ 2 * cellHarmonic q.1 (cellCenter b k q.2.1) τ q.2.2
            ((l : ℝ)⁻¹ • toEuclidean x)| ≤ ε₄ * (l : ℝ) ^ 2 := by
    rintro ⟨G, i, lab⟩ hq
    have hG : G ∈ 𝒩 := (Finset.mem_product.1 hq).1
    have hH := isHarmonicQuadratic_cellHarmonic (h𝒩 G hG) (cellCenter b k i) τ lab
    filter_upwards [eventually_abs_tangentSolution_sub_sub_mul_torsion_le hd (mul_pos hθ hκ) hθ
      hg hd' 0 (by positivity : (0 : ℝ) < d + 3) hH 0 (R := fun l : ℕ => (l : ℝ))
      tendsto_natCast_atTop_atTop hε₄] with l hl x
    by_cases hx : x ∈ clusterBallAt ω ((l : ℝ) • (0 : Space d)) (l * (d + 3))
    · have h := hl x hx
      simp only [zero_mul, sub_zero] at h
      exact h
    · rw [tangentSolution, dirichletSolution_of_notMem _ _ hx, sub_self, abs_zero]
      positivity
  filter_upwards [(Filter.eventually_all_finset _).2 key] with l hl G hG i lab hlab x
  exact hl ⟨G, i, lab⟩ (Finset.mem_product.2 ⟨hG, Finset.mem_product.2 ⟨Finset.mem_univ _,
    Fintype.mem_piFinset.2 fun t => Finset.mem_Icc.2 (abs_le.1 (hlab t))⟩⟩) x

include hθ hdens in
/-- **The anchors are good for all large radii**, almost surely. -/
theorem ae_eventually_mem_anchorGood {b : Fin d → ℝ} {L : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (hk : 0 < k) (j : Fin d) {R₀ : ℝ} (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂percolation d p, ∀ᶠ l in atTop, ω ∈ anchorGood b L k j δ l := by
  filter_upwards [hdens] with ω hω
  filter_upwards [hω.eventually_exists_mem_infiniteCluster_dist_le hθ (R₀ + 1) hδ,
    eventually_ge_atTop (d + cellCount L k)] with l hl hl' row t
  refine hl _ ((norm_childCentre_le hL hk hR t).trans ?_)
  have h : ((d + cellCount L k : ℕ) : ℝ) ≤ l := by exact_mod_cast hl'
  push_cast at h
  have e : (R₀ + 1) * (l : ℝ) = R₀ * l + l := by ring
  linarith

end SandpileBall
