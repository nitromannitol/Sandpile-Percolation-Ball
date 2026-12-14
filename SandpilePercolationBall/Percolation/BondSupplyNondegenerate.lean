import SandpilePercolationBall.Percolation.BondSupplyPerturb
import SandpilePercolationBall.Percolation.BondSupplySymmetry

/-!
# Bonds pairing nontrivially with two directions

Section 5 of the proof, "A supply of bonds", step F4(a): for any two nonzero vectors `v, w` and
any orientation `i`, with positive probability the bond `(0, i)` is open, the origin lies in the
infinite cluster, the bond has a bypass of bounded length, and its drop `ξ` satisfies
`⟪v, ξ⟫ ≠ 0` and `⟪w, ξ⟫ ≠ 0` (`exists_measure_supplyEvent_inner_ne_zero`).

* The supports of the drops in the various orientations are images of each other under
  permutations of the coordinates (`mem_dropSupport_permSpace`), so every support `𝔖_i`
  contains a nonzero point (`exists_mem_dropSupport_ne_zero`).
* By the deletion argument (`exists_perturb_mem_dropSupport`), `𝔖_i` is not contained in a
  hyperplane (`exists_mem_dropSupport_inner_ne_zero_of_ne`), nor in the union of two
  hyperplanes (`exists_mem_dropSupport_inner_ne_zero_and`).

## Main definitions

* `supplyEvent i U B`: the bond `(0, i)` is open, the origin lies in the infinite cluster, the
  bond has a bypass of length at most `B`, and its drop lies in `U`.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Permutations of the coordinates -/

/-- **The supports are permuted with the coordinates.** If `a ∈ 𝔖_i` and `σ` is a permutation of
the coordinates, then `σ a ∈ 𝔖_{σ i}`. -/
theorem mem_dropSupport_permSpace (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : ClusterDensityEstimate d p)
    (hgreen : GreenFunctionEstimate d p κ) (σ : Equiv.Perm (Fin d)) {i : Fin d} {a : Space d}
    (ha : a ∈ dropSupport p i) : permSpace σ a ∈ dropSupport p (σ i) := by
  intro ε hε
  have hU := ae_coordinateLiftsUnique hd hκ hgood hdens hgreen
  have hmp := measurePreserving_permConfig p σ
  set G := {ω : Config d | (CoordinateLiftsUnique ω ∧ ∃ Φ, IsCoordinateLift ω 0 Φ) ∧
    CoordinateLiftsUnique (permConfig σ ω)}
  have hG : percolation d p Gᶜ = 0 := by
    have h := hU.and (hmp.quasiMeasurePreserving.ae hU)
    exact ae_iff.1 (h.mono fun ω hω => ⟨hω.1, hω.2.1⟩)
  have hsub : dropEvent i (ball a ε) ∩ G ⊆
      permConfig σ ⁻¹' dropEvent (σ i) (ball (permSpace σ a) ε) := by
    rintro ω ⟨⟨hω0, hx₀, hξ⟩, ⟨hU₁, Φ, hΦ⟩, hU₂⟩
    have hy₀ : (0 : Site d) + unitVec i ∈ infiniteCluster ω :=
      mem_infiniteCluster_of_openAdj hx₀ ⟨i, Or.inl ⟨rfl, hω0⟩⟩
    have hΨ := hΦ.permConfig (σ := σ)
    rw [permSite_zero] at hΨ
    have hx₀' : (0 : Site d) ∈ infiniteCluster (permConfig σ ω) := by
      simpa only [permSite_zero] using (mem_infiniteCluster_permConfig (σ := σ)).2 hx₀
    have hu : permSite σ ((0 : Site d) + unitVec i) = 0 + unitVec (σ i) := by
      rw [permSite_add, permSite_zero, permSite_unitVec]
    have hy₀' : (0 : Site d) + unitVec (σ i) ∈ infiniteCluster (permConfig σ ω) := by
      rw [← hu]
      exact mem_infiniteCluster_permConfig.2 hy₀
    have hu' : permSite σ.symm ((0 : Site d) + unitVec (σ i)) = 0 + unitVec i := by
      rw [← hu, permSite_symm_permSite]
    refine ⟨?_, hx₀', ?_⟩
    · exact (permConfig_apply_perm σ ω 0 i).trans hω0
    · have h₁ : liftDrop (permConfig σ ω) (0, σ i) = permSpace σ (liftDrop ω (0, i)) := by
        rw [liftDrop_eq (e := ((0 : Site d), σ i)) hU₂ hΨ hx₀' hy₀',
          liftDrop_eq (e := ((0 : Site d), i)) hU₁ hΦ hx₀ hy₀, map_sub]
        simp only [hu', permSite_zero]
      rw [h₁, mem_ball, LinearIsometryEquiv.dist_map]
      exact mem_ball.1 hξ
  rw [← hmp.measure_preimage
    (nullMeasurableSet_dropEvent hd hκ hgood hdens hgreen (σ i) measurableSet_ball)]
  exact (ha ε hε).trans_le ((measure_inter_conull hG).symm.trans_le (measure_mono hsub))

/-- **Every support contains a nonzero point**: the supports span by
`exists_mem_dropSupport_inner_ne_zero`, and a permutation of the coordinates moves a nonzero
support point of any orientation into `𝔖_i`. -/
theorem exists_mem_dropSupport_ne_zero (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : ClusterDensityEstimate d p)
    (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) :
    ∃ a ∈ dropSupport p i, a ≠ 0 := by
  classical
  have hv : EuclideanSpace.single i (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun X : Space d => X i) h
    simp at this
  obtain ⟨j, a, ha, hva⟩ := exists_mem_dropSupport_inner_ne_zero hd hκ hgood hdens hgreen hv
  have ha0 : a ≠ 0 := fun h => hva (by rw [h, inner_zero_right])
  refine ⟨permSpace (Equiv.swap j i) a, ?_, ?_⟩
  · have := mem_dropSupport_permSpace hd hκ hgood hdens hgreen (Equiv.swap j i) ha
    rwa [Equiv.swap_apply_left] at this
  · exact fun h => ha0 ((permSpace (Equiv.swap j i)).injective (h.trans (map_zero _).symm))

/-! ### The supports avoid unions of two hyperplanes -/

/-- A continuous real function nonzero at a point is nonzero on a ball around it. -/
private theorem exists_ball_ne_zero {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : Continuous f) {x : X} (hx : f x ≠ 0) : ∃ η > 0, ∀ y, dist y x < η → f y ≠ 0 :=
  Metric.eventually_nhds_iff.1 (hf.continuousAt.eventually_ne hx)

/-- **`𝔖_i` is not contained in a hyperplane.** For every `u ≠ 0` there is `b ∈ 𝔖_i` with
`⟪u, b⟫ ≠ 0`. -/
theorem exists_mem_dropSupport_inner_ne_zero_of_ne (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) (i : Fin d)
    {u : Space d} (hu : u ≠ 0) : ∃ b ∈ dropSupport p i, ⟪u, b⟫_ℝ ≠ 0 := by
  obtain ⟨a₁, ha₁, ha₁0⟩ := exists_mem_dropSupport_ne_zero hd hκ hgood hdens hgreen i
  obtain ⟨j, a₂, ha₂, hua₂⟩ := exists_mem_dropSupport_inner_ne_zero hd hκ hgood hdens hgreen hu
  have ha₂0 : a₂ ≠ 0 := fun h => hua₂ (by rw [h, inner_zero_right])
  obtain ⟨η, hη, hη'⟩ := exists_ball_ne_zero (continuous_const.inner continuous_id) hua₂
  obtain ⟨ξ₁, ξ₂, t, hξ₁, -, hξ₂, ht, -, hξ⟩ := exists_perturb_mem_dropSupport hd hp₁ hκ hgood
    hdens hgreen ha₁ ha₂ ha₁0 ha₂0 hη one_pos
  by_cases h : ⟪u, ξ₁⟫_ℝ = 0
  · refine ⟨_, hξ, ?_⟩
    rw [inner_add_right, h, zero_add, inner_smul_right]
    exact mul_ne_zero ht (hη' ξ₂ hξ₂)
  · exact ⟨ξ₁, hξ₁, h⟩

/-- **`𝔖_i` is not contained in the union of two hyperplanes.** For all `v, w ≠ 0` there is
`ξ ∈ 𝔖_i` with `⟪v, ξ⟫ ≠ 0` and `⟪w, ξ⟫ ≠ 0`. -/
theorem exists_mem_dropSupport_inner_ne_zero_and (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) (i : Fin d)
    {v w : Space d} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ ξ ∈ dropSupport p i, ⟪v, ξ⟫_ℝ ≠ 0 ∧ ⟪w, ξ⟫_ℝ ≠ 0 := by
  obtain ⟨b, hb, hvb⟩ :=
    exists_mem_dropSupport_inner_ne_zero_of_ne hd hp₁ hκ hgood hdens hgreen i hv
  by_cases hwb : ⟪w, b⟫_ℝ ≠ 0
  · exact ⟨b, hb, hvb, hwb⟩
  have hb0 : b ≠ 0 := fun h => hvb (by rw [h, inner_zero_right])
  obtain ⟨j, a₂, ha₂, hwa₂⟩ := exists_mem_dropSupport_inner_ne_zero hd hκ hgood hdens hgreen hw
  have ha₂0 : a₂ ≠ 0 := fun h => hwa₂ (by rw [h, inner_zero_right])
  -- `⟪v, ξ₁ + t ξ₂⟫ ≠ 0` near `(b, a₂, 0)`
  have hF : Continuous fun q : Space d × Space d × ℝ => ⟪v, q.1 + q.2.2 • q.2.1⟫_ℝ := by
    fun_prop
  obtain ⟨η, hη, hη'⟩ := exists_ball_ne_zero hF (x := (b, a₂, 0)) (by simpa using hvb)
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_ball_ne_zero (continuous_const.inner continuous_id) hwa₂
  obtain ⟨ξ₁, ξ₂, t, hξ₁, hξ₁b, hξ₂, ht, htη, hξ⟩ := exists_perturb_mem_dropSupport hd hp₁ hκ
    hgood hdens hgreen hb ha₂ hb0 ha₂0 (lt_min hη hη₂) (half_pos hη)
  have hdist : ∀ s : ℝ, |s| ≤ η / 2 → dist (ξ₁, ξ₂, s) (b, a₂, (0 : ℝ)) < η := fun s hs => by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hξ₁b.trans_le (min_le_left _ _))
      (max_lt (hξ₂.trans_le (min_le_left _ _)) (hs.trans_lt (half_lt_self hη)))
  have hv₁ := hη' _ (hdist 0 (by rw [abs_zero]; positivity))
  have hv₂ := hη' _ (hdist t htη)
  simp only [zero_smul, add_zero] at hv₁ hv₂
  by_cases h : ⟪w, ξ₁⟫_ℝ = 0
  · refine ⟨_, hξ, hv₂, ?_⟩
    rw [inner_add_right, h, zero_add, inner_smul_right]
    exact mul_ne_zero ht (hη₂' ξ₂ (hξ₂.trans_le (min_le_right _ _)))
  · exact ⟨ξ₁, hξ₁, hv₁, h⟩

/-! ### Step F4(a) -/

/-- The event that the bond `(0, i)` is open, the origin lies in the infinite cluster, the bond
has a bypass of length at most `B`, and its drop lies in `U`. -/
def supplyEvent (i : Fin d) (U : Set (Space d)) (B : ℕ) : Set (Config d) :=
  {ω | ω (0, i) = true ∧ 0 ∈ infiniteCluster ω ∧ HasBypass ω (0, i) B ∧ liftDrop ω (0, i) ∈ U}

/-- The supply event grows with the set `U` and the bypass bound `B`. -/
theorem supplyEvent_mono {i : Fin d} {U U' : Set (Space d)} {B B' : ℕ} (hU : U ⊆ U')
    (hB : B ≤ B') : supplyEvent i U B ⊆ supplyEvent i U' B' :=
  fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃.mono hB, hU h₄⟩

/-- Near a nonzero support point, the supply event has positive probability for some `B`. -/
theorem exists_measure_supplyEvent_pos (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) {i : Fin d}
    {a : Space d} (ha : a ∈ dropSupport p i) {ρ : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ ‖a‖) :
    ∃ B : ℕ, 0 < percolation d p (supplyEvent i (ball a ρ) B) := by
  obtain ⟨B, hB⟩ := exists_measure_dropEvent_hasBypass_pos hd hp₁ hκ hgood hdens hgreen ha hρ hρa
  exact ⟨B, hB.trans_le (measure_mono fun ω ⟨⟨h₁, h₂, h₄⟩, h₃⟩ => ⟨h₁, h₂, h₃, h₄⟩)⟩

/-- **Step F4(a).** For any two nonzero vectors `v, w` and any orientation `i`, there is `B` such
that with positive probability the bond `(0, i)` is open, the origin lies in the infinite
cluster, the bond has a bypass of length at most `B`, and the drop `ξ` across it satisfies
`⟪v, ξ⟫ ≠ 0` and `⟪w, ξ⟫ ≠ 0`. -/
theorem exists_measure_supplyEvent_inner_ne_zero (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) (i : Fin d)
    {v w : Space d} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ B : ℕ, 0 < percolation d p
      (supplyEvent i {ξ | ⟪v, ξ⟫_ℝ ≠ 0 ∧ ⟪w, ξ⟫_ℝ ≠ 0} B) := by
  obtain ⟨ξ, hξ, hvξ, hwξ⟩ :=
    exists_mem_dropSupport_inner_ne_zero_and hd hp₁ hκ hgood hdens hgreen i hv hw
  have hξ0 : ξ ≠ 0 := fun h => hvξ (by rw [h, inner_zero_right])
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_ball_ne_zero (continuous_const.inner continuous_id) hvξ
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_ball_ne_zero (continuous_const.inner continuous_id) hwξ
  set ρ := min (min η₁ η₂) ‖ξ‖
  have hρ : 0 < ρ := lt_min (lt_min hη₁ hη₂) (norm_pos_iff.2 hξ0)
  obtain ⟨B, hB⟩ := exists_measure_supplyEvent_pos hd hp₁ hκ hgood hdens hgreen hξ hρ
    (min_le_right _ _)
  refine ⟨B, hB.trans_le (measure_mono (supplyEvent_mono (fun ζ hζ => ?_) le_rfl))⟩
  have hζ' := mem_ball.1 hζ
  exact ⟨hη₁' ζ (hζ'.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    hη₂' ζ (hζ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩

end SandpileBall
