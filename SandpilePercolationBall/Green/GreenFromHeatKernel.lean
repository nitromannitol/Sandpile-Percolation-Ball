import SandpilePercolationBall.Green.GreenFromHeatKernelBridge
import SandpilePercolationBall.Green.GreenFromHeatKernelThree
import SandpilePercolationBall.Green.GreenFromHeatKernelTwo

/-!
# Theorem 2 of Dario and Gu from Theorem 1 at a fixed variance

If Theorem 1 of Dario and Gu (the quantitative local limit theorem for the heat kernel) holds with
the variance `σ`, then their Theorem 2 (`GreenFunctionEstimate`) holds with the diffusivity
`κ = σ/2`, that is with `σ̄² = σ` (`greenFunctionEstimate_of_heatKernelBody`).

The vendored formalizations give Theorem 2 at the conductivity `σθ/2` of the continuum Green
function, with the Green column as witness (`greenEstimateLP_three_of_heatKernelBody`,
`greenEstimateLP_two_of_heatKernelBody`). The statement is transferred to our encoding by
`greenFunctionEstimate_of_greenEstimateLP`:

* the homogenized Green function `ḡ` of diffusivity `κ` is the continuum Green function of
  conductivity `θκ` (`homogenizedGreen_eq_continuumGreen`);
* the random scale and constant are composed with the encoding `toLatticeConfig`, which carries
  their tails (`green_real_preimage_le`) and the almost sure statements;
* the Green column, extended by zero, is a Green function of Dario and Gu
  (`green_isDarioGuGreenFunction_extend`), and its bounds become ours since `dist x y = |x - y|`;
* in dimension two, the limit `g(x) - ḡ(x - y) → K` along the cofinite filter of the infinite
  cluster follows from the vendored limit, which is uniform outside Euclidean balls.
-/

namespace SandpileBall

open MeasureTheory Filter Topology

variable {d : ℕ}

/-- The homogenized Green function of Dario and Gu with diffusivity `κ` is the continuum Green
function of the vendored formalizations with conductivity `θκ`. -/
theorem homogenizedGreen_eq_continuumGreen (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    {a : {a : ℝ // 0 < a}} (ha : a.val = κ * percolationProbability d p)
    (z : {v : Space d // v ≠ 0}) :
    homogenizedGreen d p κ z.val = LatticeProb.Percolation.continuumGreen d hd a z := by
  unfold homogenizedGreen LatticeProb.Percolation.continuumGreen
  rw [ha, Real.rpow_eq_pow, Real.rpow_eq_pow]
  split_ifs <;> ring

/-- A bound on the law of Lattice-Probability of an event bounds the percolation probability of
its preimage under the encoding. -/
theorem green_real_preimage_le {p : unitInterval}
    {T : Set (LatticeProb.Percolation.Configuration d)} {b : ℝ} (hb : 0 ≤ b)
    (h : LatticeProb.Percolation.latticeBondLaw d p T ≤ ENNReal.ofReal b) :
    (percolation d p).real (toLatticeConfig ⁻¹' T) ≤ b := by
  rw [measureReal_def, percolation_preimage_toLatticeConfig]
  exact ENNReal.toReal_le_of_le_ofReal hb h

/-- **Transfer of Theorem 2 to our encoding.** Theorem 2 of Dario and Gu in the vendored encoding,
at the conductivity `θκ`, gives `GreenFunctionEstimate d p κ`. -/
theorem greenFunctionEstimate_of_greenEstimateLP (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) {κ : ℝ} {a : {a : ℝ // 0 < a}}
    (ha : a.val = κ * percolationProbability d p) (h : GreenEstimateLP d hd p a) :
    GreenFunctionEstimate d p κ := by
  have : NeZero d := ⟨by omega⟩
  intro δ hδ
  obtain ⟨C, s, hC, hs, hy⟩ := h δ hδ
  refine ⟨C, s, hC, hs, fun y => ?_⟩
  obtain ⟨M, K, hM0, hMt, hKt, hae⟩ := hy y
  have htail : ∀ X : LatticeProb.Percolation.Configuration d → ℝ,
      (∀ R : ℝ, 0 ≤ R → LatticeProb.Percolation.latticeBondLaw d p {ω | R ≤ X ω} ≤
        ENNReal.ofReal (C * Real.exp (-Real.rpow R s / C))) →
      ∀ R : ℝ, 0 ≤ R →
        (percolation d p).real {ω | R ≤ X (toLatticeConfig ω)} ≤ C * Real.exp (-(R ^ s) / C) :=
    fun X hX R hR => green_real_preimage_le (by positivity) (hX R hR)
  refine ⟨fun ω => M (toLatticeConfig ω), fun ω => K (toLatticeConfig ω), fun ω => hM0 _,
    htail M hMt, fun h2 => htail (fun ω => |K ω|) (hKt h2), ?_⟩
  rw [← map_toLatticeConfig_percolation] at hae
  filter_upwards [ae_of_ae_map toLatticeConfig.measurable.aemeasurable hae,
    green_ae_hasUniqueInfiniteOpenComponent hd hpc] with ω hω hu hyω
  have hC' := green_mem_uniqueInfiniteComponent_iff hu
  have hy' := (hC' y).2 hyω
  obtain ⟨g, hg, hlim, hbound⟩ := hω hu hy'
  have hv : ∀ x : Site d, x ≠ y → toEuclidean x - toEuclidean y ≠ 0 :=
    fun x hxy => sub_ne_zero.2 (toEuclidean_injective.ne hxy)
  -- the values of the extension and of `ḡ` off the pole
  have hG : ∀ (x : Site d) (hx : x ∈ (LatticeProb.Percolation.uniqueInfiniteComponent hu).supp)
      (hxy : x ≠ y),
      Rigidity.Section3.extend _ g x - homogenizedGreen d p κ (toEuclidean x - toEuclidean y) =
        g ⟨x, hx⟩ - LatticeProb.Percolation.continuumGreen d hd a ⟨_, hv x hxy⟩ := by
    intro x hx hxy
    rw [homogenizedGreen_eq_continuumGreen hd ha ⟨_, hv x hxy⟩]
    simp only [Rigidity.Section3.extend, hx, ↓reduceDIte]
  refine ⟨Rigidity.Section3.extend _ g, green_isDarioGuGreenFunction_extend hd hC' hy' hg,
    fun hd2 => ?_, fun x hx hxy hMx => ?_⟩
  · -- the limit in dimension two
    rw [← tendsto_sub_nhds_zero_iff]
    refine green_tendsto_cofinite_of_forall fun ε hε => ?_
    obtain ⟨R, hR⟩ := hlim hd2 ε hε
    refine ⟨max R (‖toEuclidean y‖ + 1), fun x hx => ?_⟩
    have hxy : (x : Site d) ≠ y := by
      rintro hxy
      rw [hxy] at hx
      linarith [le_max_right R (‖toEuclidean y‖ + 1)]
    have hxC := (hC' x).2 x.2
    rw [hG x hxC hxy]
    exact hR ⟨x, hxC⟩ ⟨_, hv x hxy⟩ rfl ((le_max_left _ _).trans hx)
  · -- the quantitative bound
    have hxC := (hC' x).2 hx
    have hdist : dist (toEuclidean x) (toEuclidean y) = ‖toEuclidean x - toEuclidean y‖ :=
      dist_eq_norm _ _
    have hpow : ‖toEuclidean x - toEuclidean y‖ ^ ((d : ℝ) - 2) =
        ‖toEuclidean x - toEuclidean y‖ ^ (d - 2) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hd]
      norm_num
    rw [hdist] at hMx ⊢
    rw [hpow, hG x hxC hxy]
    exact hbound ⟨x, hxC⟩ ⟨_, hv x hxy⟩ rfl hMx

/-- **Theorem 2 of Dario and Gu from Theorem 1.** If Theorem 1 of Dario and Gu holds with the
variance `σ`, then their Theorem 2 holds with the diffusivity `σ/2`. -/
theorem greenFunctionEstimate_of_heatKernelBody {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) {σ : ℝ} (hσ : 0 < σ) (h : HeatKernelBodyD d p σ) :
    GreenFunctionEstimate d p (σ / 2) := by
  have : NeZero d := ⟨by omega⟩
  have hpc' := lpCriticalProbability_lt hpc
  have hθ : 0 < LatticeProb.Percolation.theta d p :=
    Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc'
  have hκ : 0 < σ * LatticeProb.Percolation.theta d p / 2 := by positivity
  have ha : σ * LatticeProb.Percolation.theta d p / 2 = σ / 2 * percolationProbability d p := by
    rw [percolationProbability_eq_theta]
    ring
  rcases (show d = 2 ∨ 3 ≤ d by omega) with rfl | hd3
  · exact greenFunctionEstimate_of_greenEstimateLP hd hpc (a := ⟨_, hκ⟩) ha
      (greenEstimateLP_two_of_heatKernelBody hpc' hσ h hκ)
  · exact greenFunctionEstimate_of_greenEstimateLP hd hpc (a := ⟨_, hκ⟩) ha
      (greenEstimateLP_three_of_heatKernelBody hd3 hd hpc' hσ h hκ)

end SandpileBall
