import SandpilePercolationBall.Walk.HeatKernelBridge
import SandpilePercolationBall.Walk.LocalLimit
import SandpilePercolationBall.Green.HeatKernelBody
import SandpilePercolationBall.Percolation.Connectivity
import SandpilePercolationBall.Percolation.DensityTailProof
import SandpilePercolationBall.Percolation.GoodCube

/-!
# The homogenized diffusivity from Theorem 1 of Dario and Gu

`HeatKernelBodyD d p σ` is the quantitative local limit theorem of Dario and Gu
(arXiv:1909.10439v4, Theorem 1) for the variance `σ`, stated for the vendored heat kernel
`openHeatD`, Gaussian kernel `gaussianHeatD` and unique infinite open component of
Lattice-Probability. Transported to our encoding (`Walk/HeatKernelBridge.lean`), its instance at
the pole `y = 0` says that, almost surely when the origin is in the infinite cluster, the row
`x ↦ p_t(0, x)` of the heat kernel is a kernel satisfying the local limit theorem on the
infinite cluster (`ae_isLocalLimitKernel_openHeatD`). Since this row gives the heat semigroup at
the origin on bounded functions (`heatSemigroup_eq_tsum_openHeatD`), the walk satisfies the
central limit theorem with covariance `σ t I`, so the homogenized diffusivity is `σ / 2`
(`isHomogenizedDiffusivity_of_heatKernelBody`).

## Main statements

* `ae_isLocalLimitKernel_openHeatD`: the row of the heat kernel at the origin satisfies the local
  limit theorem.
* `isHomogenizedDiffusivity_of_heatKernelBody`: Theorem 1 of Dario and Gu with variance `σ`
  identifies the homogenized diffusivity as `σ / 2`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- **The heat kernel from the origin satisfies the local limit theorem.** If Theorem 1 of Dario
and Gu holds with variance `σ`, then for every `δ > 0`, almost surely when the origin is in the
infinite cluster, `x ↦ p_t(0, x)` satisfies the local limit theorem on the infinite cluster with
density `θ(p)`, Gaussian parameter `σ` and exponent `δ`. -/
theorem ae_isLocalLimitKernel_openHeatD (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) {σ : ℝ} (h : HeatKernelBodyD d p σ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᵐ ω ∂percolation d p, (0 : Site d) ∈ infiniteCluster ω →
      IsLocalLimitKernel (infiniteCluster ω) (percolationProbability d p) σ δ
        (fun t x => Rigidity.Green.openHeatD (toLatticeConfig ω) t 0 x) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, s, -, -, hy⟩ := h δ hδ
  obtain ⟨T, -, -, -, hT⟩ := hy 0
  filter_upwards [ae_percolation_of_ae_latticeBondLaw hT,
    ae_hasUniqueInfiniteOpenComponent_toLatticeConfig hd hpc] with ω hω hu h0
  have hsupp := uniqueInfiniteComponent_supp_toLatticeConfig hu
  refine ⟨fun t ht x => Rigidity.Green.openHeatD_nonneg _ ht 0 x,
    fun t ht => Rigidity.Green.hasSum_vsrwHeat Rigidity.Green.two_mul_dim_pos
      (LatticeProb.Percolation.openGraph_degree_le _) ht 0,
    fun t _ x hx => openHeatD_toLatticeConfig_eq_zero
      (fun hr => hx (mem_infiniteCluster_of_reachable hr.symm h0)) t,
    C, T (toLatticeConfig ω), fun x hx t ht1 hTt hxt => ?_⟩
  have hb := hω hu (by rwa [hsupp]) x (by rwa [hsupp]) t ht1 hTt (by rwa [edzD_zero_right])
  rw [edzD_zero_right, gaussianHeatD_eq_gaussianKernel, ← percolationProbability_eq_theta,
    openHeatD_symm] at hb
  exact hb

/-- **Theorem 1 of Dario and Gu identifies the homogenized diffusivity.** For supercritical bond
percolation in dimension `d ≥ 2`, if the quantitative local limit theorem of Dario and Gu holds
with variance `σ > 0`, then `σ / 2` is the homogenized diffusivity: the walk from the origin of
the infinite cluster satisfies `E₀[exp(i ⟪ξ, X_t⟫ / √t)] → exp(-σ |ξ|² / 2)`. -/
theorem isHomogenizedDiffusivity_of_heatKernelBody (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) {σ : ℝ} (hσ : 0 < σ) (h : HeatKernelBodyD d p σ) :
    IsHomogenizedDiffusivity d p (σ / 2) := by
  have : NeZero d := ⟨by omega⟩
  have hgood := goodCubeEstimate hd hpc
  refine isHomogenizedDiffusivity_of_isLocalLimitKernel (densityTail_of_goodCube hd hgood)
    (percolationProbability_pos (by omega) hgood) hσ (δ := 1 / 4) (by norm_num)
    (fun ω t x => Rigidity.Green.openHeatD (toLatticeConfig ω) t 0 x) ?_
  filter_upwards [ae_isLocalLimitKernel_openHeatD hd hpc h (by norm_num : (0 : ℝ) < 1 / 4)]
    with ω hω h0
  exact ⟨hω h0, fun t ht f hf => heatSemigroup_eq_tsum_openHeatD ω ht hf 0⟩

end SandpileBall
