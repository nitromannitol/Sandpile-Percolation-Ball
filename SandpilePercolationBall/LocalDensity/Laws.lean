import SandpilePercolationBall.LocalDensity.LawsAnnealed
import SandpilePercolationBall.LocalDensity.LawsMeasurable
import SandpilePercolationBall.LocalDensity.LawsInterp
import SandpilePercolationBall.LocalDensity.LawsProfile
import SandpilePercolationBall.LocalDensity.LawsLimit
import SandpilePercolationBall.LocalDensity.LawsUniform
import SandpilePercolationBall.LocalDensity.LawsTight
import SandpilePercolationBall.LocalDensity.LawsSupport

/-!
# Choosing one scalar: the laws of the scaled potentials

Let `d ≥ 2` and `θ, κ > 0`, and assume that the Green function input with the conductivity `θ κ`
and the density input with the density `θ` hold almost surely. Let `D_m = V ∩ B_m(0)`, let the
pair `(ω, r)` have the annealed law at radius `m` (`annealedMeasure`: `ω` percolation, and given
`ω` the phase `r` Haar distributed on the annihilator of `LL(V ∩ Q_{m+1}(0))`), and let
`v_m = v_{D_m}(r)` be the phase potential.

* **Interpolation** (`scaledInterp`, `tendsto_interp_error`). The Gaussian interpolation
  `Ṽ_m ∈ C(B̄₁)` of the scaled values `v_m(x) / m²` at the points `x / m` satisfies
  `max_{x ∈ D_m} |Ṽ_m(x / m) - v_m(x) / m²| → 0` in annealed probability.
* **Tightness** (`isTightMeasureSet_interpLaw`, `exists_subseq_tendsto_interpLaw`,
  `exists_isCompact_prod_scaledHeights`). The laws of `Ṽ_m` are tight, every sequence of them has
  a weakly convergent subsequence, and the pairs `(Ṽ_m, μ_m)` with the scaled heights
  `μ_m = m^{-d} ∑_{x ∈ D_m} L v_m(x) δ_{x / m}` lie in a fixed compact set up to probability `ε`.
* **Limit laws** (`ae_mem_limitProfiles_of_tendsto`). Every weak limit of the laws of
  `Ṽ_{m_k}`, `m_k → ∞`, is concentrated on the limit profiles `limitProfiles d θ κ`: functions `W`
  vanishing on the unit sphere with `θ κ ΔW = -f` weakly in the unit ball, `0 ≤ f ≤ (2d - 1) θ`.
-/
