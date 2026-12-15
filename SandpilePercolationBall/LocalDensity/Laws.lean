import SandpilePercolationBall.LocalDensity.LawsAnnealed
import SandpilePercolationBall.LocalDensity.LawsMeasurable
import SandpilePercolationBall.LocalDensity.LawsInterp
import SandpilePercolationBall.LocalDensity.LawsProfile
import SandpilePercolationBall.LocalDensity.LawsLimit
import SandpilePercolationBall.LocalDensity.LawsUniform
import SandpilePercolationBall.LocalDensity.LawsTight
import SandpilePercolationBall.LocalDensity.LawsSupport

/-!
# The laws of the rescaled functions `v_m`

This file is a form of the beginning of Section 5.2. Let `d ≥ 2` and `θ, κ > 0`, assume that the
Green function estimate with conductivity `θ κ` and the density estimate with density `θ` hold
almost surely, let `D_m = V ∩ B_m(0)`, let `(ω, r)` have the law `annealedMeasure` at radius `m`,
and let `v_m = v_{D_m}(r)`.

The interpolations `Ṽ_m ∈ C(B̄₁)` of the values `v_m(x) / m²` at the points `x / m` are uniformly
close to these values in probability, their laws are tight, and every weak limit is concentrated on
`limitProfiles d θ κ`: the functions `W` vanishing on the unit sphere with `θ κ ΔW = -f` weakly in
the unit ball and `0 ≤ f ≤ (2d - 1) θ`.
-/
