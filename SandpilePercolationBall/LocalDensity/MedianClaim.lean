import SandpilePercolationBall.LocalDensity.MedianClaimLimit
import SandpilePercolationBall.LocalDensity.MedianClaimFinal
import SandpilePercolationBall.LocalDensity.Assembly

/-!
# Selecting the density

A form of Proposition 7.4. Assume `d ≥ 2`, the homogenized diffusivity `κ`, the good cube and
Green function estimates, the tail of the density of the cluster, and `RowProperty`, a form of
Propositions 3.4 and 3.5 with constants `A`, `K`. Then there are `lam ≥ 1/2` and radii
`m_j → ∞` along which, for every `η > 0`, the probability that
`max_{D_{m_j}} |v_{m_j} - lam τ_{D_{m_j}}| > η m_j²` tends to `0` (`MedianLimit d p lam`).

As in the proof of Proposition 7.4, we take radii `l_j → ∞` along which the law of the rescaled
odometer converges to `Q`, medians `d^{(k)}` at the smaller radii, and their limit `d_*`. If for
`Q`-almost every `W` the right side of the equation for `W` equals `2 d θ κ d_*` almost everywhere
in `B₁`, then `W` is the paraboloid `d_* (1 - |X|²)`, and `lam = 2 d κ d_*`.

## Main results

* `exists_median_limit_of_forcing`: the conclusion, assuming the identity for the right side.
* `exists_median_limit`: the conclusion.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- The Green function and density inputs hold almost surely, with `θ = θ(p)`. -/
private lemma ae_hasGreenInput_and_hasDensityInput (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hdensity : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂percolation d p, HasGreenInput d (percolationProbability d p * κ) ω ∧
      HasDensityInput d (percolationProbability d p) ω := by
  obtain ⟨C, C₁, hC, hC₁, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  obtain ⟨C₂, hC₂, hD⟩ := ae_forall_hasDensityAt_of_threshold (by omega) hdensity
  filter_upwards [hG, hD] with ω hGω hDω
  exact ⟨⟨C, C₁, hC, hC₁, hGω⟩, ⟨C₂, hC₂, hDω⟩⟩

/-- **Selecting the density, from the identity for the right side.** Assume that for every
`S : MedianSubseq`, with limit law `Q = S.Q` and limit median `d_* = S.dstar`, `Q`-almost every `W`
has every right side equal to `2 d θ κ d_*` almost everywhere in `B₁`, where `θ = θ(p)`. Then there
is `lam ≥ 1/2` with `MedianLimit d p lam`. -/
theorem exists_median_limit_of_forcing (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {K : ℕ}
    (hforcing : ∀ S : MedianSubseq d p K,
      ∀ᵐ W ∂(S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)),
        ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
          (W, f) ∈ profilePairs d (percolationProbability d p) κ →
            (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
              fun _ => 2 * d * (percolationProbability d p * κ) * S.dstar) :
    ∃ lam : ℝ, 1 / 2 ≤ lam ∧ MedianLimit d p lam := by
  set θ := percolationProbability d p with hθ_def
  have hθ : 0 < θ := percolationProbability_pos (by omega) hgood
  have hin := ae_hasGreenInput_and_hasDensityInput hd hdensity hgreen
  have hg : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω := hin.mono fun _ h => h.1
  have hD : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω := hin.mono fun _ h => h.2
  obtain ⟨S⟩ := nonempty_medianSubseq hd hθ hκ.1 hg hD K
  have hθκ : θ * κ ≠ 0 := (mul_pos hθ hκ.1).ne'
  have hW : ∀ᵐ W ∂(S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)),
      ∀ X : closedBall (0 : Space d) 1, W X = S.dstar * (1 - ‖(X : Space d)‖ ^ 2) := by
    filter_upwards [S.ae_mem_limitProfiles hd hθ hκ.1 hg hD, hforcing S] with W hWl hWf
    exact eq_mul_one_sub_norm_sq_of_mem_limitProfiles (by omega) hθκ hWl hWf
  exact ⟨2 * d * κ * S.dstar,
    one_half_le_of_ae_eq hd hθ hκ.1 hg hD S.strictMono_l S.tendsto_interpLaw hW,
    medianLimit_of_ae_eq hd hθ hκ.1 hg hD S.strictMono_l S.tendsto_interpLaw hW⟩

/-- **Selecting the density**, a form of Proposition 7.4. Assume `d ≥ 2`, the homogenized
diffusivity `κ`, the good cube and Green function estimates, the tail of the density, and
`RowProperty` with constants `A`, `K`. Then there is `lam ≥ 1/2` with
`MedianLimit d p lam`. -/
theorem exists_median_limit (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) :
    ∃ lam : ℝ, 1 / 2 ≤ lam ∧ MedianLimit d p lam := by
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  have hin := ae_hasGreenInput_and_hasDensityInput hd hdensity hgreen
  exact exists_median_limit_of_forcing hd hκ hgood hdensity hgreen fun S =>
    S.ae_forcing_eq_const hd hθ hκ.1 (hin.mono fun _ h => h.1) (hin.mono fun _ h => h.2) hgood
      hrow

end SandpileBall
