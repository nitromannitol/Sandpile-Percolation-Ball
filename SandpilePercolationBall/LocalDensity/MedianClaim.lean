import SandpilePercolationBall.LocalDensity.MedianClaimLimit
import SandpilePercolationBall.LocalDensity.MedianClaimFinal
import SandpilePercolationBall.LocalDensity.Assembly

/-!
# The claim (median)

Assume `d ≥ 2`, the homogenized diffusivity `κ`, the good cube, cluster density and Green
function estimates, and the row property with constants `A`, `K`. Then there is `lam ≥ 1/2` such
that `MedianLimit d p lam` holds: along a sequence of radii `m_j → ∞`, for every `η > 0` the
annealed probability of the test event `max_{D_{m_j}} |v_{m_j} - lam τ_{D_{m_j}}| > η m_j²` tends to
`0`.

## Proof

Let `θ = θ(p) > 0`. Fix median subsequences: parent radii `l_j → ∞` with `Law(Ṽ_{l_j}) → Q`,
child medians `d^{(k)}` and their limit `d_*` (`nonempty_medianSubseq`). The forcing identity
says that for `Q`-almost every `W`, every forcing of `W` is `2 d θ κ d_*` almost everywhere in
`B₁`. Since `Q` is carried by the limit profiles, `Q`-almost every `W` is the paraboloid
`d_* (1 - |X|²)` (`eq_mul_one_sub_norm_sq_of_mem_limitProfiles`), and then
`MedianLimit d p (2 d κ d_*)` and `2 d κ d_* ≥ 1/2` (`medianLimit_of_ae_eq`,
`one_half_le_of_ae_eq`). The forcing identity holds for every median subsequence by the row
property (`MedianSubseq.ae_forcing_eq_const`).

## Main results

* `exists_median_limit_of_forcing`: the claim, from the forcing identity for every median
  subsequence.
* `exists_median_limit`: the claim.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- The Green function and density inputs hold almost surely, with `θ = θ(p)`. -/
private lemma ae_hasGreenInput_and_hasDensityInput (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hdensity : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂percolation d p, HasGreenInput d (percolationProbability d p * κ) ω ∧
      HasDensityInput d (percolationProbability d p) ω := by
  obtain ⟨C, C₁, hC, hC₁, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  obtain ⟨C₂, hC₂, hD⟩ := ae_forall_hasDensityAt_of_threshold hd hdensity
  filter_upwards [hG, hD] with ω hGω hDω
  exact ⟨⟨C, C₁, hC, hC₁, hGω⟩, ⟨C₂, hC₂, hDω⟩⟩

/-- **The claim (median), from the forcing identity.** Under the hypotheses of the local density
theorem, assume that for every median subsequence `S` with parent law limit `Q = S.Q` and
`d_* = S.dstar`, `Q`-almost every `W` has every forcing equal to `2 d θ κ d_*` almost everywhere
in `B₁`, where `θ = θ(p)`. Then there is `lam ≥ 1/2` with `MedianLimit d p lam`. -/
theorem exists_median_limit_of_forcing (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) {K : ℕ}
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

/-- **The claim (median).** Assume `d ≥ 2`, the homogenized diffusivity `κ`, the good cube,
cluster density and Green function estimates, and the row property with constants `A`, `K`.
Then there is `lam ≥ 1/2` with `MedianLimit d p lam`. -/
theorem exists_median_limit (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hgood : GoodCubeEstimate d p)
    (hdensity : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) :
    ∃ lam : ℝ, 1 / 2 ≤ lam ∧ MedianLimit d p lam := by
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  have hin := ae_hasGreenInput_and_hasDensityInput hd hdensity hgreen
  exact exists_median_limit_of_forcing hd hκ hgood hdensity hgreen fun S =>
    S.ae_forcing_eq_const hd hθ hκ.1 (hin.mono fun _ h => h.1) (hin.mono fun _ h => h.2) hgood
      hrow

end SandpileBall
