import SandpilePercolationBall.Shape.IdentifyLimitDensity
import SandpilePercolationBall.Shape.IdentifyLimitGrowth

/-!
# Identification of the height limit

Identification step of Section 1. Along a subsequence, the rescaled heights converge weakly to a
density `σ` with `0 ≤ σ ≤ 2 d` and compact support, and the rescaled odometer converges to the
candidate profile `U = Γ - Γ ⋆ σ` (`IsHeightLimit`). In a good environment, under confinement
of the sites with `w = u + (2 d + 1)⁻¹ s > 0` and density of the rescaled cluster, the limit is
identified: `σ = ρ 1_{B_b}` almost everywhere and `U` is the explicit profile
`odometerProfile d a ρ` away from the origin, where `a = θ κ`, `ρ = θ lam` and `b` is the radius
of the ball of volume `1 / ρ`.

Where the source argues with interior Sobolev regularity of `U`, the identification here is the
comparison theorem for the obstacle problem `candidateProfile_eq_odometerProfile`, whose four
hypotheses are supplied as follows.

1. `U ≥ 0` off the origin: `IsHeightLimit.candidateProfile_nonneg`.
2. `U` vanishes outside a bounded set: `IsHeightLimit.isBounded_support_candidateProfile`.
3. `σ = ρ` almost everywhere on `{U > 0} \ {0}`, from the local density theorem:
   `IsGoodEnvironment.ae_eq_of_candidateProfile_pos`.
4. Nondegeneracy, from the growth estimate: `IsGoodEnvironment.exists_nondegenerate`.

## Main statement

* `IsGoodEnvironment.identify_heightLimit`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- **Identification of the height limit.** Let `ω` be a good environment, `a = θ κ` and
`ρ = θ lam`. Let the sources `o n` lie in the infinite cluster with `|o n| ≤ C R`, and let `u n`
be the odometers. Suppose that eventually every site with `u + (2 d + 1)⁻¹ s > 0` has rescaled
position of norm at most `K` (confinement), and that the rescaled cluster is eventually
`δ`-dense in every ball. Then any height limit `σ` along a subsequence `N`, with
`0 ≤ σ ≤ 2 d` measurable and compactly supported, equals `ρ 1_{B_b}` almost everywhere, and the
candidate profile `Γ - Γ ⋆ σ` is the explicit profile `odometerProfile d a ρ` away from the
origin. -/
theorem IsGoodEnvironment.identify_heightLimit (hd : 2 ≤ d) {p : unitInterval} {κ lam ρ : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hθ : 0 < percolationProbability d p)
    (hρ : ρ = percolationProbability d p * lam) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {C K : ℝ} {o : ℕ → Site d} {u : ℕ → Site d → ℕ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
      IsOdometer ω (o n) n (u n))
    (hconf : ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    {N : ℕ → ℕ} (hN : StrictMono N) {σ : Space d → ℝ} (hσ : Measurable σ)
    (hσ0 : ∀ X, 0 ≤ σ X) (hσM : ∀ X, σ X ≤ 2 * d) (hσc : HasCompactSupport σ)
    (hlim : IsHeightLimit d (homogenizedConductivity d p κ) ω o u N σ) :
    σ =ᵐ[volume] (ball 0 (ballRadius d ρ)).indicator (fun _ => ρ) ∧
      ∀ X ≠ 0, candidateProfile d (homogenizedConductivity d p κ) σ X =
        odometerProfile d (homogenizedConductivity d p κ) ρ X := by
  subst hρ
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hσb : ∃ M, ∀ Y, |σ Y| ≤ M :=
    ⟨2 * d, fun Y => abs_le.2 ⟨by linarith [hσ0 Y, hσM Y], hσM Y⟩⟩
  have hσi : Integrable σ := by
    rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport σ)]
    have : IsFiniteMeasure (volume.restrict (tsupport σ)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hσc.isCompact.measure_lt_top⟩
    obtain ⟨M, hM⟩ := hσb
    exact Integrable.of_bound hσ.aestronglyMeasurable M
      (Eventually.of_forall fun Y => (Real.norm_eq_abs _).trans_le (hM Y))
  have hU : ∀ X ≠ 0, ContinuousAt (candidateProfile d (homogenizedConductivity d p κ) σ) X :=
    fun _ hX => continuousAt_candidateProfile hd ha hσ hσb hσc hX
  obtain ⟨c, hc, hnd⟩ := hω.exists_nondegenerate hd hκ hθ
  obtain ⟨h₁, h₂⟩ := candidateProfile_eq_odometerProfile hd ha (mul_pos hθ hlam) hσ hσ0 hσM hσc
    (fun X hX => hlim.candidateProfile_nonneg hN.tendsto_atTop hdense hX (hU X hX))
    (hlim.isBounded_support_candidateProfile hN.tendsto_atTop hdense
      (hseq.mono fun _ h => h.2.2) hconf hU)
    (hω.ae_eq_of_candidateProfile_pos hd hκ hθ (hseq.mono fun _ h => h.2) hN hσ hσb hσc hlim)
    hc (hnd hseq hN.tendsto_atTop hσ0 hσi hlim)
  exact ⟨h₂, h₁⟩

end SandpileBall
