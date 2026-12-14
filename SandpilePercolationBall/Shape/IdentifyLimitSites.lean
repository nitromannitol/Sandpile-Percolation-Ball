import SandpilePercolationBall.Shape.Limit
import SandpilePercolationBall.Shape.Representation
import SandpilePercolationBall.Continuum.ProfileLemmas

/-!
# The limiting profile seen from the cluster sites

Along a subsequence with height limit `σ` (`IsHeightLimit`), the rescaled odometer converges to
the candidate profile `U = Γ - Γ ⋆ σ` uniformly on compact sets avoiding the origin. When the
rescaled cluster is dense, every point `X ≠ 0` is approximated by rescaled positions `X_x` of
cluster sites, and `R^{-2} u(x)` approximates `U(X)`
(`IsHeightLimit.eventually_exists_near`). This gives the first two hypotheses of the
identification theorem `candidateProfile_eq_odometerProfile`:

* `IsHeightLimit.candidateProfile_nonneg`: `U ≥ 0` away from the origin, since `u ≥ 0`;
* `IsHeightLimit.isBounded_support_candidateProfile`: `U` vanishes outside a bounded set, when
  the sites with `w = u + (2 d + 1)⁻¹ s > 0` stay in a fixed rescaled ball (confinement).

`continuousAt_candidateProfile` records that `U` is continuous away from the origin.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {σ : Space d → ℝ}

/-- The candidate profile `U = Γ - Γ ⋆ σ` is continuous away from the origin. -/
theorem continuousAt_candidateProfile (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) {X : Space d} (hX : X ≠ 0) :
    ContinuousAt (candidateProfile d a σ) X :=
  ((continuousAt_fundamentalSolution (norm_ne_zero_iff.2 hX)).comp
    continuous_norm.continuousAt).sub (continuous_newtonPotential hd ha hσ hσb hσc).continuousAt

/-- The candidate profile `U = Γ - Γ ⋆ σ` is continuous on the complement of the origin. -/
theorem continuousOn_candidateProfile (hd : 2 ≤ d) (ha : 0 < a) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    ContinuousOn (candidateProfile d a σ) {0}ᶜ :=
  continuousOn_of_forall_continuousAt fun _ hX =>
    continuousAt_candidateProfile hd ha hσ hσb hσc hX

namespace IsHeightLimit

variable {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}

/-- **Approximation from the cluster.** Let `X ≠ 0` be a continuity point of `U`, and suppose
that the rescaled cluster is dense. Then for every `ε > 0`, eventually along the subsequence
there is a cluster site `x` with `|X_x - X| < ε` and `|R^{-2} u(x) - U(X)| < ε`. -/
theorem eventually_exists_near (hlim : IsHeightLimit d a ω o u N σ)
    (hN : Tendsto N atTop atTop)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    {X : Space d} (hX : X ≠ 0) (hU : ContinuousAt (candidateProfile d a σ) X) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o (N j)) (N j) x - X‖ < ε ∧
      |(u (N j) x : ℝ) / scale d (N j) ^ 2 - candidateProfile d a σ X| < ε := by
  obtain ⟨δ, hδ, hUδ⟩ := Metric.continuousAt_iff.1 hU (ε / 2) (half_pos hε)
  have hX' : 0 < ‖X‖ := norm_pos_iff.2 hX
  set δ' := min δ (min ε (‖X‖ / 2))
  have hδ' : 0 < δ' := lt_min hδ (lt_min hε (half_pos hX'))
  have hK0 : (0 : Space d) ∉ closedBall X (‖X‖ / 2) := by
    rw [mem_closedBall, dist_zero_left]
    linarith
  filter_upwards [hlim.2.2 _ (isCompact_closedBall X (‖X‖ / 2)) hK0 (ε / 2) (half_pos hε),
    hN.eventually (hdense ‖X‖ δ' hδ')] with j hj hdj
  obtain ⟨x, hx, hxX⟩ := hdj X le_rfl
  have hxδ : dist (scaledPosition d (o (N j)) (N j) x) X < δ' := by rwa [dist_eq_norm]
  refine ⟨x, hx, hxX.trans_le ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  have h₁ := hj x hx
    (mem_closedBall.2 (hxδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h₂ := hUδ (hxδ.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h₂
  calc _ ≤ |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
          candidateProfile d a σ (scaledPosition d (o (N j)) (N j) x)| +
        |candidateProfile d a σ (scaledPosition d (o (N j)) (N j) x) -
          candidateProfile d a σ X| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h₁ h₂
    _ = ε := add_halves ε

/-- **Positivity of the limiting profile.** If the rescaled cluster is dense, then `U ≥ 0` at
every point `X ≠ 0` where `U` is continuous, since the odometer is nonnegative. -/
theorem candidateProfile_nonneg (hlim : IsHeightLimit d a ω o u N σ)
    (hN : Tendsto N atTop atTop)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    {X : Space d} (hX : X ≠ 0) (hU : ContinuousAt (candidateProfile d a σ) X) :
    0 ≤ candidateProfile d a σ X := by
  by_contra h
  push Not at h
  obtain ⟨j, x, -, -, hx⟩ := (hlim.eventually_exists_near hN hdense hX hU (neg_pos.2 h)).exists
  have : 0 ≤ (u (N j) x : ℝ) / scale d (N j) ^ 2 := by positivity
  linarith [(abs_lt.1 hx).2]

/-- **The limiting profile vanishes beyond the confinement radius.** If the rescaled cluster is
dense and eventually every site with `w = u + (2 d + 1)⁻¹ s > 0` has `|X_x| ≤ K`, then
`U(X) = 0` at every point with `|X| > K` (and `X ≠ 0`) where `U` is continuous. -/
theorem candidateProfile_eq_zero_of_lt_norm (hlim : IsHeightLimit d a ω o u N σ)
    (hN : Tendsto N atTop atTop)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hodo : ∀ᶠ n in atTop, IsOdometer ω (o n) n (u n)) {K : ℝ}
    (hconf : ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    {X : Space d} (hX : X ≠ 0) (hXK : K < ‖X‖) (hU : ContinuousAt (candidateProfile d a σ) X) :
    candidateProfile d a σ X = 0 := by
  have key : ∀ ε > 0, |candidateProfile d a σ X| < ε := by
    intro ε hε
    obtain ⟨j, ⟨x, -, hxX, hx⟩, hj, hcj⟩ := ((hlim.eventually_exists_near hN hdense hX hU
      (lt_min hε (sub_pos.2 hXK))).and ((hN.eventually hodo).and (hN.eventually hconf))).exists
    have hux : u (N j) x = 0 := by
      by_contra hne
      have hs : (0 : ℝ) ≤ (2 * d + 1 : ℝ)⁻¹ * heights ω (o (N j)) (N j) (u (N j)) x :=
        mul_nonneg (by positivity) (Int.cast_nonneg (hj.heights_nonneg x))
      have hK := hcj x (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 (Nat.pos_of_ne_zero hne)) hs)
      have htri := norm_sub_norm_le X (scaledPosition d (o (N j)) (N j) x)
      rw [norm_sub_rev] at htri
      linarith [min_le_right ε (‖X‖ - K)]
    rw [hux, Nat.cast_zero, zero_div, zero_sub, abs_neg] at hx
    exact hx.trans_le (min_le_left _ _)
  by_contra h
  exact lt_irrefl _ (key _ (abs_pos.2 h))

/-- **Bounded support of the limiting profile.** Under the hypotheses of
`candidateProfile_eq_zero_of_lt_norm`, if `U` is continuous away from the origin, then `U`
vanishes outside a bounded set. -/
theorem isBounded_support_candidateProfile (hlim : IsHeightLimit d a ω o u N σ)
    (hN : Tendsto N atTop atTop)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hodo : ∀ᶠ n in atTop, IsOdometer ω (o n) n (u n)) {K : ℝ}
    (hconf : ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hU : ∀ X ≠ 0, ContinuousAt (candidateProfile d a σ) X) :
    Bornology.IsBounded (Function.support (candidateProfile d a σ)) := by
  refine (isBounded_closedBall (x := 0) (r := |K|)).subset fun X hX => ?_
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  push Not at h
  have hX0 : X ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact (abs_nonneg K).not_gt h
  exact hX (hlim.candidateProfile_eq_zero_of_lt_norm hN hdense hodo hconf hX0
    ((le_abs_self K).trans_lt h) (hU X hX0))

end IsHeightLimit

end SandpileBall
