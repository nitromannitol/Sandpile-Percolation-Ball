import SandpilePercolationBall.Shape.Limit
import SandpilePercolationBall.Shape.LimitLemmas
import SandpilePercolationBall.Shape.RepresentationPole
import SandpilePercolationBall.Continuum.BallPotential

/-!
# The conclusions of the shape theorem from the subsequential limits

Let `a > 0`, `ρ > 0`, `b = ballRadius d ρ`, and suppose that every extraction of the sequence of
sandpiles has a further extraction along which the rescaled sandpile has the height limit
`ρ 1_{B_b}` (`IsHeightLimit`). This file derives the following conclusions of the main theorem
along the full sequence, by the subsequence principle (`eventually_atTop_of_forall_subseq`,
`tendsto_atTop_of_forall_subseq`).

* For the density `ρ 1_{B_b}`, the Newtonian potential is `-P`, `P = poleProfile d a ρ`, and the
  candidate profile is `U = odometerProfile d a ρ` (`newtonPotential_indicator_closedBall`; the
  open and the closed ball differ by a null set).
* `(limit)`, first part: the heights converge weakly to `ρ 1_{B_b} dX`
  (`tendsto_heights_of_forall_subseq`).
* Locally uniformly off the origin, `R^{-2} u(x) → U(X_x)`
  (`eventually_abs_sub_odometerProfile_lt_of_forall_subseq`).
* `(pole)`: uniformly on the cluster, `R^{-2} u(x) - R^{d-2} g_R(x, o) - P(X_x) → 0`
  (`eventually_abs_sub_poleProfile_lt_of_forall_subseq`).
* Divergence at the pole: given the Green function input, for every `M` there is `δ > 0` such
  that eventually `R^{-2} u(x) ≥ M` whenever `|X_x| < δ`
  (`exists_eventually_le_div_scale_sq_of_forall_subseq`). This combines `(pole)`, the continuity
  of `P` at the origin, the lower bound for the pole term near the pole
  (`HasGreenAsymptotics.eventually_fundamentalSolution_two_mul_sub_one_le`) and `Γ(r) → ∞` as
  `r ↓ 0`. The thresholds of the Green function input are polylogarithmic in polynomial boxes,
  hence eventually below `ε R` at sources with `|o| ≤ C R`
  (`eventually_le_mul_scale_of_forall_rpow`). Along every sequence of cluster sites with
  `X_x → 0`, `R^{-2} u(x) → ∞` (`tendsto_div_scale_sq_atTop_of_forall_subseq`).
* Inner firing: for every `ε > 0`, eventually every cluster site with `|X_x| < b - ε` fires
  (`eventually_pos_of_norm_lt_of_forall_subseq`). Near the origin this is the divergence at the
  pole; on the compact annulus `δ ≤ |X| ≤ b - ε` the profile `U` has a positive minimum.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction Metric Set Asymptotics

namespace SandpileBall

variable {d : ℕ}

/-! ### The uniform density on the ball -/

/-- The uniform densities on the open and on the closed ball agree almost everywhere. -/
theorem indicator_ball_ae_eq_indicator_closedBall (hd : d ≠ 0) (b ρ : ℝ) :
    (ball (0 : Space d) b).indicator (fun _ => ρ) =ᵐ[volume]
      (closedBall (0 : Space d) b).indicator fun _ => ρ := by
  have : NeZero d := ⟨hd⟩
  exact indicator_ae_eq_of_ae_eq_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 b).le
    measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne)

/-- `∫ φ ρ 1_{B_b} = ρ ∫_{B_b} φ`. -/
theorem integral_mul_indicator_ball_radius (b ρ : ℝ) (φ : Space d → ℝ) :
    ∫ X, φ X * (ball (0 : Space d) b).indicator (fun _ => ρ) X =
      ρ * ∫ X in ball (0 : Space d) b, φ X := by
  have h : (fun X => φ X * (ball (0 : Space d) b).indicator (fun _ => ρ) X) =
      (ball (0 : Space d) b).indicator fun X => ρ * φ X := by
    funext X
    by_cases hX : X ∈ ball (0 : Space d) b <;> simp [hX, mul_comm]
  rw [h, integral_indicator measurableSet_ball, integral_const_mul]

/-! ### Height limits with the uniform density on the ball -/

namespace IsHeightLimit

variable {a ρ : ℝ} {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}

/-- Along a subsequence with height limit `ρ 1_{B_b}`, the heights converge weakly to
`ρ 1_{B_b} dX`. -/
theorem tendsto_heights_ball
    (h : IsHeightLimit d a ω o u N ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    (φ : Space d →ᵇ ℝ) :
    Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω (o (N j)) (N j) (u (N j)) x : ℝ) * φ (scaledPosition d (o (N j)) (N j) x))
      atTop (𝓝 (ρ * ∫ X in ball 0 (ballRadius d ρ), φ X)) := by
  rw [← integral_mul_indicator_ball_radius (ballRadius d ρ) ρ φ]
  exact h.1 φ

/-- Along a subsequence with height limit `ρ 1_{B_b}`, the pole statement holds with the
profile `P = poleProfile d a ρ`: uniformly on the cluster,
`R^{-2} u(x) - R^{d-2} g_R(x, o) - P(X_x) → 0`. -/
theorem eventually_abs_sub_poleProfile_lt (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (h : IsHeightLimit d a ω o u N ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω,
      |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
          scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g x (o (N j)) -
        poleProfile d a ρ (scaledPosition d (o (N j)) (N j) x)| < ε := by
  have h' := h.congr_ae (indicator_ball_ae_eq_indicator_closedBall (by omega) _ ρ)
  filter_upwards [h'.2.1 g hg ε hε] with j hj x hx
  have := hj x hx
  rwa [newtonPotential_indicator_closedBall hd ha hρ, ← sub_eq_add_neg] at this

/-- Along a subsequence with height limit `ρ 1_{B_b}`, the rescaled odometer converges to the
profile `U = odometerProfile d a ρ`, uniformly on compact sets avoiding the origin. -/
theorem eventually_abs_sub_odometerProfile_lt (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (h : IsHeightLimit d a ω o u N ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {K : Set (Space d)} (hK : IsCompact K) (hK0 : (0 : Space d) ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o (N j)) (N j) x ∈ K →
      |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
        odometerProfile d a ρ (scaledPosition d (o (N j)) (N j) x)| < ε := by
  have h' := h.congr_ae (indicator_ball_ae_eq_indicator_closedBall (by omega) _ ρ)
  filter_upwards [h'.2.2 K hK hK0 ε hε] with j hj x hx hxK
  have := hj x hx hxK
  rwa [candidateProfile, ← odometerProfile_eq_fundamentalSolution_sub_newtonPotential hd ha hρ]
    at this

end IsHeightLimit

/-! ### Conclusions along the full sequence -/

section Conclusions

variable {a ρ : ℝ} {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ}

/-- **Weak convergence of the heights.** If every extraction has a further extraction with
height limit `ρ 1_{B_b}`, then `n⁻¹ ∑_{x ∈ V} s(x) δ_{X_x} → ρ 1_{B_b} dX` weakly. -/
theorem tendsto_heights_of_forall_subseq
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    (φ : Space d →ᵇ ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
      atTop (𝓝 (ρ * ∫ X in ball 0 (ballRadius d ρ), φ X)) := by
  refine tendsto_atTop_of_forall_subseq fun ψ hψ => ?_
  obtain ⟨ψ', hψ', h⟩ := hsub ψ hψ
  exact ⟨ψ', hψ', h.tendsto_heights_ball φ⟩

/-- **The pole statement.** If every extraction has a further extraction with height limit
`ρ 1_{B_b}`, then uniformly on the cluster, `R^{-2} u(x) - R^{d-2} g_R(x, o) - P(X_x) → 0`. -/
theorem eventually_abs_sub_poleProfile_lt_of_forall_subseq (hd : 2 ≤ d) (ha : 0 < a)
    (hρ : 0 < ρ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {g : Site d → Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
      |(u n x : ℝ) / scale d n ^ 2 -
          scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x (o n) -
        poleProfile d a ρ (scaledPosition d (o n) n x)| < ε := by
  refine eventually_atTop_of_forall_subseq fun ψ hψ => ?_
  obtain ⟨ψ', hψ', h⟩ := hsub ψ hψ
  exact ⟨ψ', hψ', h.eventually_abs_sub_poleProfile_lt hd ha hρ hg hε⟩

/-- **Locally uniform convergence off the origin.** If every extraction has a further extraction
with height limit `ρ 1_{B_b}`, then `R^{-2} u(x) → U(X_x)` uniformly on cluster sites whose scaled
position lies in a fixed compact set avoiding the origin. -/
theorem eventually_abs_sub_odometerProfile_lt_of_forall_subseq (hd : 2 ≤ d) (ha : 0 < a)
    (hρ : 0 < ρ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {K : Set (Space d)} (hK : IsCompact K) (hK0 : (0 : Space d) ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
      |(u n x : ℝ) / scale d n ^ 2 - odometerProfile d a ρ (scaledPosition d (o n) n x)| < ε := by
  refine eventually_atTop_of_forall_subseq fun ψ hψ => ?_
  obtain ⟨ψ', hψ', h⟩ := hsub ψ hψ
  exact ⟨ψ', hψ', h.eventually_abs_sub_odometerProfile_lt hd ha hρ hK hK0 hε⟩

end Conclusions

/-! ### Thresholds at the sources -/

/-- Thresholds that are at most a fixed power of `log l` on boxes of radius `l^{C₀}`, for every
`C₀` and all large `l`, are eventually at most `ε R`, `R = n^{1/d}`, at sources `o n` with
`|o n| ≤ C R`. -/
theorem eventually_le_mul_scale_of_forall_rpow (hd : d ≠ 0) {C₁ : ℝ} {T : Site d → ℝ}
    (hT : ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁)
    {C : ℝ} {o : ℕ → Site d} (ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, T (o n) ≤ ε * scale d n := by
  have hs : (0 : ℝ) < 1 / d := by positivity
  have hlog := ((isLittleO_log_rpow_rpow_atTop C₁ hs).comp_tendsto
    tendsto_natCast_atTop_atTop).bound hε
  filter_upwards [hT (1 / d + 1), ho, hlog, eventually_ge_atTop ⌈C⌉₊, eventually_gt_atTop 0]
    with n hTn hon hln hCn hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hCn' : C ≤ n := (Nat.le_ceil C).trans (by exact_mod_cast hCn)
  refine (hTn (o n) fun i => ?_).trans ?_
  · calc (|o n i| : ℝ) = ‖toEuclidean (o n) i‖ := by rw [toEuclidean_apply, Real.norm_eq_abs]
      _ ≤ ‖toEuclidean (o n)‖ := PiLp.norm_apply_le _ i
      _ ≤ C * scale d n := hon
      _ ≤ n * scale d n := mul_le_mul_of_nonneg_right hCn' (scale_nonneg d n)
      _ = (n : ℝ) ^ (1 / d + 1 : ℝ) := by
        rw [Real.rpow_add hn', Real.rpow_one, scale, mul_comm]
  · simp only [Function.comp_apply, Real.norm_eq_abs] at hln
    calc Real.log n ^ C₁ ≤ |Real.log n ^ C₁| := le_abs_self _
      _ ≤ ε * |(n : ℝ) ^ (1 / d : ℝ)| := hln
      _ = ε * scale d n := by rw [abs_of_nonneg (Real.rpow_nonneg hn'.le _), scale]

/-! ### Divergence at the pole and inner firing -/

section Pole

variable {a ρ : ℝ} {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ}

/-- **Divergence at the pole.** Given the Green function input, sources `o n` in the infinite
cluster with `|o n| ≤ C R`, and height limits `ρ 1_{B_b}` along subsequences of every
extraction: for every `M` there is `δ > 0` such that eventually `R^{-2} u(x) ≥ M` at every
cluster site with `|X_x| < δ`. -/
theorem exists_eventually_le_div_scale_sq_of_forall_subseq (hd : 2 ≤ d) (ha : 0 < a)
    (hρ : 0 < ρ) (hgreen : HasGreenInput d a ω) {C : ℝ}
    (ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    (M : ℝ) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x‖ < δ →
      M ≤ (u n x : ℝ) / scale d n ^ 2 := by
  obtain ⟨C', C₁, hC', -, T, -, hT, ⟨g, hg⟩, hasym⟩ := hgreen
  -- `P` is bounded below near the origin
  obtain ⟨δ₀, hδ₀, hPδ⟩ :=
    Metric.continuousAt_iff.1 ((continuous_poleProfile (d := d) (a := a) hρ).continuousAt
      (x := 0)) 1 one_pos
  -- `Γ` is large near zero
  obtain ⟨r, hr, hrΓ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((tendsto_fundamentalSolution_nhdsGT_zero hd ha).eventually_ge_atTop
      (M + 3 - poleProfile d a ρ 0))
  have hr' : 0 < r := hr
  set δ := min δ₀ (r / 4) with hδdef
  have hδ : 0 < δ := lt_min hδ₀ (by linarith)
  have hδr : δ ≤ r / 4 := min_le_right _ _
  have hΓδ : M + 3 - poleProfile d a ρ 0 ≤ fundamentalSolution d a (2 * δ) :=
    hrΓ ⟨by linarith, by linarith⟩
  refine ⟨δ, hδ, ?_⟩
  have hTn := eventually_le_mul_scale_of_forall_rpow (by omega) hT (ho.mono fun _ h => h.2) hδ
  filter_upwards [(hasym g hg).eventually_fundamentalSolution_two_mul_sub_one_le hd ha hC'.le hg
      (ho.mono fun _ h => h.1) hδ hTn,
    eventually_abs_sub_poleProfile_lt_of_forall_subseq hd ha hρ hsub hg one_pos]
    with n h₁ h₂ x hx hxδ
  have e₁ := h₁ x hx hxδ
  have e₂ := abs_lt.1 (h₂ x hx)
  have e₃ : dist (poleProfile d a ρ (scaledPosition d (o n) n x)) (poleProfile d a ρ 0) < 1 :=
    hPδ (by rw [dist_zero_right]; exact hxδ.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at e₃
  have e₄ := abs_lt.1 e₃
  linarith

/-- **Divergence along sequences tending to the pole.** Under the hypotheses of
`exists_eventually_le_div_scale_sq_of_forall_subseq`, along every sequence of cluster sites
`x n` with `X_{x n} → 0`, `R^{-2} u(x n) → ∞`. -/
theorem tendsto_div_scale_sq_atTop_of_forall_subseq (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (hgreen : HasGreenInput d a ω) {C : ℝ}
    (ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    (x : ℕ → Site d) (hx : ∀ᶠ n in atTop, x n ∈ infiniteCluster ω)
    (hX : Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop := by
  refine tendsto_atTop.2 fun M => ?_
  obtain ⟨δ, hδ, h⟩ := exists_eventually_le_div_scale_sq_of_forall_subseq hd ha hρ hgreen ho hsub M
  filter_upwards [h, hx, hX.eventually (ball_mem_nhds 0 hδ)] with n hn hxn hXn
  exact hn (x n) hxn (by rwa [dist_zero_right] at hXn)

/-- **Inner firing.** Under the hypotheses of
`exists_eventually_le_div_scale_sq_of_forall_subseq`, for every `ε > 0`, eventually every
cluster site with `|X_x| < b - ε` fires. -/
theorem eventually_pos_of_norm_lt_of_forall_subseq (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (hgreen : HasGreenInput d a ω) {C : ℝ}
    (ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
      ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x := by
  obtain ⟨δ, hδ, hnear⟩ :=
    exists_eventually_le_div_scale_sq_of_forall_subseq hd ha hρ hgreen ho hsub 1
  set K : Set (Space d) := {X | δ ≤ ‖X‖ ∧ ‖X‖ ≤ ballRadius d ρ - ε} with hKdef
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : Space d) (ballRadius d ρ - ε)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun X hX => mem_closedBall_zero_iff.2 hX.2
  have hK0 : (0 : Space d) ∉ K := fun h => by
    have := h.1
    rw [norm_zero] at this
    linarith
  -- `U` has a positive lower bound on the annulus `K`
  obtain ⟨m, hm, hUm⟩ : ∃ m > 0, ∀ X ∈ K, m ≤ odometerProfile d a ρ X := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, by simp [hK]⟩
    obtain ⟨X₀, hX₀, hmin⟩ := hKc.exists_isMinOn hK
      ((continuousOn_odometerProfile hρ).mono fun X hX hX0 => hK0 (hX0 ▸ hX))
    exact ⟨odometerProfile d a ρ X₀,
      odometerProfile_pos hd ha hρ (hδ.trans_le hX₀.1) (by linarith [hX₀.2]),
      fun X hX => hmin hX⟩
  filter_upwards [hnear, eventually_abs_sub_odometerProfile_lt_of_forall_subseq hd ha hρ hsub
    hKc hK0 hm, eventually_gt_atTop 0] with n h₁ h₂ hn x hx hxb
  have hR2 : 0 < scale d n ^ 2 := pow_pos (scale_pos d hn) 2
  have key : 0 < (u n x : ℝ) / scale d n ^ 2 := by
    rcases lt_or_ge ‖scaledPosition d (o n) n x‖ δ with h | h
    · linarith [h₁ x hx h]
    · have := abs_lt.1 (h₂ x hx ⟨h, hxb.le⟩)
      linarith [hUm _ ⟨h, hxb.le⟩]
  exact Nat.cast_pos.1 ((div_pos_iff_of_pos_right hR2).1 key)

end Pole

end SandpileBall
