import SandpilePercolationBall.Zd.Depth

/-!
# The sandpile on `ℤ^d`: transverse slope bounds (Lemma 9.6 and (9.5))

Let `u n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and let `U` be a subsequential
limit of the rescaled odometer functions along a strictly increasing sequence `N`, continuous off
the origin. Set `r_K = poleRadius` and `Ũ(t, z) = U(r_K - t, z)` (`depthLimit`).

This file proves Lemma 9.6 (equations (9.3) and (9.4)) and the bound (9.5):
* Step 1 (`IsOdometerLimitZd.exists_depthLimit_slope_at_level`): for `0 < t₁ < r_K`, there is
  `δ > 0` such that (9.3) holds at `t = t₁` for every transverse coordinate `i ≠ 0` and every
  `0 < b ≤ 2 δ`.
* Steps 2–3 (`IsOdometer.depthOdometer_le_slopeBarrier`, `slopeDeficit`,
  `IsOdometerLimitZd.tendsto_slopeDeficit_div_scale_sq`): the discrete comparison `ũ_n ≤ φ` on
  `{0 < j < a_n, s > -b_n / 2}` (`b_n` even) by Lemma 9.1, and `h² ℓ_n → 0`.
* Step 4 (`IsOdometerLimitZd.exists_depthLimit_slope_bounds`): Lemma 9.6, equations (9.3) and
  (9.4).
* Bound (9.5) (`IsOdometerLimitZd.exists_depthLimit_price_bound_of_small`,
  `IsOdometerLimitZd.exists_depthLimit_price_bound`): there is `t₀ ∈ (0, t₁)` with
  `|∂_s Ũ(t₀, ·)| ≤ δ` and `Ũ(t₀, z', s₁) - Ũ(t₀, z', s₂) - (s₂² - s₁²) / 2 ≤ t₀² / 8` for
  `0 ≤ s₁ ≤ s₂`.
-/

open Filter Topology Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Symmetry and regularity of `Ũ` -/

lemma norm_reflectSpace_zero (i : Fin d) (X : Space d) :
    ‖reflectSpace i 0 X‖ = ‖X‖ := by
  have h := dist_reflectSpace i 0 X 0
  have h0 : reflectSpace i 0 (0 : Space d) = 0 := by
    ext j
    by_cases hj : j = i <;> simp [reflectSpace_apply, hj]
  simpa [h0, dist_zero_right] using h

lemma reflectSpace_eq_add_sub_smul (i : Fin d) (r : ℝ) (X : Space d) :
    reflectSpace i r X =
      r • toEuclidean (unitVec i) + (X - (2 * X i) • toEuclidean (unitVec i)) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [unitVec]
    ring
  · simp [reflectSpace_apply, hj, unitVec]

lemma contDiff_reflectSpace (i : Fin d) (r : ℝ) :
    ContDiff ℝ 1 (reflectSpace i r) := by
  have heq : reflectSpace i r = fun X =>
      r • toEuclidean (unitVec i) +
        (X - (2 * EuclideanSpace.proj i X) • toEuclidean (unitVec i)) := by
    funext X
    exact reflectSpace_eq_add_sub_smul i r X
  rw [heq]
  have h0 : ContDiff ℝ 1 (fun X : Space d => X i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : Space d →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ 1 (fun X : Space d => 2 * X i) :=
    contDiff_const.mul h0
  have h2 : ContDiff ℝ 1
      (fun X : Space d => (2 * X i) • toEuclidean (unitVec i)) :=
    h1.smul contDiff_const
  exact contDiff_const.add (contDiff_id.sub h2)

section DepthLimitRegularity

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- If `X_0 < r_K`, then `reflectSpace 0 r_K X ≠ 0`. -/
lemma reflectSpace_poleRadius_ne_zero (hd : 2 ≤ d) {X : Space d}
    (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U) :
    reflectSpace ⟨0, by omega⟩ (poleRadius (by omega) U) X ≠ 0 := by
  intro h0
  have h := congrArg (fun Y : Space d => Y ⟨0, by omega⟩) h0
  simp only [reflectSpace_apply_self, PiLp.zero_apply] at h
  linarith

/-- By Lemma 9.3(c), `Ũ` is invariant under reflecting any transverse coordinate `i ≠ 0`. -/
theorem IsOdometerLimitZd.depthLimit_reflectSpace_zero (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {X : Space d}
    (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U) :
    depthLimit (by omega) U (reflectSpace i 0 X) = depthLimit (by omega) U X := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  let ε : Fin d → ℤˣ := fun j => if j = i then -1 else 1
  have hcomm : reflectSpace i₀ r (reflectSpace i 0 X) =
      signedPermSpace (Equiv.refl (Fin d)) ε (reflectSpace i₀ r X) := by
    ext j
    simp only [signedPermSpace_apply, Equiv.refl_apply, ε]
    by_cases hj0 : j = i₀
    · subst hj0
      have hji : i₀ ≠ i := hi.symm
      simp [reflectSpace_apply, hji]
    · by_cases hji : j = i
      · subst hji
        simp [reflectSpace_apply, hj0]
      · simp [reflectSpace_apply, hj0, hji]
  have hne : reflectSpace i₀ r X ≠ 0 := reflectSpace_poleRadius_ne_zero hd hX
  rw [depthLimit, hcomm]
  exact hU.comp_signedPermSpace (by omega) hu hN.tendsto_atTop hc (Equiv.refl (Fin d)) ε hne

/-- By Lemma 9.3(b), `Ũ` is `C¹` on the half-space `{X | X_0 < r_K}`. -/
theorem IsOdometerLimitZd.contDiffOn_one_depthLimit (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ContDiffOn ℝ 1 (depthLimit (by omega) U)
      {X : Space d | X ⟨0, by omega⟩ < poleRadius (by omega) U} := by
  have hU1 : ContDiffOn ℝ 1 U {0}ᶜ := hU.contDiffOn_one hd hu hN hc
  have hmaps : Set.MapsTo (reflectSpace ⟨0, by omega⟩ (poleRadius (by omega) U))
      {X : Space d | X ⟨0, by omega⟩ < poleRadius (by omega) U} {0}ᶜ :=
    fun _ hX => reflectSpace_poleRadius_ne_zero hd hX
  exact hU1.comp (contDiff_reflectSpace _ _).contDiffOn hmaps

/-- `Ũ` is differentiable at every point with `X_0 < r_K`. -/
theorem IsOdometerLimitZd.differentiableAt_depthLimit (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U) :
    DifferentiableAt ℝ (depthLimit (by omega) U) X := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hopen : IsOpen {Y : Space d | Y i₀ < poleRadius (by omega) U} :=
    isOpen_lt (EuclideanSpace.proj i₀).continuous continuous_const
  exact ((hU.contDiffOn_one_depthLimit hd hu hN hc).contDiffAt
    (hopen.mem_nhds hX)).differentiableAt one_ne_zero

/-- `fderiv ℝ Ũ` is continuous on `{X | X_0 < r_K}`. -/
theorem IsOdometerLimitZd.continuousOn_fderiv_depthLimit (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ContinuousOn (fderiv ℝ (depthLimit (by omega) U))
      {X : Space d | X ⟨0, by omega⟩ < poleRadius (by omega) U} := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hopen : IsOpen {Y : Space d | Y i₀ < poleRadius (by omega) U} :=
    isOpen_lt (EuclideanSpace.proj i₀).continuous continuous_const
  exact (hU.contDiffOn_one_depthLimit hd hu hN hc).continuousOn_fderiv_of_isOpen hopen le_rfl

/-- By Lemma 9.3(a), `Ũ` vanishes outside a ball. -/
theorem IsOdometerLimitZd.depthLimit_eq_zero_of_lt_norm (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ X : Space d, R < ‖X‖ → depthLimit (by omega) U X = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  have hr : 0 < r := hU.poleRadius_pos hd hu hN hc
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_pos hd hu
  refine ⟨M + r, by linarith, fun X hX => ?_⟩
  have hnorm : M < ‖reflectSpace i₀ r X‖ := by
    have hdist := dist_reflectSpace_const i₀ r 0 X
    have htri : ‖reflectSpace i₀ 0 X‖ ≤ dist (reflectSpace i₀ r X) (reflectSpace i₀ 0 X) +
        ‖reflectSpace i₀ r X‖ := by
      simpa [dist_zero_right, dist_comm] using
        dist_triangle (reflectSpace i₀ 0 X) (reflectSpace i₀ r X) (0 : Space d)
    rw [norm_reflectSpace_zero, hdist, sub_zero, abs_of_pos hr] at htri
    linarith
  exact hU.eq_zero_of_lt_norm (by omega) hN.tendsto_atTop hc hM0 hM hnorm

/-- `fderiv ℝ Ũ` vanishes outside a ball. -/
theorem IsOdometerLimitZd.exists_fderiv_depthLimit_eq_zero_of_lt_norm (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ X : Space d, R < ‖X‖ → fderiv ℝ (depthLimit (by omega) U) X = 0 := by
  obtain ⟨R, hR0, hR⟩ := hU.depthLimit_eq_zero_of_lt_norm hd hu hN hc
  refine ⟨R, hR0, fun X hX => ?_⟩
  have hev : depthLimit (by omega) U =ᶠ[𝓝 X] fun _ => (0 : ℝ) := by
    have hopen : IsOpen {Y : Space d | R < ‖Y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hX] with Y hY
    exact hR Y hY
  rw [hev.fderiv_eq]
  exact fderiv_const_apply (0 : ℝ)

/-- `fderiv ℝ Ũ` vanishes on `{X | X_0 ≤ 0}`. -/
theorem IsOdometerLimitZd.fderiv_depthLimit_eq_zero_of_nonpos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ⟨0, by omega⟩ ≤ 0) :
    fderiv ℝ (depthLimit (by omega) U) X = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hneg : ∀ Y : Space d, Y i₀ < 0 → fderiv ℝ (depthLimit (by omega) U) Y = 0 := by
    intro Y hY
    have hopen : IsOpen {Z : Space d | Z i₀ < 0} :=
      isOpen_lt (EuclideanSpace.proj i₀).continuous continuous_const
    have hev : depthLimit (by omega) U =ᶠ[𝓝 Y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hY] with Z hZ
      exact hU.depthLimit_eq_zero_of_nonpos hd hu hN hc hZ.le
    rw [hev.fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  rcases lt_or_eq_of_le hX with hlt | heq
  · exact hneg X hlt
  · have hr : 0 < poleRadius (by omega) U := hU.poleRadius_pos hd hu hN hc
    have hcont : ContinuousAt (fderiv ℝ (depthLimit (by omega) U)) X := by
      have hopen : IsOpen {Y : Space d | Y i₀ < poleRadius (by omega) U} :=
        isOpen_lt (EuclideanSpace.proj i₀).continuous continuous_const
      have hXmem : X ∈ {Y : Space d | Y i₀ < poleRadius (by omega) U} := by
        simpa [i₀, heq] using hr
      exact (hU.continuousOn_fderiv_depthLimit hd hu hN hc).continuousAt (hopen.mem_nhds hXmem)
    let seq : ℕ → Space d := fun m => X - (1 / (m + 1 : ℝ)) • toEuclidean (unitVec i₀)
    have hseq_lim : Tendsto seq atTop (𝓝 X) := by
      have h0 : Tendsto (fun m : ℕ => (1 / (m + 1 : ℝ)) • toEuclidean (unitVec i₀))
          atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const
          (toEuclidean (unitVec i₀))
      simpa [seq] using (tendsto_const_nhds (x := X)).sub h0
    have hlim1 : Tendsto (fun m => fderiv ℝ (depthLimit (by omega) U) (seq m)) atTop
        (𝓝 (fderiv ℝ (depthLimit (by omega) U) X)) :=
      hcont.tendsto.comp hseq_lim
    have hlim2 : Tendsto (fun m => fderiv ℝ (depthLimit (by omega) U) (seq m)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun m => (hneg (seq m) ?_).symm
      have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      have hcoord : seq m i₀ = X i₀ - 1 / (m + 1 : ℝ) := by
        simp [seq, unitVec]
      have hXi0 : X i₀ = 0 := heq
      linarith
    exact tendsto_nhds_unique hlim1 hlim2

/-- For `t₁ < r_K`, `fderiv ℝ Ũ` is uniformly continuous on `{X | X_0 ≤ t₁}` (since it is
continuous on `{X_0 < r_K}` and vanishes outside a compact subset of `{0 ≤ X_0 ≤ t₁}`). -/
theorem IsOdometerLimitZd.uniformContinuousOn_fderiv_depthLimit (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁ : t₁ < poleRadius (by omega) U) :
    UniformContinuousOn (fderiv ℝ (depthLimit (by omega) U))
      {X : Space d | X ⟨0, by omega⟩ ≤ t₁} := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨R, hR0, hR⟩ := hU.exists_fderiv_depthLimit_eq_zero_of_lt_norm hd hu hN hc
  set K : Set (Space d) :=
    Metric.closedBall (0 : Space d) (R + 2) ∩ {X : Space d | -1 ≤ X i₀ ∧ X i₀ ≤ t₁}
  have hKcomp : IsCompact K :=
    (isCompact_closedBall (0 : Space d) (R + 2)).inter_right
      ((isClosed_le continuous_const (EuclideanSpace.proj i₀).continuous).inter
        (isClosed_le (EuclideanSpace.proj i₀).continuous continuous_const))
  have hKsub : K ⊆ {X : Space d | X i₀ < poleRadius (by omega) U} := fun X hX =>
    hX.2.2.trans_lt ht₁
  have hKunif : UniformContinuousOn (fderiv ℝ (depthLimit (by omega) U)) K :=
    hKcomp.uniformContinuousOn_of_continuous
      ((hU.continuousOn_fderiv_depthLimit hd hu hN hc).mono hKsub)
  rw [Metric.uniformContinuousOn_iff] at hKunif ⊢
  intro ε hε
  obtain ⟨η, hη, hη_bound⟩ := hKunif ε hε
  refine ⟨min η 1, lt_min hη one_pos, fun X hX Y hY hdist => ?_⟩
  have hdist_η : dist X Y < η := hdist.trans_le (min_le_left _ _)
  have hdist_1 : dist X Y < 1 := hdist.trans_le (min_le_right _ _)
  have hcoord_diff : |X i₀ - Y i₀| < 1 := by
    have h1 : ‖(X - Y) i₀‖ ≤ ‖X - Y‖ := PiLp.norm_apply_le _ i₀
    rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
    exact h1.trans_lt hdist_1
  have hnorm_diff : |‖X‖ - ‖Y‖| < 1 := by
    have h1 : |‖X‖ - ‖Y‖| ≤ dist X Y := abs_norm_sub_norm_le X Y
    exact h1.trans_lt hdist_1
  by_cases hXK : X ∈ K
  · by_cases hYK : Y ∈ K
    · exact hη_bound X hXK Y hYK hdist_η
    · -- `Y ∉ K`: either `‖Y‖ > R + 2` (so `‖X‖ > R`) or `Y i₀ < -1` (so `X i₀ < 0`)
      have hfx : fderiv ℝ (depthLimit (by omega) U) X = 0 := by
        by_cases hYn : R + 2 < ‖Y‖
        · exact hR X (by linarith [(abs_lt.1 hnorm_diff).1])
        · have hY0 : Y i₀ < -1 := by
            by_contra hge
            push Not at hge
            exact hYK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hge, hY⟩
          exact hU.fderiv_depthLimit_eq_zero_of_nonpos hd hu hN hc
            (by linarith [(abs_lt.1 hcoord_diff).2])
      have hfy : fderiv ℝ (depthLimit (by omega) U) Y = 0 := by
        by_cases hYn : R + 2 < ‖Y‖
        · exact hR Y (by linarith)
        · have hY0 : Y i₀ < -1 := by
            by_contra hge
            push Not at hge
            exact hYK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hge, hY⟩
          exact hU.fderiv_depthLimit_eq_zero_of_nonpos hd hu hN hc (by linarith)
      simp [hfx, hfy, hε]
  · -- `X ∉ K`, so both `fderiv Ũ X = 0` and `fderiv Ũ Y = 0`
    have hfx : fderiv ℝ (depthLimit (by omega) U) X = 0 := by
      by_cases hXn : R + 2 < ‖X‖
      · exact hR X (by linarith)
      · have hX0 : X i₀ < -1 := by
          by_contra hge
          push Not at hge
          exact hXK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hge, hX⟩
        exact hU.fderiv_depthLimit_eq_zero_of_nonpos hd hu hN hc (by linarith)
    have hfy : fderiv ℝ (depthLimit (by omega) U) Y = 0 := by
      by_cases hXn : R + 2 < ‖X‖
      · exact hR Y (by linarith [(abs_lt.1 hnorm_diff).2])
      · have hX0 : X i₀ < -1 := by
          by_contra hge
          push Not at hge
          exact hXK ⟨by rw [Metric.mem_closedBall, dist_zero_right]; linarith, hge, hX⟩
        exact hU.fderiv_depthLimit_eq_zero_of_nonpos hd hu hN hc
          (by linarith [(abs_lt.1 hcoord_diff).1])
    simp [hfx, hfy, hε]

/-! ### Lemma 9.6, Step 1: (9.3) at `t = t₁` for small `δ` -/

/-- Directional derivative of `Ũ` along a transverse coordinate `i ≠ 0`. -/
lemma IsOdometerLimitZd.hasDerivAt_depthLimit_line (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {X : Space d}
    (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U) (s : ℝ) :
    HasDerivAt
      (fun τ : ℝ => depthLimit (by omega) U (X + (τ - X i) • toEuclidean (unitVec i)))
      (fderiv ℝ (depthLimit (by omega) U) (X + (s - X i) • toEuclidean (unitVec i))
        (toEuclidean (unitVec i)))
      s := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set p : ℝ → Space d := fun τ => X + (τ - X i) • toEuclidean (unitVec i)
  have hi0 : i₀ ≠ i := hi.symm
  have hp0 : (p s) i₀ = X i₀ := by
    simp [p, unitVec, hi0]
  have hp_lt : (p s) i₀ < poleRadius (by omega) U := by rwa [hp0]
  have hdiff : HasFDerivAt (depthLimit (by omega) U)
      (fderiv ℝ (depthLimit (by omega) U) (p s)) (p s) :=
    (hU.differentiableAt_depthLimit hd hu hN hc hp_lt).hasFDerivAt
  have hline : HasDerivAt p (toEuclidean (unitVec i)) s := by
    have h1 : HasDerivAt (fun τ : ℝ => τ - X i) 1 s := (hasDerivAt_id s).sub_const (X i)
    have h2 : HasDerivAt (fun τ : ℝ => (τ - X i) • toEuclidean (unitVec i))
        ((1 : ℝ) • toEuclidean (unitVec i)) s := h1.smul_const (toEuclidean (unitVec i))
    simpa [p] using h2.const_add X
  exact hdiff.comp_hasDerivAt s hline

/-- **Lemma 9.6, Step 1.** For `0 < t₁ < r_K`, there exists `δ > 0` such that (9.3) holds at
`t = t₁` for every transverse coordinate `i ≠ 0` and every `0 < b ≤ 2 δ`:
`Ũ(t₁, z', s) ≤ Ũ(t₁, z', s + b) + t₁ (s + b / 2)` for `s ≥ -b / 2`. -/
theorem IsOdometerLimitZd.exists_depthLimit_slope_at_level (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
      ∀ (b : ℝ), 0 < b → b ≤ 2 * δ →
      ∀ (X : Space d), X ⟨0, by omega⟩ = t₁ → -b / 2 ≤ X i →
        depthLimit (by omega) U X ≤
          depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) + t₁ * (X i + b / 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hunif := Metric.uniformContinuousOn_iff.1
    (hU.uniformContinuousOn_fderiv_depthLimit hd hu hN hc ht₁r) t₁ ht₁0
  obtain ⟨η, hη, hη_bound⟩ := hunif
  refine ⟨η / 4, by linarith, fun i hi b hb0 hbδ X hXt hXs => ?_⟩
  set e : Space d := toEuclidean (unitVec i)
  set p : ℝ → Space d := fun τ => X + (τ - X i) • e
  set g : ℝ → ℝ := fun τ =>
    depthLimit (by omega) U (p τ) - depthLimit (by omega) U (p (τ + b))
  have hp_eq : p (X i) = X := by simp [p]
  have hp_shift : p (X i + b) = X + b • e := by
    simp [p]
  have hp_symm : p (-b / 2 + b) = reflectSpace i 0 (p (-b / 2)) := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [p, e, unitVec]
      ring
    · simp [p, e, reflectSpace_apply, hj, unitVec]
  have hi0 : i₀ ≠ i := hi.symm
  have hp_coord : ∀ τ, (p τ) i₀ = t₁ := fun τ => by
    simp [p, e, unitVec, hi0, i₀, hXt]
  have hg_zero : g (-b / 2) = 0 := by
    dsimp [g]
    rw [hp_symm, hU.depthLimit_reflectSpace_zero hd hu hN hc hi
      (by rw [hp_coord]; exact ht₁r), sub_self]
  have hg_deriv : ∀ τ : ℝ, HasDerivAt g
      (fderiv ℝ (depthLimit (by omega) U) (p τ) e -
        fderiv ℝ (depthLimit (by omega) U) (p (τ + b)) e) τ := by
    intro τ
    have hXlt : X ⟨0, by omega⟩ < poleRadius (by omega) U := by rw [hXt]; exact ht₁r
    have h1 := hU.hasDerivAt_depthLimit_line hd hu hN hc hi hXlt τ
    have h2_base := hU.hasDerivAt_depthLimit_line hd hu hN hc hi hXlt (τ + b)
    have h2 : HasDerivAt (fun s => depthLimit (by omega) U (p (s + b)))
        (fderiv ℝ (depthLimit (by omega) U) (p (τ + b)) e) τ := by
      simpa [Function.comp_def, p, e] using h2_base.comp τ ((hasDerivAt_id τ).add_const b)
    exact h1.sub h2
  have hg_bound : ∀ τ : ℝ,
      |fderiv ℝ (depthLimit (by omega) U) (p τ) e -
        fderiv ℝ (depthLimit (by omega) U) (p (τ + b)) e| ≤ t₁ := by
    intro τ
    have hdist : dist (p τ) (p (τ + b)) < η := by
      have hsub : p τ - p (τ + b) = (-b) • e := by
        dsimp [p]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        congr 1
        ring
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb0,
        norm_toEuclidean_unitVec, mul_one]
      linarith
    have hfd := hη_bound (p τ) (hp_coord τ).le (p (τ + b)) (hp_coord (τ + b)).le hdist
    rw [dist_eq_norm] at hfd
    have happ : |(fderiv ℝ (depthLimit (by omega) U) (p τ) -
        fderiv ℝ (depthLimit (by omega) U) (p (τ + b))) e| ≤
        ‖fderiv ℝ (depthLimit (by omega) U) (p τ) -
          fderiv ℝ (depthLimit (by omega) U) (p (τ + b))‖ * ‖e‖ := by
      simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm
        (fderiv ℝ (depthLimit (by omega) U) (p τ) -
          fderiv ℝ (depthLimit (by omega) U) (p (τ + b))) e
    rw [sub_apply, norm_toEuclidean_unitVec, mul_one] at happ
    exact happ.trans hfd.le
  rcases eq_or_lt_of_le hXs with hEq | hLt
  · have : g (X i) = 0 := by rw [← hEq, hg_zero]
    dsimp [g] at this
    rw [hp_eq, hp_shift] at this
    have hzero : X i + b / 2 = 0 := by linarith
    rw [hzero, mul_zero]
    linarith
  · obtain ⟨c, -, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun τ => fderiv ℝ (depthLimit (by omega) U) (p τ) e -
        fderiv ℝ (depthLimit (by omega) U) (p (τ + b)) e)
      hLt
      (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ => hg_deriv τ)
    have hpos : 0 < X i - (-b / 2) := by linarith
    have hval : g (X i) = (fderiv ℝ (depthLimit (by omega) U) (p c) e -
        fderiv ℝ (depthLimit (by omega) U) (p (c + b)) e) * (X i - (-b / 2)) := by
      rw [hg_zero, sub_zero] at hc_eq
      exact (eq_div_iff hpos.ne').1 hc_eq |>.symm
    have hle : g (X i) ≤ t₁ * (X i + b / 2) := by
      have h1 := (abs_le.1 (hg_bound c)).2
      have h2 : X i - (-b / 2) = X i + b / 2 := by ring
      rw [hval, h2]
      exact mul_le_mul_of_nonneg_right h1 (by linarith)
    dsimp [g] at hle
    rw [hp_eq, hp_shift] at hle
    linarith

end DepthLimitRegularity

/-! ### Lemma 9.6, Steps 2–3: discrete comparison and `h² ℓ_n → 0` -/

private lemma reflect_add_zsmul_of_ne {i₀ i : Fin d} (hi : i ≠ i₀) (m c : ℤ) (x : Site d) :
    reflect i₀ m (x + c • unitVec i) = reflect i₀ m x + c • unitVec i := by
  funext j
  by_cases hj : j = i₀
  · subst hj
    simp [reflect_apply, unitVec, hi.symm]
  · simp [reflect_apply, hj]

private lemma laplacian_allOpen_comp_add (f : Site d → ℤ) (v y : Site d) :
    laplacian (allOpen d) (fun z => f (z + v)) y = laplacian (allOpen d) f (y + v) := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : y + unitVec k + v = y + v + unitVec k := by abel
  have h2 : y - unitVec k + v = y + v - unitVec k := by abel
  rw [h1, h2]

private lemma laplacian_allOpen_bilinear {i₀ i : Fin d} (hi : i ≠ i₀) (m p : ℤ) (y : Site d) :
    laplacian (allOpen d) (fun z => (m - z i₀) * (z i + p)) y = 0 := by
  rw [laplacian_allOpen_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk0 : k = i₀
  · subst hk0
    simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hi, two_nsmul]
    ring
  · by_cases hki : k = i
    · subst hki
      simp only [Pi.add_apply, Pi.sub_apply, unitVec, Pi.single_eq_same,
        Pi.single_eq_of_ne hi.symm, two_nsmul]
      ring
    · simp only [Pi.add_apply, Pi.sub_apply, unitVec,
        Pi.single_eq_of_ne (Ne.symm hk0), Pi.single_eq_of_ne (Ne.symm hki), two_nsmul]
      ring

private lemma laplacian_allOpen_congr {f g : Site d → ℤ} {y : Site d} (h0 : f y = g y)
    (hp : ∀ k : Fin d, f (y + unitVec k) = g (y + unitVec k))
    (hm : ∀ k : Fin d, f (y - unitVec k) = g (y - unitVec k)) :
    laplacian (allOpen d) f y = laplacian (allOpen d) g y := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h0, hp k, hm k]

private lemma laplacian_allOpen_add_add_const (f g : Site d → ℤ) (c : ℤ) (y : Site d) :
    laplacian (allOpen d) (fun z => f z + g z + c) y =
      laplacian (allOpen d) f y + laplacian (allOpen d) g y := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [two_nsmul]
  ring

section DiscreteComparison

/-- **Lemma 9.6, Step 2 (discrete comparison).** Fix a transverse coordinate `i ≠ 0`, a depth `a`
with `a < m_n`, an even transverse shift `2 * p`, and a nonnegative integer `ℓ`. If
`ũ_n(a, z', s) ≤ ũ_n(a, z', s + 2p) + a (s + p) + ℓ` for all `s ≥ -p`, then
`ũ_n(j, z', s) ≤ ũ_n(j, z', s + 2p) + j (s + p) + ℓ` for all `0 ≤ j ≤ a` and `s ≥ -p`. -/
theorem IsOdometer.depthOdometer_le_slopeBarrier (hd : 2 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {a : ℤ}
    (ham : a < depthShift (by omega) u) (p ℓ : ℕ)
    (hbdy : ∀ x : Site d, x ⟨0, by omega⟩ = a → -(p : ℤ) ≤ x i →
      depthOdometer (by omega) u x ≤
        depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
          (a * (x i + p)).toNat + ℓ) :
    ∀ x : Site d, 0 ≤ x ⟨0, by omega⟩ → x ⟨0, by omega⟩ ≤ a → -(p : ℤ) ≤ x i →
      depthOdometer (by omega) u x ≤
        depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
          (x ⟨0, by omega⟩ * (x i + p)).toNat + ℓ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set m : ℤ := depthShift (by omega) u
  let v : Site d := (2 * (p : ℤ)) • unitVec i
  let D : Set (Site d) := {y : Site d | m - a < y i₀ ∧ y i₀ < m ∧ -(p : ℤ) < y i}
  let φ : Site d → ℕ := fun y => u (y + v) + ((m - y i₀) * (y i + p)).toNat + ℓ
  have hv_i0 : v i₀ = 0 := by
    have hne : i₀ ≠ i := hi.symm
    simp [v, unitVec, hne]
  have hv_i : v i = 2 * (p : ℤ) := by
    simp [v, unitVec]
  have h0D : (0 : Site d) ∉ D := by
    intro h0
    have : m - a < (0 : Site d) i₀ := h0.1
    simp only [Pi.zero_apply] at this
    omega
  -- Helper: on the reflection hyperplane `y i = -p`, `u y ≤ φ y` by symmetry in `i`.
  have hsymm : ∀ y : Site d, y i = -(p : ℤ) → u y ≤ φ y := by
    intro y hy
    have href : y + v = reflect i 0 y := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, hv_i, reflect_apply_self]
        omega
      · simp [v, unitVec, reflect_apply, hj]
    have heq : u (y + v) = u y := by
      rw [href]
      exact hu.apply_reflect_zero i y
    dsimp [φ]
    omega
  -- Lemma 9.1 on `D` gives `u y ≤ φ y` for all `y ∈ D`.
  have hcomp : ∀ y ∈ D, u y ≤ φ y := by
    refine hu.le_on_of_laplacian_le h0D fun y hy _ => ⟨?_, ?_⟩
    · -- `-Δ φ ≤ 2d - 1` at `y ∈ D`
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hcast : ∀ z : Site d, z i₀ ≤ m → -(p : ℤ) ≤ z i →
          (φ z : ℤ) = (u (z + v) : ℤ) + (m - z i₀) * (z i + p) + (ℓ : ℤ) := by
        intro z hz0 hzi
        have hnn : 0 ≤ (m - z i₀) * (z i + p) := mul_nonneg (by omega) (by omega)
        simp only [φ, Nat.cast_add, Int.toNat_of_nonneg hnn]
      have hlap_eq : laplacian (allOpen d) (fun z => (φ z : ℤ)) y =
          laplacian (allOpen d)
            (fun z => (u (z + v) : ℤ) + (m - z i₀) * (z i + p) + (ℓ : ℤ)) y := by
        refine laplacian_allOpen_congr (hcast y hy2.le hy3.le) (fun k => ?_) (fun k => ?_)
        · refine hcast (y + unitVec k) ?_ ?_
          · by_cases hk : k = i₀
            · subst hk; simp [unitVec]; omega
            · simp [unitVec, Ne.symm hk]; omega
          · by_cases hk : k = i
            · subst hk; simp [unitVec]; omega
            · simp [unitVec, Ne.symm hk]; omega
        · refine hcast (y - unitVec k) ?_ ?_
          · by_cases hk : k = i₀
            · subst hk; simp [unitVec]; omega
            · simp [unitVec, Ne.symm hk]; omega
          · by_cases hk : k = i
            · subst hk; simp [unitVec]; omega
            · simp [unitVec, Ne.symm hk]; omega
      rw [hlap_eq, laplacian_allOpen_add_add_const,
        laplacian_allOpen_comp_add (fun w => (u w : ℤ)) v y,
        laplacian_allOpen_bilinear hi m p y, add_zero]
      have hyv0 : y + v ≠ 0 := by
        intro h0
        have hcoord : (y + v) i₀ = 0 := by rw [h0]; rfl
        simp only [Pi.add_apply, hv_i0, add_zero] at hcoord
        omega
      exact hu.neg_laplacian_le_allOpen (by omega) hyv0
    · -- Boundary `y' ∉ D` adjacent to `y ∈ D`
      obtain ⟨hy1, hy2, hy3⟩ := hy
      intro y' hyy' hy'D
      have hstep : ∀ j : Fin d, y' j = y j ∨ y' j = y j + 1 ∨ y' j = y j - 1 := by
        intro j
        obtain ⟨k, (⟨rfl, -⟩ | ⟨h, -⟩)⟩ := hyy'
        · by_cases hk : j = k
          · subst hk; right; left; simp [unitVec]
          · left; simp [unitVec, hk]
        · by_cases hk : j = k
          · subst hk
            right; right
            have : y j = y' j + 1 := by simpa [unitVec] using congrFun h j
            omega
          · left
            have : y j = y' j := by simpa [unitVec, hk] using congrFun h j
            exact this.symm
      have h0_range : m - a ≤ y' i₀ ∧ y' i₀ ≤ m := by
        rcases hstep i₀ with h | h | h <;> omega
      have hi_range : -(p : ℤ) ≤ y' i := by
        rcases hstep i with h | h | h <;> omega
      have hcases : y' i₀ = m ∨ y' i = -(p : ℤ) ∨ y' i₀ = m - a := by
        have hnot : ¬ (m - a < y' i₀ ∧ y' i₀ < m ∧ -(p : ℤ) < y' i) := hy'D
        omega
      rcases hcases with htop | hside | hbot
      · have hu0 : u y' = 0 := by
          by_contra hne
          have hlt := hu.coord_lt_depthShift (by omega) hn (Nat.pos_of_ne_zero hne)
          change y' i₀ < m at hlt
          omega
        simp [hu0]
      · exact hsymm y' hside
      · let x : Site d := reflect i₀ m y'
        have hx0 : x ⟨0, by omega⟩ = a := by
          change reflect i₀ m y' i₀ = a
          rw [reflect_apply_self]; omega
        have hxi : -(p : ℤ) ≤ x i := by
          dsimp only [x]
          rw [reflect_apply_of_ne y' hi]; exact hi_range
        have hb := hbdy x hx0 hxi
        have hrx : reflect i₀ m x = y' := reflect_reflect y'
        have hrxv : reflect i₀ m (x + v) = y' + v := by
          rw [reflect_add_zsmul_of_ne hi m (2 * (p : ℤ)) x, hrx]
        have hax : m - y' i₀ = a := by omega
        have hxi_eq : x i = y' i := reflect_apply_of_ne y' hi
        change u (reflect i₀ m x) ≤
          u (reflect i₀ m (x + v)) + (a * (x i + p)).toNat + ℓ at hb
        rw [hrx, hrxv, hxi_eq, ← hax] at hb
        exact hb
  -- Translate back to depth coordinates for all `0 ≤ x i₀ ≤ a` and `-p ≤ x i`.
  intro x hx0 hxa hxi
  rcases eq_or_lt_of_le hx0 with hx0_eq | hx0_lt
  · have hu0 : depthOdometer (by omega) u x = 0 :=
      hu.depthOdometer_eq_zero_of_nonpos (by omega) hn (by omega)
    simp [hu0]
  · rcases eq_or_lt_of_le hxa with hxa_eq | hxa_lt
    · rw [hxa_eq]
      exact hbdy x hxa_eq hxi
    · rcases eq_or_lt_of_le hxi with hxi_eq | hxi_lt
      · have hy := hsymm (reflect i₀ m x) (by rw [reflect_apply_of_ne x hi]; omega)
        have hrxv : reflect i₀ m x + v = reflect i₀ m (x + v) :=
          (reflect_add_zsmul_of_ne hi m (2 * (p : ℤ)) x).symm
        have hsub : m - (reflect i₀ m x) i₀ = x i₀ := by rw [reflect_apply_self]; ring
        have hcoord : (reflect i₀ m x) i = x i := reflect_apply_of_ne x hi
        dsimp only [φ] at hy
        rw [hrxv, hsub, hcoord] at hy
        exact hy
      · let y : Site d := reflect i₀ m x
        have hx0_lt' : 0 < x i₀ := hx0_lt
        have hxa_lt' : x i₀ < a := hxa_lt
        have hyD : y ∈ D := by
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [y]; rw [reflect_apply_self]; omega
          · dsimp only [y]; rw [reflect_apply_self]; omega
          · dsimp only [y]; rw [reflect_apply_of_ne x hi]; exact hxi_lt
        have hle := hcomp y hyD
        have hrxv : y + v = reflect i₀ m (x + v) :=
          (reflect_add_zsmul_of_ne hi m (2 * (p : ℤ)) x).symm
        have hsub : m - y i₀ = x i₀ := by dsimp only [y]; rw [reflect_apply_self]; ring
        have hcoord : y i = x i := reflect_apply_of_ne x hi
        dsimp only [φ] at hle
        rw [hrxv, hsub, hcoord] at hle
        exact hle

/-- The least nonnegative integer `ℓ_n` such that
`ũ_n(a, z', s) ≤ ũ_n(a, z', s + 2p) + a (s + p) + ℓ_n` for all `s ≥ -p`. -/
noncomputable def slopeDeficit (hd : 2 ≤ d) (u : Site d → ℕ) (i : Fin d) (a : ℤ) (p : ℕ) : ℕ :=
  sSup {ℓ : ℕ | ∃ x : Site d, x ⟨0, by omega⟩ = a ∧ -(p : ℤ) ≤ x i ∧
    0 < depthOdometer (by omega) u x ∧
    ℓ = depthOdometer (by omega) u x -
      (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) + (a * (x i + p)).toNat)}

private lemma finite_slopeDeficit_set (hd : 2 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d) (a : ℤ) (p : ℕ) :
    {ℓ : ℕ | ∃ x : Site d, x ⟨0, by omega⟩ = a ∧ -(p : ℤ) ≤ x i ∧
      0 < depthOdometer (by omega) u x ∧
      ℓ = depthOdometer (by omega) u x -
        (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
          (a * (x i + p)).toNat)}.Finite := by
  have hpos_fin : {x : Site d | 0 < depthOdometer (by omega) u x}.Finite := by
    change (reflect ⟨0, by omega⟩ (depthShift (by omega) u) ⁻¹' {y : Site d | 0 < u y}).Finite
    exact hu.finite_pos.preimage reflect_injective.injOn
  have hsub_fin : {x : Site d | x ⟨0, by omega⟩ = a ∧ -(p : ℤ) ≤ x i ∧
      0 < depthOdometer (by omega) u x}.Finite :=
    hpos_fin.subset fun _ hx => hx.2.2
  refine (hsub_fin.image fun x => depthOdometer (by omega) u x -
    (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
      (a * (x i + p)).toNat)).subset ?_
  rintro ℓ ⟨x, hx0, hxi, hxpos, rfl⟩
  exact ⟨x, ⟨hx0, hxi, hxpos⟩, rfl⟩

/-- `slopeDeficit` satisfies the boundary inequality on `{j = a, s ≥ -p}`. -/
theorem IsOdometer.depthOdometer_le_slopeBarrier_at_level (hd : 2 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (i : Fin d) (a : ℤ) (p : ℕ)
    (x : Site d) (hx0 : x ⟨0, by omega⟩ = a) (hxi : -(p : ℤ) ≤ x i) :
    depthOdometer (by omega) u x ≤
      depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
        (a * (x i + p)).toNat + slopeDeficit hd u i a p := by
  by_cases hpos : 0 < depthOdometer (by omega) u x
  · have hmem : depthOdometer (by omega) u x -
        (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) + (a * (x i + p)).toNat) ≤
        slopeDeficit hd u i a p :=
      le_csSup (finite_slopeDeficit_set hd hu i a p).bddAbove ⟨x, hx0, hxi, hpos, rfl⟩
    omega
  · have h0 : depthOdometer (by omega) u x = 0 := by omega
    simp [h0]

/-- If `slopeDeficit > 0`, it is attained at a site `x` with `ũ_n x > 0`. -/
theorem IsOdometer.exists_eq_slopeDeficit (hd : 2 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) {i : Fin d} {a : ℤ} {p : ℕ}
    (hpos : 0 < slopeDeficit hd u i a p) :
    ∃ x : Site d, x ⟨0, by omega⟩ = a ∧ -(p : ℤ) ≤ x i ∧
      0 < depthOdometer (by omega) u x ∧
      slopeDeficit hd u i a p = depthOdometer (by omega) u x -
        (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) + (a * (x i + p)).toNat) := by
  set S : Set ℕ := {ℓ : ℕ | ∃ x : Site d, x ⟨0, by omega⟩ = a ∧ -(p : ℤ) ≤ x i ∧
    0 < depthOdometer (by omega) u x ∧
    ℓ = depthOdometer (by omega) u x -
      (depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) + (a * (x i + p)).toNat)}
  have hfin : S.Finite := finite_slopeDeficit_set hd hu i a p
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have : slopeDeficit hd u i a p = 0 := by
      change sSup S = 0
      rw [hemp]
      exact csSup_empty
    omega
  let F : Finset ℕ := hfin.toFinset
  have hFne : F.Nonempty := by simpa [F] using hne
  have hgr : IsGreatest S (F.max' hFne) := by
    refine ⟨hfin.mem_toFinset.1 (Finset.max'_mem F hFne), fun ℓ hℓ => ?_⟩
    exact Finset.le_max' F ℓ (hfin.mem_toFinset.2 hℓ)
  have hmem : slopeDeficit hd u i a p ∈ S := by
    change sSup S ∈ S
    rw [hgr.csSup_eq]
    exact hgr.1
  exact hmem

/-- **Lemma 9.6, Step 2 (with minimal deficit).** For `a < m_n`, `ũ_n ≤ φ` on
`{0 ≤ j ≤ a, s ≥ -p}` with `ℓ = slopeDeficit`. -/
theorem IsOdometer.depthOdometer_le_slopeBarrier_deficit (hd : 2 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {a : ℤ}
    (ham : a < depthShift (by omega) u) (p : ℕ) :
    ∀ x : Site d, 0 ≤ x ⟨0, by omega⟩ → x ⟨0, by omega⟩ ≤ a → -(p : ℤ) ≤ x i →
      depthOdometer (by omega) u x ≤
        depthOdometer (by omega) u (x + (2 * p : ℤ) • unitVec i) +
          (x ⟨0, by omega⟩ * (x i + p)).toNat + slopeDeficit hd u i a p :=
  hu.depthOdometer_le_slopeBarrier hd hn hi ham p (slopeDeficit hd u i a p)
    fun x hx0 hxi => hu.depthOdometer_le_slopeBarrier_at_level hd i a p x hx0 hxi

/-- Rescaling a site shifted along `unitVec i`. -/
private lemma scaledPosition_add_zsmul (n : ℕ) (x : Site d) (c : ℤ) (i : Fin d) :
    scaledPosition d 0 n (x + c • unitVec i) =
      scaledPosition d 0 n x + ((c : ℝ) / scale d n) • toEuclidean (unitVec i) := by
  ext j
  by_cases hji : j = i
  · subst hji
    simp [scaledPosition, unitVec, div_eq_inv_mul]
    ring
  · simp [scaledPosition, unitVec, hji]

/-- **Lemma 9.6, Step 3.** If `0 < t₁ < r_K`, `i ≠ 0`, `b > 0`, and (9.3) holds at level `t₁`
for `(i, b)`, then for `a_k = ⌊t₁ * scale d (N k)⌋` and integers `p_k` with
`2 * p_k / scale d (N k) → b`, we have `h² ℓ_k → 0`. -/
theorem IsOdometerLimitZd.tendsto_slopeDeficit_div_scale_sq (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {b : ℝ} (hb0 : 0 < b)
    (hstep1 : ∀ X : Space d, X ⟨0, by omega⟩ = t₁ → -b / 2 ≤ X i →
      depthLimit (by omega) U X ≤
        depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) + t₁ * (X i + b / 2))
    {p : ℕ → ℕ}
    (hp : Tendsto (fun k => (2 * (p k : ℝ)) / scale d (N k)) atTop (𝓝 b)) :
    Tendsto
      (fun k => (slopeDeficit hd (u (N k)) i ⌊t₁ * scale d (N k)⌋ (p k) : ℝ) /
        scale d (N k) ^ 2)
      atTop (𝓝 0) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  have hr : 0 < r := hU.poleRadius_pos hd hu hN hc
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_pos hd hu
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  have hm := hU.tendsto_depthShift_div_scale hd hu hN hc
  have hp_half : Tendsto (fun k => (p k : ℝ) / scale d (N k)) atTop (𝓝 (b / 2)) := by
    have h := hp.div_const 2
    refine h.congr fun k => ?_
    ring
  -- Compact slab `C` containing all scaled points `X, Y, X', Y'`, avoiding `{X_0 ≥ r_K}`.
  set C : Set (Space d) :=
    Metric.closedBall (0 : Space d) (M + r + b + 4) ∩
      {Z : Space d | -1 ≤ Z i₀ ∧ Z i₀ ≤ t₁}
  have hCcomp : IsCompact C :=
    (isCompact_closedBall (0 : Space d) (M + r + b + 4)).inter_right
      ((isClosed_le continuous_const (EuclideanSpace.proj i₀).continuous).inter
        (isClosed_le (EuclideanSpace.proj i₀).continuous continuous_const))
  have hCcont : ContinuousOn (depthLimit (by omega) U) C := fun Z hZ =>
    (continuousAt_depthLimit_of_lt hd hc (hZ.2.2.trans_lt ht₁r)).continuousWithinAt
  have hCunif := Metric.uniformContinuousOn_iff.1
    (hCcomp.uniformContinuousOn_of_continuous hCcont)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε5 : 0 < ε / 5 := by linarith
  obtain ⟨η, hη, hUη⟩ := hCunif (ε / 5) hε5
  set B : ℝ := M + r + b / 2 + 2
  have hBpos : 0 < B := by positivity
  -- Thresholds for `1 / R_k` and `|p_k / R_k - b / 2|`.
  set γ₁ : ℝ := min (min (η / 2) 1) (min t₁ (ε / (10 * B)))
  have hγ₁ : 0 < γ₁ :=
    lt_min (lt_min (half_pos hη) one_pos) (lt_min ht₁0 (div_pos hε (by positivity)))
  set γ₂ : ℝ := min (min (η / 6) (1 / 2)) (ε / (20 * t₁))
  have hγ₂ : 0 < γ₂ :=
    lt_min (lt_min (by positivity) (by norm_num)) (div_pos hε (by positivity))
  filter_upwards [hR.eventually_gt_atTop 0,
    hN.tendsto_atTop.eventually hM,
    hm.eventually (Metric.ball_mem_nhds r one_pos),
    hRinv.eventually (gt_mem_nhds hγ₁),
    hp_half.eventually (Metric.ball_mem_nhds (b / 2) hγ₂),
    hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc ht₁r hε5] with
    k hRpos hMk hmk hinv hpk hstrip
  set Rk : ℝ := scale d (N k)
  set ak : ℤ := ⌊t₁ * Rk⌋
  set ℓk : ℕ := slopeDeficit hd (u (N k)) i ak (p k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  by_cases hℓ0 : ℓk = 0
  · simp [hℓ0, hε]
  · have hℓpos : 0 < ℓk := Nat.pos_of_ne_zero hℓ0
    obtain ⟨x, hx0, hxi, hxpos, hℓeq⟩ := (hu (N k)).exists_eq_slopeDeficit hd hℓpos
    -- Unpack the smallness hypotheses.
    have hinv_η : 1 / Rk < η / 2 := hinv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hinv_1 : 1 / Rk < 1 := hinv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hinv_t1 : 1 / Rk < t₁ := hinv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hinv_ε : 1 / Rk < ε / (10 * B) :=
      hinv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hpk_dist : |(p k : ℝ) / Rk - b / 2| < γ₂ := by
      simpa [Metric.mem_ball, Real.dist_eq, Rk] using hpk
    have hpk_η : |(p k : ℝ) / Rk - b / 2| < η / 6 :=
      hpk_dist.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hpk_half : |(p k : ℝ) / Rk - b / 2| < 1 / 2 :=
      hpk_dist.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hpk_ε : |(p k : ℝ) / Rk - b / 2| < ε / (20 * t₁) :=
      hpk_dist.trans_le (min_le_right _ _)
    have hmk_abs : |(depthShift (by omega) (u (N k)) : ℝ) / Rk - r| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq, Rk] using hmk
    -- Bounds on `ak / Rk`.
    have hak_le : (ak : ℝ) / Rk ≤ t₁ := (div_le_iff₀ hRpos).2 (Int.floor_le (t₁ * Rk))
    have hak_gt : t₁ - 1 / Rk < (ak : ℝ) / Rk := by
      have hlt : t₁ * Rk < (ak : ℝ) + 1 := Int.lt_floor_add_one (t₁ * Rk)
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hRpos]
      exact hlt
    have hak_pos : 0 < (ak : ℝ) / Rk := by linarith
    have hak_int_pos : 0 < ak := by
      have : (0 : ℝ) < (ak : ℝ) := by
        have := mul_pos hak_pos hRpos
        rwa [div_mul_cancel₀ _ hRpos.ne'] at this
      exact_mod_cast this
    -- Define the scaled sites `X, Y` and projected continuum points `X', Y'`.
    set e0 : Space d := toEuclidean (unitVec i₀)
    set ei : Space d := toEuclidean (unitVec i)
    set X : Space d := scaledPosition d 0 (N k) x
    set Y : Space d := scaledPosition d 0 (N k) (x + (2 * (p k : ℤ)) • unitVec i)
    have hX0 : X i₀ = (ak : ℝ) / Rk := by
      simp [X, scaledPosition, i₀, Rk, hx0, div_eq_inv_mul]
    have hXi : X i = (x i : ℝ) / Rk := by
      simp [X, scaledPosition, Rk, div_eq_inv_mul]
    have hXi_ge : -(p k : ℝ) / Rk ≤ X i := by
      have hxi' : -(p k : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hxi
      rw [hXi]
      exact div_le_div_of_nonneg_right hxi' hRpos.le
    have hY_eq : Y = X + (2 * (p k : ℝ) / Rk) • ei := by
      have h := scaledPosition_add_zsmul (N k) x (2 * (p k : ℤ)) i
      simpa [X, Y, Rk, ei, mul_div_assoc] using h
    have hY0 : Y i₀ = (ak : ℝ) / Rk := by
      have hne : i₀ ≠ i := hi.symm
      simp [hY_eq, hX0, ei, unitVec, hne]
    -- Norm bound on `X` from confinement.
    have hXnorm : ‖X‖ ≤ M + r + 1 := by
      set rk : ℝ := (depthShift (by omega) (u (N k)) : ℝ) / Rk
      have hynorm : ‖scaledPosition d 0 (N k)
          (reflect i₀ (depthShift (by omega) (u (N k))) x)‖ ≤ M := hMk _ hxpos
      rw [scaledPosition_reflect] at hynorm
      have hdist : dist (reflectSpace i₀ 0 X) (reflectSpace i₀ rk X) = |rk| := by
        simpa [sub_zero, abs_neg] using dist_reflectSpace_const i₀ 0 rk X
      have htri : ‖reflectSpace i₀ 0 X‖ ≤
          dist (reflectSpace i₀ 0 X) (reflectSpace i₀ rk X) + ‖reflectSpace i₀ rk X‖ := by
        simpa [dist_zero_right] using
          dist_triangle (reflectSpace i₀ 0 X) (reflectSpace i₀ rk X) (0 : Space d)
      rw [norm_reflectSpace_zero, hdist] at htri
      have hrk_abs : |rk| ≤ r + 1 := by
        have h2 := abs_lt.1 hmk_abs
        rw [abs_le]
        constructor <;> linarith
      linarith
    have hXi_abs : |X i| ≤ M + r + 1 := by
      have h1 : ‖X i‖ ≤ ‖X‖ := PiLp.norm_apply_le X i
      rw [Real.norm_eq_abs] at h1
      exact h1.trans hXnorm
    -- Define `X'` on `{Z_0 = t₁, Z_i ≥ -b/2}` and `Y' = X' + b • ei`.
    set s' : ℝ := max (X i) (-b / 2)
    set X' : Space d := X + (t₁ - X i₀) • e0 + (s' - X i) • ei
    set Y' : Space d := X' + b • ei
    have hX'0 : X' i₀ = t₁ := by
      have hne : i₀ ≠ i := hi.symm
      simp [X', e0, ei, unitVec, hne]
    have hX'i : X' i = s' := by
      have hne : i ≠ i₀ := hi
      simp [X', e0, ei, unitVec, hne]
    have hX'i_ge : -b / 2 ≤ X' i := by
      rw [hX'i]; exact le_max_right _ _
    have hY'0 : Y' i₀ = t₁ := by
      have hne : i₀ ≠ i := hi.symm
      simp [Y', hX'0, ei, unitVec, hne]
    have hs'_diff : |s' - X i| ≤ |(p k : ℝ) / Rk - b / 2| := by
      dsimp [s']
      rcases le_or_gt (-b / 2) (X i) with h | h
      · rw [max_eq_left h, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [max_eq_right h.le, abs_of_pos (by linarith)]
        have h1 : -b / 2 - X i ≤ (p k : ℝ) / Rk - b / 2 := by
          have : -(p k : ℝ) / Rk = -((p k : ℝ) / Rk) := neg_div _ _
          linarith
        exact h1.trans (le_abs_self _)
    have hdist_X : dist X X' < η := by
      rw [dist_comm, dist_eq_norm]
      have hsub : X' - X = (t₁ - X i₀) • e0 + (s' - X i) • ei := by
        simp [X', add_assoc]
      rw [hsub]
      have h1 : ‖(t₁ - X i₀) • e0 + (s' - X i) • ei‖ ≤
          ‖(t₁ - X i₀) • e0‖ + ‖(s' - X i) • ei‖ := norm_add_le _ _
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        norm_toEuclidean_unitVec, norm_toEuclidean_unitVec, mul_one, mul_one] at h1
      have ht_diff : |t₁ - X i₀| < 1 / Rk := by
        rw [hX0, abs_of_nonneg (by linarith)]
        linarith
      linarith
    have hdist_Y : dist Y Y' < η := by
      rw [dist_comm, dist_eq_norm]
      have hsub : Y' - Y = (X' - X) + (b - 2 * (p k : ℝ) / Rk) • ei := by
        rw [hY_eq]
        dsimp [Y']
        rw [sub_smul]
        abel
      rw [hsub]
      have h1 : ‖(X' - X) + (b - 2 * (p k : ℝ) / Rk) • ei‖ ≤
          ‖X' - X‖ + ‖(b - 2 * (p k : ℝ) / Rk) • ei‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, norm_toEuclidean_unitVec, mul_one] at h1
      have hXX' : ‖X' - X‖ < η / 2 + η / 6 := by
        have hsub' : X' - X = (t₁ - X i₀) • e0 + (s' - X i) • ei := by simp [X', add_assoc]
        rw [hsub']
        have h2 := norm_add_le ((t₁ - X i₀) • e0) ((s' - X i) • ei)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_toEuclidean_unitVec, norm_toEuclidean_unitVec, mul_one, mul_one] at h2
        have ht_diff : |t₁ - X i₀| < 1 / Rk := by
          rw [hX0, abs_of_nonneg (by linarith)]; linarith
        linarith
      have hb_diff : |b - 2 * (p k : ℝ) / Rk| = 2 * |(p k : ℝ) / Rk - b / 2| := by
        have : b - 2 * (p k : ℝ) / Rk = -(2 * ((p k : ℝ) / Rk - b / 2)) := by ring
        rw [this, abs_neg, abs_mul, abs_of_pos two_pos]
      linarith
    -- Membership of `X, Y, X', Y'` in the compact slab `C`.
    have hXC : X ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · rw [hX0]; linarith
      · rw [hX0]; exact hak_le
    have hYC : Y ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hY_eq]
        have h1 := norm_add_le X ((2 * (p k : ℝ) / Rk) • ei)
        rw [norm_smul, Real.norm_eq_abs, norm_toEuclidean_unitVec, mul_one] at h1
        have h2 : |2 * (p k : ℝ) / Rk| ≤ b + 1 := by
          have h3 := abs_lt.1 hpk_half
          rw [abs_of_nonneg (by positivity), mul_div_assoc]
          linarith
        linarith
      · rw [hY0]; linarith
      · rw [hY0]; exact hak_le
    have hX'C : X' ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hsub' : X' - X = (t₁ - X i₀) • e0 + (s' - X i) • ei := by simp [X', add_assoc]
        have htri : ‖X'‖ ≤ ‖X‖ + ‖X' - X‖ := by
          simpa using norm_add_le X (X' - X)
        have h2 : ‖X' - X‖ ≤ |t₁ - X i₀| + |s' - X i| := by
          rw [hsub']
          have h3 := norm_add_le ((t₁ - X i₀) • e0) ((s' - X i) • ei)
          simpa [e0, ei, norm_smul, Real.norm_eq_abs, norm_toEuclidean_unitVec] using h3
        have ht_diff : |t₁ - X i₀| < 1 / Rk := by
          rw [hX0, abs_of_nonneg (by linarith)]; linarith
        linarith
      · rw [hX'0]; linarith
      · rw [hX'0]
    have hY'C : Y' ∈ C := by
      refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h1 := norm_add_le X' (b • ei)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0, norm_toEuclidean_unitVec, mul_one] at h1
        have hX'n : ‖X'‖ ≤ M + r + 3 := by
          have hsub' : X' - X = (t₁ - X i₀) • e0 + (s' - X i) • ei := by simp [X', add_assoc]
          have htri : ‖X'‖ ≤ ‖X‖ + ‖X' - X‖ := by simpa using norm_add_le X (X' - X)
          have h2 : ‖X' - X‖ ≤ |t₁ - X i₀| + |s' - X i| := by
            rw [hsub']
            have h3 := norm_add_le ((t₁ - X i₀) • e0) ((s' - X i) • ei)
            simpa [e0, ei, norm_smul, Real.norm_eq_abs, norm_toEuclidean_unitVec] using h3
          have ht_diff : |t₁ - X i₀| < 1 / Rk := by
            rw [hX0, abs_of_nonneg (by linarith)]; linarith
          linarith
        linarith
      · rw [hY'0]; linarith
      · rw [hY'0]
    -- Apply (9.2), uniform continuity on `C`, and Step 1 at `X'`.
    have h92_X : |(depthOdometer (by omega) (u (N k)) x : ℝ) / Rk ^ 2 -
        depthLimit (by omega) U X| < ε / 5 :=
      hstrip x (by change X i₀ ≤ t₁; rw [hX0]; exact hak_le)
    have h92_Y : |(depthOdometer (by omega) (u (N k)) (x + (2 * (p k : ℤ)) • unitVec i) : ℝ) /
        Rk ^ 2 - depthLimit (by omega) U Y| < ε / 5 :=
      hstrip (x + (2 * (p k : ℤ)) • unitVec i) (by change Y i₀ ≤ t₁; rw [hY0]; exact hak_le)
    have huc_X : |depthLimit (by omega) U X - depthLimit (by omega) U X'| < ε / 5 := by
      rw [← Real.dist_eq]; exact hUη X hXC X' hX'C hdist_X
    have huc_Y : |depthLimit (by omega) U Y - depthLimit (by omega) U Y'| < ε / 5 := by
      rw [← Real.dist_eq]; exact hUη Y hYC Y' hY'C hdist_Y
    have hs1 : depthLimit (by omega) U X' ≤
        depthLimit (by omega) U Y' + t₁ * (X' i + b / 2) :=
      hstep1 X' hX'0 hX'i_ge
    -- Rewrite `ℓk / Rk²` as an exact real difference (since `0 < ℓk`).
    have hℓ_sub : (depthOdometer (by omega) (u (N k)) (x + (2 * (p k : ℤ)) • unitVec i) +
        (ak * (x i + p k)).toNat) ≤ depthOdometer (by omega) (u (N k)) x := by omega
    have hprod_nn : 0 ≤ ak * (x i + (p k : ℤ)) := mul_nonneg hak_int_pos.le (by omega)
    have hℓ_real : (ℓk : ℝ) / Rk ^ 2 =
        (depthOdometer (by omega) (u (N k)) x : ℝ) / Rk ^ 2 -
          (depthOdometer (by omega) (u (N k)) (x + (2 * (p k : ℤ)) • unitVec i) : ℝ) / Rk ^ 2 -
          ((ak : ℝ) / Rk) * (X i + (p k : ℝ) / Rk) := by
      have hcast_nat : (ℓk : ℝ) = (depthOdometer (by omega) (u (N k)) x : ℝ) -
          ((depthOdometer (by omega) (u (N k)) (x + (2 * (p k : ℤ)) • unitVec i) : ℝ) +
            ((ak * (x i + (p k : ℤ))).toNat : ℝ)) := by
        dsimp only [ℓk]
        rw [hℓeq, Nat.cast_sub hℓ_sub, Nat.cast_add]
      have hcast_prod : ((ak * (x i + (p k : ℤ))).toNat : ℝ) =
          (ak : ℝ) * ((x i : ℝ) + (p k : ℝ)) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hprod_nn]
        push_cast
        rfl
      rw [hcast_nat, hcast_prod, hXi]
      field_simp
      ring
    -- Bound the difference of the linear terms.
    have hlin : |t₁ * (X' i + b / 2) - ((ak : ℝ) / Rk) * (X i + (p k : ℝ) / Rk)| < ε / 5 := by
      have hdecomp : t₁ * (X' i + b / 2) - ((ak : ℝ) / Rk) * (X i + (p k : ℝ) / Rk) =
          (t₁ - (ak : ℝ) / Rk) * (X i + (p k : ℝ) / Rk) +
            t₁ * ((s' - X i) + (b / 2 - (p k : ℝ) / Rk)) := by
        rw [hX'i]; ring
      rw [hdecomp]
      have htri := abs_add_le ((t₁ - (ak : ℝ) / Rk) * (X i + (p k : ℝ) / Rk))
        (t₁ * ((s' - X i) + (b / 2 - (p k : ℝ) / Rk)))
      rw [abs_mul, abs_mul, abs_of_pos ht₁0] at htri
      have hterm1 : |t₁ - (ak : ℝ) / Rk| * |X i + (p k : ℝ) / Rk| < ε / 10 := by
        have h1 : |t₁ - (ak : ℝ) / Rk| < ε / (10 * B) := by
          rw [abs_of_nonneg (by linarith)]; linarith
        have h2 : |X i + (p k : ℝ) / Rk| ≤ B := by
          have h3 := abs_add_le (X i) ((p k : ℝ) / Rk)
          have h4 : |(p k : ℝ) / Rk| ≤ b / 2 + 1 := by
            have := abs_lt.1 hpk_half
            rw [abs_of_nonneg (by positivity)]
            linarith
          dsimp [B]
          linarith
        have h3 : |t₁ - (ak : ℝ) / Rk| * |X i + (p k : ℝ) / Rk| ≤
            |t₁ - (ak : ℝ) / Rk| * B :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        have h4 : |t₁ - (ak : ℝ) / Rk| * B < (ε / (10 * B)) * B :=
          mul_lt_mul_of_pos_right h1 hBpos
        have h5 : (ε / (10 * B)) * B = ε / 10 := by field_simp
        linarith
      have hterm2 : t₁ * |(s' - X i) + (b / 2 - (p k : ℝ) / Rk)| < ε / 10 := by
        have h1 : |(s' - X i) + (b / 2 - (p k : ℝ) / Rk)| ≤
            |s' - X i| + |b / 2 - (p k : ℝ) / Rk| := abs_add_le _ _
        have h2 : |b / 2 - (p k : ℝ) / Rk| = |(p k : ℝ) / Rk - b / 2| := abs_sub_comm _ _
        have h3 : |(s' - X i) + (b / 2 - (p k : ℝ) / Rk)| < 2 * (ε / (20 * t₁)) := by
          linarith
        have h4 : t₁ * |(s' - X i) + (b / 2 - (p k : ℝ) / Rk)| < t₁ * (2 * (ε / (20 * t₁))) :=
          mul_lt_mul_of_pos_left h3 ht₁0
        have h5 : t₁ * (2 * (ε / (20 * t₁))) = ε / 10 := by field_simp; ring
        linarith
      linarith
    -- Combine all five bounds.
    have h1 := (abs_lt.1 h92_X).2
    have h2 := (abs_lt.1 h92_Y).1
    have h3 := (abs_lt.1 huc_X).2
    have h4 := (abs_lt.1 huc_Y).1
    have h5 := (abs_lt.1 hlin).2
    rw [hℓ_real]
    linarith

end DiscreteComparison

/-! ### Lemma 9.6, Step 4: equations (9.3) and (9.4) -/

section Lemma96

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- Convergence of the rescaled depth odometer along any sequence of sites whose scaled positions
tend to a point `X` with `X_0 < r_K`. -/
theorem IsOdometerLimitZd.tendsto_depthOdometer_div_scale_sq (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U)
    {x : ℕ → Site d} (hx : Tendsto (fun k => scaledPosition d 0 (N k) (x k)) atTop (𝓝 X)) :
    Tendsto (fun k => (depthOdometer (by omega) (u (N k)) (x k) : ℝ) / scale d (N k) ^ 2)
      atTop (𝓝 (depthLimit (by omega) U X)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set T : ℝ := (X i₀ + poleRadius (by omega) U) / 2
  have hXT : X i₀ < T := by dsimp [T]; linarith
  have hTr : T < poleRadius (by omega) U := by dsimp [T]; linarith
  have hcoord : Tendsto (fun k => scaledPosition d 0 (N k) (x k) i₀) atTop (𝓝 (X i₀)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.tendsto X |>.comp hx
  have hleT : ∀ᶠ k in atTop, scaledPosition d 0 (N k) (x k) i₀ ≤ T :=
    (hcoord.eventually (gt_mem_nhds hXT)).mono fun _ h => h.le
  have hdiff : Tendsto (fun k =>
      (depthOdometer (by omega) (u (N k)) (x k) : ℝ) / scale d (N k) ^ 2 -
        depthLimit (by omega) U (scaledPosition d 0 (N k) (x k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hleT,
      hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hTr hε] with k hk hstrip
    simpa [Real.dist_eq] using hstrip (x k) hk
  have hUc : Tendsto (fun k => depthLimit (by omega) U (scaledPosition d 0 (N k) (x k)))
      atTop (𝓝 (depthLimit (by omega) U X)) :=
    (continuousAt_depthLimit_of_lt hd hc hX).tendsto.comp hx
  simpa using hdiff.add hUc

/-- Step 4 (interior points): if (9.3) holds at `t = t₁` for `(i, b)`, then it holds at every
interior point `0 < X_0 < t₁`, `-b / 2 < X_i`. -/
private lemma IsOdometerLimitZd.depthLimit_slope_of_interior (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {b : ℝ} (hb0 : 0 < b)
    (hstep1 : ∀ X : Space d, X ⟨0, by omega⟩ = t₁ → -b / 2 ≤ X i →
      depthLimit (by omega) U X ≤
        depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) + t₁ * (X i + b / 2))
    {X : Space d} (hX0 : 0 < X ⟨0, by omega⟩) (hXt : X ⟨0, by omega⟩ < t₁)
    (hXi : -b / 2 < X i) :
    depthLimit (by omega) U X ≤
      depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) +
        X ⟨0, by omega⟩ * (X i + b / 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  let p : ℕ → ℕ := fun k => ⌊(b / 2) * scale d (N k)⌋₊
  have hp_half : Tendsto (fun k => (p k : ℝ) / scale d (N k)) atTop (𝓝 (b / 2)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRinv
    filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
    have hnn : 0 ≤ (b / 2) * scale d (N k) := mul_nonneg (half_pos hb0).le hRpos.le
    have hle : (p k : ℝ) ≤ (b / 2) * scale d (N k) := Nat.floor_le hnn
    have hlt : (b / 2) * scale d (N k) < (p k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (p k : ℝ) / scale d (N k) ≤ b / 2 := (div_le_iff₀ hRpos).2 hle
    have h2 : b / 2 - 1 / scale d (N k) < (p k : ℝ) / scale d (N k) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hRpos]
      exact hlt
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hp : Tendsto (fun k => (2 * (p k : ℝ)) / scale d (N k)) atTop (𝓝 b) := by
    have h := hp_half.const_mul 2
    have hlim : 2 * (b / 2) = b := by ring
    rw [hlim] at h
    exact h.congr fun k => by ring
  let a : ℕ → ℤ := fun k => ⌊t₁ * scale d (N k)⌋
  have ha_lim : Tendsto (fun k => (a k : ℝ) / scale d (N k)) atTop (𝓝 t₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRinv
    filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
    have hle : (a k : ℝ) ≤ t₁ * scale d (N k) := Int.floor_le _
    have hlt : t₁ * scale d (N k) < (a k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : (a k : ℝ) / scale d (N k) ≤ t₁ := (div_le_iff₀ hRpos).2 hle
    have h2 : t₁ - 1 / scale d (N k) < (a k : ℝ) / scale d (N k) := by
      rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hRpos]
      exact hlt
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  let x : ℕ → Site d := fun k => latticeApprox (scale d (N k)) X
  have hx_pos : Tendsto (fun k => scaledPosition d 0 (N k) (x k)) atTop (𝓝 X) :=
    tendsto_scaledPosition_latticeApprox (by omega) hN.tendsto_atTop X
  have hx_shift : Tendsto (fun k => scaledPosition d 0 (N k) (x k + (2 * (p k : ℤ)) • unitVec i))
      atTop (𝓝 (X + b • toEuclidean (unitVec i))) := by
    have h := hx_pos.add (hp.smul_const (toEuclidean (unitVec i)))
    refine h.congr fun k => ?_
    rw [scaledPosition_add_zsmul]
    push_cast
    rfl
  have hx0_lim : Tendsto (fun k => (x k i₀ : ℝ) / scale d (N k)) atTop (𝓝 (X i₀)) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.tendsto X).comp hx_pos
    exact h.congr fun k => by simp [scaledPosition, div_eq_inv_mul]
  have hxi_lim : Tendsto (fun k => (x k i : ℝ) / scale d (N k)) atTop (𝓝 (X i)) := by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto X).comp hx_pos
    exact h.congr fun k => by simp [scaledPosition, div_eq_inv_mul]
  have hXr : X i₀ < poleRadius (by omega) U := hXt.trans ht₁r
  have hXbr : (X + b • toEuclidean (unitVec i)) i₀ < poleRadius (by omega) U := by
    have hne : i₀ ≠ i := hi.symm
    have heq : (X + b • toEuclidean (unitVec i)) i₀ = X i₀ := by
      simp [unitVec, hne]
    rw [heq]
    exact hXr
  have hlhs : Tendsto (fun k => (depthOdometer (by omega) (u (N k)) (x k) : ℝ) / scale d (N k) ^ 2)
      atTop (𝓝 (depthLimit (by omega) U X)) :=
    hU.tendsto_depthOdometer_div_scale_sq hd hu hN hc hXr hx_pos
  have hrhs1 : Tendsto (fun k =>
      (depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) : ℝ) /
        scale d (N k) ^ 2)
      atTop (𝓝 (depthLimit (by omega) U (X + b • toEuclidean (unitVec i)))) :=
    hU.tendsto_depthOdometer_div_scale_sq hd hu hN hc hXbr hx_shift
  have hrhs2 : Tendsto (fun k =>
      ((x k i₀ : ℝ) / scale d (N k)) * ((x k i : ℝ) / scale d (N k) + (p k : ℝ) / scale d (N k)))
      atTop (𝓝 (X i₀ * (X i + b / 2))) :=
    hx0_lim.mul (hxi_lim.add hp_half)
  have hrhs3 : Tendsto (fun k =>
      (slopeDeficit hd (u (N k)) i (a k) (p k) : ℝ) / scale d (N k) ^ 2) atTop (𝓝 0) :=
    hU.tendsto_slopeDeficit_div_scale_sq hd hu hN hc ht₁0 ht₁r hi hb0 hstep1 hp
  have hrhs : Tendsto (fun k =>
      (depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) : ℝ) /
        scale d (N k) ^ 2 +
      ((x k i₀ : ℝ) / scale d (N k)) * ((x k i : ℝ) / scale d (N k) + (p k : ℝ) / scale d (N k)) +
      (slopeDeficit hd (u (N k)) i (a k) (p k) : ℝ) / scale d (N k) ^ 2)
      atTop (𝓝 (depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) +
        X i₀ * (X i + b / 2))) := by
    simpa [add_zero] using (hrhs1.add hrhs2).add hrhs3
  have hm := hU.tendsto_depthShift_div_scale hd hu hN hc
  have ham_ev : ∀ᶠ k in atTop, a k < depthShift (by omega) (u (N k)) := by
    have hdiff : Tendsto (fun k =>
        (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k) - (a k : ℝ) / scale d (N k))
        atTop (𝓝 (poleRadius (by omega) U - t₁)) := hm.sub ha_lim
    filter_upwards [hR.eventually_gt_atTop 0,
      hdiff.eventually (lt_mem_nhds (sub_pos.2 ht₁r))] with k hRpos hpos
    have hlt : (a k : ℝ) / scale d (N k) < (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k) :=
      by linarith
    have hlt' : (a k : ℝ) < (depthShift (by omega) (u (N k)) : ℝ) :=
      (div_lt_div_iff_of_pos_right hRpos).1 hlt
    exact_mod_cast hlt'
  have hx0_ev : ∀ᶠ k in atTop, 0 ≤ x k i₀ := by
    filter_upwards [hR.eventually_gt_atTop 0,
      hx0_lim.eventually (lt_mem_nhds hX0)] with k hRpos hpos
    have h1 : (0 : ℝ) < (x k i₀ : ℝ) := by
      have := mul_pos hpos hRpos
      rwa [div_mul_cancel₀ _ hRpos.ne'] at this
    exact (Int.cast_lt (R := ℝ).1 (by simpa using h1)).le
  have hxa_ev : ∀ᶠ k in atTop, x k i₀ ≤ a k := by
    have hdiff : Tendsto (fun k => (a k : ℝ) / scale d (N k) - (x k i₀ : ℝ) / scale d (N k))
        atTop (𝓝 (t₁ - X i₀)) := ha_lim.sub hx0_lim
    filter_upwards [hR.eventually_gt_atTop 0,
      hdiff.eventually (lt_mem_nhds (sub_pos.2 hXt))] with k hRpos hpos
    have hlt : (x k i₀ : ℝ) / scale d (N k) < (a k : ℝ) / scale d (N k) := by linarith
    have hlt' : (x k i₀ : ℝ) < (a k : ℝ) := (div_lt_div_iff_of_pos_right hRpos).1 hlt
    exact (Int.cast_lt (R := ℝ).1 hlt').le
  have hxi_ev : ∀ᶠ k in atTop, -(p k : ℤ) ≤ x k i := by
    have hsum : Tendsto (fun k => (x k i : ℝ) / scale d (N k) + (p k : ℝ) / scale d (N k))
        atTop (𝓝 (X i + b / 2)) := hxi_lim.add hp_half
    filter_upwards [hR.eventually_gt_atTop 0,
      hsum.eventually (lt_mem_nhds (by linarith : 0 < X i + b / 2))] with k hRpos hpos
    have hlt : -((p k : ℝ) / scale d (N k)) < (x k i : ℝ) / scale d (N k) := by linarith
    rw [← neg_div] at hlt
    have hlt' : -(p k : ℝ) < (x k i : ℝ) := (div_lt_div_iff_of_pos_right hRpos).1 hlt
    have hlt'' : ((-(p k : ℤ) : ℤ) : ℝ) < (x k i : ℝ) := by simpa using hlt'
    exact (Int.cast_lt (R := ℝ).1 hlt'').le
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hR.eventually_gt_atTop 0,
    hN.tendsto_atTop.eventually_ge_atTop (2 * d),
    ham_ev, hx0_ev, hxa_ev, hxi_ev] with k hRpos hNk ham hx0 hxa hxi
  have hcomp := (hu (N k)).depthOdometer_le_slopeBarrier_deficit hd hNk hi ham (p k)
    (x k) hx0 hxa hxi
  have hprod_nn : 0 ≤ x k i₀ * (x k i + (p k : ℤ)) := mul_nonneg hx0 (by omega)
  have hcast : ((x k i₀ * (x k i + (p k : ℤ))).toNat : ℝ) =
      (x k i₀ : ℝ) * ((x k i : ℝ) + (p k : ℝ)) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hprod_nn]
    push_cast
    rfl
  have hreal : (depthOdometer (by omega) (u (N k)) (x k) : ℝ) ≤
      (depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) : ℝ) +
        (x k i₀ : ℝ) * ((x k i : ℝ) + (p k : ℝ)) +
        (slopeDeficit hd (u (N k)) i (a k) (p k) : ℝ) := by
    have h1 : (depthOdometer (by omega) (u (N k)) (x k) : ℝ) ≤
        ((depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) +
          (x k i₀ * (x k i + (p k : ℤ))).toNat +
          slopeDeficit hd (u (N k)) i (a k) (p k) : ℕ) : ℝ) := by
      exact_mod_cast hcomp
    simpa [Nat.cast_add, hcast] using h1
  have hdiv := div_le_div_of_nonneg_right hreal (sq_nonneg (scale d (N k)))
  have hrhs_eq :
      ((depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) : ℝ) +
        (x k i₀ : ℝ) * ((x k i : ℝ) + (p k : ℝ)) +
        (slopeDeficit hd (u (N k)) i (a k) (p k) : ℝ)) / scale d (N k) ^ 2 =
      (depthOdometer (by omega) (u (N k)) (x k + (2 * (p k : ℤ)) • unitVec i) : ℝ) /
        scale d (N k) ^ 2 +
      ((x k i₀ : ℝ) / scale d (N k)) * ((x k i : ℝ) / scale d (N k) + (p k : ℝ) / scale d (N k)) +
      (slopeDeficit hd (u (N k)) i (a k) (p k) : ℝ) / scale d (N k) ^ 2 := by
    field_simp
  rwa [hrhs_eq] at hdiv

/-- Step 4 (continuity extension): if (9.3) holds at `t = t₁` for `(i, b)`, then it holds for all
`0 ≤ X_0 ≤ t₁` and `-b / 2 ≤ X_i`. -/
private lemma IsOdometerLimitZd.depthLimit_slope_of_level (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U)
    {i : Fin d} (hi : i ≠ ⟨0, by omega⟩) {b : ℝ} (hb0 : 0 < b)
    (hstep1 : ∀ X : Space d, X ⟨0, by omega⟩ = t₁ → -b / 2 ≤ X i →
      depthLimit (by omega) U X ≤
        depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) + t₁ * (X i + b / 2))
    {X : Space d} (hX0 : 0 ≤ X ⟨0, by omega⟩) (hXt : X ⟨0, by omega⟩ ≤ t₁)
    (hXi : -b / 2 ≤ X i) :
    depthLimit (by omega) U X ≤
      depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) +
        X ⟨0, by omega⟩ * (X i + b / 2) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set e0 : Space d := toEuclidean (unitVec i₀)
  set ei : Space d := toEuclidean (unitVec i)
  let seq : ℕ → Space d := fun m =>
    X + ((1 / (m + 2 : ℝ)) * (t₁ / 2 - X i₀)) • e0 + (1 / (m + 1 : ℝ)) • ei
  have h0_1 : Tendsto (fun m : ℕ => (1 / (m + 1 : ℝ)) • ei) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const ei
  have h0_2 : Tendsto (fun m : ℕ => ((1 / (m + 2 : ℝ)) * (t₁ / 2 - X i₀)) • e0) atTop (𝓝 0) := by
    have hshift : Tendsto (fun m : ℕ => (1 / ((m + 1 : ℕ) + 1 : ℝ))) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hmul : Tendsto (fun m : ℕ => (1 / (m + 2 : ℝ)) * (t₁ / 2 - X i₀)) atTop (𝓝 0) := by
      have h := hshift.mul_const (t₁ / 2 - X i₀)
      rw [zero_mul] at h
      refine h.congr fun m => ?_
      push_cast
      ring
    simpa using hmul.smul_const e0
  have hseq_lim : Tendsto seq atTop (𝓝 X) := by
    simpa [seq] using ((tendsto_const_nhds (x := X)).add h0_2).add h0_1
  have hseq_shift : Tendsto (fun m => seq m + b • ei) atTop (𝓝 (X + b • ei)) :=
    hseq_lim.add tendsto_const_nhds
  have hXr : X i₀ < poleRadius (by omega) U := hXt.trans_lt ht₁r
  have hXbr : (X + b • ei) i₀ < poleRadius (by omega) U := by
    have hne : i₀ ≠ i := hi.symm
    have heq : (X + b • ei) i₀ = X i₀ := by simp [ei, unitVec, hne]
    rw [heq]
    exact hXr
  have hlhs : Tendsto (fun m => depthLimit (by omega) U (seq m)) atTop
      (𝓝 (depthLimit (by omega) U X)) :=
    (continuousAt_depthLimit_of_lt hd hc hXr).tendsto.comp hseq_lim
  have hrhs1 : Tendsto (fun m => depthLimit (by omega) U (seq m + b • ei)) atTop
      (𝓝 (depthLimit (by omega) U (X + b • ei))) :=
    (continuousAt_depthLimit_of_lt hd hc hXbr).tendsto.comp hseq_shift
  have hcoord0 : Tendsto (fun m => seq m i₀) atTop (𝓝 (X i₀)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.tendsto X).comp hseq_lim
  have hcoordi : Tendsto (fun m => seq m i) atTop (𝓝 (X i)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto X).comp hseq_lim
  have hrhs : Tendsto (fun m =>
      depthLimit (by omega) U (seq m + b • ei) + seq m i₀ * (seq m i + b / 2))
      atTop (𝓝 (depthLimit (by omega) U (X + b • ei) + X i₀ * (X i + b / 2))) :=
    hrhs1.add (hcoord0.mul (hcoordi.add tendsto_const_nhds))
  refine le_of_tendsto_of_tendsto' hlhs hrhs fun m => ?_
  have hne0 : i₀ ≠ i := hi.symm
  have hnei : i ≠ i₀ := hi
  have hsm0 : seq m i₀ =
      (1 - 1 / (m + 2 : ℝ)) * X i₀ + (1 / (m + 2 : ℝ)) * (t₁ / 2) := by
    simp [seq, e0, ei, unitVec, hne0]
    ring
  have hsmi : seq m i = X i + 1 / (m + 1 : ℝ) := by
    simp [seq, e0, ei, unitVec, hnei]
  have hlam_pos : (0 : ℝ) < 1 / (m + 2 : ℝ) := by positivity
  have hlam_lt : (1 / (m + 2 : ℝ)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have hsm0_pos : 0 < seq m i₀ := by
    rw [hsm0]
    have h1 : 0 ≤ (1 - 1 / (m + 2 : ℝ)) * X i₀ := mul_nonneg (by linarith) hX0
    have h2 : 0 < (1 / (m + 2 : ℝ)) * (t₁ / 2) := mul_pos hlam_pos (half_pos ht₁0)
    linarith
  have hsm0_lt : seq m i₀ < t₁ := by
    rw [hsm0]
    have h1 : (1 - 1 / (m + 2 : ℝ)) * X i₀ ≤ (1 - 1 / (m + 2 : ℝ)) * t₁ :=
      mul_le_mul_of_nonneg_left hXt (by linarith)
    have h2 : (1 / (m + 2 : ℝ)) * (t₁ / 2) < (1 / (m + 2 : ℝ)) * t₁ :=
      mul_lt_mul_of_pos_left (half_lt_self ht₁0) hlam_pos
    linarith
  have hsmi_gt : -b / 2 < seq m i := by
    rw [hsmi]
    have : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    linarith
  exact hU.depthLimit_slope_of_interior hd hu hN hc ht₁0 ht₁r hi hb0 hstep1
    hsm0_pos hsm0_lt hsmi_gt

/-- **Lemma 9.6 (equations (9.3) and (9.4)).** Let `0 < t₁ < r_K`. There is `δ > 0` such that
for every transverse coordinate `i ≠ 0`:
* (9.3): for every `0 < b ≤ 2 δ` and every `X` with `0 ≤ X_0 ≤ t₁` and `-b / 2 ≤ X_i`,
  `Ũ(X) ≤ Ũ(X + b e_i) + X_0 (X_i + b / 2)`;
* (9.4): for every `X, Y` agreeing off coordinate `i` with `0 ≤ X_0 ≤ t₁` and
  `0 ≤ X_i ≤ Y_i ≤ δ`, `Ũ(X) - Ũ(Y) ≤ X_0 (Y_i - X_i) / 2`. -/
theorem IsOdometerLimitZd.exists_depthLimit_slope_bounds (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (b : ℝ), 0 < b → b ≤ 2 * δ →
        ∀ (X : Space d), 0 ≤ X ⟨0, by omega⟩ → X ⟨0, by omega⟩ ≤ t₁ → -b / 2 ≤ X i →
          depthLimit (by omega) U X ≤
            depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) +
              X ⟨0, by omega⟩ * (X i + b / 2)) ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (X Y : Space d), (∀ j, j ≠ i → Y j = X j) →
          0 ≤ X ⟨0, by omega⟩ → X ⟨0, by omega⟩ ≤ t₁ →
          0 ≤ X i → X i ≤ Y i → Y i ≤ δ →
          depthLimit (by omega) U X - depthLimit (by omega) U Y ≤
            X ⟨0, by omega⟩ * (Y i - X i) / 2) := by
  obtain ⟨δ, hδ, hstep1⟩ := hU.exists_depthLimit_slope_at_level hd hu hN hc ht₁0 ht₁r
  have h93 : ∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
      ∀ (b : ℝ), 0 < b → b ≤ 2 * δ →
      ∀ (X : Space d), 0 ≤ X ⟨0, by omega⟩ → X ⟨0, by omega⟩ ≤ t₁ → -b / 2 ≤ X i →
        depthLimit (by omega) U X ≤
          depthLimit (by omega) U (X + b • toEuclidean (unitVec i)) +
            X ⟨0, by omega⟩ * (X i + b / 2) :=
    fun i hi b hb0 hbδ X hX0 hXt hXi =>
      hU.depthLimit_slope_of_level hd hu hN hc ht₁0 ht₁r hi hb0
        (hstep1 i hi b hb0 hbδ) hX0 hXt hXi
  refine ⟨δ, hδ, h93, fun i hi X Y hXY hX0 hXt hXi0 hXYi hYiδ => ?_⟩
  rcases eq_or_lt_of_le (hXi0.trans hXYi) with hY0 | hYpos
  · have hXeqY : X = Y := by
      ext j
      by_cases hj : j = i
      · subst hj; linarith
      · exact (hXY j hj).symm
    subst hXeqY
    simp
  · set b : ℝ := X i + Y i
    have hb0 : 0 < b := by dsimp [b]; linarith
    have hbδ : b ≤ 2 * δ := by dsimp [b]; linarith
    set X' : Space d := reflectSpace i 0 X
    have hX'0 : X' ⟨0, by omega⟩ = X ⟨0, by omega⟩ :=
      reflectSpace_apply_of_ne i 0 X hi.symm
    have hX'i : X' i = -X i := by simp [X']
    have hX'shift : X' + b • toEuclidean (unitVec i) = Y := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp [X', b, unitVec]
      · simp [X', reflectSpace_apply_of_ne i 0 X hj, unitVec, hj, hXY j hj]
    have hsymm : depthLimit (by omega) U X' = depthLimit (by omega) U X :=
      hU.depthLimit_reflectSpace_zero hd hu hN hc hi (hXt.trans_lt ht₁r)
    have hbound := h93 i hi b hb0 hbδ X'
      (by rw [hX'0]; exact hX0) (by rw [hX'0]; exact hXt)
      (by rw [hX'i]; dsimp [b]; linarith)
    rw [hsymm, hX'shift, hX'0, hX'i] at hbound
    dsimp [b] at hbound
    linarith

end Lemma96

/-! ### The bound (9.5) -/

section PriceBound

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- **Equation (9.5) for a given `(t₁, δ)` satisfying (9.4).** There exists `t₀ ∈ (0, t₁)` such
that every transverse partial derivative `∂_i Ũ` at depth `t₀` is at most `δ` in absolute value,
and for every transverse coordinate `i ≠ 0` and every `X, Y` agreeing off coordinate `i` with
`X_0 = t₀` and `0 ≤ X_i ≤ Y_i`,
`Ũ(X) - Ũ(Y) - (Y_i² - X_i²) / 2 ≤ t₀² / 8`. -/
theorem IsOdometerLimitZd.exists_depthLimit_price_bound_of_small (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ δ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U) (hδ : 0 < δ)
    (h94 : ∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
      ∀ (X Y : Space d), (∀ j, j ≠ i → Y j = X j) →
        0 ≤ X ⟨0, by omega⟩ → X ⟨0, by omega⟩ ≤ t₁ →
        0 ≤ X i → X i ≤ Y i → Y i ≤ δ →
        depthLimit (by omega) U X - depthLimit (by omega) U Y ≤
          X ⟨0, by omega⟩ * (Y i - X i) / 2) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (X : Space d), X ⟨0, by omega⟩ = t₀ →
          |fderiv ℝ (depthLimit (by omega) U) X (toEuclidean (unitVec i))| ≤ δ) ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (X Y : Space d), (∀ j, j ≠ i → Y j = X j) →
          X ⟨0, by omega⟩ = t₀ → 0 ≤ X i → X i ≤ Y i →
          depthLimit (by omega) U X - depthLimit (by omega) U Y -
            (Y i ^ 2 - X i ^ 2) / 2 ≤ t₀ ^ 2 / 8) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨η, hη, hη_bound⟩ := Metric.uniformContinuousOn_iff.1
    (hU.uniformContinuousOn_fderiv_depthLimit hd hu hN hc ht₁r) δ hδ
  set t₀ : ℝ := min (t₁ / 2) (η / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos ht₁0) (half_pos hη)
  have ht₀_lt_t1 : t₀ < t₁ := (min_le_left _ _).trans_lt (half_lt_self ht₁0)
  have ht₀_lt_η : t₀ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have ht₀_lt_r : t₀ < poleRadius (by omega) U := ht₀_lt_t1.trans ht₁r
  -- Uniform derivative bound `|∂_i Ũ(t₀, ·)| ≤ δ` for every `i ≠ 0`.
  have hderiv : ∀ (i : Fin d), i ≠ i₀ →
      ∀ (X : Space d), X i₀ = t₀ →
        |fderiv ℝ (depthLimit (by omega) U) X (toEuclidean (unitVec i))| ≤ δ := by
    intro i _ X hXt
    set Y : Space d := X - t₀ • toEuclidean (unitVec i₀)
    have hY0 : Y i₀ = 0 := by simp [Y, hXt, unitVec]
    have hdist : dist X Y < η := by
      have hsub : X - Y = t₀ • toEuclidean (unitVec i₀) := by simp [Y]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀_pos,
        norm_toEuclidean_unitVec, mul_one]
      exact ht₀_lt_η
    have hfd := hη_bound X (by change X i₀ ≤ t₁; linarith)
      Y (by change Y i₀ ≤ t₁; linarith) hdist
    have hfdY : fderiv ℝ (depthLimit (by omega) U) Y = 0 :=
      hU.fderiv_depthLimit_eq_zero_of_nonpos hd hu hN hc (by change Y i₀ ≤ 0; linarith)
    rw [hfdY, dist_zero_right] at hfd
    have happ : |fderiv ℝ (depthLimit (by omega) U) X (toEuclidean (unitVec i))| ≤
        ‖fderiv ℝ (depthLimit (by omega) U) X‖ * ‖toEuclidean (unitVec i)‖ := by
      simpa [Real.norm_eq_abs] using
        ContinuousLinearMap.le_opNorm (fderiv ℝ (depthLimit (by omega) U) X)
          (toEuclidean (unitVec i))
    rw [norm_toEuclidean_unitVec, mul_one] at happ
    exact happ.trans hfd.le
  refine ⟨t₀, ht₀_pos, ht₀_lt_t1, hderiv, fun i hi X Y hXY hXt hXi0 hXYi => ?_⟩
  set e : Space d := toEuclidean (unitVec i)
  set p : ℝ → Space d := fun τ => X + (τ - X i) • e
  set g : ℝ → ℝ := fun τ => depthLimit (by omega) U (p τ) + τ ^ 2 / 2
  have hne0 : i₀ ≠ i := hi.symm
  have hp0 : ∀ τ, (p τ) i₀ = t₀ := fun τ => by
    simp [p, e, unitVec, hne0, i₀, hXt]
  have hp_off : ∀ τ j, j ≠ i → (p τ) j = X j := fun τ j hj => by
    simp [p, e, unitVec, hj]
  have hp_i : ∀ τ, (p τ) i = τ := fun τ => by
    simp [p, e, unitVec]
  have hp_X : p (X i) = X := by simp [p]
  have hp_Y : p (Y i) = Y := by
    ext j
    by_cases hj : j = i
    · subst hj; exact hp_i (Y j)
    · rw [hp_off (Y i) j hj, hXY j hj]
  have hg_deriv : ∀ τ : ℝ,
      HasDerivAt g (fderiv ℝ (depthLimit (by omega) U) (p τ) e + τ) τ := by
    intro τ
    have h1 := hU.hasDerivAt_depthLimit_line hd hu hN hc hi
      (by change X i₀ < poleRadius (by omega) U; rw [hXt]; exact ht₀_lt_r) τ
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) τ τ := by
      convert (hasDerivAt_pow 2 τ).div_const 2 using 1
      ring
    exact h1.add h2
  -- Monotonicity of `s ↦ Ũ(t₀, z', s) + s² / 2` on `[δ, ∞)`.
  have hg_mono : ∀ {a b : ℝ}, δ ≤ a → a ≤ b → g a ≤ g b := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hcI, hc_eq⟩ := exists_hasDerivAt_eq_slope g
        (fun τ => fderiv ℝ (depthLimit (by omega) U) (p τ) e + τ)
        hlt
        (fun τ _ => (hg_deriv τ).continuousAt.continuousWithinAt)
        (fun τ _ => hg_deriv τ)
      have hbd : |fderiv ℝ (depthLimit (by omega) U) (p c) e| ≤ δ := hderiv i hi (p c) (hp0 c)
      have hge : 0 ≤ fderiv ℝ (depthLimit (by omega) U) (p c) e + c := by
        have h1 := (abs_le.1 hbd).1
        have h2 : a < c := hcI.1
        linarith
      have hdiv : 0 ≤ (g b - g a) / (b - a) := by linarith
      have hsub : 0 ≤ g b - g a := by
        have := mul_nonneg hdiv (sub_pos.2 hlt).le
        rwa [div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at this
      linarith
  have hlhs_eq : depthLimit (by omega) U X - depthLimit (by omega) U Y -
      (Y i ^ 2 - X i ^ 2) / 2 = g (X i) - g (Y i) := by
    dsimp [g]
    rw [hp_X, hp_Y]
    ring
  rw [hlhs_eq]
  rcases le_or_gt δ (X i) with hδX | hXδ
  · have hle : g (X i) ≤ g (Y i) := hg_mono hδX hXYi
    have hsq : 0 ≤ t₀ ^ 2 / 8 := by positivity
    linarith
  · set s₂' : ℝ := min (Y i) δ
    have hs₂'_ge : X i ≤ s₂' := le_min hXYi hXδ.le
    have hs₂'_le : s₂' ≤ δ := min_le_right _ _
    have hg_step : g s₂' ≤ g (Y i) := by
      rcases le_or_gt (Y i) δ with hYδ | hδY
      · have : s₂' = Y i := min_eq_left hYδ
        rw [this]
      · have : s₂' = δ := min_eq_right hδY.le
        rw [this]
        exact hg_mono le_rfl hδY.le
    have hsmall := h94 i hi X (p s₂') (fun j hj => hp_off s₂' j hj)
      (by rw [hXt]; exact ht₀_pos.le) (by rw [hXt]; exact ht₀_lt_t1.le)
      hXi0 (by rw [hp_i]; exact hs₂'_ge) (by rw [hp_i]; exact hs₂'_le)
    rw [hXt, hp_i] at hsmall
    have hdiff : g (X i) - g s₂' =
        depthLimit (by omega) U X - depthLimit (by omega) U (p s₂') -
          (s₂' ^ 2 - X i ^ 2) / 2 := by
      dsimp [g]
      rw [hp_X]
      ring
    have hquad : t₀ * (s₂' - X i) / 2 - (s₂' ^ 2 - X i ^ 2) / 2 ≤ t₀ ^ 2 / 8 := by
      have h1 : 0 ≤ (s₂' - X i - t₀ / 2) ^ 2 := sq_nonneg _
      have h2 : 0 ≤ X i * (s₂' - X i) := mul_nonneg hXi0 (by linarith)
      nlinarith
    linarith

/-- **The bound (9.5).** For any `0 < t₁ < r_K`, there exist `δ > 0` and `t₀ ∈ (0, t₁)` such that
`|∂_i Ũ(t₀, ·)| ≤ δ` for every transverse coordinate `i ≠ 0`, and
`Ũ(t₀, z', s₁) - Ũ(t₀, z', s₂) - (s₂² - s₁²) / 2 ≤ t₀² / 8` for all `0 ≤ s₁ ≤ s₂`. -/
theorem IsOdometerLimitZd.exists_depthLimit_price_bound (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (ht₁r : t₁ < poleRadius (by omega) U) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < t₁ ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (X : Space d), X ⟨0, by omega⟩ = t₀ →
          |fderiv ℝ (depthLimit (by omega) U) X (toEuclidean (unitVec i))| ≤ δ) ∧
      (∀ (i : Fin d), i ≠ ⟨0, by omega⟩ →
        ∀ (X Y : Space d), (∀ j, j ≠ i → Y j = X j) →
          X ⟨0, by omega⟩ = t₀ → 0 ≤ X i → X i ≤ Y i →
          depthLimit (by omega) U X - depthLimit (by omega) U Y -
            (Y i ^ 2 - X i ^ 2) / 2 ≤ t₀ ^ 2 / 8) := by
  obtain ⟨δ, hδ, -, h94⟩ := hU.exists_depthLimit_slope_bounds hd hu hN hc ht₁0 ht₁r
  exact ⟨δ, hδ, hU.exists_depthLimit_price_bound_of_small hd hu hN hc ht₁0 ht₁r hδ h94⟩

end PriceBound

end SandpileBall
