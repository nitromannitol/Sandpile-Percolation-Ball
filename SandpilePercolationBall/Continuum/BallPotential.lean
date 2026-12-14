import SandpilePercolationBall.Continuum.BallPotentialRadial
import SandpilePercolationBall.Continuum.BallPotentialLiouville
import SandpilePercolationBall.Continuum.NewtonBall

/-!
# The Newtonian potential of a uniform ball

Let `d ≥ 2`, `a > 0`, `ρ > 0`, and let `b = ballRadius d ρ` be the radius of the ball of volume
`1 / ρ`. Write `Γ = fundamentalSolution d a`, `U = odometerProfile d a ρ` and
`P = poleProfile d a ρ = U - Γ`.

* `hasFDerivAt_poleProfile`: `P` is differentiable, with `∇P(X) = X / (d ω_d a max(b, |X|)^d)`.
  In particular `P` is `C¹` across the sphere `|X| = b`.
* `integral_poleProfile_mul_laplacian`: `∫ P a Δφ = ρ ∫_{B_b} φ`, that is `a Δ P = ρ 1_{B_b}` in
  the sense of distributions.
* `newtonPotential_indicator_closedBall`: the Newtonian potential of the uniform density
  `ρ 1_{B̄_b}` is `-P`. Consequently `U(X) = Γ(|X|) - (Γ ⋆ ρ 1_{B̄_b})(X)`
  (`odometerProfile_eq_fundamentalSolution_sub_newtonPotential`).
* `integral_ball_fundamentalSolution_sub`: for every ball `B_r(z)` and `X ∈ B̄_r(z)`,
  `∫_{B_r(z)} Γ(|X - Y|) dY = ω_d r^d Γ(r) + (r² - |X - z|²) / (2 d a)`; outside the ball the
  integral is `ω_d r^d Γ(|X - z|)` (`integral_ball_fundamentalSolution_sub_of_le`, Newton's
  theorem).
* `integral_odometerProfile_mul_laplacian`: `∫ U a Δφ = ∫ ρ 1_{B_b} φ - φ(0)`, that is
  `-a Δ U = δ₀ - ρ 1_{B_b}` in the sense of distributions.

## Proof

The weak equation for `P` is `integral_mul_laplacian_of_hasFDerivAt_div_max_pow`, with
`κ = 1 / (d ω_d a)` and `d κ / b^d = ρ / a` since `ω_d ρ b^d = 1`. The Newtonian potential `N` of
`ρ 1_{B̄_b}` solves `-a Δ N = ρ 1_{B̄_b}` weakly, so `N + P` is continuous and weakly harmonic on
`ℝ^d`. It tends to `0` at infinity since `Γ - N → 0` and `P + Γ = U` vanishes outside `B_b`.
By the Liouville theorem `IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact_space`, `N = -P`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a ρ : ℝ}

/-! ### The gradient of the pole profile -/

/-- The derivative of the norm away from the origin: `D|y| = |y|⁻¹ ⟪y, ·⟫`. -/
theorem hasFDerivAt_norm_of_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : E} (hy : y ≠ 0) : HasFDerivAt (fun z : E => ‖z‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h := (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_pos hy' 2).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h
  convert h using 1
  ext v
  simp
  field_simp

/-- The identity `κ / b^d = ρ / (d a)` for `κ = 1 / (d ω_d a)`, from `ω_d ρ b^d = 1`. -/
private lemma inv_div_ballRadius_pow (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ) :
    ((d : ℝ) * unitBallVolume d * a)⁻¹ / ballRadius d ρ ^ d = ρ / (d * a) := by
  have hω := unitBallVolume_pos d
  have hb := ballRadius_pos (d := d) hρ
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hωρ := unitBallVolume_mul_mul_ballRadius_pow (d := d) (by omega) hρ
  field_simp
  linear_combination -hωρ

/-- **The gradient of the pole profile.** `P = U - Γ` is differentiable on `ℝ^d`, with
`∇P(y) = y / (d ω_d a max(b, |y|)^d)`. -/
theorem hasFDerivAt_poleProfile (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ) (y : Space d) :
    HasFDerivAt (poleProfile d a ρ)
      ((((d : ℝ) * unitBallVolume d * a)⁻¹ / max (ballRadius d ρ) ‖y‖ ^ d) • innerSL ℝ y) y := by
  have hκb := inv_div_ballRadius_pow hd ha hρ
  set b := ballRadius d ρ
  set κ := ((d : ℝ) * unitBallVolume d * a)⁻¹ with hκ
  have hb : 0 < b := ballRadius_pos hρ
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set A : Space d → ℝ := fun z =>
    -fundamentalSolution d a b + ρ / (2 * d * a) * (‖z‖ ^ 2 - b ^ 2)
  set B : Space d → ℝ := fun z => -fundamentalSolution d a ‖z‖
  have hA : ∀ z, HasFDerivAt A ((κ / b ^ d) • innerSL ℝ z) z := by
    intro z
    have h := (((hasStrictFDerivAt_norm_sq z).hasFDerivAt.sub_const (b ^ 2)).const_mul
      (ρ / (2 * d * a))).const_add (-fundamentalSolution d a b)
    convert h using 1
    ext v
    rw [hκb]
    simp
    field_simp
  have hB : ∀ z : Space d, 0 < ‖z‖ → HasFDerivAt B ((κ / ‖z‖ ^ d) • innerSL ℝ z) z := by
    intro z hz
    have h : HasFDerivAt B
        (-((-1 / (d * unitBallVolume d * a * ‖z‖ ^ (d - 1))) • ‖z‖⁻¹ • innerSL ℝ z)) z :=
      ((hasDerivAt_fundamentalSolution (a := a) hd hz).comp_hasFDerivAt z
        (hasFDerivAt_norm_of_ne_zero (norm_pos_iff.1 hz))).neg
    refine h.congr_fderiv ?_
    ext v
    have hpow : ‖z‖ ^ d = ‖z‖ ^ (d - 1) * ‖z‖ := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    simp only [hκ, hpow]
    simp
    field_simp
  rcases lt_trichotomy ‖y‖ b with h | h | h
  · rw [max_eq_left h.le]
    refine (hA y).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with z hz
    exact ite_eq_left hz
  · have hB' := hB y (h ▸ hb)
    rw [h] at hB'
    rw [h, max_self]
    have hy : ¬‖y‖ < b := by rw [h]; exact lt_irrefl b
    have h₁ : HasFDerivWithinAt (poleProfile d a ρ) ((κ / b ^ d) • innerSL ℝ y)
        {z | ‖z‖ < b} y := by
      refine (hA y).hasFDerivWithinAt.congr (fun z hz => ite_eq_left hz) ?_
      change (if ‖y‖ < b then A y else B y) = A y
      rw [ite_eq_right hy]
      simp only [A, B, h, sub_self, mul_zero, add_zero]
    have h₂ : HasFDerivWithinAt (poleProfile d a ρ) ((κ / b ^ d) • innerSL ℝ y)
        {z | ‖z‖ < b}ᶜ y :=
      hB'.hasFDerivWithinAt.congr (fun z hz => ite_eq_right hz) (ite_eq_right hy)
    have h₃ := h₁.union h₂
    rwa [union_compl_self, hasFDerivWithinAt_univ] at h₃
  · rw [max_eq_right h.le]
    refine (hB y (hb.trans h)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with z hz
    exact ite_eq_right (not_lt.2 (le_of_lt hz))

/-! ### The weak equation of the pole profile -/

/-- **Weak equation of the pole profile.** For every test function `φ`,
`∫ P a Δφ = ρ ∫_{B_b} φ`, that is `a Δ (U - Γ) = ρ 1_{B_b}` in the sense of distributions. -/
theorem integral_poleProfile_mul_laplacian (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    {φ : Space d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, poleProfile d a ρ X * (a * Δ φ X) =
      ρ * ∫ X in ball (0 : Space d) (ballRadius d ρ), φ X := by
  have : NeZero d := ⟨by omega⟩
  have hκb := inv_div_ballRadius_pow hd ha hρ
  have h := integral_mul_laplacian_of_hasFDerivAt_div_max_pow (μ := volume) (ballRadius_pos hρ)
    ((d : ℝ) * unitBallVolume d * a)⁻¹ (Ψ := poleProfile d a ρ)
    (fun y => by rw [finrank_euclideanSpace_fin]; exact hasFDerivAt_poleProfile hd ha hρ y)
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc
  rw [finrank_euclideanSpace_fin, mul_div_assoc, hκb] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  calc ∫ X, poleProfile d a ρ X * (a * Δ φ X) = a * ∫ X, poleProfile d a ρ X * Δ φ X := by
        rw [← integral_const_mul]
        congr 1
        funext X
        ring
    _ = ρ * ∫ X in ball (0 : Space d) (ballRadius d ρ), φ X := by
        rw [h]
        field_simp

/-! ### The Newtonian potential of the ball -/

/-- The open and the closed ball differ by a null set. -/
theorem setIntegral_closedBall_eq_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure] (f : E → ℝ) (z : E) (r : ℝ) :
    ∫ X in closedBall z r, f X ∂μ = ∫ X in ball z r, f X ∂μ :=
  setIntegral_congr_set (ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball μ z r).le measurableSet_ball.nullMeasurableSet
    measure_closedBall_lt_top.ne).symm

/-- The density `ρ 1_{B̄_b}` written as `ρ` times an indicator function. -/
theorem mul_indicator_one_eq_indicator {E : Type*} (s : Set E) (ρ : ℝ) :
    (fun Y => ρ * s.indicator 1 Y) = s.indicator fun _ => ρ := by
  funext Y
  by_cases hY : Y ∈ s <;> simp [hY]

/-- `∫ ρ 1_{B̄_b} φ = ρ ∫_{B_b} φ`. -/
private lemma integral_indicator_closedBall_mul (hd : 2 ≤ d) (b ρ : ℝ) (φ : Space d → ℝ) :
    ∫ X, (closedBall (0 : Space d) b).indicator (fun _ => ρ) X * φ X =
      ρ * ∫ X in ball (0 : Space d) b, φ X := by
  have : NeZero d := ⟨by omega⟩
  have h : (fun X => (closedBall (0 : Space d) b).indicator (fun _ => ρ) X * φ X) =
      (closedBall (0 : Space d) b).indicator fun X => ρ * φ X := by
    funext X
    by_cases hX : X ∈ closedBall (0 : Space d) b <;> simp [hX]
  rw [h, integral_indicator measurableSet_closedBall, setIntegral_closedBall_eq_ball,
    integral_const_mul]

/-- **The Newtonian potential of a uniform ball.** For `b = ballRadius d ρ`, the potential of the
uniform density `ρ 1_{B̄_b}` (of total mass one) is `-P`:
`(Γ ⋆ ρ 1_{B̄_b})(X) = Γ(b) + ρ (b² - |X|²) / (2 d a)` for `|X| < b` and `Γ(|X|)` for `|X| ≥ b`. -/
theorem newtonPotential_indicator_closedBall (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (X : Space d) :
    newtonPotential d a ((closedBall (0 : Space d) (ballRadius d ρ)).indicator fun _ => ρ) X =
      -poleProfile d a ρ X := by
  set b := ballRadius d ρ
  set σ := (closedBall (0 : Space d) b).indicator fun _ => ρ
  set N := newtonPotential d a σ
  have hσ : Measurable σ := measurable_indicator_closedBall b ρ
  have hσb : ∃ C, ∀ Y, |σ Y| ≤ C := ⟨|ρ|, abs_indicator_closedBall_le b ρ⟩
  have hσc : HasCompactSupport σ := hasCompactSupport_indicator_closedBall b ρ
  have hNc : Continuous N := continuous_newtonPotential hd ha hσ hσb hσc
  have hPc : Continuous (poleProfile d a ρ) := continuous_poleProfile hρ
  set W : Space d → ℝ := fun X => N X + poleProfile d a ρ X
  have hharm : IsWeakHarmonicOn W univ := by
    intro φ hφ hφc _
    have hΔc : Continuous (Δ φ) := continuous_laplacian (hφ.of_le (by simp))
    have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
    have hN := integral_newtonPotential_mul_laplacian hd ha hσ hσb hσc hφ hφc
    have hP := integral_poleProfile_mul_laplacian hd ha hρ hφ hφc
    rw [integral_indicator_closedBall_mul hd] at hN
    have hint₁ : Integrable fun X => N X * Δ φ X :=
      (hNc.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
    have hint₂ : Integrable fun X => poleProfile d a ρ X * Δ φ X :=
      (hPc.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
    have hmul : ∀ f : Space d → ℝ,
        ∫ X, f X * (a * Δ φ X) = a * ∫ X, f X * Δ φ X := fun f => by
      rw [← integral_const_mul]
      congr 1
      funext X
      ring
    rw [hmul] at hN hP
    have key : a * ∫ X, W X * Δ φ X = 0 := by
      simp only [W, add_mul]
      rw [integral_add hint₁ hint₂, mul_add, hN, hP]
      ring
    exact (mul_eq_zero.1 key).resolve_left ha.ne'
  have hlim : Tendsto W (cocompact (Space d)) (𝓝 0) := by
    have h₁ := tendsto_fundamentalSolution_sub_newtonPotential_ball hd ha hρ
    have h₂ : Tendsto (odometerProfile d a ρ) (cocompact (Space d)) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop b] with Y hY
      exact (odometerProfile_of_ballRadius_le hY).symm
    have h₃ := h₂.sub h₁
    rw [sub_zero] at h₃
    refine h₃.congr fun Y => ?_
    simp only [W, N, σ, b, poleProfile_eq_sub]
    ring
  have hW : N X + poleProfile d a ρ X = 0 :=
    congrFun (IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact_space (by omega)
      (hNc.add hPc) hharm hlim) X
  linarith

/-- **The Newtonian potential of a uniform ball**, with the density written as
`ρ 1_{B̄_b}(Y) = ρ * 1_{B̄_b}(Y)`. -/
theorem newtonPotential_mul_indicator_closedBall (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (X : Space d) :
    newtonPotential d a (fun Y => ρ * (closedBall (0 : Space d) (ballRadius d ρ)).indicator 1 Y)
      X = -poleProfile d a ρ X := by
  rw [mul_indicator_one_eq_indicator]
  exact newtonPotential_indicator_closedBall hd ha hρ X

/-- **The profile as a potential.** `U(X) = Γ(|X|) - (Γ ⋆ ρ 1_{B̄_b})(X)` for every `X`. -/
theorem odometerProfile_eq_fundamentalSolution_sub_newtonPotential (hd : 2 ≤ d) (ha : 0 < a)
    (hρ : 0 < ρ) (X : Space d) :
    odometerProfile d a ρ X = fundamentalSolution d a ‖X‖ -
      newtonPotential d a ((closedBall (0 : Space d) (ballRadius d ρ)).indicator fun _ => ρ) X := by
  rw [newtonPotential_indicator_closedBall hd ha hρ, poleProfile_eq_sub]
  ring

/-! ### Balls with arbitrary centre and radius -/

/-- The density `ρ = 1 / (ω_d r^d)` has `ballRadius d ρ = r`. -/
theorem ballRadius_inv_unitBallVolume_mul_pow (hd : 1 ≤ d) {r : ℝ} (hr : 0 < r) :
    ballRadius d (unitBallVolume d * r ^ d)⁻¹ = r := by
  have hω := unitBallVolume_pos d
  have hρ : 0 < (unitBallVolume d * r ^ d)⁻¹ := by positivity
  have h := unitBallVolume_mul_mul_ballRadius_pow hd hρ
  have hb := ballRadius_pos (d := d) hρ
  generalize ballRadius d (unitBallVolume d * r ^ d)⁻¹ = b at h hb ⊢
  refine (pow_left_inj₀ hb.le hr.le (by omega : d ≠ 0)).1 ?_
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hω.ne', one_mul,
    inv_mul_eq_one₀ (pow_pos hr d).ne'] at h
  exact h.symm

/-- The integral of `Γ(|X - Y|)` over a ball `B_r(z)`, in terms of the pole profile of density
`1 / (ω_d r^d)`. -/
private lemma setIntegral_ball_fundamentalSolution_eq (hd : 2 ≤ d) (ha : 0 < a) (z : Space d)
    {r : ℝ} (hr : 0 < r) (X : Space d) :
    ∫ Y in ball z r, fundamentalSolution d a ‖X - Y‖ =
      -(unitBallVolume d * r ^ d) * poleProfile d a (unitBallVolume d * r ^ d)⁻¹ (X - z) := by
  have : NeZero d := ⟨by omega⟩
  have hω := unitBallVolume_pos d
  set ρ := (unitBallVolume d * r ^ d)⁻¹ with hρdef
  have hρ : 0 < ρ := by positivity
  have hb : ballRadius d ρ = r := ballRadius_inv_unitBallVolume_mul_pow (by omega) hr
  have hN := newtonPotential_indicator_closedBall hd ha hρ (X - z)
  rw [hb] at hN
  -- translate the ball to the origin
  have htrans : ∫ Y in ball z r, fundamentalSolution d a ‖X - Y‖ =
      ∫ Y in ball (0 : Space d) r, fundamentalSolution d a ‖X - z - Y‖ := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
      ← integral_add_left_eq_self _ z]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    have hmem : z + Y ∈ ball z r ↔ Y ∈ ball (0 : Space d) r := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, add_sub_cancel_left, sub_zero]
    by_cases hY : Y ∈ ball (0 : Space d) r
    · rw [indicator_of_mem (hmem.2 hY), indicator_of_mem hY, sub_sub]
    · rw [indicator_of_notMem (fun h => hY (hmem.1 h)), indicator_of_notMem hY]
  -- the potential of the uniform density on the closed ball
  have hpot : newtonPotential d a ((closedBall (0 : Space d) r).indicator fun _ => ρ) (X - z) =
      ρ * ∫ Y in ball (0 : Space d) r, fundamentalSolution d a ‖X - z - Y‖ := by
    rw [newtonPotential, ← setIntegral_closedBall_eq_ball, ← integral_const_mul,
      ← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    by_cases hY : Y ∈ closedBall (0 : Space d) r
    · simp only [indicator_of_mem hY]
      ring
    · simp only [indicator_of_notMem hY, mul_zero]
  rw [hN] at hpot
  have hρω : ρ * (unitBallVolume d * r ^ d) = 1 := by
    rw [hρdef]
    exact inv_mul_cancel₀ (by positivity)
  rw [htrans]
  calc ∫ Y in ball (0 : Space d) r, fundamentalSolution d a ‖X - z - Y‖
      = (ρ * (unitBallVolume d * r ^ d)) *
          ∫ Y in ball (0 : Space d) r, fundamentalSolution d a ‖X - z - Y‖ := by
        rw [hρω, one_mul]
    _ = -(unitBallVolume d * r ^ d) * poleProfile d a ρ (X - z) := by
        rw [mul_comm ρ, mul_assoc, ← hpot]
        ring

/-- **Newton's theorem inside a ball.** For every ball `B_r(z)` and `X ∈ B̄_r(z)`,
`∫_{B_r(z)} Γ(|X - Y|) dY = ω_d r^d Γ(r) + (r² - |X - z|²) / (2 d a)`. -/
theorem integral_ball_fundamentalSolution_sub (hd : 2 ≤ d) (ha : 0 < a) (z : Space d) {r : ℝ}
    (hr : 0 < r) {X : Space d} (hX : X ∈ closedBall z r) :
    ∫ Y in ball z r, fundamentalSolution d a ‖X - Y‖ =
      unitBallVolume d * r ^ d * fundamentalSolution d a r +
        (r ^ 2 - ‖X - z‖ ^ 2) / (2 * d * a) := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [setIntegral_ball_fundamentalSolution_eq hd ha z hr X, poleProfile,
    ballRadius_inv_unitBallVolume_mul_pow (by omega) hr]
  rw [mem_closedBall, dist_eq_norm] at hX
  rcases hX.lt_or_eq with hX | hX
  · rw [ite_eq_left hX]
    field_simp
    ring
  · rw [ite_eq_right (by rw [hX]; exact lt_irrefl r), hX]
    ring

/-- **Newton's theorem inside a ball**, multiplied by a constant `θ`:
`θ ∫_{B_r(z)} Γ(|X - Y|) dY = θ ω_d r^d Γ(r) + θ (r² - |X - z|²) / (2 d a)` on `B̄_r(z)`. -/
theorem mul_integral_ball_fundamentalSolution_sub (hd : 2 ≤ d) (ha : 0 < a) (θ : ℝ)
    (z : Space d) {r : ℝ} (hr : 0 < r) {X : Space d} (hX : X ∈ closedBall z r) :
    θ * ∫ Y in ball z r, fundamentalSolution d a ‖X - Y‖ =
      θ * unitBallVolume d * r ^ d * fundamentalSolution d a r +
        θ * (r ^ 2 - ‖X - z‖ ^ 2) / (2 * d * a) := by
  rw [integral_ball_fundamentalSolution_sub hd ha z hr hX]
  ring

/-- **Newton's theorem outside a ball.** For every ball `B_r(z)` and `|X - z| ≥ r`,
`∫_{B_r(z)} Γ(|X - Y|) dY = ω_d r^d Γ(|X - z|)`. -/
theorem integral_ball_fundamentalSolution_sub_of_le (hd : 2 ≤ d) (ha : 0 < a) (z : Space d)
    {r : ℝ} (hr : 0 < r) {X : Space d} (hX : r ≤ ‖X - z‖) :
    ∫ Y in ball z r, fundamentalSolution d a ‖X - Y‖ =
      unitBallVolume d * r ^ d * fundamentalSolution d a ‖X - z‖ := by
  rw [setIntegral_ball_fundamentalSolution_eq hd ha z hr X, poleProfile,
    ballRadius_inv_unitBallVolume_mul_pow (by omega) hr, ite_eq_right (not_lt.2 hX)]
  ring

/-! ### The weak equation of the profile -/

/-- **Weak equation of the profile.** For every test function `φ`,
`∫ U a Δφ = ∫ ρ 1_{B_b} φ - φ(0)`, that is `-a Δ U = δ₀ - ρ 1_{B_b}` in the sense of
distributions. -/
theorem integral_odometerProfile_mul_laplacian (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, odometerProfile d a ρ X * (a * Δ φ X) =
      (∫ X, (Metric.ball (0 : Space d) (ballRadius d ρ)).indicator (fun _ => ρ) X * φ X) -
        φ 0 := by
  have hψ : Continuous fun X => a * Δ φ X :=
    continuous_const.mul (continuous_laplacian (hφ.of_le (by simp)))
  have hψc : HasCompactSupport fun X => a * Δ φ X := (hasCompactSupport_laplacian hφc).mul_left
  have hP : Integrable fun X => poleProfile d a ρ X * (a * Δ φ X) :=
    ((continuous_poleProfile hρ).mul hψ).integrable_of_hasCompactSupport hψc.mul_left
  have hΓ : Integrable fun X => fundamentalSolution d a ‖X‖ * (a * Δ φ X) :=
    LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (locallyIntegrable_fundamentalSolution hd) hψ hψc
  have hU : (fun X => odometerProfile d a ρ X * (a * Δ φ X)) = fun X =>
      poleProfile d a ρ X * (a * Δ φ X) + fundamentalSolution d a ‖X‖ * (a * Δ φ X) := by
    funext X
    rw [poleProfile_eq_sub]
    ring
  have hind : (fun X => (ball (0 : Space d) (ballRadius d ρ)).indicator (fun _ => ρ) X * φ X) =
      (ball (0 : Space d) (ballRadius d ρ)).indicator fun X => ρ * φ X := by
    funext X
    by_cases hX : X ∈ ball (0 : Space d) (ballRadius d ρ) <;> simp [hX]
  rw [hU, integral_add hP hΓ, integral_poleProfile_mul_laplacian hd ha hρ hφ hφc,
    integral_fundamentalSolution_mul_laplacian hd ha hφ hφc, hind,
    integral_indicator measurableSet_ball, integral_const_mul]
  ring

end SandpileBall
