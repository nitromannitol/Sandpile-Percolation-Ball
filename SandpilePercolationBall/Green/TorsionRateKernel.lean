import SandpilePercolationBall.Shape.TorsionEstimateWeak
import SandpilePercolationBall.Green.PotentialLimitKernel
import SandpilePercolationBall.Green.PotentialLimitContinuum
import SandpilePercolationBall.Continuum.NewtonSmall

/-!
# The truncated kernel at a power rate

Two quantitative ingredients of the torsion estimate `(torsion)` with a rate, where the kernel
`Γ` is truncated at a scaled radius `ε` (`truncatedFundamentalSolution`).

* `exists_setIntegral_closedBall_abs_fundamentalSolution_le`: `∫_{B̄_ε} |Γ| ≤ A ε` for
  `0 < ε ≤ 1`. Indeed `|Γ(ρ)| ≤ A ρ^{1-d}` for `0 < ρ ≤ 1`, and
  `∫_{B_{2ε}} |Z|^{1-d} dZ = 2 d ω_d ε` in polar coordinates.
* `abs_inv_pow_mul_sum_truncated_sub_integral_le`: the density estimate `(ii)` applied to the
  truncated kernel. For `|X| ≤ 2`, the Riemann sum of `Y ↦ Γ_ε(X - Y)` over the rescaled sites of
  `V ∩ B_l(z)` is within `|C₀| (L + B) l^{-1/8}` of `θ ∫_{B_1} Γ_ε(X - ·)`, where
  `L + B = 1 / (d ω_d a ε^{d-1}) + 2 (|Γ(ε)| + |Γ(4)|)` is the Lipschitz norm of the test
  `Y ↦ Γ(clamp(|X - Y|, ε, 4)) χ(Y)`, with the Lipschitz cutoff `χ(Y) = clamp(2 - |Y|, 0, 1)`.
-/

open MeasureTheory Filter Topology Metric Real

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The singularity of `Γ` -/

/-- The radial profile vanishes at the origin (by the conventions `log 0 = 0` and
`0 ^ x = 0` for `x ≠ 0`). -/
lemma fundamentalSolution_zero_radius (a : ℝ) : fundamentalSolution d a 0 = 0 := by
  rcases eq_or_ne d 2 with rfl | hd
  · rw [fundamentalSolution_two, log_zero, neg_zero, zero_div]
  · rw [fundamentalSolution_of_ne_two hd, zero_rpow, zero_div]
    intro h
    exact hd (by exact_mod_cast (by linarith : (d : ℝ) = 2))

/-- **Size of `Γ` near the origin, integrable form.** For `d ≥ 2` and `a > 0` there is `A ≥ 0`
with `|Γ(ρ)| ≤ A (ρ^{d-1})⁻¹` for all `0 < ρ ≤ 1`. -/
theorem exists_abs_fundamentalSolution_le_inv_pow (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      |fundamentalSolution d a ρ| ≤ A * (ρ ^ (d - 1))⁻¹ := by
  obtain ⟨A, hA, h⟩ := exists_abs_fundamentalSolution_le_rpow (a := a) hd ha
  refine ⟨A, hA, fun ρ hρ hρ₁ => (h ρ hρ hρ₁).trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [← rpow_natCast, hcast, ← rpow_neg hρ.le, neg_sub]
  exact rpow_le_rpow_of_exponent_ge hρ hρ₁ (by linarith)

/-- **The integral of `|Γ|` over small balls.** For `d ≥ 2` and `a > 0` there is `A ≥ 0` with
`∫_{B̄_ε} |Γ(|Z|)| dZ ≤ A ε` for all `0 < ε ≤ 1`. -/
theorem exists_setIntegral_closedBall_abs_fundamentalSolution_le (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ Z in closedBall (0 : Space d) ε, |fundamentalSolution d a ‖Z‖| ≤ A * ε := by
  obtain ⟨A₀, hA₀, hA⟩ := exists_abs_fundamentalSolution_le_inv_pow (a := a) hd ha
  have hω := unitBallVolume_pos d
  refine ⟨A₀ * (d * unitBallVolume d * 2), by positivity, fun ε hε hε₁ => ?_⟩
  set k : Space d → ℝ := fun Z => A₀ * (‖Z‖ ^ (d - 1))⁻¹ with hk
  have hkint : IntegrableOn k (ball (0 : Space d) (2 * ε)) :=
    (integrableOn_ball_inv_norm_pow (by omega) _).const_mul A₀
  have hsub : closedBall (0 : Space d) ε ⊆ ball (0 : Space d) (2 * ε) :=
    closedBall_subset_ball (by linarith)
  have h₁ : ∫ Z in closedBall (0 : Space d) ε, |fundamentalSolution d a ‖Z‖| ≤
      ∫ Z in closedBall (0 : Space d) ε, k Z := by
    refine setIntegral_mono_on ((locallyIntegrable_fundamentalSolution (a := a) hd
      |>.integrableOn_isCompact (isCompact_closedBall _ _)).abs) (hkint.mono_set hsub)
      measurableSet_closedBall fun Z hZ => ?_
    rcases eq_or_ne Z 0 with rfl | hZ0
    · rw [norm_zero, fundamentalSolution_zero_radius, abs_zero]
      exact mul_nonneg hA₀ (inv_nonneg.2 (pow_nonneg (norm_nonneg _) _))
    · exact hA _ (norm_pos_iff.2 hZ0)
        ((mem_closedBall_zero_iff.1 hZ).trans hε₁)
  have h₂ : ∫ Z in closedBall (0 : Space d) ε, k Z ≤ ∫ Z in ball (0 : Space d) (2 * ε), k Z :=
    setIntegral_mono_set hkint (Eventually.of_forall fun Z => by
      simp only [Pi.zero_apply, k]
      positivity) hsub.eventuallyLE
  have h₃ : ∫ Z in ball (0 : Space d) (2 * ε), k Z = A₀ * (d * unitBallVolume d * (2 * ε)) := by
    rw [integral_const_mul, integral_ball_inv_norm_pow (by omega) (by positivity),
      show d - (d - 1) = 1 by omega, pow_one, Nat.cast_one, div_one]
  calc ∫ Z in closedBall (0 : Space d) ε, |fundamentalSolution d a ‖Z‖|
      ≤ A₀ * (d * unitBallVolume d * (2 * ε)) := h₁.trans (h₂.trans h₃.le)
    _ = A₀ * (d * unitBallVolume d * 2) * ε := by ring

/-! ### The density step for the truncated kernel -/

/-- The kernel `Γ` at the radius `|X - Y|` clamped to `[ε, 4]`. -/
private noncomputable def clampKernel (d : ℕ) (a ε : ℝ) (X Y : Space d) : ℝ :=
  fundamentalSolution d a (max (min ‖X - Y‖ 4) ε)

/-- The Lipschitz cutoff `χ(Y) = clamp(2 - |Y|, 0, 1)`. -/
private noncomputable def twoCutoff (Y : Space d) : ℝ :=
  max 0 (min 1 (2 - ‖Y‖))

private lemma abs_clampKernel_sub_le (hd : 2 ≤ d) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε)
    (X Y Y' : Space d) :
    |clampKernel d a ε X Y - clampKernel d a ε X Y'| ≤
      ‖Y - Y'‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) := by
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine (abs_fundamentalSolution_sub_le hd ha hε (le_max_right _ _) (le_max_right _ _)).trans
    (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  refine (abs_norm_sub_norm_le _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, norm_sub_rev]

private lemma abs_clampKernel_le (hd : 2 ≤ d) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (hε₄ : ε ≤ 4)
    (X Y : Space d) :
    |clampKernel d a ε X Y| ≤ |fundamentalSolution d a ε| + |fundamentalSolution d a 4| := by
  set ρ := max (min ‖X - Y‖ 4) ε
  have hρε : ε ≤ ρ := le_max_right _ _
  have hρ4 : ρ ≤ 4 := max_le (min_le_right _ _) hε₄
  have hanti := antitoneOn_fundamentalSolution (d := d) hd ha
  have h₁ : fundamentalSolution d a ρ ≤ fundamentalSolution d a ε :=
    hanti (Set.mem_Ioi.2 hε) (Set.mem_Ioi.2 (hε.trans_le hρε)) hρε
  have h₂ : fundamentalSolution d a 4 ≤ fundamentalSolution d a ρ :=
    hanti (Set.mem_Ioi.2 (hε.trans_le hρε)) (Set.mem_Ioi.2 (by norm_num)) hρ4
  rw [clampKernel, abs_le]
  constructor
  · linarith [neg_abs_le (fundamentalSolution d a 4), abs_nonneg (fundamentalSolution d a ε)]
  · linarith [le_abs_self (fundamentalSolution d a ε), abs_nonneg (fundamentalSolution d a 4)]

private lemma twoCutoff_nonneg (Y : Space d) : 0 ≤ twoCutoff Y := by
  unfold twoCutoff
  exact le_max_left _ _

private lemma twoCutoff_le_one (Y : Space d) : twoCutoff Y ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma abs_twoCutoff_sub_le (Y Y' : Space d) :
    |twoCutoff Y - twoCutoff Y'| ≤ ‖Y - Y'‖ := by
  unfold twoCutoff
  rw [max_comm 0, max_comm 0, min_comm 1, min_comm 1]
  refine (abs_max_sub_max_le_abs _ _ _).trans ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_left]
  exact (abs_norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)

private lemma twoCutoff_eq_one {Y : Space d} (hY : ‖Y‖ < 1) : twoCutoff Y = 1 := by
  rw [twoCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma twoCutoff_eq_zero {Y : Space d} (hY : 2 < ‖Y‖) : twoCutoff Y = 0 := by
  rw [twoCutoff, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- **The density step for the truncated kernel.** Let `0 < ε ≤ 1`, `l > 0`, `K ≥ 2`, and
suppose that the infinite cluster has density `θ` at the center `z` and scale `l` with radius `K`
and constant `C₀`. Then for `|X| ≤ 2`, with `Y_y = (y - z) / l`,
`|l^{-d} ∑_{y ∈ V ∩ B_l(z)} Γ_ε(X - Y_y) - θ ∫_{B_1} Γ_ε(X - Y) dY|` is at most
`|C₀| (1 / (d ω_d a ε^{d-1}) + 2 (|Γ(ε)| + |Γ(4)|)) l^{-1/8}`. -/
theorem abs_inv_pow_mul_sum_truncated_sub_integral_le (hd : 2 ≤ d) (ha : 0 < a) {ω : Config d}
    {θ K C₀ : ℝ} {z : Site d} {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 2 ≤ K)
    (hdens : HasDensityAt ω θ K C₀ z l) {X : Space d} (hX : ‖X‖ ≤ 2) :
    |l⁻¹ ^ d * ∑ y ∈ clusterBall ω z l,
          truncatedFundamentalSolution d a ε (X - l⁻¹ • (toEuclidean y - toEuclidean z)) -
        θ * ∫ Y in ball (0 : Space d) 1, truncatedFundamentalSolution d a ε (X - Y)| ≤
      |C₀| * (1 / (d * unitBallVolume d * a * ε ^ (d - 1)) +
        2 * (|fundamentalSolution d a ε| + |fundamentalSolution d a 4|)) *
        l ^ (-(1 / 8 : ℝ)) := by
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Lk := 1 / (d * unitBallVolume d * a * ε ^ (d - 1)) with hLk
  set Bk := |fundamentalSolution d a ε| + |fundamentalSolution d a 4| with hBk
  have hLk0 : 0 ≤ Lk := by positivity
  have hBk0 : 0 ≤ Bk := by positivity
  set φ : Space d → ℝ := fun Y => clampKernel d a ε X Y * twoCutoff Y with hφ
  -- the test agrees with the truncated kernel on the unit ball
  have hφeq : ∀ Y ∈ ball (0 : Space d) 1, φ Y = truncatedFundamentalSolution d a ε (X - Y) := by
    intro Y hY
    have hY1 : ‖Y‖ < 1 := mem_ball_zero_iff.1 hY
    have h4 : ‖X - Y‖ ≤ 4 := (norm_sub_le X Y).trans (by linarith)
    simp only [hφ, twoCutoff_eq_one hY1, mul_one, clampKernel, min_eq_left h4,
      truncatedFundamentalSolution]
  have hφb : ∀ Y, |φ Y| ≤ Bk := fun Y => by
    rw [abs_mul, abs_of_nonneg (twoCutoff_nonneg Y)]
    calc |clampKernel d a ε X Y| * twoCutoff Y ≤ Bk * 1 :=
          mul_le_mul (abs_clampKernel_le hd ha hε (by linarith) X Y) (twoCutoff_le_one Y)
            (twoCutoff_nonneg Y) hBk0
      _ = Bk := mul_one _
  have hLφ0 : 0 ≤ Lk + Bk := by positivity
  have hφL : LipschitzWith ⟨Lk + Bk, hLφ0⟩ φ := by
    refine LipschitzWith.of_dist_le_mul fun Y Y' => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |φ Y - φ Y'| ≤ (Lk + Bk) * ‖Y - Y'‖
    have hsplit : φ Y - φ Y' =
        (clampKernel d a ε X Y - clampKernel d a ε X Y') * twoCutoff Y +
          clampKernel d a ε X Y' * (twoCutoff Y - twoCutoff Y') := by
      simp only [hφ]
      ring
    rw [hsplit]
    have h₁ : |(clampKernel d a ε X Y - clampKernel d a ε X Y') * twoCutoff Y| ≤
        Lk * ‖Y - Y'‖ := by
      rw [abs_mul, abs_of_nonneg (twoCutoff_nonneg Y)]
      calc |clampKernel d a ε X Y - clampKernel d a ε X Y'| * twoCutoff Y
          ≤ ‖Y - Y'‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) * 1 :=
            mul_le_mul (abs_clampKernel_sub_le hd ha hε X Y Y') (twoCutoff_le_one Y)
              (twoCutoff_nonneg Y) (by positivity)
        _ = Lk * ‖Y - Y'‖ := by rw [hLk]; ring
    have h₂ : |clampKernel d a ε X Y' * (twoCutoff Y - twoCutoff Y')| ≤ Bk * ‖Y - Y'‖ := by
      rw [abs_mul]
      exact mul_le_mul (abs_clampKernel_le hd ha hε (by linarith) X Y')
        (abs_twoCutoff_sub_le Y Y') (abs_nonneg _) hBk0
    calc |(clampKernel d a ε X Y - clampKernel d a ε X Y') * twoCutoff Y +
          clampKernel d a ε X Y' * (twoCutoff Y - twoCutoff Y')|
        ≤ Lk * ‖Y - Y'‖ + Bk * ‖Y - Y'‖ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
      _ = (Lk + Bk) * ‖Y - Y'‖ := by ring
  have hφ0 : ∀ Y, K < ‖Y‖ → φ Y = 0 := fun Y hY => by
    simp only [hφ, twoCutoff_eq_zero (by linarith : 2 < ‖Y‖), mul_zero]
  have h := hdens φ ⟨Lk + Bk, hLφ0⟩ Bk 0 1 hφL hφb hφ0 (by rw [norm_zero]; linarith)
  rw [setOf_smul_mem_ball_eq_clusterBall ω z hl, finsum_mem_coe_finset,
    rpow_neg hl.le, rpow_natCast, ← inv_pow] at h
  change _ ≤ C₀ * ((Lk + Bk) + Bk) * l ^ (-(1 / 8 : ℝ)) at h
  have hsum : ∑ y ∈ clusterBall ω z l, φ (l⁻¹ • (toEuclidean y - toEuclidean z)) =
      ∑ y ∈ clusterBall ω z l,
        truncatedFundamentalSolution d a ε (X - l⁻¹ • (toEuclidean y - toEuclidean z)) :=
    Finset.sum_congr rfl fun y hy => hφeq _ (by
      have := (setOf_smul_mem_ball_eq_clusterBall ω z hl).symm ▸ Finset.mem_coe.2 hy
      exact this.2)
  have hint : ∫ Y in ball (0 : Space d) 1, φ Y =
      ∫ Y in ball (0 : Space d) 1, truncatedFundamentalSolution d a ε (X - Y) :=
    setIntegral_congr_fun measurableSet_ball hφeq
  rw [hsum, hint] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _)
    (by positivity)) (by positivity)) |>.trans_eq ?_
  ring

end SandpileBall
