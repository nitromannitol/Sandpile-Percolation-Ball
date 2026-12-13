import SandpilePercolationBall.Main.Statement

/-!
# Elementary properties of the limiting profile

For a conductivity `a > 0` and a density `ρ > 0`:

* `unitBallVolume_eq`: `ω_d = π^{d/2} / Γ(d/2 + 1)`, hence `ω_d > 0` and `ω_2 = π`;
* `homogenizedGreen_eq_fundamentalSolution`: the homogenized Green function `ḡ` of Dario–Gu
  is `Γ(|x|)` for the conductivity `a = θ κ`, i.e. `d (d - 2) ω_d = 4 π^{d/2} / Γ(d/2 - 1)`;
* `ballRadius_pos`, `unitBallVolume_mul_mul_ballRadius_pow`: `b > 0` and `ω_d ρ b^d = 1`;
* `poleProfile_eq_sub`: `poleProfile = U - Γ`;
* `continuous_poleProfile`, `continuousOn_odometerProfile`: continuity of `U - Γ` on `ℝ^d` and
  of `U` away from the origin;
* `odometerProfile_pos`, `odometerProfile_nonneg`: for `d ≥ 2`, `U > 0` on the punctured open
  ball `0 < |X| < b` and `U ≥ 0` away from the origin.

The positivity of `U` inside the ball is reduced, with `t = |X| / b ∈ (0, 1)`, to the elementary
inequalities `log (t²) < t² - 1` and `1 + x ≤ exp x`.
-/

open MeasureTheory Real

namespace SandpileBall

variable {d : ℕ} {a ρ : ℝ}

/-! ### The volume of the unit ball -/

/-- The volume of the unit ball of `ℝ^d` is `π^{d/2} / Γ(d/2 + 1)`. -/
theorem unitBallVolume_eq (d : ℕ) :
    unitBallVolume d = π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2 + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hball : Metric.ball (0 : Space 0) 1 = Set.univ :=
      Set.eq_univ_of_forall fun x => by simp [Subsingleton.elim x 0]
    have huniv := (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
      (s := Set.univ) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at huniv
    rw [unitBallVolume, hball, ← huniv, volume_pi, Measure.pi_univ]
    simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [unitBallVolume, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal
        (div_nonneg (by positivity) (Gamma_pos_of_pos (by positivity)).le),
      sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul pi_pos.le]
    congr 2
    ring

/-- The volume of the unit ball of `ℝ^d` is positive. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_eq]
  exact div_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity))

/-- The area of the unit disc is `π`. -/
theorem unitBallVolume_two : unitBallVolume 2 = π := by
  rw [unitBallVolume_eq, show ((2 : ℕ) : ℝ) / 2 + 1 = (1 : ℕ) + 1 by norm_num,
    Gamma_nat_eq_factorial]
  norm_num

/-- For `d ∉ {0, 2}`, `d (d - 2) ω_d = 4 π^{d/2} / Γ(d/2 - 1)`. -/
theorem natCast_mul_sub_two_mul_unitBallVolume (hd₀ : d ≠ 0) (hd₂ : d ≠ 2) :
    (d : ℝ) * (d - 2) * unitBallVolume d =
      4 * π ^ ((d : ℝ) / 2) / Gamma ((d : ℝ) / 2 - 1) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀
  have hd' : (d : ℝ) - 2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hd₂)
  have hG₁ : Gamma ((d : ℝ) / 2 - 1 + 1) = ((d : ℝ) / 2 - 1) * Gamma ((d : ℝ) / 2 - 1) :=
    Gamma_add_one (by intro h; apply hd'; linarith)
  have hG₂ : Gamma ((d : ℝ) / 2 + 1) = (d : ℝ) / 2 * Gamma ((d : ℝ) / 2) :=
    Gamma_add_one (by positivity)
  rw [sub_add_cancel] at hG₁
  rw [unitBallVolume_eq, hG₂, hG₁]
  rcases eq_or_ne (Gamma ((d : ℝ) / 2 - 1)) 0 with hG | hG
  · simp [hG]
  · field_simp
    ring

/-! ### The homogenized Green function -/

/-- The homogenized Green function `ḡ` of Dario–Gu, with diffusivity `2κ` on a cluster of
density `θ`, is the fundamental solution `Γ(|x|)` for the conductivity `a = θ κ`. -/
theorem homogenizedGreen_eq_fundamentalSolution (d : ℕ) (p : unitInterval) (κ : ℝ)
    (x : Space d) :
    homogenizedGreen d p κ x = fundamentalSolution d (homogenizedConductivity d p κ) ‖x‖ := by
  unfold homogenizedGreen fundamentalSolution homogenizedConductivity
  split_ifs with h₂
  · ring
  · rcases eq_or_ne d 0 with rfl | h₀
    · have hG : Gamma (-1) = 0 := by simpa using Gamma_neg_nat_eq_zero 1
      simp [hG]
    · rw [natCast_mul_sub_two_mul_unitBallVolume h₀ h₂]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

/-! ### The radius of the ball -/

/-- The radius `b = (ω_d ρ)^{-1/d}` is positive. -/
theorem ballRadius_pos (hρ : 0 < ρ) : 0 < ballRadius d ρ :=
  rpow_pos_of_pos (mul_pos (unitBallVolume_pos d) hρ) _

/-- The ball of radius `b` has volume `1 / ρ`: `ω_d ρ b^d = 1`. -/
theorem unitBallVolume_mul_mul_ballRadius_pow (hd : 1 ≤ d) (hρ : 0 < ρ) :
    unitBallVolume d * ρ * ballRadius d ρ ^ d = 1 := by
  have hpos : 0 < unitBallVolume d * ρ := mul_pos (unitBallVolume_pos d) hρ
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [ballRadius, ← rpow_natCast, ← rpow_mul hpos.le,
    show -(1 : ℝ) / d * d = -1 by field_simp, rpow_neg_one, mul_inv_cancel₀ hpos.ne']

/-! ### Continuity -/

/-- `Γ` is continuous away from `0`. -/
theorem continuousAt_fundamentalSolution {r : ℝ} (hr : r ≠ 0) :
    ContinuousAt (fundamentalSolution d a) r := by
  rcases eq_or_ne d 2 with rfl | h₂
  · have : fundamentalSolution 2 a = fun r => -log r / (2 * π * a) :=
      funext fun _ => ite_eq_left rfl
    rw [this]
    exact ((continuousAt_log hr).neg).div_const _
  · have : fundamentalSolution d a =
        fun r => r ^ ((2 : ℝ) - d) / (d * (d - 2) * unitBallVolume d * a) :=
      funext fun _ => ite_eq_right h₂
    rw [this]
    exact (continuousAt_rpow_const _ _ (Or.inl hr)).div_const _

/-- Away from the origin, `poleProfile = U - Γ`. The identity holds at every point. -/
theorem poleProfile_eq_sub (d : ℕ) (a ρ : ℝ) (X : Space d) :
    poleProfile d a ρ X = odometerProfile d a ρ X - fundamentalSolution d a ‖X‖ := by
  unfold poleProfile odometerProfile
  split_ifs <;> ring

/-- The profile `U - Γ`, extended at the origin, is continuous on `ℝ^d`. -/
theorem continuous_poleProfile (hρ : 0 < ρ) : Continuous (poleProfile d a ρ) := by
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have hfun : poleProfile d a ρ = fun X =>
      if ballRadius d ρ ≤ ‖X‖ then -fundamentalSolution d a ‖X‖
      else -fundamentalSolution d a (ballRadius d ρ) +
        ρ / (2 * d * a) * (‖X‖ ^ 2 - ballRadius d ρ ^ 2) := by
    funext X
    simp only [poleProfile, ← not_lt, ite_not]
  rw [hfun]
  refine continuous_if_le continuous_const continuous_norm ?_ ?_ ?_
  · intro X hX
    have hX' : ‖X‖ ≠ 0 := (hb.trans_le hX).ne'
    exact ((continuousAt_fundamentalSolution hX').comp continuous_norm.continuousAt).neg
      |>.continuousWithinAt
  · exact (continuous_const.add (continuous_const.mul
      ((continuous_norm.pow 2).sub continuous_const))).continuousOn
  · intro X hX
    rw [← hX]
    ring

/-- The profile `U` is continuous away from the origin. -/
theorem continuousOn_odometerProfile (hρ : 0 < ρ) :
    ContinuousOn (odometerProfile d a ρ) {X | X ≠ 0} := by
  have hfun : odometerProfile d a ρ = fun X =>
      poleProfile d a ρ X + fundamentalSolution d a ‖X‖ := by
    funext X
    rw [poleProfile_eq_sub]
    ring
  rw [hfun]
  intro X hX
  exact ((continuous_poleProfile hρ).continuousAt.add
    ((continuousAt_fundamentalSolution (norm_ne_zero_iff.mpr hX)).comp
      continuous_norm.continuousAt)).continuousWithinAt

/-! ### Positivity -/

/-- Algebraic core of `odometerProfile_pos` in dimension `2`. -/
private lemma radial_pos_two_aux {a ρ b t L lb : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : ρ = 1 / (π * b ^ 2)) (hL : 2 * L < t ^ 2 - 1) :
    0 < -(L + lb) / (2 * π * a) - -lb / (2 * π * a) +
      ρ / (2 * 2 * a) * ((t * b) ^ 2 - b ^ 2) := by
  have key : -(L + lb) / (2 * π * a) - -lb / (2 * π * a) +
      ρ / (2 * 2 * a) * ((t * b) ^ 2 - b ^ 2) = (t ^ 2 - 1 - 2 * L) / (4 * π * a) := by
    subst hρ
    field_simp
    ring
  rw [key]
  exact div_pos (by linarith) (by positivity)

/-- Algebraic core of `odometerProfile_pos` in dimension `d ≥ 3`, with `k = d - 2`,
`T = t^{-k}`, `B = b^{-k}` and `e = b^d`. -/
private lemma radial_pos_aux {D k ω a ρ b t T B e L : ℝ} (hD : 0 < D) (hk : 0 < k)
    (hω : 0 < ω) (ha : 0 < a) (hB : 0 < B) (he : 0 < e) (hρ : ρ = 1 / (ω * e))
    (hb : b ^ 2 = B * e) (hT : 1 - k * L ≤ T) (hL : 2 * L < t ^ 2 - 1) :
    0 < T * B / (D * k * ω * a) - B / (D * k * ω * a) +
      ρ / (2 * D * a) * ((t * b) ^ 2 - b ^ 2) := by
  have key : T * B / (D * k * ω * a) - B / (D * k * ω * a) +
      ρ / (2 * D * a) * ((t * b) ^ 2 - b ^ 2) =
        B / (D * ω * a) * ((T - 1) / k + (t ^ 2 - 1) / 2) := by
    rw [mul_pow, show t ^ 2 * b ^ 2 - b ^ 2 = (t ^ 2 - 1) * b ^ 2 by ring, hb]
    subst hρ
    field_simp
  have h₁ : -L ≤ (T - 1) / k := by
    rw [le_div_iff₀ hk]
    linarith
  rw [key]
  exact mul_pos (by positivity) (by linarith)

/-- The radial profile `Γ(r) - Γ(b) + ρ (r² - b²) / (2 d a)` is positive for `0 < r < b`. -/
theorem fundamentalSolution_sub_add_pos (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ) {r : ℝ}
    (hr : 0 < r) (hrb : r < ballRadius d ρ) :
    0 < fundamentalSolution d a r - fundamentalSolution d a (ballRadius d ρ) +
      ρ / (2 * d * a) * (r ^ 2 - ballRadius d ρ ^ 2) := by
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have hωρ := unitBallVolume_mul_mul_ballRadius_pow (d := d) (by omega) hρ
  generalize ballRadius d ρ = b at hb hrb hωρ ⊢
  obtain ⟨t, rfl⟩ : ∃ t, r = t * b := ⟨r / b, (div_mul_cancel₀ r hb.ne').symm⟩
  have ht₀ : 0 < t := (mul_pos_iff_of_pos_right hb).mp hr
  have ht₁ : t < 1 := (mul_lt_iff_lt_one_left hb).mp (by simpa using hrb)
  have hL : 2 * log t < t ^ 2 - 1 := by
    have := log_lt_sub_one_of_pos (pow_pos ht₀ 2) (pow_lt_one₀ ht₀.le ht₁ two_ne_zero).ne
    rwa [log_pow, Nat.cast_ofNat] at this
  rcases hd.eq_or_lt with rfl | hd₃
  · rw [unitBallVolume_two] at hωρ
    simp only [fundamentalSolution, ite_true, Nat.cast_ofNat]
    rw [log_mul ht₀.ne' hb.ne']
    exact radial_pos_two_aux ha hb (by field_simp; linarith) hL
  · have hd₂ : d ≠ 2 := by omega
    have hk : (0 : ℝ) < d - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd₃
      linarith
    simp only [fundamentalSolution, hd₂, ite_false]
    rw [mul_rpow ht₀.le hb.le]
    have hT : 1 - (d - 2) * log t ≤ t ^ ((2 : ℝ) - d) := by
      rw [rpow_def_of_pos ht₀]
      linarith [add_one_le_exp (log t * (2 - d))]
    have hb₂ : b ^ 2 = b ^ ((2 : ℝ) - d) * b ^ d := by
      rw [← rpow_natCast b d, ← rpow_add hb, sub_add_cancel, rpow_two]
    have he : 0 < b ^ d := pow_pos hb d
    have hω := unitBallVolume_pos d
    exact radial_pos_aux (by positivity) hk hω ha (rpow_pos_of_pos hb _) he
      (by field_simp; linarith) hb₂ hT hL

/-- For `d ≥ 2`, the profile `U` is positive on the punctured open ball `0 < |X| < b`. -/
theorem odometerProfile_pos (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ) {X : Space d}
    (hX : 0 < ‖X‖) (hXb : ‖X‖ < ballRadius d ρ) : 0 < odometerProfile d a ρ X := by
  rw [odometerProfile, ite_eq_left hXb]
  exact fundamentalSolution_sub_add_pos hd ha hρ hX hXb

/-- The profile `U` vanishes outside the open ball of radius `b`. -/
theorem odometerProfile_of_ballRadius_le {X : Space d} (hX : ballRadius d ρ ≤ ‖X‖) :
    odometerProfile d a ρ X = 0 :=
  ite_eq_right (not_lt.mpr hX)

/-- For `d ≥ 2`, the profile `U` is nonnegative away from the origin. -/
theorem odometerProfile_nonneg (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ) {X : Space d}
    (hX : X ≠ 0) : 0 ≤ odometerProfile d a ρ X := by
  rcases lt_or_ge ‖X‖ (ballRadius d ρ) with hXb | hXb
  · exact (odometerProfile_pos hd ha hρ (norm_pos_iff.mpr hX) hXb).le
  · exact (odometerProfile_of_ballRadius_le hXb).ge

end SandpileBall
