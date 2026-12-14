import SandpilePercolationBall.Shape.Environment
import SandpilePercolationBall.Shape.Representation

/-!
# Thresholds near the source and density of cluster sites at scale `R`

Let `o n` be sources with `|o n| ≤ C R`, `R = n^{1/d}`. The thresholds of the Green function and
density inputs are polylogarithmic in polynomial boxes. The sites within distance `K R` of
`o n` lie in the box of radius `n` for large `n`, so their thresholds are at most `(log n)^{C₁}`,
which is eventually below every positive power of `R`
(`eventually_threshold_le_scale_rpow`).

In particular the density input applies at the center `o n` and the scale `R`. Testing it with a
tent function shows that the infinite cluster meets every ball of a fixed radius `δ` in scaled
coordinates `X_x = (x - o n) / R` around points of a fixed ball
(`IsGoodEnvironment.eventually_exists_mem_ball`).

## Main statements

* `eventually_threshold_le_scale_rpow`: thresholds near the source are below `R^μ`.
* `IsGoodEnvironment.eventually_exists_mem_ball`: density of cluster sites at scale `R`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Thresholds near the source -/

/-- A coordinate of a site is at most the Euclidean norm of its position. -/
lemma abs_apply_le_norm_toEuclidean (y : Site d) (i : Fin d) :
    |(y i : ℝ)| ≤ ‖toEuclidean y‖ := by
  have h := PiLp.norm_apply_le (toEuclidean y) i
  rwa [Real.norm_eq_abs] at h

/-- Polylogarithmic quantities are eventually below every positive power of the scale
`R = n^{1/d}`. -/
theorem eventually_log_rpow_le_scale_rpow (hd : d ≠ 0) (C₁ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ n : ℕ in atTop, Real.log n ^ C₁ ≤ scale d n ^ μ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
  have h := (isLittleO_log_rpow_rpow_atTop C₁ (div_pos hμ hd')).bound one_pos
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hn0 _)] at hn
  rw [scale, ← Real.rpow_mul hn0, one_div, inv_mul_eq_div]
  exact (le_abs_self _).trans hn

/-- Eventually, every site within distance `K R` of a source `o n` with `|o n| ≤ C R` lies in the
box of radius `n`, where `R = n^{1/d}` and `d ≥ 2`. -/
theorem eventually_abs_apply_le_of_dist_le (hd : 2 ≤ d) {o : ℕ → Site d} {C : ℝ}
    (ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ y : Site d, dist (toEuclidean y) (toEuclidean (o n)) ≤ K * scale d n →
      ∀ i, (|y i| : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) := by
  have hd₀ : d ≠ 0 := by omega
  filter_upwards [ho, (tendsto_scale_atTop hd₀).eventually_ge_atTop (max (C + K) 1)]
    with n hon hR y hy i
  have hR₁ : 1 ≤ scale d n := (le_max_right _ _).trans hR
  have h₁ := abs_apply_le_norm_toEuclidean y i
  have h₂ : ‖toEuclidean y‖ ≤ ‖toEuclidean (o n)‖ + dist (toEuclidean y) (toEuclidean (o n)) := by
    rw [dist_eq_norm]
    exact norm_le_norm_add_norm_sub' _ _
  have h₃ : (C + K) * scale d n ≤ scale d n ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hR) (scale_nonneg d n)
  have h₄ : scale d n ^ 2 ≤ scale d n ^ d := pow_le_pow_right₀ hR₁ hd
  rw [scale_pow hd₀] at h₄
  rw [Real.rpow_one]
  linarith

/-- **Thresholds near the source.** Let `T` be thresholds that are polylogarithmic in polynomial
boxes, as in the Green function and density inputs, and let `|o n| ≤ C R` eventually,
`R = n^{1/d}`, `d ≥ 2`. Then for every `K` and `μ > 0`, eventually, every site `y` within distance
`K R` of `o n` has `T y ≤ R^μ`. -/
theorem eventually_threshold_le_scale_rpow (hd : 2 ≤ d) {T : Site d → ℝ} {C₁ : ℝ}
    (hT : ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁)
    {o : ℕ → Site d} {C : ℝ} (ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n)
    (K : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ n in atTop, ∀ y : Site d, dist (toEuclidean y) (toEuclidean (o n)) ≤ K * scale d n →
      T y ≤ scale d n ^ μ := by
  have hd₀ : d ≠ 0 := by omega
  filter_upwards [hT 1, eventually_abs_apply_le_of_dist_le hd ho K,
    eventually_log_rpow_le_scale_rpow hd₀ C₁ hμ] with n h₁ h₂ h₃ y hy
  exact (h₁ y (h₂ y hy)).trans h₃

/-- **Threshold at the source.** Under the hypotheses of `eventually_threshold_le_scale_rpow`,
eventually `T (o n) ≤ R^μ`. -/
theorem eventually_threshold_source_le_scale_rpow (hd : 2 ≤ d) {T : Site d → ℝ} {C₁ : ℝ}
    (hT : ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁)
    {o : ℕ → Site d} {C : ℝ} (ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n)
    {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ n in atTop, T (o n) ≤ scale d n ^ μ := by
  filter_upwards [eventually_threshold_le_scale_rpow hd hT ho 0 hμ] with n hn
  exact hn (o n) (by rw [dist_self, zero_mul])

/-- `R^μ ≤ η R` eventually, for `μ < 1` and `η > 0`. -/
theorem eventually_scale_rpow_le_mul (hd : d ≠ 0) {μ η : ℝ} (hμ : μ < 1) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, scale d n ^ μ ≤ η * scale d n := by
  have hR := tendsto_scale_atTop hd
  have hlim := (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - μ)).comp hR
  filter_upwards [hlim.eventually (ge_mem_nhds hη), hR.eventually_gt_atTop 0] with n hn hR₀
  rw [Function.comp_apply, neg_sub, Real.rpow_sub hR₀, Real.rpow_one, div_le_iff₀ hR₀] at hn
  exact hn

/-! ### Density of cluster sites at scale `R` -/

/-- The tent function `max (1 - ρ⁻¹ |X - Y|) 0` is `ρ⁻¹`-Lipschitz. -/
private lemma lipschitzWith_tent {ρ : ℝ} (hρ : 0 < ρ) (Y : Space d) :
    LipschitzWith (Real.toNNReal ρ⁻¹) fun X : Space d => max (1 - ρ⁻¹ * dist X Y) 0 := by
  refine LipschitzWith.of_dist_le_mul fun X X' => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hρ.le), Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - ρ⁻¹ * dist X Y - (1 - ρ⁻¹ * dist X' Y) = ρ⁻¹ * (dist X' Y - dist X Y) by ring,
    abs_mul, abs_of_pos (inv_pos.2 hρ), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le X X' Y) (inv_nonneg.2 hρ.le)

/-- The integral of the tent function over its ball is at least `vol(B_{ρ/2}) / 2`. -/
private lemma half_mul_measureReal_le_setIntegral_tent {ρ : ℝ} (hρ : 0 < ρ) (Y : Space d) :
    (1 / 2 : ℝ) * volume.real (ball (0 : Space d) (ρ / 2)) ≤
      ∫ X in ball Y ρ, max (1 - ρ⁻¹ * dist X Y) 0 := by
  have hc : Continuous fun X : Space d => max (1 - ρ⁻¹ * dist X Y) 0 :=
    (lipschitzWith_tent hρ Y).continuous
  have hint : ∀ r, IntegrableOn (fun X : Space d => max (1 - ρ⁻¹ * dist X Y) 0) (ball Y r) :=
    fun r => (hc.continuousOn.integrableOn_compact (isCompact_closedBall Y r)).mono_set
      ball_subset_closedBall
  have h₁ : (1 / 2 : ℝ) * volume.real (ball Y (ρ / 2)) ≤
      ∫ X in ball Y (ρ / 2), max (1 - ρ⁻¹ * dist X Y) 0 := by
    refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
      (fun X hX => ?_) (hint _)
    have hX' : dist X Y < ρ / 2 := mem_ball.1 hX
    have : ρ⁻¹ * dist X Y ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hρ]
      linarith
    exact le_max_of_le_left (by linarith)
  have h₂ : ∫ X in ball Y (ρ / 2), max (1 - ρ⁻¹ * dist X Y) 0 ≤
      ∫ X in ball Y ρ, max (1 - ρ⁻¹ * dist X Y) 0 :=
    setIntegral_mono_set (hint _) (ae_of_all _ fun X => le_max_right _ _)
      (ball_subset_ball (by linarith)).eventuallyLE
  have h₃ : volume.real (ball Y (ρ / 2)) = volume.real (ball (0 : Space d) (ρ / 2)) := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball_center]
  rw [← h₃]
  exact h₁.trans h₂

/-- **Density of cluster sites at scale `R`.** Let `d ≥ 2`, `θ(p) > 0`, let `ω` be a good
environment, and let `o n` be sources with `|o n| ≤ C R` eventually, `R = n^{1/d}`. For every
`K, δ > 0`, eventually in `n`, every point `Y` with `|Y| ≤ K` is within `δ` of the scaled
position `X_x = (x - o n) / R` of a site `x` of the infinite cluster.

The density input applies at the center `o n` and scale `R`, since the threshold at `o n` is
polylogarithmic. If no scaled site were within `δ` of `Y`, testing it with a tent function of
radius `ρ = min δ 1` at `Y` would bound `θ` times a fixed positive integral by `O(R^{-1/8})`. -/
theorem IsGoodEnvironment.eventually_exists_mem_ball (hd : 2 ≤ d) {p : unitInterval}
    {κ lam : ℝ} (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {o : ℕ → Site d} {C : ℝ}
    (ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) :
    ∀ K δ : ℝ, 0 < K → 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ := by
  intro K δ hK hδ
  obtain ⟨C₁, -, hdens⟩ := hω.density
  set K₁ : ℕ := ⌈K⌉₊ + 1 with hK₁_def
  obtain ⟨TD, -, hTD, hTDdens⟩ := hdens K₁
  set θ := percolationProbability d p
  set ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  have hρδ : ρ ≤ δ := min_le_left _ _
  set I₀ := (1 / 2 : ℝ) * volume.real (ball (0 : Space d) (ρ / 2))
  have hI₀ : 0 < I₀ := mul_pos (by norm_num) (ENNReal.toReal_pos
    (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne)
  set A := densityConstant d K₁ * ((Real.toNNReal ρ⁻¹ : ℝ) + 1)
  have hlim : Tendsto (fun n : ℕ => A * scale d n ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (tendsto_scale_atTop (by omega))).const_mul A
  have hK₁ : K + 1 ≤ (K₁ : ℝ) := by
    rw [hK₁_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil K]
  filter_upwards [eventually_threshold_source_le_scale_rpow hd hTD ho one_pos,
    (tendsto_order.1 hlim).2 (θ * I₀) (mul_pos hθ hI₀)] with n hTn hn Y hY
  rw [Real.rpow_one] at hTn
  have hdensn := hTDdens (o n) (scale d n) hTn
  by_contra hne
  push Not at hne
  set φ : Space d → ℝ := fun X => max (1 - ρ⁻¹ * dist X Y) 0
  have hφB : ∀ X, |φ X| ≤ 1 := fun X => by
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ zero_le_one
    have : 0 ≤ ρ⁻¹ * dist X Y := mul_nonneg (inv_nonneg.2 hρ.le) dist_nonneg
    linarith
  have hφ0 : ∀ X : Space d, (K₁ : ℝ) < ‖X‖ → φ X = 0 := fun X hX => by
    have h₁ : ‖X‖ - ‖Y‖ ≤ dist X Y := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le X Y
    have h₂ : 1 ≤ ρ⁻¹ * dist X Y := by
      rw [le_inv_mul_iff₀ hρ, mul_one]
      linarith
    exact max_eq_right (by linarith)
  have hball : ‖Y‖ + ρ ≤ (K₁ : ℝ) := by linarith
  have h := hdensn φ (Real.toNNReal ρ⁻¹) 1 Y ρ (lipschitzWith_tent hρ Y) hφB hφ0 hball
  have hempty : {x | x ∈ infiniteCluster ω ∧
      (scale d n)⁻¹ • (toEuclidean x - toEuclidean (o n)) ∈ ball Y ρ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h₁ := hne x hx.1
    have h₂ := mem_ball.1 hx.2
    rw [scaledPosition, ← dist_eq_norm] at h₁
    linarith
  rw [hempty, finsum_mem_empty, mul_zero, zero_sub, abs_neg] at h
  have hint := half_mul_measureReal_le_setIntegral_tent hρ Y
  have h₁ : θ * I₀ ≤ θ * ∫ X in ball Y ρ, φ X := mul_le_mul_of_nonneg_left hint hθ.le
  have h₂ := le_abs_self (θ * ∫ X in ball Y ρ, φ X)
  have h₃ : (A * scale d n ^ (-(1 / 8 : ℝ))) = densityConstant d K₁ *
      ((Real.toNNReal ρ⁻¹ : ℝ) + 1) * scale d n ^ (-(1 / 8 : ℝ)) := rfl
  linarith

end SandpileBall
