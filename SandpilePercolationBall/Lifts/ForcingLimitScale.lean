import SandpilePercolationBall.Shape.ConfinementDensity

/-!
# Thresholds and density of cluster sites along a general scale sequence

Let `R k → ∞` be a sequence of real scales. This file records, for the origin as the center
and the scale `R k`, the facts that `Shape.ConfinementDensity` proves for sources `o n` and the
scale `n^{1/d}`.

* Thresholds that are polylogarithmic in polynomial boxes are eventually below every positive
  power `R_k^μ` on the ball of radius `K R_k` about the origin
  (`eventually_threshold_le_rpow_of_tendsto`). Indeed such sites lie in the box of radius
  `⌈R_k⌉^2`, so their thresholds are at most `(log ⌈R_k⌉)^{C₁} = o(R_k^μ)`.
* Under the density input with `θ > 0`, for every `K` and `δ > 0`, eventually every point `Y`
  with `|Y| ≤ K` is within `δ` of a rescaled site `x / R_k` of the infinite cluster
  (`HasDensityInput.eventually_exists_mem_ball`). Otherwise, testing the density input at the
  origin and the scale `R_k` with a tent function at `Y` would bound `θ` times a fixed positive
  integral by `O(R_k^{-1/8})`.
* Every point of `ℝ^d` is within distance `d` of a lattice site
  (`exists_dist_toEuclidean_le`); rounding each coordinate gives one within `√d / 2`.

## Main statements

* `eventually_threshold_le_rpow_of_tendsto`
* `HasDensityInput.eventually_exists_mem_ball`
* `exists_dist_toEuclidean_le`
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Thresholds on balls of radius `K R_k` -/

/-- **Thresholds at scale `R_k`.** Let `T` be thresholds that are at most `(log l)^{C₁}` on
boxes of radius `l^{C₀}`, for every `C₀` and all large `l`, and let `R k → ∞`. Then for every
`K` and `μ > 0`, eventually every site `y` with `|y| ≤ K R_k` has `T y ≤ R_k^μ`. -/
theorem eventually_threshold_le_rpow_of_tendsto {T : Site d → ℝ} {C₁ : ℝ}
    (hT : ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → T y ≤ Real.log l ^ C₁)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (K : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ k in atTop, ∀ y : Site d, ‖toEuclidean y‖ ≤ K * R k → T y ≤ R k ^ μ := by
  have hn : Tendsto (fun k => ⌈R k⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hR
  have hlog := (isLittleO_log_rpow_rpow_atTop C₁ hμ).bound
    (by positivity : (0 : ℝ) < (1 / 2) ^ μ)
  filter_upwards [hn.eventually (hT 2),
    hn.eventually (tendsto_natCast_atTop_atTop.eventually hlog),
    hR.eventually_ge_atTop (max K 1)] with k h₁ h₂ hRk y hy
  have hR₁ : 1 ≤ R k := (le_max_right _ _).trans hRk
  have hR₀ : 0 < R k := by linarith
  have hnR : R k ≤ ⌈R k⌉₊ := Nat.le_ceil _
  have hnR' : (⌈R k⌉₊ : ℝ) < R k + 1 := Nat.ceil_lt_add_one hR₀.le
  have hn₀ : (0 : ℝ) ≤ ⌈R k⌉₊ := Nat.cast_nonneg _
  have hbox : ∀ i, (|y i| : ℝ) ≤ (⌈R k⌉₊ : ℝ) ^ (2 : ℝ) := fun i => by
    have h₃ := abs_apply_le_norm_toEuclidean y i
    have h₄ : K * R k ≤ R k * R k :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hRk) hR₀.le
    have h₅ : R k * R k ≤ (⌈R k⌉₊ : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul hnR hnR hR₀.le hn₀
    rw [Real.rpow_two]
    linarith
  refine (h₁ y hbox).trans ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn₀ _)] at h₂
  refine (le_abs_self _).trans (h₂.trans ?_)
  rw [← Real.mul_rpow (by norm_num) hn₀]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hμ.le

/-! ### Density of cluster sites at scale `R_k` -/

/-- The tent function `max (1 - ρ⁻¹ |X - Y|) 0` is `ρ⁻¹`-Lipschitz. -/
private lemma lipschitzWith_tent' {ρ : ℝ} (hρ : 0 < ρ) (Y : Space d) :
    LipschitzWith (Real.toNNReal ρ⁻¹) fun X : Space d => max (1 - ρ⁻¹ * dist X Y) 0 := by
  refine LipschitzWith.of_dist_le_mul fun X X' => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.2 hρ.le), Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - ρ⁻¹ * dist X Y - (1 - ρ⁻¹ * dist X' Y) = ρ⁻¹ * (dist X' Y - dist X Y) by ring,
    abs_mul, abs_of_pos (inv_pos.2 hρ), abs_sub_comm]
  exact mul_le_mul_of_nonneg_left (abs_dist_sub_le X X' Y) (inv_nonneg.2 hρ.le)

/-- The integral of the tent function over its ball is at least `vol(B_{ρ/2}) / 2`. -/
private lemma half_mul_measureReal_le_setIntegral_tent' {ρ : ℝ} (hρ : 0 < ρ) (Y : Space d) :
    (1 / 2 : ℝ) * volume.real (ball (0 : Space d) (ρ / 2)) ≤
      ∫ X in ball Y ρ, max (1 - ρ⁻¹ * dist X Y) 0 := by
  have hc : Continuous fun X : Space d => max (1 - ρ⁻¹ * dist X Y) 0 :=
    (lipschitzWith_tent' hρ Y).continuous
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

/-- **Density of cluster sites at scale `R_k`.** Let `θ > 0`, let the density input hold for
`θ` and `ω`, and let `R k → ∞`. For every `K` and `δ > 0`, eventually in `k`, every point `Y`
with `|Y| ≤ K` is within `δ` of the rescaled position `x / R_k` of a site `x` of the infinite
cluster.

The density input applies at the origin and the scale `R_k` once `R_k` exceeds the threshold at
the origin. If no rescaled site were within `δ` of `Y`, testing it with a tent function of radius
`ρ = min δ 1` at `Y` would bound `θ` times a fixed positive integral by `O(R_k^{-1/8})`. -/
theorem HasDensityInput.eventually_exists_mem_ball {θ : ℝ} {ω : Config d} (hθ : 0 < θ)
    (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (K : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖(R k)⁻¹ • toEuclidean x - Y‖ < δ := by
  obtain ⟨C₁, -, hdens⟩ := hdens
  set K₁ : ℕ := ⌈K⌉₊ + 1 with hK₁_def
  obtain ⟨TD, -, -, hTDdens⟩ := hdens K₁
  set ρ := min δ 1
  have hρ : 0 < ρ := lt_min hδ one_pos
  have hρ₁ : ρ ≤ 1 := min_le_right _ _
  have hρδ : ρ ≤ δ := min_le_left _ _
  set I₀ := (1 / 2 : ℝ) * volume.real (ball (0 : Space d) (ρ / 2))
  have hI₀ : 0 < I₀ := mul_pos (by norm_num) (ENNReal.toReal_pos
    (measure_ball_pos volume 0 (by positivity)).ne' measure_ball_lt_top.ne)
  set A := densityConstant d K₁ * ((Real.toNNReal ρ⁻¹ : ℝ) + 1)
  have hlim : Tendsto (fun k : ℕ => A * R k ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hR).const_mul A
  have hK₁ : K + 1 ≤ (K₁ : ℝ) := by
    rw [hK₁_def, Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil K]
  filter_upwards [hR.eventually_ge_atTop (TD 0),
    (tendsto_order.1 hlim).2 (θ * I₀) (mul_pos hθ hI₀)] with k hTk hk Y hY
  have hdensk := hTDdens 0 (R k) hTk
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
  have h := hdensk φ (Real.toNNReal ρ⁻¹) 1 Y ρ (lipschitzWith_tent' hρ Y) hφB hφ0 hball
  have hempty : {x | x ∈ infiniteCluster ω ∧
      (R k)⁻¹ • (toEuclidean x - toEuclidean 0) ∈ ball Y ρ} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
    have h₁ := hne x hx.1
    have h₂ := mem_ball.1 hx.2
    rw [toEuclidean_zero, sub_zero, dist_eq_norm] at h₂
    linarith
  rw [hempty, finsum_mem_empty, mul_zero, zero_sub, abs_neg] at h
  have hint := half_mul_measureReal_le_setIntegral_tent' hρ Y
  have h₁ : θ * I₀ ≤ θ * ∫ X in ball Y ρ, φ X := mul_le_mul_of_nonneg_left hint hθ.le
  have h₂ := le_abs_self (θ * ∫ X in ball Y ρ, φ X)
  have h₃ : (A * R k ^ (-(1 / 8 : ℝ))) = densityConstant d K₁ *
      ((Real.toNNReal ρ⁻¹ : ℝ) + 1) * R k ^ (-(1 / 8 : ℝ)) := rfl
  linarith

/-! ### Lattice sites near every point -/

/-- Every point of `ℝ^d` is within distance `d` of a lattice site: rounding each coordinate
gives a site within distance `√d / 2`. -/
theorem exists_dist_toEuclidean_le (X : Space d) : ∃ z : Site d, dist (toEuclidean z) X ≤ d := by
  refine ⟨fun i => round (X i), ?_⟩
  rw [EuclideanSpace.dist_eq]
  have h : ∀ i, dist (toEuclidean (fun i => round (X i)) i) (X i) ^ 2 ≤ 1 := fun i => by
    rw [toEuclidean_apply, Real.dist_eq, abs_sub_comm, sq_le_one_iff_abs_le_one, abs_abs]
    linarith [abs_sub_round (X i)]
  rw [Real.sqrt_le_left (Nat.cast_nonneg d)]
  calc ∑ i, dist (toEuclidean (fun i => round (X i)) i) (X i) ^ 2 ≤ ∑ _i : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => h i
    _ = d := by simp
    _ ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d

end SandpileBall
