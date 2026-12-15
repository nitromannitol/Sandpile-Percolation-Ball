import SandpilePercolationBall.Zd.Limit
import SandpilePercolationBall.Zd.Comparison
import SandpilePercolationBall.Shape.LimitLemmas
import SandpilePercolationBall.Shape.Representation
import SandpilePercolationBall.Sandpile.OneStep
import SandpilePercolationBall.Sandpile.Growth

/-!
# The sandpile on `ℤ^d`: Hausdorff convergence (Lemma 9.4)

Let `u n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and let `U` be a subsequential
limit of the rescaled odometer functions along a strictly increasing sequence `N`, continuous off
the origin. Set `K = closure {X | 0 < U X}`.

* `IsOdometer.zero_lt_apply_zero`: for `n ≥ 2d`, the origin topples.
* Step 1 (`IsOdometerLimitZd.eventually_forall_mem_closure_pos_exists_pos_of_isCompact`): for
  every `ε > 0`, eventually every point of `K` lies within `ε` of a rescaled toppled vertex.
* Step 2 (`IsOdometer.exists_boundary_gt_of_pos`,
  `IsOdometerLimitZd.eventually_forall_pos_exists_mem_closure_pos_of_confined`): for every
  `ε > 0`, eventually every rescaled toppled vertex lies within `ε` of `K`, via comparison
  (Lemma 9.1) with `φ(y) = u(x) - 1 + ∑_i (y_i - x_i)(y_i - x_i - 1) / 2`.
* Together (`IsOdometerLimitZd.tendsto_hausdorffEDist_pos_of_isCompact`): the rescaled toppled
  sets `h {u_{N k} > 0}` converge to `K` in Hausdorff distance.
* Step 3 (`IsOdometer.hausdorffEDist_pos_heights_pos_le`,
  `tendsto_hausdorffEDist_heights_of_pos`): the Hausdorff distance between `h {u_n > 0}` and
  `h {η_n > 0}` is at most `h = n^{-1/d}` for `n ≥ 2d`, so `h {η_{N k} > 0}` converges to the
  same limit `K`.
* Wrappers discharging the Lemma 9.3 inputs
  (`IsOdometerLimitZd.eventually_forall_mem_closure_pos_exists_pos`,
  `IsOdometerLimitZd.eventually_forall_pos_exists_mem_closure_pos`,
  `IsOdometerLimitZd.tendsto_hausdorffEDist_pos`,
  `IsOdometerLimitZd.tendsto_hausdorffEDist_heights_pos`).
-/

open Filter Topology Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Auxiliary facts -/

private lemma dist_scaledPosition_eq (o : Site d) (n : ℕ) (x y : Site d) :
    dist (scaledPosition d o n x) (scaledPosition d o n y) =
      dist (toEuclidean x) (toEuclidean y) / scale d n := by
  rw [scaledPosition, scaledPosition, dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (scale_nonneg d n), inv_mul_eq_div]

private lemma scaledPosition_self (o : Site d) (n : ℕ) : scaledPosition d o n o = 0 := by
  simp [scaledPosition]

/-- For `n ≥ 2d`, the origin topples. -/
theorem IsOdometer.zero_lt_apply_zero (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) : 0 < u 0 := by
  by_contra h0
  have hu0 : u 0 = 0 := Nat.eq_zero_of_not_pos h0
  have hlap : laplacian (allOpen d) (fun y => (u y : ℤ)) 0 ≤ 0 :=
    laplacian_apply_nonpos (fun _ => Nat.cast_nonneg _) (by simp [hu0])
  have hle := hu.heights_le_allOpen hd 0
  simp only [heights, Pi.sub_apply, pointMass, ite_true] at hle
  omega

/-- If `U > 0` on a punctured ball around `0`, then `0` lies in the closure of
`{X ≠ 0 | 0 < U X}`. -/
lemma zero_mem_closure_ne_zero_pos_of_ball (hd : 1 ≤ d) {U : Space d → ℝ}
    (hball : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Space d) r ⊆ insert 0 {X | X ≠ 0 ∧ 0 < U X}) :
    (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X} := by
  obtain ⟨r, hr, hsub⟩ := hball
  rw [Metric.mem_closure_iff]
  intro ε hε
  let i₀ : Fin d := ⟨0, by omega⟩
  let t : ℝ := min r ε / 2
  have ht : 0 < t := half_pos (lt_min hr hε)
  have he : ‖toEuclidean (unitVec i₀)‖ = 1 := by
    have hsq : ‖toEuclidean (unitVec i₀)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [unitVec, Pi.single_apply]
    nlinarith [norm_nonneg (toEuclidean (unitVec i₀))]
  refine ⟨t • toEuclidean (unitVec i₀), ?_, ?_⟩
  · have hnorm : ‖t • toEuclidean (unitVec i₀)‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht.le, he, mul_one]
    have hne : t • toEuclidean (unitVec i₀) ≠ 0 := by
      rw [← norm_pos_iff, hnorm]
      exact ht
    have hmem : t • toEuclidean (unitVec i₀) ∈ Metric.ball (0 : Space d) r := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact lt_of_lt_of_le (half_lt_self (lt_min hr hε)) (min_le_left r ε)
    exact (hsub hmem).resolve_left hne
  · rw [dist_zero_left, norm_smul, Real.norm_of_nonneg ht.le, he, mul_one]
    exact lt_of_lt_of_le (half_lt_self (lt_min hr hε)) (min_le_right r ε)

/-- If `U > 0` on a punctured ball around `0`, then `closure {0 < U}` equals
`closure {X ≠ 0 | 0 < U X}` (so `U 0` plays no role). -/
lemma closure_pos_eq_of_ball (hd : 1 ≤ d) {U : Space d → ℝ}
    (hball : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Space d) r ⊆ insert 0 {X | X ≠ 0 ∧ 0 < U X}) :
    closure {X : Space d | 0 < U X} = closure {X : Space d | X ≠ 0 ∧ 0 < U X} := by
  refine Subset.antisymm ?_ (closure_mono fun _ h => h.2)
  refine closure_minimal (fun X hX => ?_) isClosed_closure
  by_cases hX0 : X = 0
  · subst hX0
    exact zero_mem_closure_ne_zero_pos_of_ball hd hball
  · exact subset_closure ⟨hX0, hX⟩

private lemma tendsto_scaledPosition_floor (hd : d ≠ 0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (Y : Space d) :
    Tendsto (fun k => scaledPosition d 0 (N k) (fun i => ⌊scale d (N k) * Y i⌋)) atTop (𝓝 Y) := by
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop := (tendsto_scale_atTop hd).comp hN
  have h0 : Tendsto (fun k => (d : ℝ) * (scale d (N k))⁻¹) atTop (𝓝 0) := by
    simpa using hR.inv_tendsto_atTop.const_mul (d : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hR.eventually_gt_atTop 0] with k hk
  have hsq : ‖scaledPosition d 0 (N k) (fun i => ⌊scale d (N k) * Y i⌋) - Y‖ ^ 2 ≤
      ((d : ℝ) * (scale d (N k))⁻¹) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ i : Fin d,
        ‖(scaledPosition d 0 (N k) (fun i => ⌊scale d (N k) * Y i⌋) - Y) i‖ ≤
          (scale d (N k))⁻¹ := by
      intro i
      rw [Real.norm_eq_abs]
      have e : (scaledPosition d 0 (N k) (fun j => ⌊scale d (N k) * Y j⌋) - Y) i =
          (scale d (N k))⁻¹ * ((⌊scale d (N k) * Y i⌋ : ℝ) - scale d (N k) * Y i) := by
        simp only [scaledPosition, PiLp.sub_apply, PiLp.smul_apply, toEuclidean_apply,
          toEuclidean_zero, sub_zero, smul_eq_mul]
        field_simp
      rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 hk.le)]
      have hfl : |(⌊scale d (N k) * Y i⌋ : ℝ) - scale d (N k) * Y i| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [Int.floor_le (scale d (N k) * Y i),
          Int.lt_floor_add_one (scale d (N k) * Y i)]
      calc (scale d (N k))⁻¹ * |(⌊scale d (N k) * Y i⌋ : ℝ) - scale d (N k) * Y i|
          ≤ (scale d (N k))⁻¹ * 1 := mul_le_mul_of_nonneg_left hfl (inv_nonneg.2 hk.le)
        _ = (scale d (N k))⁻¹ := mul_one _
    have hdd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_self_pow (by norm_num) d
    calc ∑ i : Fin d, ‖(scaledPosition d 0 (N k) (fun i => ⌊scale d (N k) * Y i⌋) - Y) i‖ ^ 2
        ≤ ∑ _i : Fin d, ((scale d (N k))⁻¹) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * ((scale d (N k))⁻¹) ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * ((scale d (N k))⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right hdd (sq_nonneg _)
      _ = ((d : ℝ) * (scale d (N k))⁻¹) ^ 2 := by rw [mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-! ### Step 1: every point of `K` is close to a rescaled toppled site -/

section Step1

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- **Lemma 9.4, Step 1.** For every `ε > 0`, eventually every point of `closure {0 < U}` lies
within `ε` of `scaledPosition d 0 (N k) x` for some toppled site `x`. -/
theorem IsOdometerLimitZd.eventually_forall_mem_closure_pos_exists_pos_of_isCompact (hd : 2 ≤ d)
    (hN : StrictMono N) (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    (hball : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Space d) r ⊆ insert 0 {X | X ≠ 0 ∧ 0 < U X})
    (hKc : IsCompact (closure {X : Space d | 0 < U X})) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ X ∈ closure {X : Space d | 0 < U X},
      ∃ x : Site d, 0 < u (N k) x ∧ dist (scaledPosition d 0 (N k) x) X ≤ ε := by
  set K : Set (Space d) := closure {X : Space d | 0 < U X}
  set S : Set (Space d) := {X : Space d | X ≠ 0 ∧ 0 < U X}
  have hKS : K = closure S := closure_pos_eq_of_ball (by omega) hball
  have hε2 : 0 < ε / 2 := half_pos hε
  -- The open balls of radius `ε / 2` centered at points of `S` cover `K`.
  have hcov : K ⊆ ⋃ Y : S, Metric.ball (Y : Space d) (ε / 2) := by
    intro X hX
    rw [hKS, Metric.mem_closure_iff] at hX
    obtain ⟨Y, hYS, hXY⟩ := hX (ε / 2) hε2
    exact mem_iUnion.2 ⟨⟨Y, hYS⟩, by simpa [Metric.mem_ball] using hXY⟩
  obtain ⟨F, hKF⟩ := hKc.elim_finite_subcover (fun Y : S => Metric.ball (Y : Space d) (ε / 2))
    (fun _ => Metric.isOpen_ball) hcov
  -- Each `Y ∈ S` is eventually approximated within `ε / 2` by a rescaled toppled site.
  have hpt : ∀ Y : S, ∀ᶠ k in atTop,
      ∃ x : Site d, 0 < u (N k) x ∧ dist (scaledPosition d 0 (N k) x) Y < ε / 2 := by
    intro Y
    have hY0 : (Y : Space d) ≠ 0 := Y.2.1
    have hYn : 0 < ‖(Y : Space d)‖ := norm_pos_iff.2 hY0
    have hUY : 0 < U Y := Y.2.2
    let B : Set (Space d) := Metric.closedBall (Y : Space d) (‖(Y : Space d)‖ / 2)
    have hBc : IsCompact B := isCompact_closedBall _ _
    have hB0 : (0 : Space d) ∉ B := by
      intro h
      rw [Metric.mem_closedBall, dist_zero_left] at h
      linarith
    have hx := tendsto_scaledPosition_floor (d := d) (by omega) hN.tendsto_atTop (Y : Space d)
    have hUc : Tendsto (fun k => U (scaledPosition d 0 (N k)
        (fun i => ⌊scale d (N k) * (Y : Space d) i⌋))) atTop (𝓝 (U Y)) :=
      (hc.continuousAt (isOpen_compl_singleton.mem_nhds hY0)).tendsto.comp hx
    filter_upwards [hU B hBc hB0 (U Y / 2) (half_pos hUY),
      hx.eventually (Metric.closedBall_mem_nhds (Y : Space d) (half_pos hYn)),
      hUc.eventually (lt_mem_nhds (half_lt_self hUY)),
      hx.eventually (Metric.ball_mem_nhds (Y : Space d) hε2)] with k hunif hmem hUpos hballk
    refine ⟨fun i => ⌊scale d (N k) * (Y : Space d) i⌋, ?_,
      by simpa [Metric.mem_ball] using hballk⟩
    have hdiff := hunif _ hmem
    rw [abs_lt] at hdiff
    by_contra h0
    have hzero : u (N k) (fun i => ⌊scale d (N k) * (Y : Space d) i⌋) = 0 :=
      Nat.eq_zero_of_not_pos h0
    simp only [hzero, Nat.cast_zero, zero_div, zero_sub] at hdiff
    linarith
  -- Combine over the finite cover `F`.
  have hall : ∀ᶠ k in atTop, ∀ Y ∈ F,
      ∃ x : Site d, 0 < u (N k) x ∧ dist (scaledPosition d 0 (N k) x) Y < ε / 2 :=
    F.eventually_all.2 fun Y _ => hpt Y
  filter_upwards [hall] with k hk X hX
  obtain ⟨Y, hYF, hXY⟩ := mem_iUnion₂.1 (hKF hX)
  obtain ⟨x, hux, hxY⟩ := hk Y hYF
  refine ⟨x, hux, ?_⟩
  rw [Metric.mem_ball] at hXY
  linarith [dist_triangle (scaledPosition d 0 (N k) x) (Y : Space d) X, dist_comm X (Y : Space d)]

end Step1

/-! ### Step 2: comparison on a lattice ball and outer inclusion -/

section Step2

/-- The nonnegative integer `k (k - 1) / 2`. -/
private def quadInt (k : ℤ) : ℕ := (k * (k - 1) / 2).toNat

private lemma quadInt_zero : quadInt 0 = 0 := rfl

private lemma mul_pred_nonneg (k : ℤ) : 0 ≤ k * (k - 1) := by
  rcases le_or_gt k 0 with hk | hk <;> nlinarith

private lemma two_dvd_mul_pred (k : ℤ) : (2 : ℤ) ∣ k * (k - 1) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (m + m - 1), by ring⟩
  · exact ⟨(2 * m + 1) * m, by ring⟩

private lemma two_mul_quadInt (k : ℤ) : 2 * (quadInt k : ℤ) = k * (k - 1) := by
  have hnn : 0 ≤ k * (k - 1) / 2 := Int.ediv_nonneg (mul_pred_nonneg k) (by norm_num)
  rw [quadInt, Int.toNat_of_nonneg hnn]
  exact Int.mul_ediv_cancel' (two_dvd_mul_pred k)

private lemma second_diff_quadInt (k : ℤ) :
    2 * (quadInt k : ℤ) - (quadInt (k + 1) : ℤ) - (quadInt (k - 1) : ℤ) = -1 := by
  have h0 := two_mul_quadInt k
  have h1 := two_mul_quadInt (k + 1)
  have h2 := two_mul_quadInt (k - 1)
  linarith [show 2 * (k * (k - 1)) - (k + 1) * (k + 1 - 1) - (k - 1) * (k - 1 - 1) = -2 by ring]

/-- The quadratic test function `φ(y) = c + ∑_i (y_i - x_i)(y_i - x_i - 1) / 2` has
`laplacian (allOpen d) φ = -d` everywhere (that is, `Δ φ = d`). -/
private lemma laplacian_quadTest (c : ℕ) (x z : Site d) :
    laplacian (allOpen d) (fun y => ((c + ∑ i : Fin d, quadInt (y i - x i) : ℕ) : ℤ)) z =
      -(d : ℤ) := by
  rw [laplacian_allOpen_eq_sum]
  have hterm : ∀ i : Fin d,
      2 • ((c + ∑ j : Fin d, quadInt (z j - x j) : ℕ) : ℤ) -
        ((c + ∑ j : Fin d, quadInt ((z + unitVec i) j - x j) : ℕ) : ℤ) -
        ((c + ∑ j : Fin d, quadInt ((z - unitVec i) j - x j) : ℕ) : ℤ) = -1 := by
    intro i
    push_cast
    rw [two_nsmul]
    have hsum :
        (∑ j : Fin d, (quadInt (z j - x j) : ℤ)) + (∑ j : Fin d, (quadInt (z j - x j) : ℤ)) -
          (∑ j : Fin d, (quadInt ((z + unitVec i) j - x j) : ℤ)) -
          (∑ j : Fin d, (quadInt ((z - unitVec i) j - x j) : ℤ)) =
        ∑ j : Fin d, (2 * (quadInt (z j - x j) : ℤ) -
          (quadInt ((z + unitVec i) j - x j) : ℤ) -
          (quadInt ((z - unitVec i) j - x j) : ℤ)) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hsingle :
        ∑ j : Fin d, (2 * (quadInt (z j - x j) : ℤ) -
          (quadInt ((z + unitVec i) j - x j) : ℤ) -
          (quadInt ((z - unitVec i) j - x j) : ℤ)) = -1 := by
      rw [Finset.sum_eq_single i]
      · have hp : (z + unitVec i) i - x i = (z i - x i) + 1 := by
          simp [unitVec]; ring
        have hm : (z - unitVec i) i - x i = (z i - x i) - 1 := by
          simp [unitVec]; ring
        rw [hp, hm]
        exact second_diff_quadInt (z i - x i)
      · intro j _ hji
        have hp : (z + unitVec i) j = z j := by simp [unitVec, Pi.single_eq_of_ne hji]
        have hm : (z - unitVec i) j = z j := by simp [unitVec, Pi.single_eq_of_ne hji]
        rw [hp, hm]
        ring
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    linarith
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  simp

/-- Quadratic lower bound on the test function `φ(y) = c + ∑_i (y_i - x_i)(y_i - x_i - 1) / 2`. -/
private lemma quadTest_lower_bound (c : ℕ) (x y : Site d) :
    dist (toEuclidean y) (toEuclidean x) ^ 2 - d * dist (toEuclidean y) (toEuclidean x) ≤
      2 * ((c + ∑ i : Fin d, quadInt (y i - x i) : ℕ) : ℝ) := by
  have h1 : (2 : ℝ) * (∑ i : Fin d, (quadInt (y i - x i) : ℝ)) =
      ∑ i : Fin d, ((y i : ℝ) - (x i : ℝ)) ^ 2 - ∑ i : Fin d, ((y i : ℝ) - (x i : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hq : (2 : ℝ) * (quadInt (y i - x i) : ℝ) =
        ((y i - x i : ℤ) : ℝ) * (((y i - x i : ℤ) : ℝ) - 1) := by
      exact_mod_cast two_mul_quadInt (y i - x i)
    rw [hq]
    push_cast
    ring
  have hdist : dist (toEuclidean y) (toEuclidean x) ^ 2 =
      ∑ i : Fin d, ((y i : ℝ) - (x i : ℝ)) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  have hlin : ∑ i : Fin d, ((y i : ℝ) - (x i : ℝ)) ≤
      (d : ℝ) * dist (toEuclidean y) (toEuclidean x) := by
    calc ∑ i : Fin d, ((y i : ℝ) - (x i : ℝ))
        ≤ ∑ _i : Fin d, dist (toEuclidean y) (toEuclidean x) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : ‖(toEuclidean y - toEuclidean x) i‖ ≤ ‖toEuclidean y - toEuclidean x‖ :=
            PiLp.norm_apply_le _ i
          rw [PiLp.sub_apply, toEuclidean_apply, toEuclidean_apply, Real.norm_eq_abs,
            ← dist_eq_norm] at hi
          exact (le_abs_self _).trans hi
      _ = (d : ℝ) * dist (toEuclidean y) (toEuclidean x) := by simp
  push_cast
  have hc : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  linarith

/-- **Quadratic growth on a lattice ball (via Lemma 9.1).** If `u x > 0` and the lattice ball of
radius `ρ > 0` around `x` avoids `0`, then some boundary site `y` at distance in `[ρ, ρ + 1)` from
`x` satisfies `u y > (ρ² - d (ρ + 1)) / 2`. -/
theorem IsOdometer.exists_boundary_gt_of_pos (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) {x : Site d} (hux : 0 < u x) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : ρ ≤ dist (toEuclidean (0 : Site d)) (toEuclidean x)) :
    ∃ y : Site d, ρ ≤ dist (toEuclidean y) (toEuclidean x) ∧
      dist (toEuclidean y) (toEuclidean x) < ρ + 1 ∧
      (ρ ^ 2 - d * (ρ + 1)) / 2 < (u y : ℝ) := by
  let D : Set (Site d) := {z | dist (toEuclidean z) (toEuclidean x) < ρ}
  let φ : Site d → ℕ := fun y => (u x - 1) + ∑ i : Fin d, quadInt (y i - x i)
  have h0D : (0 : Site d) ∉ D := not_lt.2 h0
  have hxD : x ∈ D := by simpa [D] using hρ
  have hφx : φ x < u x := by
    have : φ x = u x - 1 := by simp [φ, quadInt_zero]
    omega
  have hlap : ∀ z : Site d, -laplacian (allOpen d) (fun y => (φ y : ℤ)) z ≤ 2 * d - 1 := by
    intro z
    rw [laplacian_quadTest]
    omega
  -- By Lemma 9.1, `u ≤ φ` on `∂D` would imply `u x ≤ φ x`, impossible.
  have hbd : ∃ z ∈ D, ∃ y, OpenAdj (allOpen d) z y ∧ y ∉ D ∧ φ y < u y := by
    by_contra h
    push Not at h
    have hle := hu.le_on_of_laplacian_le h0D (φ := φ) fun z hz _ =>
      ⟨hlap z, fun y hzy hyD => h z hz y hzy hyD⟩
    exact absurd (hle x hxD) (not_le.2 hφx)
  obtain ⟨z, hzD, y, hzy, hyD, hφy⟩ := hbd
  have hlo : ρ ≤ dist (toEuclidean y) (toEuclidean x) := not_lt.1 hyD
  have hhi : dist (toEuclidean y) (toEuclidean x) < ρ + 1 := by
    have h1 : dist (toEuclidean y) (toEuclidean z) = 1 := hzy.symm.dist_toEuclidean
    have hzD' : dist (toEuclidean z) (toEuclidean x) < ρ := hzD
    linarith [dist_triangle (toEuclidean y) (toEuclidean z) (toEuclidean x)]
  have hφy' : (φ y : ℝ) < (u y : ℝ) := by exact_mod_cast hφy
  have hlb := quadTest_lower_bound (u x - 1) x y
  have hsq : ρ ^ 2 ≤ dist (toEuclidean y) (toEuclidean x) ^ 2 :=
    pow_le_pow_left₀ hρ.le hlo 2
  have hmul : (d : ℝ) * dist (toEuclidean y) (toEuclidean x) ≤ (d : ℝ) * (ρ + 1) :=
    mul_le_mul_of_nonneg_left hhi.le (Nat.cast_nonneg d)
  refine ⟨y, hlo, hhi, ?_⟩
  change dist (toEuclidean y) (toEuclidean x) ^ 2 - d * dist (toEuclidean y) (toEuclidean x) ≤
    2 * (φ y : ℝ) at hlb
  linarith

/-- **Lemma 9.4, Step 2.** For every `ε > 0`, eventually every rescaled toppled site lies within
`ε` of `closure {0 < U}`. -/
theorem IsOdometerLimitZd.eventually_forall_pos_exists_mem_closure_pos_of_confined (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hconf : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ x, 0 < u n x → ‖scaledPosition d 0 n x‖ ≤ M)
    (h0K : (0 : Space d) ∈ closure {X : Space d | 0 < U X})
    (hnn : ∀ X : Space d, X ≠ 0 → 0 ≤ U X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Site d, 0 < u (N k) x →
      ∃ X ∈ closure {X : Space d | 0 < U X}, dist (scaledPosition d 0 (N k) x) X ≤ ε := by
  set K : Set (Space d) := closure {X : Space d | 0 < U X}
  by_contra h
  -- Extract a subsequence of counterexamples bounded in a closed ball.
  obtain ⟨M, -, hM⟩ := hconf
  have hfreq : ∃ᶠ k in atTop,
      (∃ x : Site d, 0 < u (N k) x ∧ ∀ X ∈ K, ε < dist (scaledPosition d 0 (N k) x) X) ∧
      (∀ x : Site d, 0 < u (N k) x → ‖scaledPosition d 0 (N k) x‖ ≤ M) := by
    have hnot : ∃ᶠ k in atTop,
        ∃ x : Site d, 0 < u (N k) x ∧ ∀ X ∈ K, ε < dist (scaledPosition d 0 (N k) x) X := by
      rw [not_eventually] at h
      refine h.mono fun k hk => ?_
      push Not at hk
      exact hk
    exact hnot.and_eventually (hN.tendsto_atTop.eventually hM)
  obtain ⟨ψ, hψ, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
  choose x hx_pos hx_far using fun j => (hψ_prop j).1
  have hx_mem : ∀ j, scaledPosition d 0 (N (ψ j)) (x j) ∈ Metric.closedBall (0 : Space d) M :=
    fun j => by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hψ_prop j).2 (x j) (hx_pos j)
  -- Pass to a convergent further subsequence with limit `X₀`.
  obtain ⟨X₀, -, ψ', hψ', hconv⟩ := (isCompact_closedBall (0 : Space d) M).tendsto_subseq hx_mem
  set N' : ℕ → ℕ := fun j => N (ψ (ψ' j))
  set x' : ℕ → Site d := fun j => x (ψ' j)
  have hN' : StrictMono N' := (hN.comp hψ).comp hψ'
  have hU' : IsOdometerLimitZd d u N' U :=
    fun C hC h0 δ hδ => (hψ.comp hψ').tendsto_atTop.eventually (hU C hC h0 δ hδ)
  -- Every point of `K` lies at distance at least `ε` from `X₀`.
  have hX₀_far : ∀ X ∈ K, ε ≤ dist X₀ X := fun X hX =>
    ge_of_tendsto (hconv.dist tendsto_const_nhds)
      (Eventually.of_forall fun j => (hx_far (ψ' j) X hX).le)
  -- Choose `r = ε / 3`; then `B = B̄(X₀, 2r)` avoids `K` (hence avoids `0`) and `U = 0` on `B`.
  set r : ℝ := ε / 3
  have hr : 0 < r := by positivity
  have hr3 : 3 * r = ε := by dsimp [r]; ring
  set B : Set (Space d) := Metric.closedBall X₀ (2 * r)
  have hBc : IsCompact B := isCompact_closedBall X₀ (2 * r)
  have hBK : ∀ Y ∈ B, Y ∉ K := by
    intro Y hYB hYK
    rw [Metric.mem_closedBall, dist_comm] at hYB
    linarith [hX₀_far Y hYK, hr3]
  have hB0 : (0 : Space d) ∉ B := fun h0B => hBK 0 h0B h0K
  have hBU : ∀ Y ∈ B, U Y = 0 := by
    intro Y hYB
    have hY0 : Y ≠ 0 := fun h0 => hB0 (h0 ▸ hYB)
    have hnp : ¬ 0 < U Y := fun hpos => hBK Y hYB (subset_closure hpos)
    linarith [hnn Y hY0]
  -- Compare `u` with the quadratic test function on the lattice ball around `x' j` of radius `r R`.
  have hR : Tendsto (fun j => scale d (N' j)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN'.tendsto_atTop
  have hRinv : Tendsto (fun j => (scale d (N' j))⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have herr : Tendsto (fun j => (d : ℝ) * (r / scale d (N' j) + 1 / scale d (N' j) ^ 2) / 2)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => r / scale d (N' j)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hRinv.const_mul r
    have h2 : Tendsto (fun j => 1 / scale d (N' j) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv, inv_pow] using hRinv.pow 2
    simpa using (((h1.add h2).const_mul (d : ℝ)).div_const 2)
  have hev : ∀ᶠ j in atTop,
      0 < scale d (N' j) ∧
      dist (scaledPosition d 0 (N' j) (x' j)) X₀ < r / 2 ∧
      1 / scale d (N' j) < r / 2 ∧
      (d : ℝ) * (r / scale d (N' j) + 1 / scale d (N' j) ^ 2) / 2 < r ^ 2 / 4 ∧
      ∀ y : Site d, scaledPosition d 0 (N' j) y ∈ B →
        |(u (N' j) y : ℝ) / scale d (N' j) ^ 2 - U (scaledPosition d 0 (N' j) y)| < r ^ 2 / 4 := by
    filter_upwards [hR.eventually_gt_atTop 0,
      hconv.eventually (Metric.ball_mem_nhds X₀ (half_pos hr)),
      (by simpa [one_div] using hRinv :
        Tendsto (fun j => 1 / scale d (N' j)) atTop (𝓝 0)).eventually (gt_mem_nhds (half_pos hr)),
      herr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < r ^ 2 / 4)),
      hU' B hBc hB0 (r ^ 2 / 4) (by positivity)] with j hRpos hdx hinv hsm hunif
    exact ⟨hRpos, by simpa [Metric.mem_ball] using hdx, hinv, hsm, hunif⟩
  obtain ⟨j, hRpos, hdx, hinv, hsm, hunif⟩ := hev.exists
  set R : ℝ := scale d (N' j)
  have h0dist : r * R ≤ dist (toEuclidean (0 : Site d)) (toEuclidean (x' j)) := by
    have h0X : 3 * r ≤ dist X₀ 0 := by linarith [hX₀_far 0 h0K, hr3]
    have htri : r ≤ dist (scaledPosition d 0 (N' j) 0) (scaledPosition d 0 (N' j) (x' j)) := by
      rw [scaledPosition_self, dist_comm 0]
      linarith [dist_triangle X₀ (scaledPosition d 0 (N' j) (x' j)) 0,
        dist_comm X₀ (scaledPosition d 0 (N' j) (x' j))]
    rw [dist_scaledPosition_eq, le_div_iff₀ hRpos] at htri
    exact htri
  obtain ⟨y, -, hhi, hgt⟩ :=
    (hu (N' j)).exists_boundary_gt_of_pos (by omega) (hx_pos (ψ' j)) (mul_pos hr hRpos) h0dist
  -- The boundary site `y` scales into `B`, where `U = 0`, contradicting the uniform convergence.
  have hyB : scaledPosition d 0 (N' j) y ∈ B := by
    rw [Metric.mem_closedBall]
    have hdyx : dist (scaledPosition d 0 (N' j) y) (scaledPosition d 0 (N' j) (x' j)) <
        r + 1 / R := by
      rw [dist_scaledPosition_eq, div_lt_iff₀ hRpos]
      have : (r + 1 / R) * R = r * R + 1 := by field_simp
      linarith
    linarith [dist_triangle (scaledPosition d 0 (N' j) y) (scaledPosition d 0 (N' j) (x' j)) X₀]
  have hupper : (u (N' j) y : ℝ) / R ^ 2 < r ^ 2 / 4 := by
    have h1 := hunif y hyB
    rw [hBU _ hyB, sub_zero, abs_lt] at h1
    exact h1.2
  have hlower : r ^ 2 / 4 < (u (N' j) y : ℝ) / R ^ 2 := by
    have hdiv : ((r * R) ^ 2 - (d : ℝ) * (r * R + 1)) / 2 / R ^ 2 < (u (N' j) y : ℝ) / R ^ 2 :=
      div_lt_div_of_pos_right hgt (pow_pos hRpos 2)
    have halg : ((r * R) ^ 2 - (d : ℝ) * (r * R + 1)) / 2 / R ^ 2 =
        r ^ 2 / 2 - (d : ℝ) * (r / R + 1 / R ^ 2) / 2 := by
      field_simp
    linarith
  linarith

end Step2

/-! ### Hausdorff convergence of the rescaled toppled sets -/

/-- **Lemma 9.4 (toppled sites).** Combining Steps 1 and 2 gives Hausdorff convergence of the
rescaled toppled sets `{u_{N k} > 0}` to `closure {0 < U}`. -/
theorem IsOdometerLimitZd.tendsto_hausdorffEDist_pos_of_isCompact (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ}
    (hN : StrictMono N) {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U)
    (hc : ContinuousOn U {0}ᶜ)
    (hball : ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Space d) r ⊆ insert 0 {X | X ≠ 0 ∧ 0 < U X})
    (hKc : IsCompact (closure {X : Space d | 0 < U X}))
    (hconf : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, ∀ x, 0 < u n x → ‖scaledPosition d 0 n x‖ ≤ M)
    (hnn : ∀ X : Space d, X ≠ 0 → 0 ≤ U X) :
    Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (closure {X : Space d | 0 < U X}))
      atTop (𝓝 0) := by
  have h0K : (0 : Space d) ∈ closure {X : Space d | 0 < U X} := by
    rw [closure_pos_eq_of_ball (by omega) hball]
    exact zero_mem_closure_ne_zero_pos_of_ball (by omega) hball
  refine tendsto_hausdorffEDist_zero_of_forall (fun ε hε => ?_) (fun ε hε => ?_)
  · filter_upwards [hU.eventually_forall_pos_exists_mem_closure_pos_of_confined hd hu hN hconf h0K
      hnn hε] with k hk
    rintro _ ⟨x, hux, rfl⟩
    exact hk x hux
  · filter_upwards [hU.eventually_forall_mem_closure_pos_exists_pos_of_isCompact hd hN hc hball
      hKc hε] with k hk X hX
    obtain ⟨x, hux, hxX⟩ := hk X hX
    exact ⟨scaledPosition d 0 (N k) x, ⟨x, hux, rfl⟩, hxX⟩

/-! ### Step 3: Hausdorff convergence of the rescaled sites with positive final height -/

section Step3

/-- **Lemma 9.4, Step 3 (discrete bound).** For `n ≥ 2d`, the Hausdorff distance between the
rescaled toppled sites `h {u > 0}` and the rescaled sites with positive final height `h {η > 0}`
is at most `h = (scale d n)⁻¹`. -/
theorem IsOdometer.hausdorffEDist_pos_heights_pos_le (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) :
    Metric.hausdorffEDist
      (scaledPosition d 0 n '' {x | 0 < u x})
      (scaledPosition d 0 n '' {x | 0 < heights (allOpen d) 0 n u x}) ≤
      ENNReal.ofReal (scale d n)⁻¹ := by
  refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
  · rintro _ ⟨x, hux, rfl⟩
    rcases hu.exists_heights_pos_of_pos hux with hsx | ⟨y, hxy, hsy⟩
    · refine ⟨scaledPosition d 0 n x, ⟨x, hsx, rfl⟩, ?_⟩
      simp
    · refine ⟨scaledPosition d 0 n y, ⟨y, hsy, rfl⟩, ?_⟩
      rw [edist_dist, dist_scaledPosition_eq, hxy.dist_toEuclidean, one_div]
  · rintro _ ⟨x, hsx, rfl⟩
    rcases exists_pos_of_heights_pos hsx with hux | rfl | ⟨y, hxy, huy⟩
    · refine ⟨scaledPosition d 0 n x, ⟨x, hux, rfl⟩, ?_⟩
      simp
    · refine ⟨scaledPosition d 0 n 0, ⟨0, hu.zero_lt_apply_zero hd hn, rfl⟩, ?_⟩
      simp
    · refine ⟨scaledPosition d 0 n y, ⟨y, huy, rfl⟩, ?_⟩
      rw [edist_dist, dist_scaledPosition_eq, hxy.dist_toEuclidean, one_div]

/-- **Lemma 9.4, Step 3 (passing to the limit).** If the rescaled toppled sites converge to `K` in
Hausdorff distance along a strictly increasing sequence `N`, then so do the rescaled sites with
positive final height. -/
theorem tendsto_hausdorffEDist_heights_of_pos (hd : 1 ≤ d) {u : ℕ → Site d → ℕ}
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ} (hN : StrictMono N)
    {K : Set (Space d)}
    (h : Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) K) atTop (𝓝 0)) :
    Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x}) K)
      atTop (𝓝 0) := by
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => (scale d (N k))⁻¹) atTop (𝓝 0) := hR.inv_tendsto_atTop
  have hinv : Tendsto (fun k => ENNReal.ofReal (scale d (N k))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hRinv
  have hsum : Tendsto (fun k => ENNReal.ofReal (scale d (N k))⁻¹ +
      Metric.hausdorffEDist (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) K) atTop (𝓝 0) := by
    simpa using hinv.add h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop (2 * d)] with k hk
  calc Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x}) K
      ≤ Metric.hausdorffEDist
          (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x})
          (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) +
        Metric.hausdorffEDist (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) K :=
        Metric.hausdorffEDist_triangle
    _ = Metric.hausdorffEDist
          (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x})
          (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x}) +
        Metric.hausdorffEDist (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) K := by
        rw [Metric.hausdorffEDist_comm]
    _ ≤ ENNReal.ofReal (scale d (N k))⁻¹ +
        Metric.hausdorffEDist (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) K :=
        add_le_add ((hu (N k)).hausdorffEDist_pos_heights_pos_le hd hk) le_rfl

end Step3

/-! ### Lemma 9.4: wrappers discharging the Lemma 9.3 inputs -/

section Lemma94

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- **Lemma 9.4, Step 1.** For every `ε > 0`, eventually every point of `closure {0 < U}` lies
within `ε` of `scaledPosition d 0 (N k) x` for some toppled site `x`. -/
theorem IsOdometerLimitZd.eventually_forall_mem_closure_pos_exists_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ X ∈ closure {X : Space d | 0 < U X},
      ∃ x : Site d, 0 < u (N k) x ∧ dist (scaledPosition d 0 (N k) x) X ≤ ε :=
  hU.eventually_forall_mem_closure_pos_exists_pos_of_isCompact hd hN hc
    (hU.exists_ball_subset_insert_zero_pos hd hu hN hc)
    (hU.isCompact_closure_pos hd hu hN hc) hε

/-- **Lemma 9.4, Step 2.** For every `ε > 0`, eventually every rescaled toppled site lies within
`ε` of `closure {0 < U}`. -/
theorem IsOdometerLimitZd.eventually_forall_pos_exists_mem_closure_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Site d, 0 < u (N k) x →
      ∃ X ∈ closure {X : Space d | 0 < U X}, dist (scaledPosition d 0 (N k) x) X ≤ ε := by
  have hball := hU.exists_ball_subset_insert_zero_pos hd hu hN hc
  have h0K : (0 : Space d) ∈ closure {X : Space d | 0 < U X} := by
    rw [closure_pos_eq_of_ball (by omega) hball]
    exact zero_mem_closure_ne_zero_pos_of_ball (by omega) hball
  exact hU.eventually_forall_pos_exists_mem_closure_pos_of_confined hd hu hN
    (exists_norm_le_of_pos hd hu) h0K
    (fun _ hX => hU.nonneg (by omega) hN.tendsto_atTop hc hX) hε

/-- **Lemma 9.4 (toppled sites).** The rescaled toppled sets `h {u_{N k} > 0}` converge to
`closure {0 < U}` in Hausdorff distance. -/
theorem IsOdometerLimitZd.tendsto_hausdorffEDist_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (closure {X : Space d | 0 < U X}))
      atTop (𝓝 0) :=
  hU.tendsto_hausdorffEDist_pos_of_isCompact hd hu hN hc
    (hU.exists_ball_subset_insert_zero_pos hd hu hN hc)
    (hU.isCompact_closure_pos hd hu hN hc)
    (exists_norm_le_of_pos hd hu)
    (fun _ hX => hU.nonneg (by omega) hN.tendsto_atTop hc hX)

/-- **Lemma 9.4 (sites with positive final height).** The rescaled sets `h {η_{N k} > 0}` converge
to `closure {0 < U}` in Hausdorff distance. -/
theorem IsOdometerLimitZd.tendsto_hausdorffEDist_heights_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    Tendsto (fun k => Metric.hausdorffEDist
        (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x})
        (closure {X : Space d | 0 < U X}))
      atTop (𝓝 0) :=
  tendsto_hausdorffEDist_heights_of_pos (by omega) hu hN
    (hU.tendsto_hausdorffEDist_pos hd hu hN hc)

end Lemma94

end SandpileBall
