import SandpilePercolationBall.Zd.Hausdorff

/-!
# The sandpile on `ℤ^d`: depth coordinates, (9.2), and Lemma 9.5

Let `u n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and let `U` be a subsequential
limit of the rescaled odometer functions along a strictly increasing sequence `N`, continuous off
the origin. Set `K = closure {X | 0 < U X}` and `r_K = max_{X ∈ K} X_1` (`poleRadius`).

We keep sites in `Site d` and points in `Space d`, with the first coordinate `⟨0, hd⟩` playing the
role of the depth `j` or `t` below the supporting hyperplane `{x_1 = r_K}`:
* `poleRadius`: `r_K = max_{X ∈ K} X_1`, positive by Lemma 9.3(d).
* `depthShift`: `m_n = 1 + max {x_1 : u_n x > 0}`, with `h m_n → r_K` along `N` (by Lemma 9.4).
* `depthOdometer`: `ũ_n (j, z) = u_n (m_n - j, z)`, vanishing for `j ≤ 0`.
* `depthLimit`: `Ũ (t, z) = U (r_K - t, z)`, vanishing for `t ≤ 0`.
* Equation (9.2): for every `T < r_K`,
  `sup {|h² ũ_n(j, z) - Ũ(h j, h z)| : j ≤ T/h} → 0` along `N`, where `h = (scale d n)⁻¹`.
* Lemma 9.5 (`IsOdometer.choose_two_lt_depthOdometer_axis`,
  `IsOdometerLimitZd.quad_le_depthLimit_axis`): `ũ_n(l, 0) > (2d - 1) C(l, 2)` for `1 ≤ l < m_n`,
  and `Ũ(t, 0) ≥ (2d - 1) t² / 2` for `0 < t < r_K`.
-/

open Filter Topology Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Reflection of the first coordinate in `ℝ^d` -/

/-- Reflect the `i`-th coordinate of `X : Space d` about `r / 2`: `X_i ↦ r - X_i`, leaving the
other coordinates unchanged. -/
noncomputable def reflectSpace (i : Fin d) (r : ℝ) (X : Space d) : Space d :=
  WithLp.toLp 2 fun j => if j = i then r - X i else X j

lemma reflectSpace_apply (i : Fin d) (r : ℝ) (X : Space d) (j : Fin d) :
    reflectSpace i r X j = if j = i then r - X i else X j := rfl

@[simp]
lemma reflectSpace_apply_self (i : Fin d) (r : ℝ) (X : Space d) :
    reflectSpace i r X i = r - X i := by
  simp [reflectSpace_apply]

lemma reflectSpace_apply_of_ne (i : Fin d) (r : ℝ) (X : Space d) {j : Fin d} (hj : j ≠ i) :
    reflectSpace i r X j = X j := by
  simp [reflectSpace_apply, hj]

lemma reflectSpace_reflectSpace (i : Fin d) (r : ℝ) (X : Space d) :
    reflectSpace i r (reflectSpace i r X) = X := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [reflectSpace_apply, hj]

lemma dist_reflectSpace (i : Fin d) (r : ℝ) (X Y : Space d) :
    dist (reflectSpace i r X) (reflectSpace i r Y) = dist X Y := by
  have hsq : dist (reflectSpace i r X) (reflectSpace i r Y) ^ 2 = dist X Y ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hj : j = i
    · subst hj
      simp only [reflectSpace_apply_self]
      have : r - X j - (r - Y j) = -(X j - Y j) := by ring
      rw [this, abs_neg]
    · simp [reflectSpace_apply_of_ne _ _ _ hj]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 hsq

lemma continuous_reflectSpace (i : Fin d) (r : ℝ) : Continuous (reflectSpace i r) := by
  rw [Metric.continuous_iff]
  intro X ε hε
  exact ⟨ε, hε, fun Y hY => by rwa [dist_reflectSpace]⟩

lemma dist_reflectSpace_const (i : Fin d) (r₁ r₂ : ℝ) (X : Space d) :
    dist (reflectSpace i r₁ X) (reflectSpace i r₂ X) = |r₁ - r₂| := by
  have hsq : dist (reflectSpace i r₁ X) (reflectSpace i r₂ X) ^ 2 = |r₁ - r₂| ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single i]
    · simp only [PiLp.sub_apply, reflectSpace_apply_self, Real.norm_eq_abs]
      have : r₁ - X i - (r₂ - X i) = r₁ - r₂ := by ring
      rw [this]
    · intro j _ hji
      simp [PiLp.sub_apply, reflectSpace_apply_of_ne _ _ _ hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  exact (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).1 hsq

/-- Rescaling commutes with reflecting the `i`-th coordinate: `h (m - x_i) = h m - h x_i`. -/
lemma scaledPosition_reflect (i : Fin d) (m : ℤ) (n : ℕ) (x : Site d) :
    scaledPosition d 0 n (reflect i m x) =
      reflectSpace i ((m : ℝ) / scale d n) (scaledPosition d 0 n x) := by
  ext j
  simp only [scaledPosition, PiLp.smul_apply, toEuclidean_apply, toEuclidean_zero, sub_zero,
    smul_eq_mul, reflectSpace_apply, reflect_apply]
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceIte, Int.cast_sub]
    ring
  · simp [hj]

/-! ### The pole radius `r_K = max_{X ∈ K} X_1` -/

/-- The pole radius `r_K = sup_{X ∈ K} X_1`, where `K = closure {X | 0 < U X}`. -/
noncomputable def poleRadius (hd : 1 ≤ d) (U : Space d → ℝ) : ℝ :=
  sSup ((fun X : Space d => X ⟨0, hd⟩) '' closure {X : Space d | 0 < U X})

section PoleRadius

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- `r_K = poleRadius hd U` is attained as the maximum of `X_1` on `K = closure {0 < U}`. -/
theorem IsOdometerLimitZd.isGreatest_poleRadius (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) '' closure {X : Space d | 0 < U X})
      (poleRadius (by omega) U) := by
  have hball := hU.exists_ball_subset_insert_zero_pos hd hu hN hc
  have h0K : (0 : Space d) ∈ closure {X : Space d | 0 < U X} := by
    rw [closure_pos_eq_of_ball (by omega) hball]
    exact zero_mem_closure_ne_zero_pos_of_ball (by omega) hball
  have hKc : IsCompact (closure {X : Space d | 0 < U X}) :=
    hU.isCompact_closure_pos hd hu hN hc
  obtain ⟨X₀, hX₀K, hmax⟩ := hKc.exists_isMaxOn ⟨0, h0K⟩
    (EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous.continuousOn
  have hgr : IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) '' closure {X : Space d | 0 < U X})
      (X₀ ⟨0, by omega⟩) := by
    refine ⟨⟨X₀, hX₀K, rfl⟩, ?_⟩
    rintro _ ⟨X, hXK, rfl⟩
    exact hmax hXK
  rwa [poleRadius, hgr.csSup_eq]

/-- By Lemma 9.3(d), `r_K > 0`. -/
theorem IsOdometerLimitZd.poleRadius_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    0 < poleRadius (by omega) U := by
  obtain ⟨ρ, hρ, hsub⟩ := hU.exists_ball_subset_insert_zero_pos hd hu hN hc
  let i₀ : Fin d := ⟨0, by omega⟩
  let X : Space d := (ρ / 2) • toEuclidean (unitVec i₀)
  have hnorm : ‖X‖ = ρ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (half_pos hρ).le, norm_toEuclidean_unitVec, mul_one]
  have hX0 : X ≠ 0 := by
    rw [← norm_pos_iff, hnorm]
    exact half_pos hρ
  have hXball : X ∈ Metric.ball (0 : Space d) ρ := by
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact half_lt_self hρ
  have hXpos : 0 < U X := (hsub hXball).resolve_left hX0 |>.2
  have hXcoord : X i₀ = ρ / 2 := by
    simp [X, i₀, unitVec]
  have hle : X i₀ ≤ poleRadius (by omega) U :=
    (hU.isGreatest_poleRadius hd hu hN hc).2 ⟨X, subset_closure hXpos, rfl⟩
  linarith

/-- Every point of `K = closure {0 < U}` satisfies `X_1 ≤ r_K`. -/
theorem IsOdometerLimitZd.coord_le_poleRadius (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ∈ closure {X : Space d | 0 < U X}) :
    X ⟨0, by omega⟩ ≤ poleRadius (by omega) U :=
  (hU.isGreatest_poleRadius hd hu hN hc).2 ⟨X, hX, rfl⟩

/-- Since `{0} ∪ {U > 0}` is open and `K ⊂ {X_1 ≤ r_K}`, we have `U X = 0` whenever `r_K ≤ X_1`. -/
theorem IsOdometerLimitZd.eq_zero_of_poleRadius_le (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : poleRadius (by omega) U ≤ X ⟨0, by omega⟩) :
    U X = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hr : 0 < poleRadius (by omega) U := hU.poleRadius_pos hd hu hN hc
  have hX0 : X ≠ 0 := by
    intro h0
    subst h0
    simp only [PiLp.zero_apply] at hX
    linarith
  have hnn : 0 ≤ U X := hU.nonneg (by omega) hN.tendsto_atTop hc hX0
  by_contra hne
  have hpos : 0 < U X := lt_of_le_of_ne hnn (Ne.symm hne)
  have hopen : IsOpen (insert (0 : Space d) {Y | Y ≠ 0 ∧ 0 < U Y}) :=
    hU.isOpen_insert_zero_pos hd hu hN hc
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen X (Or.inr ⟨hX0, hpos⟩)
  let Y : Space d := X + (δ / 2) • toEuclidean (unitVec i₀)
  have hYball : Y ∈ Metric.ball X δ := by
    rw [Metric.mem_ball, dist_eq_norm, show Y - X = (δ / 2) • toEuclidean (unitVec i₀) by simp [Y],
      norm_smul, Real.norm_of_nonneg (half_pos hδ).le, norm_toEuclidean_unitVec, mul_one]
    exact half_lt_self hδ
  have hYcoord : Y i₀ = X i₀ + δ / 2 := by
    simp [Y, i₀, unitVec]
  have hY0 : Y ≠ 0 := by
    intro h0
    have : Y i₀ = 0 := by simp [h0]
    linarith
  have hYpos : 0 < U Y := (hball hYball).resolve_left hY0 |>.2
  have hYle : Y i₀ ≤ poleRadius (by omega) U :=
    hU.coord_le_poleRadius hd hu hN hc (subset_closure hYpos)
  linarith

end PoleRadius

/-! ### The discrete shift `m_n = 1 + max {x_1 : u_n x > 0}` -/

/-- Every odometer function has finite support. -/
theorem IsOdometer.finite_pos {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer ω o n u) : {x : Site d | 0 < u x}.Finite := by
  obtain ⟨xs, -, -, rfl⟩ := hu
  refine xs.toFinset.finite_toSet.subset fun x hx => ?_
  simpa [firingCount, List.count_pos_iff] using hx

/-- The discrete shift `m_n = 1 + max {x_1 : u_n x > 0}` (defined via `sSup` on `ℤ`). -/
noncomputable def depthShift (hd : 1 ≤ d) (u : Site d → ℕ) : ℤ :=
  1 + sSup ((fun x : Site d => x ⟨0, hd⟩) '' {x : Site d | 0 < u x})

section DepthShift

/-- For `n ≥ 2d`, `m_n - 1` is the greatest first coordinate of a toppled site. -/
theorem IsOdometer.isGreatest_depthShift_sub_one (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) :
    IsGreatest ((fun x : Site d => x ⟨0, hd⟩) '' {x : Site d | 0 < u x})
      (depthShift hd u - 1) := by
  set S : Set ℤ := (fun x : Site d => x ⟨0, hd⟩) '' {x : Site d | 0 < u x}
  have hfin : S.Finite := hu.finite_pos.image _
  have hne : S.Nonempty := ⟨0, 0, hu.zero_lt_apply_zero hd hn, rfl⟩
  let F : Finset ℤ := hfin.toFinset
  have hFne : F.Nonempty := by simpa [F] using hne
  have hgr : IsGreatest S (F.max' hFne) := by
    refine ⟨?_, ?_⟩
    · exact hfin.mem_toFinset.1 (Finset.max'_mem F hFne)
    · intro a ha
      exact Finset.le_max' F a (hfin.mem_toFinset.2 ha)
  have hsup : depthShift hd u - 1 = F.max' hFne := by
    rw [depthShift, add_sub_cancel_left]
    exact hgr.csSup_eq
  rwa [hsup]

/-- For `n ≥ 2d`, every toppled site satisfies `x_1 < m_n`. -/
theorem IsOdometer.coord_lt_depthShift (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) {x : Site d} (hx : 0 < u x) :
    x ⟨0, hd⟩ < depthShift hd u := by
  have hle : x ⟨0, hd⟩ ≤ depthShift hd u - 1 :=
    (hu.isGreatest_depthShift_sub_one hd hn).2 ⟨x, hx, rfl⟩
  omega

/-- For `n ≥ 2d`, some toppled site achieves `x_1 = m_n - 1`. -/
theorem IsOdometer.exists_pos_coord_eq_depthShift_sub_one (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) :
    ∃ x : Site d, 0 < u x ∧ x ⟨0, hd⟩ = depthShift hd u - 1 :=
  (hu.isGreatest_depthShift_sub_one hd hn).1

/-- For `n ≥ 2d`, `1 ≤ m_n`. -/
theorem IsOdometer.one_le_depthShift (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) :
    1 ≤ depthShift hd u := by
  have h0 := hu.coord_lt_depthShift hd hn (hu.zero_lt_apply_zero hd hn)
  simp only [Pi.zero_apply] at h0
  omega

/-- By Lemma 9.4, `h m_{N k} → r_K` along `N`, where `h = (scale d (N k))⁻¹`. -/
theorem IsOdometerLimitZd.tendsto_depthShift_div_scale (hd : 2 ≤ d) {u : ℕ → Site d → ℕ}
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ} (hN : StrictMono N)
    {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    Tendsto (fun k => (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k))
      atTop (𝓝 (poleRadius (by omega) U)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  obtain ⟨X₀, hX₀K, hX₀r⟩ := (hU.isGreatest_poleRadius hd hu hN hc).1
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop (2 * d),
    hR.eventually_gt_atTop 0,
    hRinv.eventually (gt_mem_nhds hε2),
    hU.eventually_forall_mem_closure_pos_exists_pos hd hu hN hc hε2,
    hU.eventually_forall_pos_exists_mem_closure_pos hd hu hN hc hε2] with
    k hNk hRpos hinv hstep1 hstep2
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- Lower bound: `r - ε < m_{N k} / R`
    obtain ⟨x, hux, hxX₀⟩ := hstep1 X₀ hX₀K
    have hcoord : |scaledPosition d 0 (N k) x i₀ - X₀ i₀| ≤ ε / 2 := by
      have h1 : ‖(scaledPosition d 0 (N k) x - X₀) i₀‖ ≤ ‖scaledPosition d 0 (N k) x - X₀‖ :=
        PiLp.norm_apply_le _ i₀
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans hxX₀
    have hxm : (x i₀ : ℝ) ≤ (depthShift (by omega) (u (N k)) : ℝ) := by
      exact_mod_cast ((hu (N k)).coord_lt_depthShift (by omega) hNk hux).le
    have hsc : scaledPosition d 0 (N k) x i₀ = (x i₀ : ℝ) / scale d (N k) := by
      simp [scaledPosition, div_eq_inv_mul]
    have hdiv : scaledPosition d 0 (N k) x i₀ ≤
        (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k) := by
      rw [hsc]
      exact div_le_div_of_nonneg_right hxm hRpos.le
    rw [abs_le] at hcoord
    linarith [hX₀r]
  · -- Upper bound: `m_{N k} / R < r + ε`
    obtain ⟨x, hux, hx_eq⟩ := (hu (N k)).exists_pos_coord_eq_depthShift_sub_one (by omega) hNk
    obtain ⟨X, hXK, hxX⟩ := hstep2 x hux
    have hcoord : |scaledPosition d 0 (N k) x i₀ - X i₀| ≤ ε / 2 := by
      have h1 : ‖(scaledPosition d 0 (N k) x - X) i₀‖ ≤ ‖scaledPosition d 0 (N k) x - X‖ :=
        PiLp.norm_apply_le _ i₀
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans hxX
    have hXr : X i₀ ≤ r := hU.coord_le_poleRadius hd hu hN hc hXK
    have hsc : scaledPosition d 0 (N k) x i₀ =
        (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k) - 1 / scale d (N k) := by
      simp only [scaledPosition, PiLp.smul_apply, toEuclidean_apply, toEuclidean_zero, sub_zero,
        smul_eq_mul, i₀, hx_eq, Int.cast_sub, Int.cast_one]
      ring
    rw [abs_le] at hcoord
    linarith

end DepthShift

/-! ### Depth coordinates `ũ_n` and `Ũ`, and uniform convergence (9.2) -/

/-- The odometer function in depth coordinates: `ũ_n (j, z) = u_n (m_n - j, z)`, where the first
coordinate `x ⟨0, hd⟩` is the depth `j`. -/
noncomputable def depthOdometer (hd : 1 ≤ d) (u : Site d → ℕ) (x : Site d) : ℕ :=
  u (reflect ⟨0, hd⟩ (depthShift hd u) x)

/-- The limiting profile in depth coordinates: `Ũ (t, z) = U (r_K - t, z)`, where the first
coordinate `X ⟨0, hd⟩` is the depth `t`. -/
noncomputable def depthLimit (hd : 1 ≤ d) (U : Space d → ℝ) (X : Space d) : ℝ :=
  U (reflectSpace ⟨0, hd⟩ (poleRadius hd U) X)

section DepthCoords

variable {u : ℕ → Site d → ℕ} {N : ℕ → ℕ} {U : Space d → ℝ}

/-- For `n ≥ 2d`, `ũ_n (j, z) = 0` whenever `j ≤ 0`. -/
theorem IsOdometer.depthOdometer_eq_zero_of_nonpos (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) {x : Site d} (hx : x ⟨0, hd⟩ ≤ 0) :
    depthOdometer hd u x = 0 := by
  by_contra hne
  have hlt := hu.coord_lt_depthShift hd hn (Nat.pos_of_ne_zero hne)
  rw [reflect_apply_self] at hlt
  omega

/-- `Ũ (t, z) = 0` whenever `t ≤ 0`. -/
theorem IsOdometerLimitZd.depthLimit_eq_zero_of_nonpos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ⟨0, by omega⟩ ≤ 0) :
    depthLimit (by omega) U X = 0 := by
  refine hU.eq_zero_of_poleRadius_le hd hu hN hc ?_
  rw [reflectSpace_apply_self]
  linarith

/-- `Ũ` is continuous at every point with `t < r_K`. -/
theorem continuousAt_depthLimit_of_lt (hd : 2 ≤ d)
    (hc : ContinuousOn U {0}ᶜ) {X : Space d} (hX : X ⟨0, by omega⟩ < poleRadius (by omega) U) :
    ContinuousAt (depthLimit (by omega) U) X := by
  have hne : reflectSpace ⟨0, by omega⟩ (poleRadius (by omega) U) X ≠ 0 := by
    intro h0
    have : (reflectSpace ⟨0, by omega⟩ (poleRadius (by omega) U) X) ⟨0, by omega⟩ = 0 := by
      simp [h0]
    rw [reflectSpace_apply_self] at this
    linarith
  exact (hc.continuousAt (isOpen_compl_singleton.mem_nhds hne)).comp
    (continuous_reflectSpace _ _).continuousAt

/-- **Equation (9.2), uniform convergence on `{j ≤ T / h}`.** For every `T < r_K` and `ε > 0`,
eventually `|h² ũ_{N k}(j, z) - Ũ(h j, h z)| < ε` for every site `(j, z)` with `h j ≤ T`. -/
theorem IsOdometerLimitZd.eventually_abs_depthOdometer_sub_depthLimit_lt (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {T : ℝ} (hT : T < poleRadius (by omega) U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Site d,
      scaledPosition d 0 (N k) x ⟨0, by omega⟩ ≤ T →
      |(depthOdometer (by omega) (u (N k)) x : ℝ) / scale d (N k) ^ 2 -
        depthLimit (by omega) U (scaledPosition d 0 (N k) x)| < ε := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  set δ : ℝ := (r - T) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hT)
  obtain ⟨M, hM0, hM⟩ := exists_norm_le_of_pos hd hu
  set R₀ : ℝ := max M r + 1
  -- Compact slab `C` containing all reflected points inside radius `R₀ + 1` and avoiding `0`.
  set C : Set (Space d) := Metric.closedBall (0 : Space d) (R₀ + 1) ∩ {Y : Space d | δ ≤ Y i₀}
  have hCcomp : IsCompact C :=
    (isCompact_closedBall (0 : Space d) (R₀ + 1)).inter_right
      (isClosed_le continuous_const (EuclideanSpace.proj i₀).continuous)
  have hC0 : (0 : Space d) ∉ C := by
    intro h
    have : δ ≤ (0 : Space d) i₀ := h.2
    simp only [PiLp.zero_apply] at this
    linarith
  have hCsub : C ⊆ {0}ᶜ := Set.subset_compl_singleton_iff.2 hC0
  obtain ⟨η, hη, hUη⟩ := Metric.uniformContinuousOn_iff.1
    (hCcomp.uniformContinuousOn_of_continuous (hc.mono hCsub)) (ε / 2) (half_pos hε)
  set γ : ℝ := min (min δ 1) η
  have hγ : 0 < γ := lt_min (lt_min hδ one_pos) hη
  have hm := hU.tendsto_depthShift_div_scale hd hu hN hc
  filter_upwards [hN.tendsto_atTop.eventually hM,
    hm.eventually (Metric.ball_mem_nhds r hγ),
    hU C hCcomp hC0 (ε / 2) (half_pos hε)] with k hMk hmk hunif x hxT
  set rk : ℝ := (depthShift (by omega) (u (N k)) : ℝ) / scale d (N k)
  set X : Space d := scaledPosition d 0 (N k) x
  set y : Site d := reflect i₀ (depthShift (by omega) (u (N k))) x
  set Y : Space d := reflectSpace i₀ r X
  set Yk : Space d := scaledPosition d 0 (N k) y
  have hYk_eq : Yk = reflectSpace i₀ rk X := scaledPosition_reflect i₀ _ (N k) x
  have hrm : |rk - r| < γ := by simpa [Metric.mem_ball, Real.dist_eq, rk] using hmk
  have hrm_δ : |rk - r| < δ := hrm.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hrm_1 : |rk - r| < 1 := hrm.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hrm_η : |rk - r| < η := hrm.trans_le (min_le_right _ _)
  have hdist : dist Yk Y = |rk - r| := by
    rw [hYk_eq]
    exact dist_reflectSpace_const i₀ rk r X
  by_cases hnorm : ‖Y‖ ≤ R₀
  · -- Inside radius `R₀`: both `Y` and `Yk` lie in the compact set `C`.
    have hxT' : X i₀ ≤ T := hxT
    have hYC : Y ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        linarith
      · simp only [Set.mem_ofPred_eq, Y, reflectSpace_apply_self]
        dsimp [δ]
        linarith
    have hYkC : Yk ∈ C := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖Yk‖ ≤ dist Yk Y + ‖Y‖ := by
          simpa [dist_zero_right] using dist_triangle Yk Y (0 : Space d)
        linarith
      · simp only [Set.mem_ofPred_eq, hYk_eq, reflectSpace_apply_self]
        have h1 := (abs_lt.1 hrm_δ).1
        dsimp [δ] at h1 ⊢
        linarith
    have h1 : |(u (N k) y : ℝ) / scale d (N k) ^ 2 - U Yk| < ε / 2 := hunif y hYkC
    have h2 : |U Yk - U Y| < ε / 2 := by
      rw [← Real.dist_eq]
      exact hUη Yk hYkC Y hYC (hdist.trans_lt hrm_η)
    have htri : |(u (N k) y : ℝ) / scale d (N k) ^ 2 - U Y| ≤
        |(u (N k) y : ℝ) / scale d (N k) ^ 2 - U Yk| + |U Yk - U Y| :=
      abs_sub_le ((u (N k) y : ℝ) / scale d (N k) ^ 2) (U Yk) (U Y)
    change |(u (N k) y : ℝ) / scale d (N k) ^ 2 - U Y| < ε
    linarith
  · -- Outside radius `R₀`: both `U Y` and `u (N k) y` vanish.
    push Not at hnorm
    have hMY : M < ‖Y‖ := by linarith [le_max_left M r]
    have hUY : U Y = 0 := hU.eq_zero_of_lt_norm (by omega) hN.tendsto_atTop hc hM0 hM hMY
    have hMYk : M < ‖Yk‖ := by
      have htri : ‖Y‖ ≤ dist Y Yk + ‖Yk‖ := by
        simpa [dist_zero_right] using dist_triangle Y Yk (0 : Space d)
      rw [dist_comm, hdist] at htri
      linarith [le_max_left M r]
    have huy : u (N k) y = 0 := by
      by_contra hne
      exact absurd (hMk y (Nat.pos_of_ne_zero hne)) (not_le.2 hMYk)
    change |(u (N k) y : ℝ) / scale d (N k) ^ 2 - U Y| < ε
    simp [huy, hUY, hε]

/-- **Equation (9.2), supremum form.** For every `T < r_K`,
`sup {|h² ũ_{N k}(j, z) - Ũ(h j, h z)| : h j ≤ T} → 0` along `N`. -/
theorem IsOdometerLimitZd.tendsto_sSup_depthOdometer_sub_depthLimit (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {T : ℝ} (hT : T < poleRadius (by omega) U) :
    Tendsto (fun k => sSup {a : ℝ | ∃ x : Site d,
        scaledPosition d 0 (N k) x ⟨0, by omega⟩ ≤ T ∧
        a = |(depthOdometer (by omega) (u (N k)) x : ℝ) / scale d (N k) ^ 2 -
          depthLimit (by omega) U (scaledPosition d 0 (N k) x)|})
      atTop (𝓝 0) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR.eventually_gt_atTop 0,
    hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT (half_pos hε)] with
    k hRpos hbound
  set S : Set ℝ := {a : ℝ | ∃ x : Site d,
    scaledPosition d 0 (N k) x i₀ ≤ T ∧
    a = |(depthOdometer (by omega) (u (N k)) x : ℝ) / scale d (N k) ^ 2 -
      depthLimit (by omega) U (scaledPosition d 0 (N k) x)|}
  have hSne : S.Nonempty := by
    let x₀ : Site d := ⌊T * scale d (N k)⌋ • unitVec i₀
    refine ⟨_, x₀, ?_, rfl⟩
    have hx₀ : scaledPosition d 0 (N k) x₀ i₀ = (⌊T * scale d (N k)⌋ : ℝ) / scale d (N k) := by
      simp [scaledPosition, x₀, unitVec, div_eq_inv_mul]
    rw [hx₀, div_le_iff₀ hRpos]
    exact Int.floor_le (T * scale d (N k))
  have hSnn : ∀ a ∈ S, 0 ≤ a := by
    rintro _ ⟨_, _, rfl⟩
    exact abs_nonneg _
  have hSle : ∀ a ∈ S, a ≤ ε / 2 := by
    rintro _ ⟨x, hxT, rfl⟩
    exact (hbound x hxT).le
  have hsup_nn : 0 ≤ sSup S := by
    obtain ⟨a, ha⟩ := hSne
    exact (hSnn a ha).trans (le_csSup ⟨ε / 2, hSle⟩ ha)
  have hsup_le : sSup S ≤ ε / 2 := csSup_le hSne hSle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  linarith

end DepthCoords

/-! ### Lemma 9.5: lower bound on the axis -/

/-- The nonnegative integer `C(k_+ + 1, 2)`. Its second difference is `1` for `k ≥ 0` and `0` for
`k < 0`. -/
def posChooseTwo (k : ℤ) : ℕ := (k.toNat + 1).choose 2

lemma posChooseTwo_of_nonpos {k : ℤ} (hk : k ≤ 0) : posChooseTwo k = 0 := by
  have : k.toNat = 0 := Int.toNat_of_nonpos hk
  simp [posChooseTwo, this]

lemma posChooseTwo_ofNat (n : ℕ) : posChooseTwo (n : ℤ) = (n + 1).choose 2 := by
  simp [posChooseTwo]

/-- In Lean's sign convention (`-Δ`), the second difference of `k ↦ C(k_+ + 1, 2)` at `k ≥ 0` is
`-1`. -/
lemma second_diff_posChooseTwo_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    2 * (posChooseTwo k : ℤ) - (posChooseTwo (k + 1) : ℤ) - (posChooseTwo (k - 1) : ℤ) = -1 := by
  lift k to ℕ using hk
  cases k with
  | zero =>
    have h0 : posChooseTwo 0 = 0 := posChooseTwo_of_nonpos le_rfl
    have h1 : posChooseTwo 1 = 1 := by simp [posChooseTwo]
    have hm : posChooseTwo (-1) = 0 := posChooseTwo_of_nonpos (by norm_num)
    simp [h0, h1, hm]
  | succ n =>
    have h0 : posChooseTwo ((n + 1 : ℕ) : ℤ) = (n + 2).choose 2 := posChooseTwo_ofNat (n + 1)
    have h1 : posChooseTwo (((n + 1 : ℕ) : ℤ) + 1) = (n + 3).choose 2 := by
      have : ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [this, posChooseTwo_ofNat]
    have hm : posChooseTwo (((n + 1 : ℕ) : ℤ) - 1) = (n + 1).choose 2 := by
      have : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      rw [this, posChooseTwo_ofNat]
    rw [h0, h1, hm]
    have hc1 : (n + 3).choose 2 = (n + 2) + (n + 2).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    have hc2 : (n + 2).choose 2 = (n + 1) + (n + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
    omega

/-- In Lean's sign convention (`-Δ`), the second difference of `k ↦ C(k_+ + 1, 2)` at `k < 0` is
`0`. -/
lemma second_diff_posChooseTwo_of_neg {k : ℤ} (hk : k < 0) :
    2 * (posChooseTwo k : ℤ) - (posChooseTwo (k + 1) : ℤ) - (posChooseTwo (k - 1) : ℤ) = 0 := by
  rw [posChooseTwo_of_nonpos hk.le, posChooseTwo_of_nonpos (by omega),
    posChooseTwo_of_nonpos (by omega)]
  norm_num

/-- The 1D barrier `y ↦ c * C((m - y_1 - 1)_+ + 1, 2)` has `-Δ φ = -c` wherever `y_1 < m`. -/
private lemma laplacian_posChooseTwo_firstCoord (hd : 1 ≤ d) (m : ℤ) (c : ℕ) {y : Site d}
    (hy : y ⟨0, hd⟩ < m) :
    laplacian (allOpen d)
      (fun z => ((c * posChooseTwo (m - z ⟨0, hd⟩ - 1) : ℕ) : ℤ)) y = -(c : ℤ) := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [laplacian_allOpen_eq_sum, Finset.sum_eq_single i₀]
  · have hp : m - (y + unitVec i₀) i₀ - 1 = (m - y i₀ - 1) - 1 := by
      simp [unitVec]; ring
    have hm : m - (y - unitVec i₀) i₀ - 1 = (m - y i₀ - 1) + 1 := by
      simp [unitVec]; ring
    have hy' : y i₀ < m := hy
    have hnn : 0 ≤ m - y i₀ - 1 := by omega
    have hsd := second_diff_posChooseTwo_of_nonneg hnn
    push_cast
    rw [two_nsmul, show (y + unitVec i₀) ⟨0, hd⟩ = (y + unitVec i₀) i₀ from rfl,
      show (y - unitVec i₀) ⟨0, hd⟩ = (y - unitVec i₀) i₀ from rfl, hp, hm]
    nlinarith
  · intro j _ hji
    have hp : (y + unitVec j) i₀ = y i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    have hm : (y - unitVec j) i₀ = y i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    simp only [show (y + unitVec j) ⟨0, hd⟩ = y ⟨0, hd⟩ from hp,
      show (y - unitVec j) ⟨0, hd⟩ = y ⟨0, hd⟩ from hm, two_nsmul]
    ring
  · intro h
    exact absurd (Finset.mem_univ i₀) h

section Lemma95

/-- By monotonicity (Lemma 9.2), zeroing out all transverse coordinates can only increase `u`:
`u (x_1, z) ≤ u (x_1, 0)`. -/
theorem IsOdometer.apply_le_axis (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (x : Site d) :
    u x ≤ u (x ⟨0, hd⟩ • unitVec ⟨0, hd⟩) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let f : ℕ → Site d := fun k j => if j = i₀ ∨ k ≤ j.val then x j else 0
  have hf0 : f 0 = x := by
    funext j
    simp [f]
  have hfd : f d = x i₀ • unitVec i₀ := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [f, unitVec]
    · have hlt : ¬ d ≤ j.val := not_le.2 j.isLt
      simp [f, hj, hlt, unitVec]
  have hmono : ∀ k, k ≤ d → u (f 0) ≤ u (f k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      let idx : Fin d := ⟨k, hk⟩
      by_cases hk0 : k = 0
      · subst hk0
        have heq : f 1 = f 0 := by
          funext j
          by_cases hj : j = i₀
          · simp [f, hj]
          · have hjpos : 1 ≤ j.val := Nat.pos_of_ne_zero fun h0 => hj (Fin.ext h0)
            simp [f, hj, hjpos]
        rw [heq]
      · refine hu.apply_le_of_abs_le idx ?_ ?_
        · intro j hj
          have hjk : j.val ≠ k := fun h => hj (Fin.ext h)
          by_cases hji : j = i₀
          · simp [f, hji]
          · have hiff : (k + 1 ≤ j.val) ↔ (k ≤ j.val) := by omega
            simp [f, hji, hiff]
        · have hne : idx ≠ i₀ := fun h => hk0 (congrArg Fin.val h)
          have h1 : f (k + 1) idx = 0 := by
            simp [f, hne, idx]
          rw [h1, abs_zero]
          exact abs_nonneg _
  simpa [hf0, hfd] using hmono d le_rfl

/-- In depth coordinates, `ũ_n (j, z) ≤ ũ_n (j, 0)`. -/
theorem IsOdometer.depthOdometer_le_axis (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (x : Site d) :
    depthOdometer hd u x ≤ depthOdometer hd u (x ⟨0, hd⟩ • unitVec ⟨0, hd⟩) := by
  let i₀ : Fin d := ⟨0, hd⟩
  have hle := hu.apply_le_axis hd (reflect i₀ (depthShift hd u) x)
  have haxis : (reflect i₀ (depthShift hd u) x) i₀ • unitVec i₀ =
      reflect i₀ (depthShift hd u) (x i₀ • unitVec i₀) := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [reflect_apply, unitVec]
    · simp [reflect_apply, hj, unitVec]
  simpa [depthOdometer, i₀, haxis] using hle

/-- For `n ≥ 2d`, `ũ_n (1, 0) > 0`. -/
theorem IsOdometer.zero_lt_depthOdometer_unitVec (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) :
    0 < depthOdometer hd u (unitVec ⟨0, hd⟩) := by
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨x, hux, hx_eq⟩ := hu.exists_pos_coord_eq_depthShift_sub_one hd hn
  have hle := hu.apply_le_axis hd x
  have heq : x i₀ • unitVec i₀ = reflect i₀ (depthShift hd u) (unitVec i₀) := by
    funext j
    by_cases hj : j = i₀
    · subst hj
      simp [reflect_apply, unitVec, i₀, hx_eq]
    · simp [reflect_apply, hj, unitVec]
  rw [heq] at hle
  exact lt_of_lt_of_le hux hle

/-- **Lemma 9.5 (discrete bound).** For `n ≥ 2d` and `1 ≤ l < m_n`,
`ũ_n (l, 0) > (2d - 1) C(l, 2)`. -/
theorem IsOdometer.choose_two_lt_depthOdometer_axis (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) {l : ℕ} (hl1 : 1 ≤ l)
    (hlm : (l : ℤ) < depthShift hd u) :
    (2 * d - 1) * l.choose 2 < depthOdometer hd u ((l : ℤ) • unitVec ⟨0, hd⟩) := by
  let i₀ : Fin d := ⟨0, hd⟩
  rcases eq_or_lt_of_le hl1 with rfl | hl2
  · simpa [i₀] using hu.zero_lt_depthOdometer_unitVec hd hn
  · by_contra hle
    push Not at hle
    set m : ℤ := depthShift hd u
    let D : Set (Site d) := {y | m - (l : ℤ) < y i₀ ∧ y i₀ < m}
    let φ : Site d → ℕ := fun y => (2 * d - 1) * posChooseTwo (m - y i₀ - 1)
    have h0D : (0 : Site d) ∉ D := by
      intro h0
      have : m - (l : ℤ) < 0 := by simpa [D] using h0.1
      omega
    have hcomp : ∀ y ∈ D, u y ≤ φ y := by
      refine hu.le_on_of_laplacian_le h0D fun y hy _ => ⟨?_, ?_⟩
      · have hlap := laplacian_posChooseTwo_firstCoord hd m (2 * d - 1) hy.2
        have hcast : ((2 * d - 1 : ℕ) : ℤ) = 2 * (d : ℤ) - 1 := by omega
        rw [hlap, neg_neg, hcast]
      · intro y' hyy' hy'D
        have hadj : y' i₀ = y i₀ ∨ y' i₀ = y i₀ + 1 ∨ y' i₀ = y i₀ - 1 := by
          obtain ⟨j, (⟨rfl, -⟩ | ⟨h, -⟩)⟩ := hyy'
          · by_cases hj : j = i₀
            · subst hj; right; left; simp [unitVec]
            · left; simp [unitVec, Pi.single_eq_of_ne (Ne.symm hj)]
          · by_cases hj : j = i₀
            · subst hj
              right; right
              have : y i₀ = y' i₀ + 1 := by simpa [unitVec] using congrFun h i₀
              omega
            · left
              have : y i₀ = y' i₀ := by
                simpa [unitVec, Pi.single_eq_of_ne (Ne.symm hj)] using congrFun h i₀
              exact this.symm
        have hcases : y' i₀ = m ∨ y' i₀ = m - (l : ℤ) := by
          have h1 : m - (l : ℤ) < y i₀ := hy.1
          have h2 : y i₀ < m := hy.2
          have h3 : ¬ (m - (l : ℤ) < y' i₀ ∧ y' i₀ < m) := hy'D
          omega
        rcases hcases with htop | hbot
        · have hu0 : u y' = 0 := by
            by_contra hne
            have hlt : y' i₀ < m := hu.coord_lt_depthShift hd hn (Nat.pos_of_ne_zero hne)
            omega
          simp [hu0]
        · have haxis : u y' ≤ depthOdometer hd u ((l : ℤ) • unitVec i₀) := by
            have h1 := hu.apply_le_axis hd y'
            have h2 : y' i₀ • unitVec i₀ = reflect i₀ m ((l : ℤ) • unitVec i₀) := by
              funext j
              by_cases hj : j = i₀
              · subst hj
                simp [reflect_apply, unitVec, hbot]
              · simp [reflect_apply, hj, unitVec]
            simpa [depthOdometer, i₀, m, h2] using h1
          have hφy' : φ y' = (2 * d - 1) * l.choose 2 := by
            have hsub : m - y' i₀ - 1 = ((l - 1 : ℕ) : ℤ) := by omega
            simp only [φ, hsub, posChooseTwo_ofNat, Nat.sub_add_cancel hl1]
          rw [hφy']
          exact haxis.trans hle
    let y₁ : Site d := (m - 1) • unitVec i₀
    have hy₁D : y₁ ∈ D := by
      have : y₁ i₀ = m - 1 := by simp [y₁, unitVec]
      refine ⟨?_, ?_⟩ <;> omega
    have hu1 : u y₁ ≤ φ y₁ := hcomp y₁ hy₁D
    have hφ1 : φ y₁ = 0 := by
      have hy1 : y₁ i₀ = m - 1 := by simp [y₁, unitVec]
      have h0 : m - y₁ i₀ - 1 = 0 := by omega
      simp [φ, h0, posChooseTwo_of_nonpos le_rfl]
    have hy1_eq : y₁ = reflect i₀ m (unitVec i₀) := by
      funext j
      by_cases hj : j = i₀
      · subst hj
        simp [y₁, reflect_apply, unitVec]
      · simp [y₁, reflect_apply, hj, unitVec]
    have hpos : 0 < depthOdometer hd u (unitVec i₀) := hu.zero_lt_depthOdometer_unitVec hd hn
    rw [hφ1, hy1_eq] at hu1
    have hle0 : depthOdometer hd u (unitVec i₀) ≤ 0 := hu1
    omega

private lemma cast_choose_two (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

/-- **Lemma 9.5.** For `0 < t < r_K`, `Ũ (t, 0) ≥ (2d - 1) t² / 2`. -/
theorem IsOdometerLimitZd.quad_le_depthLimit_axis (hd : 2 ≤ d) {u : ℕ → Site d → ℕ}
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ} (hN : StrictMono N)
    {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t : ℝ} (ht0 : 0 < t) (htr : t < poleRadius (by omega) U) :
    (2 * d - 1 : ℝ) * t ^ 2 / 2 ≤
      depthLimit (by omega) U (t • toEuclidean (unitVec ⟨0, by omega⟩)) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  set T : ℝ := (t + r) / 2
  have hT : T < r := by dsimp [T]; linarith
  have htT : t < T := by dsimp [T]; linarith
  let l : ℕ → ℕ := fun k => ⌊t * scale d (N k)⌋₊
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => 1 / scale d (N k)) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop.congr fun k => (one_div _).symm
  have htR : Tendsto (fun k => t * scale d (N k)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ht0 hR
  -- `(l k) / R_k → t`
  have hl_div : Tendsto (fun k => (l k : ℝ) / scale d (N k)) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hRinv
    filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
    have hnn : 0 ≤ t * scale d (N k) := mul_nonneg ht0.le hRpos.le
    have hle : (l k : ℝ) ≤ t * scale d (N k) := Nat.floor_le hnn
    have hlt : t * scale d (N k) < (l k : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (l k : ℝ) / scale d (N k) ≤ t := (div_le_iff₀ hRpos).2 hle
    have h2 : t - 1 / scale d (N k) < (l k : ℝ) / scale d (N k) := by
      rw [lt_div_iff₀ hRpos, sub_mul, div_mul_cancel₀ _ hRpos.ne']
      linarith
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  -- LHS limit: `(2d - 1) C(l k, 2) / R_k² → (2d - 1) t² / 2`
  have hlhs : Tendsto (fun k => ((2 * d - 1 : ℕ) * (l k).choose 2 : ℝ) / scale d (N k) ^ 2)
      atTop (𝓝 ((2 * d - 1 : ℝ) * t ^ 2 / 2)) := by
    have hsub : Tendsto (fun k => ((l k : ℝ) - 1) / scale d (N k)) atTop (𝓝 t) := by
      have h : Tendsto (fun k => (l k : ℝ) / scale d (N k) - 1 / scale d (N k)) atTop (𝓝 (t - 0)) :=
        hl_div.sub hRinv
      rw [sub_zero] at h
      exact h.congr fun k => (sub_div _ _ _).symm
    have hprod : Tendsto (fun k => (2 * (d : ℝ) - 1) * ((l k : ℝ) / scale d (N k)) *
        (((l k : ℝ) - 1) / scale d (N k)) / 2) atTop (𝓝 ((2 * (d : ℝ) - 1) * t * t / 2)) :=
      (((tendsto_const_nhds.mul hl_div).mul hsub).div_const 2)
    have hlim_eq : (2 * (d : ℝ) - 1) * t * t / 2 = (2 * d - 1 : ℝ) * t ^ 2 / 2 := by ring
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [hR.eventually_gt_atTop 0] with k hRpos
    have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, cast_choose_two]
    field_simp
  -- RHS limit: `ũ_{N k}(l k, 0) / R_k² → Ũ(t, 0)` via (9.2)
  have hpos_lim : Tendsto (fun k => scaledPosition d 0 (N k) ((l k : ℤ) • unitVec i₀))
      atTop (𝓝 (t • toEuclidean (unitVec i₀))) := by
    have hsmul : Tendsto (fun k => ((l k : ℝ) / scale d (N k)) • toEuclidean (unitVec i₀))
        atTop (𝓝 (t • toEuclidean (unitVec i₀))) :=
      hl_div.smul_const _
    refine hsmul.congr fun k => ?_
    ext j
    by_cases hj : j = i₀
    · subst hj
      simp [scaledPosition, unitVec, div_eq_inv_mul]
    · simp [scaledPosition, unitVec, Pi.single_eq_of_ne hj]
  have hcont : ContinuousAt (depthLimit (by omega) U) (t • toEuclidean (unitVec i₀)) := by
    refine continuousAt_depthLimit_of_lt hd hc ?_
    simpa [i₀, unitVec] using htr
  have hU_lim : Tendsto (fun k => depthLimit (by omega) U
      (scaledPosition d 0 (N k) ((l k : ℤ) • unitVec i₀)))
      atTop (𝓝 (depthLimit (by omega) U (t • toEuclidean (unitVec i₀)))) :=
    hcont.tendsto.comp hpos_lim
  have hdiff : Tendsto (fun k =>
      (depthOdometer (by omega) (u (N k)) ((l k : ℤ) • unitVec i₀) : ℝ) / scale d (N k) ^ 2 -
        depthLimit (by omega) U (scaledPosition d 0 (N k) ((l k : ℤ) • unitVec i₀)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hR.eventually_gt_atTop 0,
      hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT hε] with k hRpos hbound
    have hxT : scaledPosition d 0 (N k) ((l k : ℤ) • unitVec i₀) i₀ ≤ T := by
      have hsc : scaledPosition d 0 (N k) ((l k : ℤ) • unitVec i₀) i₀ =
          (l k : ℝ) / scale d (N k) := by
        simp [scaledPosition, unitVec, div_eq_inv_mul]
      rw [hsc]
      have hle : (l k : ℝ) / scale d (N k) ≤ t :=
        (div_le_iff₀ hRpos).2 (Nat.floor_le (mul_nonneg ht0.le hRpos.le))
      linarith
    simpa [Real.dist_eq] using hbound ((l k : ℤ) • unitVec i₀) hxT
  have hrhs : Tendsto (fun k =>
      (depthOdometer (by omega) (u (N k)) ((l k : ℤ) • unitVec i₀) : ℝ) / scale d (N k) ^ 2)
      atTop (𝓝 (depthLimit (by omega) U (t • toEuclidean (unitVec i₀)))) := by
    simpa using hdiff.add hU_lim
  -- Compare LHS and RHS using the discrete bound.
  have hm := hU.tendsto_depthShift_div_scale hd hu hN hc
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [hN.tendsto_atTop.eventually_ge_atTop (2 * d),
    hR.eventually_gt_atTop 0,
    htR.eventually_ge_atTop 1,
    hm.eventually (lt_mem_nhds htr)] with k hNk hRpos hl1R hmk
  have hl1 : 1 ≤ l k := Nat.le_floor (by simpa using hl1R)
  have hlm : (l k : ℤ) < depthShift (by omega) (u (N k)) := by
    have h1 : (l k : ℝ) ≤ t * scale d (N k) := Nat.floor_le (mul_nonneg ht0.le hRpos.le)
    have h2 : t * scale d (N k) < (depthShift (by omega) (u (N k)) : ℝ) :=
      (lt_div_iff₀ hRpos).1 hmk
    exact_mod_cast (h1.trans_lt h2)
  have hlt := (hu (N k)).choose_two_lt_depthOdometer_axis (by omega) hNk hl1 hlm
  have hltR : ((2 * d - 1 : ℕ) * (l k).choose 2 : ℝ) <
      (depthOdometer (by omega) (u (N k)) ((l k : ℤ) • unitVec i₀) : ℝ) := by
    exact_mod_cast hlt
  exact div_le_div_of_nonneg_right hltR.le (sq_nonneg _)

end Lemma95

end SandpileBall
