import SandpilePercolationBall.Zd.Concavity
import SandpilePercolationBall.Zd.Depth

/-!
# The sandpile on `ℤ^d`: flat poles and non-ball limit shape (Proof of Theorem 1.2, Steps 1–4)

Let `u n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and let `U` be a subsequential
limit of the rescaled odometer functions along a strictly increasing sequence `N`, continuous off
the origin. Set `r_K = poleRadius` and `Ũ(t, z) = U(r_K - t, z)` (`depthLimit`).

Assuming the quadratic lower bound of Lemma 9.7 (`w(t, z) ≥ -|z|² / 2` for `t < t₀ / 3`, where
`w(t, z) = Ũ(t, z) - (2d - 1) t_+² / 2`), this file proves Steps 1–4 of the proof of Theorem 1.2:
* Step 1 (`IsOdometerLimitZd.concaveOn_poleInfConv`): with
  `Λ = [-t₀/4, t₀/4] × [-√d t₀, √d t₀]^{d-1}` (`poleBox`) and
  `F(X) = min_{Y ∈ Λ} {w(Y) + |X - Y|² / 2}` (`poleInfConv`), `F` is concave on an open ball `B`
  around the origin, obtained as the uniform limit on `B` of `F_h - q_h` from Lemma 9.8 with
  `ψ(j, z) = ũ_n(j, z) - (2d - 1) C(j_+ + 1, 2)` and `0 ≤ q_h ≤ d h² / 8`.
* Step 2 (`IsOdometerLimitZd.poleInfConv_nonneg_on_ball`): `F ≥ 0` on a smaller open ball around
  the origin, by concavity from `(τ, 0)` and a small disk around `(-τ, 0)`.
* Step 3 (`IsOdometerLimitZd.depthResidual_eq_zero_on_ball`,
  `IsOdometerLimitZd.exists_depthResidual_eq_zero_collar`): `F = 0` and hence `w = 0` on a ball
  around the origin, giving the collar `w = 0` on `{|t| < ε, |z| < ε}`.
* Step 4 (`IsOdometerLimitZd.exists_hasFlatPole_of_quad`,
  `IsOdometerLimitZd.closure_pos_ne_closedBall_of_hasFlatPole`,
  `IsOdometerLimitZd.exists_hasFlatPole_and_ne_closedBall_of_quad`): `HasFlatPole d U r ε i s`
  for every `i` and `s = ±1` with `r = poleRadius` (by the collar at `r e_1` and the symmetry of
  Lemma 9.3(c)), and `closure {X | 0 < U X}` is not a closed Euclidean ball.
-/

open Filter Topology Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Residual `w`, box `Λ`, infimal convolution `F`, and discrete residual `ψ` -/

/-- The residual `w(t, z) = Ũ(t, z) - (2d - 1) t_+² / 2` in depth coordinates. -/
noncomputable def depthResidual (hd : 1 ≤ d) (U : Space d → ℝ) (X : Space d) : ℝ :=
  depthLimit hd U X - (2 * d - 1 : ℝ) * max (X ⟨0, hd⟩) 0 ^ 2 / 2

/-- The compact box `Λ = [-t₀ / 4, t₀ / 4] × [-√d t₀, √d t₀]^{d-1}` in depth coordinates. -/
def poleBox (hd : 1 ≤ d) (t₀ : ℝ) : Set (Space d) :=
  {Y : Space d | |Y ⟨0, hd⟩| ≤ t₀ / 4 ∧ ∀ j : Fin d, j ≠ ⟨0, hd⟩ → |Y j| ≤ Real.sqrt d * t₀}

/-- The infimal convolution `F(X) = inf_{Y ∈ Λ} {w(Y) + |X - Y|² / 2}`. -/
noncomputable def poleInfConv (hd : 1 ≤ d) (U : Space d → ℝ) (t₀ : ℝ) (X : Space d) : ℝ :=
  sInf ((fun Y : Space d => depthResidual hd U Y + ‖X - Y‖ ^ 2 / 2) '' poleBox hd t₀)

/-- The discrete residual `ψ(j, z) = ũ_n(j, z) - (2d - 1) C(j_+ + 1, 2)` in depth coordinates. -/
noncomputable def depthDiscreteResidual (hd : 1 ≤ d) (u : Site d → ℕ) (x : Site d) : ℤ :=
  (depthOdometer hd u x : ℤ) - ((2 * d - 1 : ℕ) : ℤ) * (posChooseTwo (x ⟨0, hd⟩) : ℤ)

/-! ### Elementary bounds on `poleBox`, `depthResidual`, `poleInfConv`, and `halfDistSq` -/

lemma zero_mem_poleBox (hd : 1 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    (0 : Space d) ∈ poleBox hd t₀ := by
  refine ⟨by simp; linarith, fun j _ => ?_⟩
  simp only [PiLp.zero_apply, abs_zero]
  positivity

lemma abs_coord_le_of_mem_poleBox (hd : 1 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {Y : Space d} (hY : Y ∈ poleBox hd t₀) (j : Fin d) :
    |Y j| ≤ Real.sqrt d * t₀ := by
  by_cases hj : j = ⟨0, hd⟩
  · subst hj
    have h1 : (1 : ℝ) ≤ Real.sqrt d := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      simpa using Real.sqrt_le_sqrt hd1
    have h2 : t₀ / 4 ≤ t₀ := by linarith
    have h3 : t₀ ≤ Real.sqrt d * t₀ := by nlinarith
    exact hY.1.trans (h2.trans h3)
  · exact hY.2 j hj

lemma sqrt_nat_le_self (n : ℕ) : Real.sqrt n ≤ (n : ℝ) := by
  have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
    exact_mod_cast this
  calc Real.sqrt n ≤ Real.sqrt ((n : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
    _ = (n : ℝ) := Real.sqrt_sq (Nat.cast_nonneg n)

lemma norm_le_of_mem_poleBox (hd : 1 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {Y : Space d} (hY : Y ∈ poleBox hd t₀) :
    ‖Y‖ ≤ (d : ℝ) * t₀ := by
  have hsq : ‖Y‖ ^ 2 ≤ ((d : ℝ) * t₀) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin d, (Y j) ^ 2
        ≤ ∑ _j : Fin d, (Real.sqrt d * t₀) ^ 2 := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [← sq_abs (Y j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_of_mem_poleBox hd ht₀ hY j) 2
      _ = (d : ℝ) * (Real.sqrt d * t₀) ^ 2 := by simp
      _ = (d : ℝ) ^ 2 * t₀ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
      _ = ((d : ℝ) * t₀) ^ 2 := by rw [mul_pow]
  have hnn : 0 ≤ (d : ℝ) * t₀ := by positivity
  nlinarith [norm_nonneg Y]

lemma isClosed_poleBox (hd : 1 ≤ d) (t₀ : ℝ) : IsClosed (poleBox hd t₀) := by
  have h1 : IsClosed {Y : Space d | |Y ⟨0, hd⟩| ≤ t₀ / 4} :=
    isClosed_le ((EuclideanSpace.proj (⟨0, hd⟩ : Fin d)).continuous.abs) continuous_const
  have h2 : IsClosed {Y : Space d | ∀ j : Fin d, j ≠ ⟨0, hd⟩ → |Y j| ≤ Real.sqrt d * t₀} := by
    rw [show {Y : Space d | ∀ j : Fin d, j ≠ ⟨0, hd⟩ → |Y j| ≤ Real.sqrt d * t₀} =
        ⋂ j : Fin d, ⋂ (_ : j ≠ ⟨0, hd⟩), {Y : Space d | |Y j| ≤ Real.sqrt d * t₀} by
      ext Y; simp]
    refine isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le ((EuclideanSpace.proj j).continuous.abs) continuous_const
  exact h1.inter h2

lemma isCompact_poleBox (hd : 1 ≤ d) {t₀ : ℝ} (ht₀ : 0 < t₀) : IsCompact (poleBox hd t₀) := by
  refine (isCompact_closedBall (0 : Space d) ((d : ℝ) * t₀)).of_isClosed_subset
    (isClosed_poleBox hd t₀) fun Y hY => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_poleBox hd ht₀ hY

lemma continuousOn_depthResidual_poleBox (hd : 2 ≤ d) {U : Space d → ℝ}
    (hc : ContinuousOn U {0}ᶜ) {t₀ : ℝ} (ht₀0 : 0 < t₀)
    (ht₀r : t₀ < poleRadius (by omega) U) :
    ContinuousOn (depthResidual (by omega) U) (poleBox (by omega) t₀) := by
  have h1 : ContinuousOn (depthLimit (by omega) U) (poleBox (by omega) t₀) := by
    intro Y hY
    have hlt : Y ⟨0, by omega⟩ < poleRadius (by omega) U := by
      have := (abs_le.1 hY.1).2
      linarith
    exact (continuousAt_depthLimit_of_lt hd hc hlt).continuousWithinAt
  have h2 : Continuous fun Y : Space d =>
      (2 * d - 1 : ℝ) * max (Y ⟨0, by omega⟩) 0 ^ 2 / 2 := by
    have hc0 : Continuous fun Y : Space d => Y ⟨0, by omega⟩ :=
      (EuclideanSpace.proj (⟨0, by omega⟩ : Fin d)).continuous
    fun_prop
  exact h1.sub h2.continuousOn

lemma exists_isMinOn_poleBox (hd : 2 ≤ d) {U : Space d → ℝ} (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U) (X : Space d) :
    ∃ Y ∈ poleBox (by omega) t₀,
      poleInfConv (by omega) U t₀ X = depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2 ∧
      ∀ Y' ∈ poleBox (by omega) t₀,
        depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2 ≤
          depthResidual (by omega) U Y' + ‖X - Y'‖ ^ 2 / 2 := by
  set f : Space d → ℝ := fun Y => depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2
  have hfc : ContinuousOn f (poleBox (by omega) t₀) :=
    (continuousOn_depthResidual_poleBox hd hc ht₀0 ht₀r).add
      (by fun_prop : Continuous fun Y : Space d => ‖X - Y‖ ^ 2 / 2).continuousOn
  obtain ⟨Y, hY, hmin⟩ := (isCompact_poleBox (by omega) ht₀0).exists_isMinOn
    ⟨0, zero_mem_poleBox (by omega) ht₀0⟩ hfc
  have hmin' : ∀ Y' ∈ poleBox (by omega) t₀, f Y ≤ f Y' := fun Y' hY' => isMinOn_iff.1 hmin Y' hY'
  have hgl : IsLeast (f '' poleBox (by omega) t₀) (f Y) := by
    refine ⟨⟨Y, hY, rfl⟩, ?_⟩
    rintro _ ⟨Y', hY', rfl⟩
    exact hmin' Y' hY'
  exact ⟨Y, hY, hgl.csInf_eq, hmin'⟩

lemma poleInfConv_le (hd : 2 ≤ d) {U : Space d → ℝ} (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (X : Space d) {Y : Space d} (hY : Y ∈ poleBox (by omega) t₀) :
    poleInfConv (by omega) U t₀ X ≤ depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2 := by
  obtain ⟨Y₀, -, heq, hmin⟩ := exists_isMinOn_poleBox hd hc ht₀0 ht₀r X
  rw [heq]
  exact hmin Y hY

lemma le_poleInfConv (hd : 2 ≤ d) {U : Space d → ℝ} (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (X : Space d) {c : ℝ}
    (hc_le : ∀ Y ∈ poleBox (by omega) t₀, c ≤ depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2) :
    c ≤ poleInfConv (by omega) U t₀ X := by
  obtain ⟨Y₀, hY₀, heq, -⟩ := exists_isMinOn_poleBox hd hc ht₀0 ht₀r X
  rw [heq]
  exact hc_le Y₀ hY₀

/-- `0 ≤ q_h(X) ≤ d h² / 8`. -/
lemma halfDistSq_nonneg (h : ℝ) (X : Space d) : 0 ≤ Concavity.halfDistSq h X := by
  unfold Concavity.halfDistSq
  exact Finset.sum_nonneg fun i _ => by positivity

/-- `q_h(X) ≤ d h² / 8` for `h > 0`. -/
lemma halfDistSq_le {h : ℝ} (hh : 0 < h) (X : Space d) :
    Concavity.halfDistSq h X ≤ (d : ℝ) * h ^ 2 / 8 := by
  unfold Concavity.halfDistSq
  calc ∑ i : Fin d, Concavity.latDist h (X i) ^ 2 / 2
      ≤ ∑ _i : Fin d, (h / 2) ^ 2 / 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hlat_nn : 0 ≤ Concavity.latDist h (X i) := Metric.infDist_nonneg
        have hlat_le : Concavity.latDist h (X i) ≤ h / 2 := by
          have h1 := Concavity.latDist_le h (X i) (round (X i / h))
          have h2 : X i - h * (round (X i / h) : ℝ) = h * (X i / h - (round (X i / h) : ℝ)) := by
            field_simp
          rw [h2, abs_mul, abs_of_pos hh] at h1
          have h3 := abs_sub_round (X i / h)
          nlinarith
        have hsq : Concavity.latDist h (X i) ^ 2 ≤ (h / 2) ^ 2 :=
          pow_le_pow_left₀ hlat_nn hlat_le 2
        linarith
    _ = (d : ℝ) * h ^ 2 / 8 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-! ### Discrete Laplacian of `ψ` and uniform convergence on `S` -/

private lemma laplacian_reflect (i₀ : Fin d) (m : ℤ) (f : Site d → ℤ) (x : Site d) :
    laplacian (allOpen d) (fun z => f (reflect i₀ m z)) x =
      laplacian (allOpen d) f (reflect i₀ m x) := by
  rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j = i₀
  · subst hj
    have hp : reflect j m (x + unitVec j) = reflect j m x - unitVec j := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [reflect_apply, unitVec]; ring
      · simp [reflect_apply, hk, unitVec]
    have hm : reflect j m (x - unitVec j) = reflect j m x + unitVec j := by
      funext k
      by_cases hk : k = j
      · subst hk; simp [reflect_apply, unitVec]; ring
      · simp [reflect_apply, hk, unitVec]
    rw [hp, hm, two_nsmul]
    ring
  · have hp : reflect i₀ m (x + unitVec j) = reflect i₀ m x + unitVec j := by
      funext k
      by_cases hk : k = i₀
      · subst hk; simp [reflect_apply, unitVec, Ne.symm hj]
      · simp [reflect_apply, hk]
    have hm : reflect i₀ m (x - unitVec j) = reflect i₀ m x - unitVec j := by
      funext k
      by_cases hk : k = i₀
      · subst hk; simp [reflect_apply, unitVec, Ne.symm hj]
      · simp [reflect_apply, hk]
    rw [hp, hm]

private lemma laplacian_posChooseTwo_coord (hd : 1 ≤ d) (c : ℤ) (x : Site d)
    (hx : 0 ≤ x ⟨0, hd⟩) :
    laplacian (allOpen d) (fun z => c * (posChooseTwo (z ⟨0, hd⟩) : ℤ)) x = -c := by
  let i₀ : Fin d := ⟨0, hd⟩
  rw [laplacian_allOpen_eq_sum, Finset.sum_eq_single i₀]
  · have hp : (x + unitVec i₀) i₀ = x i₀ + 1 := by simp [unitVec]
    have hm : (x - unitVec i₀) i₀ = x i₀ - 1 := by simp [unitVec]
    have hsd := second_diff_posChooseTwo_of_nonneg hx
    rw [two_nsmul, show (x + unitVec i₀) ⟨0, hd⟩ = (x + unitVec i₀) i₀ from rfl,
      show (x - unitVec i₀) ⟨0, hd⟩ = (x - unitVec i₀) i₀ from rfl,
      show x ⟨0, hd⟩ = x i₀ from rfl, hp, hm]
    dsimp [i₀] at *
    linear_combination c * hsd
  · intro j _ hji
    have hp : (x + unitVec j) i₀ = x i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    have hm : (x - unitVec j) i₀ = x i₀ := by simp [unitVec, Pi.single_eq_of_ne (Ne.symm hji)]
    simp only [show (x + unitVec j) ⟨0, hd⟩ = x ⟨0, hd⟩ from hp,
      show (x - unitVec j) ⟨0, hd⟩ = x ⟨0, hd⟩ from hm, two_nsmul]
    ring
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-- In Lean's sign convention (`laplacian = -Δ`), `Δ ψ ≤ 0` everywhere on `ℤ^d` for `n ≥ 2d`. -/
lemma IsOdometer.laplacian_depthDiscreteResidual_nonneg (hd : 1 ≤ d) {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer (allOpen d) 0 n u) (hn : 2 * d ≤ n) (x : Site d) :
    0 ≤ laplacian (allOpen d) (depthDiscreteResidual hd u) x := by
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hx : 0 ≤ x i₀
  · have hsub : laplacian (allOpen d) (depthDiscreteResidual hd u) x =
        laplacian (allOpen d) (fun z => (depthOdometer hd u z : ℤ)) x -
          laplacian (allOpen d)
            (fun z => ((2 * d - 1 : ℕ) : ℤ) * (posChooseTwo (z i₀) : ℤ)) x := by
      rw [laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum, laplacian_allOpen_eq_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [depthDiscreteResidual, two_nsmul]
      ring
    rw [hsub, laplacian_posChooseTwo_coord hd _ x hx]
    have href : laplacian (allOpen d) (fun z => (depthOdometer hd u z : ℤ)) x =
        laplacian (allOpen d) (fun z => (u z : ℤ)) (reflect i₀ (depthShift hd u) x) :=
      laplacian_reflect i₀ (depthShift hd u) (fun z => (u z : ℤ)) x
    rw [href]
    set y : Site d := reflect i₀ (depthShift hd u) x
    have hht := hu.heights_le_allOpen hd y
    simp only [heights, Pi.sub_apply] at hht
    have hpm : 0 ≤ pointMass (0 : Site d) n y := by
      unfold pointMass
      split_ifs <;> positivity
    have hcast : ((2 * d - 1 : ℕ) : ℤ) = 2 * (d : ℤ) - 1 := by omega
    linarith
  · push Not at hx
    have hx' : x ⟨0, hd⟩ < 0 := hx
    have hzero : ∀ z : Site d, z ⟨0, hd⟩ ≤ 0 → depthDiscreteResidual hd u z = 0 := by
      intro z hz
      simp only [depthDiscreteResidual, hu.depthOdometer_eq_zero_of_nonpos hd hn hz,
        posChooseTwo_of_nonpos hz, Nat.cast_zero, mul_zero, sub_self]
    rw [laplacian_allOpen_eq_sum]
    have hsum : ∑ j : Fin d, (2 • depthDiscreteResidual hd u x -
        depthDiscreteResidual hd u (x + unitVec j) -
        depthDiscreteResidual hd u (x - unitVec j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have h0 : depthDiscreteResidual hd u x = 0 := hzero x hx'.le
      have hp : depthDiscreteResidual hd u (x + unitVec j) = 0 := by
        refine hzero _ ?_
        by_cases hj : j = ⟨0, hd⟩
        · subst hj; simp [unitVec]; omega
        · simp [unitVec, Ne.symm hj]; omega
      have hm : depthDiscreteResidual hd u (x - unitVec j) = 0 := by
        refine hzero _ ?_
        by_cases hj : j = ⟨0, hd⟩
        · subst hj; simp [unitVec]; omega
        · simp [unitVec, Ne.symm hj]; omega
      simp [h0, hp, hm]
    rw [hsum]

private lemma cast_posChooseTwo_ofNat (n : ℕ) :
    (posChooseTwo (n : ℤ) : ℝ) = ((n : ℝ) ^ 2 + (n : ℝ)) / 2 := by
  rw [posChooseTwo_ofNat]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, ih]
    push_cast
    ring

private lemma abs_sq_posChooseTwo_sub_max_sq {h : ℝ} (hh : 0 < h) (k : ℤ) :
    |h ^ 2 * (posChooseTwo k : ℝ) - max (h * (k : ℝ)) 0 ^ 2 / 2| ≤
      h * max (h * (k : ℝ)) 0 / 2 := by
  by_cases hk : k ≤ 0
  · have hhk : h * (k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh.le (by exact_mod_cast hk)
    rw [posChooseTwo_of_nonpos hk, max_eq_right hhk]
    simp
  · push Not at hk
    lift k to ℕ using hk.le
    have hhk : 0 ≤ h * (k : ℝ) := by positivity
    rw [cast_posChooseTwo_ofNat, Int.cast_natCast, max_eq_left hhk]
    have heq : h ^ 2 * (((k : ℝ) ^ 2 + (k : ℝ)) / 2) - (h * (k : ℝ)) ^ 2 / 2 =
        h * (h * (k : ℝ)) / 2 := by ring
    rw [heq, abs_of_nonneg (by positivity)]

private lemma scaledPosition_eq_inv_smul (n : ℕ) (m : Site d) :
    scaledPosition d 0 n m = (scale d n)⁻¹ • toEuclidean m := by
  simp [scaledPosition]

/-- The finite set `S = {m ∈ ℤ^d : h m ∈ Λ}`. -/
private noncomputable def poleSiteFinset (hd : 1 ≤ d) (h t₀ : ℝ) : Finset (Site d) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d =>
      Finset.Icc (-⌈Real.sqrt d * t₀ / h⌉) ⌈Real.sqrt d * t₀ / h⌉).filter
    fun m => h • toEuclidean m ∈ poleBox hd t₀

private lemma mem_poleSiteFinset (hd : 1 ≤ d) {h t₀ : ℝ} (hh : 0 < h) (ht₀ : 0 < t₀)
    (m : Site d) :
    m ∈ poleSiteFinset hd h t₀ ↔ h • toEuclidean m ∈ poleBox hd t₀ := by
  classical
  simp only [poleSiteFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hm j
  have habs := abs_coord_le_of_mem_poleBox hd ht₀ hm j
  have hcoord : (h • toEuclidean m) j = h * (m j : ℝ) := by simp [toEuclidean]
  rw [hcoord, abs_mul, abs_of_pos hh] at habs
  have hle : |(m j : ℝ)| ≤ Real.sqrt d * t₀ / h := (le_div_iff₀' hh).2 habs
  have hceil : Real.sqrt d * t₀ / h ≤ (⌈Real.sqrt d * t₀ / h⌉ : ℝ) := Int.le_ceil _
  have hboth : |(m j : ℝ)| ≤ (⌈Real.sqrt d * t₀ / h⌉ : ℝ) := hle.trans hceil
  rw [abs_le] at hboth
  exact ⟨by exact_mod_cast hboth.1, by exact_mod_cast hboth.2⟩

private lemma zero_mem_poleSiteFinset (hd : 1 ≤ d) {h t₀ : ℝ} (hh : 0 < h) (ht₀ : 0 < t₀) :
    (0 : Site d) ∈ poleSiteFinset hd h t₀ := by
  rw [mem_poleSiteFinset hd hh ht₀]
  simpa using zero_mem_poleBox hd ht₀

/-! ### Step 1: concavity of `F` on an open ball around `0` -/

private lemma norm_sub_sq_expand (X Y : Space d) :
    ‖X - Y‖ ^ 2 = ‖X‖ ^ 2 - 2 * (∑ j : Fin d, X j * Y j) + ‖Y‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have h : ∀ j : Fin d, ((X - Y) j) ^ 2 = (X j) ^ 2 - 2 * (X j * Y j) + (Y j) ^ 2 := by
    intro j
    simp only [PiLp.sub_apply]
    ring
  rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]

/-- Uniform convergence `h_k² ψ_k(m) - w(h_k m) → 0` over `m ∈ S_k`. -/
lemma IsOdometerLimitZd.eventually_abs_depthDiscreteResidual_sub_depthResidual_lt (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ m : Site d,
      (scale d (N k))⁻¹ • toEuclidean m ∈ poleBox (by omega) t₀ →
      |(scale d (N k))⁻¹ ^ 2 * (depthDiscreteResidual (by omega) (u (N k)) m : ℝ) -
        depthResidual (by omega) U ((scale d (N k))⁻¹ • toEuclidean m)| < ε := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hT : t₀ / 4 < poleRadius (by omega) U := by linarith
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => (scale d (N k))⁻¹) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop
  have htail : Tendsto (fun k => (2 * (d : ℝ) - 1) * ((scale d (N k))⁻¹ * (t₀ / 4) / 2))
      atTop (𝓝 0) := by
    have h0 : (2 * (d : ℝ) - 1) * (0 * (t₀ / 4) / 2) = 0 := by ring
    rw [← h0]
    exact tendsto_const_nhds.mul ((hRinv.mul tendsto_const_nhds).div_const 2)
  filter_upwards [hR.eventually_gt_atTop 0,
    htail.eventually (gt_mem_nhds (half_pos hε)),
    hU.eventually_abs_depthOdometer_sub_depthLimit_lt hd hu hN hc hT (half_pos hε)] with
    k hRpos htail_k hunif m hm
  set h : ℝ := (scale d (N k))⁻¹
  have hh : 0 < h := inv_pos.2 hRpos
  have hmT : scaledPosition d 0 (N k) m i₀ ≤ t₀ / 4 := by
    rw [scaledPosition_eq_inv_smul]
    exact (abs_le.1 hm.1).2
  have h1 := hunif m hmT
  rw [scaledPosition_eq_inv_smul] at h1
  have hdiv : (depthOdometer (by omega) (u (N k)) m : ℝ) / scale d (N k) ^ 2 =
      h ^ 2 * (depthOdometer (by omega) (u (N k)) m : ℝ) := by
    dsimp [h]
    rw [inv_pow, div_eq_inv_mul]
  rw [hdiv] at h1
  have hcast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcoord : (h • toEuclidean m) i₀ = h * (m i₀ : ℝ) := by simp [toEuclidean]
  have hdiff : h ^ 2 * (depthDiscreteResidual (by omega) (u (N k)) m : ℝ) -
      depthResidual (by omega) U (h • toEuclidean m) =
      (h ^ 2 * (depthOdometer (by omega) (u (N k)) m : ℝ) -
        depthLimit (by omega) U (h • toEuclidean m)) -
      (2 * (d : ℝ) - 1) * (h ^ 2 * (posChooseTwo (m i₀) : ℝ) -
        max (h * (m i₀ : ℝ)) 0 ^ 2 / 2) := by
    simp only [depthDiscreteResidual, depthResidual, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, hcast, hcoord, i₀]
    ring
  have h2_le : |h ^ 2 * (posChooseTwo (m i₀) : ℝ) - max (h * (m i₀ : ℝ)) 0 ^ 2 / 2| ≤
      h * (t₀ / 4) / 2 := by
    refine (abs_sq_posChooseTwo_sub_max_sq hh (m i₀)).trans ?_
    have hmax : max (h * (m i₀ : ℝ)) 0 ≤ t₀ / 4 := by
      refine max_le ?_ (by linarith)
      rw [← hcoord]
      exact (abs_le.1 hm.1).2
    have := mul_le_mul_of_nonneg_left hmax hh.le
    linarith
  have hd_nn : (0 : ℝ) ≤ 2 * (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h2 : |(2 * (d : ℝ) - 1) * (h ^ 2 * (posChooseTwo (m i₀) : ℝ) -
      max (h * (m i₀ : ℝ)) 0 ^ 2 / 2)| < ε / 2 := by
    rw [abs_mul, abs_of_nonneg hd_nn]
    exact (mul_le_mul_of_nonneg_left h2_le hd_nn).trans_lt htail_k
  rw [hdiff]
  calc |(h ^ 2 * (depthOdometer (by omega) (u (N k)) m : ℝ) -
          depthLimit (by omega) U (h • toEuclidean m)) -
        (2 * (d : ℝ) - 1) * (h ^ 2 * (posChooseTwo (m i₀) : ℝ) -
          max (h * (m i₀ : ℝ)) 0 ^ 2 / 2)|
      ≤ |h ^ 2 * (depthOdometer (by omega) (u (N k)) m : ℝ) -
          depthLimit (by omega) U (h • toEuclidean m)| +
        |(2 * (d : ℝ) - 1) * (h ^ 2 * (posChooseTwo (m i₀) : ℝ) -
          max (h * (m i₀ : ℝ)) 0 ^ 2 / 2)| := abs_sub _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- **Proof of Theorem 1.2, Step 1.** Assuming the quadratic lower bound of Lemma 9.7 on
`{t < t₀ / 3}`, there is `ρ > 0` with `Metric.ball 0 ρ ⊆ poleBox hd t₀` such that the infimal
convolution `F = poleInfConv hd U t₀` is concave on `Metric.ball 0 ρ`. -/
theorem IsOdometerLimitZd.concaveOn_poleInfConv (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (0 : Space d) ρ ⊆ poleBox (by omega) t₀ ∧
      ConcaveOn ℝ (Metric.ball (0 : Space d) ρ) (poleInfConv (by omega) U t₀) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set ρ : ℝ := t₀ / (256 * (d : ℝ) ^ 2)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hρ : 0 < ρ := by positivity
  have hBsub : Metric.ball (0 : Space d) ρ ⊆ poleBox (by omega) t₀ := by
    intro X hX
    rw [Metric.mem_ball, dist_zero_right] at hX
    have hcoord : ∀ j : Fin d, |X j| < ρ := fun j => by
      have h1 : ‖X j‖ ≤ ‖X‖ := PiLp.norm_apply_le X j
      rw [Real.norm_eq_abs] at h1
      exact h1.trans_lt hX
    have hρ_le : ρ ≤ t₀ / 4 := by
      dsimp [ρ]
      have : (4 : ℝ) ≤ 256 * (d : ℝ) ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left ht₀0.le (by positivity) this
    refine ⟨(hcoord i₀).le.trans hρ_le, fun j _ => ?_⟩
    have h1 : (1 : ℝ) ≤ Real.sqrt d := by
      have : (1 : ℝ) ≤ d := by linarith
      simpa using Real.sqrt_le_sqrt this
    exact (hcoord j).le.trans (hρ_le.trans (by nlinarith))
  -- Lower bound on `w Y + ‖Y‖² / 2` near `∂Λ`.
  have hgap_origin : ∀ Y ∈ poleBox (by omega) t₀,
      ¬ (|Y i₀| < t₀ / 8 ∧ ∀ j : Fin d, j ≠ i₀ → |Y j| < Real.sqrt d * t₀ / 2) →
      t₀ ^ 2 / 128 ≤ depthResidual (by omega) U Y + ‖Y‖ ^ 2 / 2 := by
    intro Y hY hnot
    by_cases ht : t₀ / 8 ≤ |Y i₀|
    · have hYlt : Y i₀ < t₀ / 3 := by
        have := (abs_le.1 hY.1).2
        linarith
      have hq := hquad Y hYlt
      have hsq : (t₀ / 8) ^ 2 ≤ (Y i₀) ^ 2 := by
        rw [← sq_abs (Y i₀)]
        exact pow_le_pow_left₀ (by positivity) ht 2
      nlinarith
    · push Not at ht
      have hex : ∃ j : Fin d, j ≠ i₀ ∧ Real.sqrt d * t₀ / 2 ≤ |Y j| := by
        by_contra hall
        push Not at hall
        exact hnot ⟨ht, hall⟩
      obtain ⟨j, -, hj⟩ := hex
      have hU_nn : 0 ≤ depthLimit (by omega) U Y := by
        have hYlt : Y i₀ < poleRadius (by omega) U := by
          have := (abs_le.1 hY.1).2
          linarith
        have hne : reflectSpace i₀ (poleRadius (by omega) U) Y ≠ 0 := by
          intro h0
          have := congrArg (fun Z : Space d => Z i₀) h0
          simp only [reflectSpace_apply_self, PiLp.zero_apply] at this
          linarith
        exact hU.nonneg (by omega) hN.tendsto_atTop hc hne
      have hw_lb : -((2 * (d : ℝ) - 1) * (t₀ / 4) ^ 2 / 2) ≤ depthResidual (by omega) U Y := by
        unfold depthResidual
        have hmax_le : max (Y i₀) 0 ≤ t₀ / 4 := max_le (abs_le.1 hY.1).2 (by linarith)
        have hmax_sq : max (Y i₀) 0 ^ 2 ≤ (t₀ / 4) ^ 2 :=
          pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
        have hd1 : (0 : ℝ) ≤ 2 * (d : ℝ) - 1 := by linarith
        nlinarith
      have hnorm_lb : (d : ℝ) * t₀ ^ 2 / 4 ≤ ‖Y‖ ^ 2 := by
        have h1 : |Y j| ≤ ‖Y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le Y j
        have h2 : (Real.sqrt d * t₀ / 2) ^ 2 ≤ ‖Y‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (hj.trans h1) 2
        have h3 : (Real.sqrt d * t₀ / 2) ^ 2 = (d : ℝ) * t₀ ^ 2 / 4 := by
          rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
        linarith
      nlinarith
  -- Uniform gap for `X ∈ Metric.ball 0 ρ` between `Λ \ Λ_in` and `Y = 0`.
  have hgap : ∀ X ∈ Metric.ball (0 : Space d) ρ, ∀ Y ∈ poleBox (by omega) t₀,
      ¬ (|Y i₀| < t₀ / 8 ∧ ∀ j : Fin d, j ≠ i₀ → |Y j| < Real.sqrt d * t₀ / 2) →
      ‖X‖ ^ 2 / 2 + t₀ ^ 2 / 256 ≤ depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2 := by
    intro X hX Y hY hnot
    rw [Metric.mem_ball, dist_zero_right] at hX
    have h0 := hgap_origin Y hY hnot
    have hsum_le : ∑ j : Fin d, X j * Y j ≤ t₀ ^ 2 / 256 := by
      calc ∑ j : Fin d, X j * Y j
          ≤ ∑ j : Fin d, |X j * Y j| := Finset.sum_le_sum fun j _ => le_abs_self _
        _ ≤ ∑ _j : Fin d, ρ * ((d : ℝ) * t₀) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            have hXj : |X j| ≤ ρ := by
              have h1 : ‖X j‖ ≤ ‖X‖ := PiLp.norm_apply_le X j
              rw [Real.norm_eq_abs] at h1
              exact h1.trans hX.le
            have hYj : |Y j| ≤ (d : ℝ) * t₀ :=
              (abs_coord_le_of_mem_poleBox (by omega) ht₀0 hY j).trans
                (mul_le_mul_of_nonneg_right (sqrt_nat_le_self d) ht₀0.le)
            exact mul_le_mul hXj hYj (abs_nonneg _) hρ.le
        _ = (d : ℝ) * (ρ * ((d : ℝ) * t₀)) := by simp
        _ = t₀ ^ 2 / 256 := by
            dsimp [ρ]
            field_simp
    rw [norm_sub_sq_expand]
    linarith
  -- Uniform convergence `F_{h_k} → F` on `Metric.ball 0 ρ`, and concavity of `F_{h_k} - q_{h_k}`.
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN.tendsto_atTop
  have hRinv : Tendsto (fun k => (scale d (N k))⁻¹) atTop (𝓝 0) :=
    hR.inv_tendsto_atTop
  -- Eventual concavity of `F_{h_k} - q_{h_k}` on `Metric.ball 0 ρ`.
  have hev_conc : ∀ᶠ k in atTop,
      ∃ (hS : (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀).Nonempty),
        ConcaveOn ℝ (Metric.ball (0 : Space d) ρ)
          (fun X => Concavity.minCost (scale d (N k))⁻¹
              (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
              (depthDiscreteResidual (by omega) (u (N k))) X -
            Concavity.halfDistSq (scale d (N k))⁻¹ X) := by
    have hgap_pos : 0 < t₀ ^ 2 / 512 := by positivity
    filter_upwards [hN.tendsto_atTop.eventually_ge_atTop (2 * d),
      hR.eventually_gt_atTop 0,
      hRinv.eventually (gt_mem_nhds (by linarith : 0 < t₀ / 8)),
      hU.eventually_abs_depthDiscreteResidual_sub_depthResidual_lt hd hu hN hc ht₀0 ht₀r
        hgap_pos] with k hNk hRpos hh8 hunif
    set h : ℝ := (scale d (N k))⁻¹
    have hh : 0 < h := inv_pos.2 hRpos
    set S : Finset (Site d) := poleSiteFinset (by omega) h t₀
    have h0S : (0 : Site d) ∈ S := zero_mem_poleSiteFinset (by omega) hh ht₀0
    have hS : S.Nonempty := ⟨0, h0S⟩
    refine ⟨hS, concaveOn_minCost_sub_halfDistSq hh hS (0 : Space d) ρ fun X hX m hm => ?_⟩
    refine ⟨?_, (hu (N k)).laplacian_depthDiscreteResidual_nonneg (by omega) hNk m⟩
    -- Show `h • toEuclidean m ∈ Λ_in`, hence all neighbors `m ± e_i` lie in `S`.
    have hm_box : h • toEuclidean m ∈ poleBox (by omega) t₀ :=
      (mem_poleSiteFinset (by omega) hh ht₀0 m).1 hm.1
    have hmin0 : Concavity.siteCost h (depthDiscreteResidual (by omega) (u (N k))) m X ≤
        Concavity.siteCost h (depthDiscreteResidual (by omega) (u (N k))) 0 X := hm.2 0 h0S
    have hψ0 : depthDiscreteResidual (by omega) (u (N k)) 0 = 0 := by
      have h0 : (0 : Site d) ⟨0, by omega⟩ ≤ 0 := le_rfl
      simp only [depthDiscreteResidual,
        (hu (N k)).depthOdometer_eq_zero_of_nonpos (by omega) hNk h0,
        posChooseTwo_of_nonpos h0, Nat.cast_zero, mul_zero, sub_self]
    have hcost0 : Concavity.siteCost h (depthDiscreteResidual (by omega) (u (N k))) 0 X =
        ‖X‖ ^ 2 / 2 := by
      simp [Concavity.siteCost, hψ0]
    have hin : |((h • toEuclidean m) i₀)| < t₀ / 8 ∧
        ∀ j : Fin d, j ≠ i₀ → |((h • toEuclidean m) j)| < Real.sqrt d * t₀ / 2 := by
      by_contra hnot
      have hg := hgap X hX (h • toEuclidean m) hm_box hnot
      have hu_m := hunif m hm_box
      have hlb : depthResidual (by omega) U (h • toEuclidean m) - t₀ ^ 2 / 512 <
          h ^ 2 * (depthDiscreteResidual (by omega) (u (N k)) m : ℝ) := by
        linarith [(abs_lt.1 hu_m).1]
      rw [hcost0] at hmin0
      unfold Concavity.siteCost at hmin0
      linarith
    intro i
    have hstep : ∀ c : ℤ, |c| = 1 → m + c • unitVec i ∈ S := by
      intro c hc_abs
      rw [mem_poleSiteFinset (by omega) hh ht₀0]
      have hcoord : ∀ j : Fin d,
          (h • toEuclidean (m + c • unitVec i)) j =
            (h • toEuclidean m) j + (if j = i then h * (c : ℝ) else 0) := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [toEuclidean, unitVec]; ring
        · simp [toEuclidean, unitVec, hj]
      have hhc : |h * (c : ℝ)| = h := by
        rw [abs_mul, abs_of_pos hh]
        have : |(c : ℝ)| = 1 := by exact_mod_cast hc_abs
        rw [this, mul_one]
      have htri : ∀ j : Fin d,
          |(h • toEuclidean (m + c • unitVec i)) j| ≤ |(h • toEuclidean m) j| + h := by
        intro j
        rw [hcoord j]
        split_ifs
        · exact (abs_add_le _ _).trans (by rw [hhc])
        · simp [hh.le]
      refine ⟨(htri i₀).trans (by linarith [hin.1]), fun j hj => ?_⟩
      have h1 : (1 : ℝ) ≤ Real.sqrt d := by
        have : (1 : ℝ) ≤ d := by linarith
        simpa using Real.sqrt_le_sqrt this
      have hh_sqrt : h ≤ Real.sqrt d * t₀ / 2 := by nlinarith
      exact (htri j).trans (by linarith [hin.2 j hj])
    exact ⟨by simpa using hstep 1 (by norm_num),
      by simpa [sub_eq_add_neg] using hstep (-1) (by norm_num)⟩
  -- Uniform convergence `F_{h_k}(X) → F(X)` on `Metric.ball 0 ρ`.
  have hconv : ∀ X ∈ Metric.ball (0 : Space d) ρ,
      Tendsto (fun k =>
        if hS : (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀).Nonempty then
          Concavity.minCost (scale d (N k))⁻¹
            (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
            (depthDiscreteResidual (by omega) (u (N k))) X -
          Concavity.halfDistSq (scale d (N k))⁻¹ X
        else 0) atTop (𝓝 (poleInfConv (by omega) U t₀ X)) := by
    -- First show `F_{h_k}(X) → F(X)` uniformly on `Metric.ball 0 ρ`.
    have hw_unif := Metric.uniformContinuousOn_iff.1
      ((isCompact_poleBox (by omega) ht₀0).uniformContinuousOn_of_continuous
        (continuousOn_depthResidual_poleBox hd hc ht₀0 ht₀r))
    have hF_unif : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
        ∀ X ∈ Metric.ball (0 : Space d) ρ,
          ∃ (hS : (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀).Nonempty),
            |Concavity.minCost (scale d (N k))⁻¹
                (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
                (depthDiscreteResidual (by omega) (u (N k))) X -
              poleInfConv (by omega) U t₀ X| < ε := by
      intro ε hε
      obtain ⟨η, hη, hη_w⟩ := hw_unif (ε / 3) (by linarith)
      have hbound_pos : 0 < (d : ℝ) * (ρ + (d : ℝ) * t₀) := by positivity
      set γ : ℝ := min (η / (d : ℝ)) (ε / (3 * ((d : ℝ) * (ρ + (d : ℝ) * t₀))))
      have hγ : 0 < γ := lt_min (div_pos hη hd_pos) (div_pos hε (by positivity))
      filter_upwards [hR.eventually_gt_atTop 0,
        hRinv.eventually (gt_mem_nhds hγ),
        hU.eventually_abs_depthDiscreteResidual_sub_depthResidual_lt hd hu hN hc ht₀0 ht₀r
          (by linarith : 0 < ε / 3)] with k hRpos hhγ hunif X hX
      set h : ℝ := (scale d (N k))⁻¹
      have hh : 0 < h := inv_pos.2 hRpos
      set S : Finset (Site d) := poleSiteFinset (by omega) h t₀
      have hS : S.Nonempty := ⟨0, zero_mem_poleSiteFinset (by omega) hh ht₀0⟩
      refine ⟨hS, ?_⟩
      rw [abs_lt]
      constructor
      · -- Lower bound: `F(X) - ε < F_h(X)`
        have hle : poleInfConv (by omega) U t₀ X - ε / 3 ≤
            Concavity.minCost h S hS (depthDiscreteResidual (by omega) (u (N k))) X := by
          refine Finset.le_inf' hS _ fun m hm => ?_
          have hm_box : h • toEuclidean m ∈ poleBox (by omega) t₀ :=
            (mem_poleSiteFinset (by omega) hh ht₀0 m).1 hm
          have h1 := poleInfConv_le hd hc ht₀0 ht₀r X hm_box
          have h2 := (abs_lt.1 (hunif m hm_box)).1
          unfold Concavity.siteCost
          linarith
        linarith
      · -- Upper bound: `F_h(X) < F(X) + ε`
        obtain ⟨Y, hY, hFY, -⟩ := exists_isMinOn_poleBox hd hc ht₀0 ht₀r X
        let m : Site d := latticeApprox (scale d (N k)) Y
        have hm_box : h • toEuclidean m ∈ poleBox (by omega) t₀ := by
          have habs_le : ∀ j : Fin d, |(h • toEuclidean m) j| ≤ |Y j| := by
            intro j
            have hcoord : (h • toEuclidean m) j = h * (m j : ℝ) := by simp [toEuclidean]
            rw [hcoord, abs_mul, abs_of_pos hh]
            have hlat := abs_latticeApprox hRpos.le Y j
            rw [← Int.cast_abs]
            dsimp only [m]
            rw [hlat]
            have hfl : (⌊scale d (N k) * |Y j|⌋ : ℝ) ≤ scale d (N k) * |Y j| := Int.floor_le _
            dsimp [h]
            have := mul_le_mul_of_nonneg_left hfl (inv_nonneg.2 hRpos.le)
            rwa [inv_mul_cancel_left₀ hRpos.ne'] at this
          exact ⟨(habs_le i₀).trans hY.1, fun j hj => (habs_le j).trans (hY.2 j hj)⟩
        have hmS : m ∈ S := (mem_poleSiteFinset (by omega) hh ht₀0 m).2 hm_box
        have hdist_mY : dist (h • toEuclidean m) Y ≤ (d : ℝ) * h := by
          rw [dist_eq_norm]
          refine norm_le_of_abs_le hh.le fun j => ?_
          have hcoord : (h • toEuclidean m - Y) j =
              h * ((m j : ℝ) - scale d (N k) * Y j) := by
            simp only [PiLp.sub_apply, PiLp.smul_apply, toEuclidean_apply, smul_eq_mul, h]
            field_simp [hRpos.ne']
          rw [hcoord, abs_mul, abs_of_pos hh]
          have h1 := abs_latticeApprox_sub_le (scale d (N k)) Y j
          nlinarith
        have hdist_lt_η : dist (h • toEuclidean m) Y < η := by
          have h1 : h < η / (d : ℝ) := hhγ.trans_le (min_le_left _ _)
          have h2 : (d : ℝ) * h < η := by rwa [lt_div_iff₀' hd_pos] at h1
          exact hdist_mY.trans_lt h2
        have hw_close : |depthResidual (by omega) U (h • toEuclidean m) -
            depthResidual (by omega) U Y| < ε / 3 := by
          rw [← Real.dist_eq]
          exact hη_w (h • toEuclidean m) hm_box Y hY hdist_lt_η
        have hnorm_close : |‖X - h • toEuclidean m‖ ^ 2 / 2 - ‖X - Y‖ ^ 2 / 2| < ε / 3 := by
          have hX_lt : ‖X‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hX
          have hY_le : ‖Y‖ ≤ (d : ℝ) * t₀ := norm_le_of_mem_poleBox (by omega) ht₀0 hY
          have hm_le : ‖h • toEuclidean m‖ ≤ (d : ℝ) * t₀ :=
            norm_le_of_mem_poleBox (by omega) ht₀0 hm_box
          have hsum_le : ‖X - h • toEuclidean m‖ + ‖X - Y‖ ≤ 2 * (ρ + (d : ℝ) * t₀) := by
            have h1 : ‖X - h • toEuclidean m‖ ≤ ‖X‖ + ‖h • toEuclidean m‖ := norm_sub_le _ _
            have h2 : ‖X - Y‖ ≤ ‖X‖ + ‖Y‖ := norm_sub_le _ _
            linarith
          have hsub_le : |‖X - h • toEuclidean m‖ - ‖X - Y‖| ≤ dist (h • toEuclidean m) Y := by
            have h1 := abs_norm_sub_norm_le (X - h • toEuclidean m) (X - Y)
            have h2 : (X - h • toEuclidean m) - (X - Y) = -(h • toEuclidean m - Y) := by abel
            rw [h2, norm_neg, ← dist_eq_norm] at h1
            exact h1
          have hdiff_eq : ‖X - h • toEuclidean m‖ ^ 2 / 2 - ‖X - Y‖ ^ 2 / 2 =
              (‖X - h • toEuclidean m‖ + ‖X - Y‖) *
                (‖X - h • toEuclidean m‖ - ‖X - Y‖) / 2 := by ring
          rw [hdiff_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
            abs_of_nonneg (by positivity)]
          have hprod : (‖X - h • toEuclidean m‖ + ‖X - Y‖) *
              |‖X - h • toEuclidean m‖ - ‖X - Y‖| / 2 ≤
              (ρ + (d : ℝ) * t₀) * ((d : ℝ) * h) := by
            have := mul_le_mul hsum_le (hsub_le.trans hdist_mY) (abs_nonneg _) (by positivity)
            linarith
          have hhh : h < ε / (3 * ((d : ℝ) * (ρ + (d : ℝ) * t₀))) :=
            hhγ.trans_le (min_le_right _ _)
          have hlt : (ρ + (d : ℝ) * t₀) * ((d : ℝ) * h) < ε / 3 := by
            rw [lt_div_iff₀ (by positivity)] at hhh
            nlinarith
          exact hprod.trans_lt hlt
        have hcost_le : Concavity.minCost h S hS (depthDiscreteResidual (by omega) (u (N k))) X ≤
            Concavity.siteCost h (depthDiscreteResidual (by omega) (u (N k))) m X :=
          Concavity.minCost_le hmS
        have hu_m := (abs_lt.1 (hunif m hm_box)).2
        have hw_m := (abs_lt.1 hw_close).2
        have hn_m := (abs_lt.1 hnorm_close).2
        unfold Concavity.siteCost at hcost_le
        linarith
    intro X hX
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hq_lim : Tendsto (fun k => (d : ℝ) * (scale d (N k))⁻¹ ^ 2 / 8) atTop (𝓝 0) := by
      have h0 : (d : ℝ) * (0 : ℝ) ^ 2 / 8 = 0 := by ring
      rw [← h0]
      exact (tendsto_const_nhds.mul (hRinv.pow 2)).div_const 8
    filter_upwards [hR.eventually_gt_atTop 0,
      hq_lim.eventually (gt_mem_nhds (half_pos hε)),
      hF_unif (ε / 2) (half_pos hε)] with k hRpos hqk hFk
    obtain ⟨hS, hF_close⟩ := hFk X hX
    simp only [hS, ↓reduceDIte, Real.dist_eq]
    have hq_nn : 0 ≤ Concavity.halfDistSq (scale d (N k))⁻¹ X := halfDistSq_nonneg _ _
    have hq_ub : Concavity.halfDistSq (scale d (N k))⁻¹ X < ε / 2 :=
      (halfDistSq_le (inv_pos.2 hRpos) X).trans_lt hqk
    have htri := abs_sub_le
      (Concavity.minCost (scale d (N k))⁻¹
        (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
        (depthDiscreteResidual (by omega) (u (N k))) X -
        Concavity.halfDistSq (scale d (N k))⁻¹ X)
      (Concavity.minCost (scale d (N k))⁻¹
        (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
        (depthDiscreteResidual (by omega) (u (N k))) X)
      (poleInfConv (by omega) U t₀ X)
    have hsub_q : |(Concavity.minCost (scale d (N k))⁻¹
        (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
        (depthDiscreteResidual (by omega) (u (N k))) X -
        Concavity.halfDistSq (scale d (N k))⁻¹ X) -
        Concavity.minCost (scale d (N k))⁻¹
        (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
        (depthDiscreteResidual (by omega) (u (N k))) X| < ε / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hq_nn]
      exact hq_ub
    linarith
  -- Pass concavity to the pointwise limit `F` on `Metric.ball 0 ρ`.
  refine ⟨ρ, hρ, hBsub, convex_ball (0 : Space d) ρ, ?_⟩
  intro X hX Y hY a b ha hb hab
  have hXY : a • X + b • Y ∈ Metric.ball (0 : Space d) ρ :=
    convex_ball (0 : Space d) ρ hX hY ha hb hab
  set G : ℕ → Space d → ℝ := fun k Z =>
    if hS : (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀).Nonempty then
      Concavity.minCost (scale d (N k))⁻¹
        (poleSiteFinset (by omega) (scale d (N k))⁻¹ t₀) hS
        (depthDiscreteResidual (by omega) (u (N k))) Z -
      Concavity.halfDistSq (scale d (N k))⁻¹ Z
    else 0
  have hlhs : Tendsto (fun k => a * G k X + b * G k Y) atTop
      (𝓝 (a * poleInfConv (by omega) U t₀ X + b * poleInfConv (by omega) U t₀ Y)) :=
    (tendsto_const_nhds.mul (hconv X hX)).add (tendsto_const_nhds.mul (hconv Y hY))
  have hrhs : Tendsto (fun k => G k (a • X + b • Y)) atTop
      (𝓝 (poleInfConv (by omega) U t₀ (a • X + b • Y))) := hconv (a • X + b • Y) hXY
  have hev_le : ∀ᶠ k in atTop, a * G k X + b * G k Y ≤ G k (a • X + b • Y) := by
    filter_upwards [hev_conc] with k ⟨hS, hconc⟩
    simp only [G, hS, ↓reduceDIte]
    simpa [smul_eq_mul] using hconc.2 hX hY ha hb hab
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto hlhs hrhs hev_le

/-! ### Steps 2–3: nonnegativity of `F` and vanishing of `w` near the origin -/

lemma IsOdometerLimitZd.depthResidual_eq_zero_of_nonpos (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {X : Space d} (hX : X ⟨0, by omega⟩ ≤ 0) :
    depthResidual (by omega) U X = 0 := by
  unfold depthResidual
  rw [hU.depthLimit_eq_zero_of_nonpos hd hu hN hc hX, max_eq_right hX]
  ring

lemma IsOdometerLimitZd.poleInfConv_zero (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    poleInfConv (by omega) U t₀ 0 = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := poleInfConv_le hd hc ht₀0 ht₀r (0 : Space d) (zero_mem_poleBox (by omega) ht₀0)
    have h0 : depthResidual (by omega) U 0 = 0 :=
      hU.depthResidual_eq_zero_of_nonpos hd hu hN hc (by simp)
    simpa [h0] using hle
  · refine le_poleInfConv hd hc ht₀0 ht₀r (0 : Space d) fun Y hY => ?_
    have hYlt : Y ⟨0, by omega⟩ < t₀ / 3 := by
      have := (abs_le.1 hY.1).2
      linarith
    have hq := hquad Y hYlt
    have hsq : 0 ≤ (Y ⟨0, by omega⟩) ^ 2 := sq_nonneg _
    rw [zero_sub, norm_neg]
    linarith

private lemma norm_sq_eq_coord_add_erase (i₀ : Fin d) (X : Space d) :
    ‖X‖ ^ 2 = (X i₀) ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (X j) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.add_sum_erase Finset.univ (fun j => (X j) ^ 2)
    (Finset.mem_univ i₀)]

/-- **Proof of Theorem 1.2, Step 2.** Under the concavity of `F` on `Metric.ball 0 ρ` and the
quadratic lower bound of Lemma 9.7, `F ≥ 0` on a smaller open ball around the origin. -/
theorem IsOdometerLimitZd.poleInfConv_nonneg_on_ball (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ ρ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U) (hρ : 0 < ρ)
    (hconc : ConcaveOn ℝ (Metric.ball (0 : Space d) ρ) (poleInfConv (by omega) U t₀))
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ ρ ∧
      ∀ X ∈ Metric.ball (0 : Space d) r₁, 0 ≤ poleInfConv (by omega) U t₀ X := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let e₀ : Space d := toEuclidean (unitVec i₀)
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set τ : ℝ := ρ / 2
  have hτ : 0 < τ := half_pos hρ
  set P : Space d := τ • e₀
  have hP_ball : P ∈ Metric.ball (0 : Space d) ρ := by
    rw [Metric.mem_ball, dist_zero_right, show ‖P‖ = τ by
      dsimp [P, e₀]
      rw [norm_smul, Real.norm_of_nonneg hτ.le, norm_toEuclidean_unitVec, mul_one]]
    dsimp [τ]
    linarith
  -- Step 2a: `F(τ, 0) ≥ 0`.
  have hFP : 0 ≤ poleInfConv (by omega) U t₀ P := by
    refine le_poleInfConv hd hc ht₀0 ht₀r P fun Y hY => ?_
    have hYlt : Y i₀ < t₀ / 3 := by
      have := (abs_le.1 hY.1).2
      linarith
    have hq := hquad Y hYlt
    have hnorm : ‖P - Y‖ ^ 2 = (τ - Y i₀) ^ 2 + (‖Y‖ ^ 2 - (Y i₀) ^ 2) := by
      rw [norm_sq_eq_coord_add_erase i₀ (P - Y), norm_sq_eq_coord_add_erase i₀ Y]
      have hPi0 : (P - Y) i₀ = τ - Y i₀ := by simp [P, e₀, unitVec]
      have hPne : ∀ j ∈ Finset.univ.erase i₀, ((P - Y) j) ^ 2 = (Y j) ^ 2 := by
        intro j hj
        have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
        have hPj : P j = 0 := by simp [P, e₀, unitVec, Pi.single_eq_of_ne hji]
        simp only [PiLp.sub_apply, hPj, zero_sub, neg_sq]
      rw [hPi0, Finset.sum_congr rfl hPne]
      ring
    have hsq : 0 ≤ (τ - Y i₀) ^ 2 := sq_nonneg _
    rw [hnorm]
    linarith
  -- Step 2b: `F(-τ, z) ≥ 0` on a small transverse cube in `{t = -τ}`.
  set δ : ℝ := min (ρ / (2 * (d : ℝ))) (τ ^ 2 / (2 * (d : ℝ) ^ 2 * t₀))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hFQ_ball : ∀ Q : Space d, Q i₀ = -τ → (∀ j : Fin d, j ≠ i₀ → |Q j| ≤ δ) →
      Q ∈ Metric.ball (0 : Space d) ρ ∧ 0 ≤ poleInfConv (by omega) U t₀ Q := by
    intro Q hQi₀ hQz
    have hQball : Q ∈ Metric.ball (0 : Space d) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hδ1 : δ ≤ ρ / (2 * (d : ℝ)) := min_le_left _ _
      have hsq_lt : ‖Q‖ ^ 2 < ρ ^ 2 := by
        rw [norm_sq_eq_coord_add_erase i₀ Q, hQi₀, neg_sq]
        have hsum_le : ∑ j ∈ Finset.univ.erase i₀, (Q j) ^ 2 ≤ (d : ℝ) * δ ^ 2 := by
          calc ∑ j ∈ Finset.univ.erase i₀, (Q j) ^ 2
              ≤ ∑ _j ∈ Finset.univ.erase i₀, δ ^ 2 := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [← sq_abs (Q j)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hQz j (Finset.ne_of_mem_erase hj)) 2
            _ = ((Finset.univ.erase i₀).card : ℝ) * δ ^ 2 := by simp
            _ ≤ (d : ℝ) * δ ^ 2 := by
                have hcard : (Finset.univ.erase i₀).card ≤ d := by simp
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (sq_nonneg δ)
        have hdδ : (d : ℝ) * δ ^ 2 ≤ ρ ^ 2 / (4 * (d : ℝ)) := by
          have h1 : δ ^ 2 ≤ (ρ / (2 * (d : ℝ))) ^ 2 := pow_le_pow_left₀ hδ.le hδ1 2
          have h2 : (d : ℝ) * (ρ / (2 * (d : ℝ))) ^ 2 = ρ ^ 2 / (4 * (d : ℝ)) := by
            field_simp
            ring
          nlinarith
        have h4d : ρ ^ 2 / (4 * (d : ℝ)) ≤ ρ ^ 2 / 4 := by
          have h1 : (4 : ℝ) ≤ 4 * (d : ℝ) := by linarith
          exact div_le_div_of_nonneg_left (sq_nonneg ρ) (by norm_num) h1
        have hτ2 : τ ^ 2 = ρ ^ 2 / 4 := by dsimp [τ]; ring
        nlinarith
      nlinarith [norm_nonneg Q]
    refine ⟨hQball, le_poleInfConv hd hc ht₀0 ht₀r Q fun Y hY => ?_⟩
    by_cases hYt : Y i₀ ≤ 0
    · have hw0 : depthResidual (by omega) U Y = 0 :=
        hU.depthResidual_eq_zero_of_nonpos hd hu hN hc hYt
      rw [hw0, zero_add]
      positivity
    · push Not at hYt
      have hYlt : Y i₀ < t₀ / 3 := by
        have := (abs_le.1 hY.1).2
        linarith
      have hq := hquad Y hYlt
      have hnorm : ‖Q - Y‖ ^ 2 =
          (-τ - Y i₀) ^ 2 + ∑ j ∈ Finset.univ.erase i₀, (Q j) ^ 2 -
            2 * ∑ j ∈ Finset.univ.erase i₀, Q j * Y j + (‖Y‖ ^ 2 - (Y i₀) ^ 2) := by
        rw [norm_sq_eq_coord_add_erase i₀ (Q - Y), norm_sq_eq_coord_add_erase i₀ Y]
        have h0 : (Q - Y) i₀ = -τ - Y i₀ := by simp [PiLp.sub_apply, hQi₀]
        have hexp : ∑ j ∈ Finset.univ.erase i₀, ((Q - Y) j) ^ 2 =
            ∑ j ∈ Finset.univ.erase i₀, (Q j) ^ 2 -
              2 * ∑ j ∈ Finset.univ.erase i₀, Q j * Y j +
              ∑ j ∈ Finset.univ.erase i₀, (Y j) ^ 2 := by
          have h : ∀ j ∈ Finset.univ.erase i₀,
              ((Q - Y) j) ^ 2 = (Q j) ^ 2 - 2 * (Q j * Y j) + (Y j) ^ 2 := by
            intro j _
            simp only [PiLp.sub_apply]
            ring
          rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
        rw [h0, hexp]
        ring
      have hcross : ∑ j ∈ Finset.univ.erase i₀, Q j * Y j ≤ τ ^ 2 / 2 := by
        calc ∑ j ∈ Finset.univ.erase i₀, Q j * Y j
            ≤ ∑ j ∈ Finset.univ.erase i₀, |Q j * Y j| :=
              Finset.sum_le_sum fun j _ => le_abs_self _
          _ ≤ ∑ _j ∈ Finset.univ.erase i₀, δ * ((d : ℝ) * t₀) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [abs_mul]
              have hYj : |Y j| ≤ (d : ℝ) * t₀ :=
                (abs_coord_le_of_mem_poleBox (by omega) ht₀0 hY j).trans
                  (mul_le_mul_of_nonneg_right (sqrt_nat_le_self d) ht₀0.le)
              exact mul_le_mul (hQz j (Finset.ne_of_mem_erase hj)) hYj (abs_nonneg _) hδ.le
          _ = ((Finset.univ.erase i₀).card : ℝ) * (δ * ((d : ℝ) * t₀)) := by simp
          _ ≤ (d : ℝ) * (δ * ((d : ℝ) * t₀)) := by
              have hcard : (Finset.univ.erase i₀).card ≤ d := by simp
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ ≤ τ ^ 2 / 2 := by
              have hδ2 : δ ≤ τ ^ 2 / (2 * (d : ℝ) ^ 2 * t₀) := min_le_right _ _
              have hmul : (d : ℝ) * (δ * ((d : ℝ) * t₀)) = ((d : ℝ) ^ 2 * t₀) * δ := by ring
              rw [hmul]
              have h1 := mul_le_mul_of_nonneg_left hδ2 (by positivity : 0 ≤ (d : ℝ) ^ 2 * t₀)
              have h2 : (d : ℝ) ^ 2 * t₀ * (τ ^ 2 / (2 * (d : ℝ) ^ 2 * t₀)) = τ ^ 2 / 2 := by
                field_simp
              linarith
      have hQsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase i₀, (Q j) ^ 2 :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hfirst : τ ^ 2 ≤ (-τ - Y i₀) ^ 2 := by nlinarith
      rw [hnorm]
      linarith
  -- Step 2c: convex combination between `P = (τ, 0)` and `Q ∈ {-τ} × [-δ, δ]^{d-1}`.
  set r₁ : ℝ := min (τ / 2) (δ / 4)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_le : r₁ ≤ ρ := by
    have : r₁ ≤ τ / 2 := min_le_left _ _
    dsimp [τ] at this
    linarith
  refine ⟨r₁, hr₁, hr₁_le, fun X hX => ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hX
  have hXcoord : ∀ j : Fin d, |X j| < r₁ := fun j => by
    have h1 : ‖X j‖ ≤ ‖X‖ := PiLp.norm_apply_le X j
    rw [Real.norm_eq_abs] at h1
    exact h1.trans_lt hX
  have hXi₀ : |X i₀| < τ / 2 := (hXcoord i₀).trans_le (min_le_left _ _)
  set a : ℝ := (τ + X i₀) / (2 * τ)
  set b : ℝ := (τ - X i₀) / (2 * τ)
  have ha_gt : 1 / 4 < a := by
    dsimp [a]
    rw [lt_div_iff₀ (by positivity)]
    linarith [(abs_lt.1 hXi₀).1]
  have hb_gt : 1 / 4 < b := by
    dsimp [b]
    rw [lt_div_iff₀ (by positivity)]
    linarith [(abs_lt.1 hXi₀).2]
  have ha_nn : 0 ≤ a := by linarith
  have hb_pos : 0 < b := by linarith
  have hab : a + b = 1 := by dsimp [a, b]; field_simp; ring
  let Q : Space d := b⁻¹ • (X - a • P)
  have hQi₀ : Q i₀ = -τ := by
    have hPi₀ : P i₀ = τ := by simp [P, e₀, unitVec]
    have hQ0 : Q i₀ = b⁻¹ * (X i₀ - a * τ) := by simp [Q, hPi₀]
    have hsub_ne : τ - X i₀ ≠ 0 := by linarith [(abs_lt.1 hXi₀).2]
    rw [hQ0]
    dsimp [a, b]
    field_simp [hsub_ne]
    ring
  have hQz : ∀ j : Fin d, j ≠ i₀ → |Q j| ≤ δ := by
    intro j hj
    have hPj : P j = 0 := by simp [P, e₀, unitVec, Pi.single_eq_of_ne hj]
    have hQj : Q j = b⁻¹ * X j := by simp [Q, hPj]
    rw [hQj, abs_mul, abs_of_pos (inv_pos.2 hb_pos)]
    have hXj : |X j| < δ / 4 := (hXcoord j).trans_le (min_le_right _ _)
    have hinv : b⁻¹ < 4 := by
      rw [inv_lt_comm₀ hb_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h1 : b⁻¹ * |X j| ≤ 4 * (δ / 4) :=
      mul_le_mul hinv.le hXj.le (abs_nonneg _) (by norm_num)
    linarith
  obtain ⟨hQball, hFQ⟩ := hFQ_ball Q hQi₀ hQz
  have hcomb : a • P + b • Q = X := by
    dsimp [Q]
    rw [smul_inv_smul₀ hb_pos.ne']
    abel
  have hle := hconc.2 hP_ball hQball ha_nn hb_pos.le hab
  rw [hcomb] at hle
  simp only [smul_eq_mul] at hle
  have hnn : 0 ≤ a * poleInfConv (by omega) U t₀ P + b * poleInfConv (by omega) U t₀ Q :=
    add_nonneg (mul_nonneg ha_nn hFP) (mul_nonneg hb_pos.le hFQ)
  exact hnn.trans hle

/-- **Proof of Theorem 1.2, Step 3.** On the ball where `F ≥ 0` and `F` is concave, `F = 0` and
hence `w = 0`. -/
theorem IsOdometerLimitZd.depthResidual_eq_zero_on_ball (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ ρ r₁ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hr₁_le : r₁ ≤ ρ)
    (hconc : ConcaveOn ℝ (Metric.ball (0 : Space d) ρ) (poleInfConv (by omega) U t₀))
    (hFnn : ∀ X ∈ Metric.ball (0 : Space d) r₁, 0 ≤ poleInfConv (by omega) U t₀ X)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    ∀ X ∈ Metric.ball (0 : Space d) r₁, depthResidual (by omega) U X = 0 := by
  have hF0 : poleInfConv (by omega) U t₀ 0 = 0 :=
    hU.poleInfConv_zero hd hu hN hc ht₀0 ht₀r hquad
  have hFzero : ∀ X ∈ Metric.ball (0 : Space d) r₁, poleInfConv (by omega) U t₀ X = 0 := by
    intro X hX
    have hnegX : -X ∈ Metric.ball (0 : Space d) r₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hX
    have hXρ : X ∈ Metric.ball (0 : Space d) ρ := Metric.ball_subset_ball hr₁_le hX
    have hnegXρ : -X ∈ Metric.ball (0 : Space d) ρ := Metric.ball_subset_ball hr₁_le hnegX
    have hmid := hconc.2 hXρ hnegXρ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hsum0 : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • (-X) = 0 := by module
    rw [hsum0, hF0] at hmid
    simp only [smul_eq_mul] at hmid
    linarith [hFnn X hX, hFnn (-X) hnegX]
  intro X hX
  obtain ⟨Y, hY, hFX, -⟩ := exists_isMinOn_poleBox hd hc ht₀0 ht₀r X
  have hFX0 : depthResidual (by omega) U Y + ‖X - Y‖ ^ 2 / 2 = 0 := by
    rw [← hFX, hFzero X hX]
  have hYX : Y = X := by
    by_contra hne
    have hdist_pos : 0 < ‖Y - X‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hXnorm : ‖X‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hX
    set s : ℝ := min (1 / 2) ((r₁ - ‖X‖) / (2 * ‖Y - X‖))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos (sub_pos.2 hXnorm) (by positivity))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    have hs_le_r : s ≤ (r₁ - ‖X‖) / (2 * ‖Y - X‖) := min_le_right _ _
    let X' : Space d := X + s • (Y - X)
    have hX'ball : X' ∈ Metric.ball (0 : Space d) r₁ := by
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖X'‖ ≤ ‖X‖ + s * ‖Y - X‖ := by
        calc ‖X + s • (Y - X)‖ ≤ ‖X‖ + ‖s • (Y - X)‖ := norm_add_le _ _
          _ = ‖X‖ + s * ‖Y - X‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      have hs_mul : s * ‖Y - X‖ ≤ (r₁ - ‖X‖) / 2 := by
        have h1 := mul_le_mul_of_nonneg_right hs_le_r hdist_pos.le
        have h2 : (r₁ - ‖X‖) / (2 * ‖Y - X‖) * ‖Y - X‖ = (r₁ - ‖X‖) / 2 := by
          field_simp
        linarith
      linarith
    have hle0 : 0 ≤ depthResidual (by omega) U Y + ‖X' - Y‖ ^ 2 / 2 := by
      rw [← hFzero X' hX'ball]
      exact poleInfConv_le hd hc ht₀0 ht₀r X' hY
    have hsub_eq : X' - Y = (1 - s) • (X - Y) := by dsimp [X']; module
    have hnorm_lt : ‖X' - Y‖ ^ 2 < ‖X - Y‖ ^ 2 := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by linarith), mul_pow]
      have hsq_pos : 0 < ‖X - Y‖ ^ 2 := by
        rw [norm_sub_rev]
        positivity
      have h1s : (1 - s) ^ 2 < 1 := by nlinarith
      nlinarith
    linarith
  subst hYX
  simpa using hFX0

/-- **Proof of Theorem 1.2, Steps 1–3 (collar).** Assuming the quadratic lower bound of Lemma 9.7
on `{t < t₀ / 3}`, there is `ε ∈ (0, r_K)` such that `w = 0` on `{|t| < ε, |z| < ε}`. -/
theorem IsOdometerLimitZd.exists_depthResidual_eq_zero_collar (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    ∃ ε : ℝ, 0 < ε ∧ ε < poleRadius (by omega) U ∧
      ∀ X : Space d, |X ⟨0, by omega⟩| < ε →
        (∀ j : Fin d, j ≠ ⟨0, by omega⟩ → |X j| < ε) →
        depthResidual (by omega) U X = 0 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  obtain ⟨ρ, hρ, hBsub, hconc⟩ := hU.concaveOn_poleInfConv hd hu hN hc ht₀0 ht₀r hquad
  obtain ⟨r₁, hr₁, hr₁_le, hFnn⟩ :=
    hU.poleInfConv_nonneg_on_ball hd hu hN hc ht₀0 ht₀r hρ hconc hquad
  have hw0 := hU.depthResidual_eq_zero_on_ball hd hu hN hc ht₀0 ht₀r hr₁_le hconc hFnn hquad
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  -- Note `ρ ≤ t₀ / 4 < r_K`, so `r₁ / d < r_K`.
  have hρ_le : ρ ≤ t₀ / 4 := by
    by_contra hlt
    push Not at hlt
    set Z : Space d := ((t₀ / 4 + ρ) / 2) • toEuclidean (unitVec i₀)
    have hZball : Z ∈ Metric.ball (0 : Space d) ρ := by
      rw [Metric.mem_ball, dist_zero_right]
      have hpos : 0 < (t₀ / 4 + ρ) / 2 := by linarith
      rw [show ‖Z‖ = (t₀ / 4 + ρ) / 2 by
        dsimp [Z]
        rw [norm_smul, Real.norm_of_nonneg hpos.le, norm_toEuclidean_unitVec, mul_one]]
      linarith
    have hZbox := hBsub hZball
    have hZcoord : Z i₀ = (t₀ / 4 + ρ) / 2 := by simp [Z, unitVec]
    have h1 := (abs_le.1 hZbox.1).2
    have h2 : Z ⟨0, by omega⟩ = (t₀ / 4 + ρ) / 2 := hZcoord
    linarith
  set ε : ℝ := r₁ / (d : ℝ)
  have hε : 0 < ε := by positivity
  have hεr : ε < poleRadius (by omega) U := by
    have h1 : ε < r₁ := by
      dsimp [ε]
      rw [div_lt_iff₀ hd_pos]
      nlinarith
    linarith
  refine ⟨ε, hε, hεr, fun X hXt hXz => hw0 X ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have hcoord : ∀ j : Fin d, |X j| < ε := fun j => by
    by_cases hj : j = i₀
    · subst hj; exact hXt
    · exact hXz j hj
  have hsq : ‖X‖ ^ 2 < r₁ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ j : Fin d, (X j) ^ 2
        < ∑ _j : Fin d, ε ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty ⟨i₀, Finset.mem_univ i₀⟩ fun j _ => ?_
          rw [← sq_abs (X j)]
          exact pow_lt_pow_left₀ (hcoord j) (abs_nonneg _) (by norm_num)
      _ = (d : ℝ) * ε ^ 2 := by simp
      _ = r₁ ^ 2 / (d : ℝ) := by dsimp [ε]; field_simp
      _ < r₁ ^ 2 := by
          rw [div_lt_iff₀ hd_pos]
          nlinarith
  nlinarith [norm_nonneg X]

/-! ### Step 4: flat poles at `± r_K e_i` and non-ball limit shape -/

/-- The collar `w = 0` on `{|t| < ε, |z| < ε}` is `HasFlatPole d U r_K ε 0 1`. -/
lemma hasFlatPole_zero_one_of_collar (hd : 2 ≤ d) {U : Space d → ℝ} {ε : ℝ}
    (hcollar : ∀ Y : Space d, |Y ⟨0, by omega⟩| < ε →
      (∀ j : Fin d, j ≠ ⟨0, by omega⟩ → |Y j| < ε) →
      depthResidual (by omega) U Y = 0) :
    HasFlatPole d U (poleRadius (by omega) U) ε ⟨0, by omega⟩ 1 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set r : ℝ := poleRadius (by omega) U
  intro X hXt hXz
  let Y : Space d := reflectSpace i₀ r X
  have hYt : |Y i₀| < ε := by
    simpa [Y, reflectSpace_apply_self, one_mul] using hXt
  have hYz : ∀ j : Fin d, j ≠ i₀ → |Y j| < ε := fun j hj => by
    rw [reflectSpace_apply_of_ne i₀ r X hj]
    exact hXz j hj
  have hw0 : depthResidual (by omega) U Y = 0 := hcollar Y hYt hYz
  have hUX : depthLimit (by omega) U Y = U X := by
    dsimp only [depthLimit, Y, i₀, r]
    rw [reflectSpace_reflectSpace]
  have hYi₀ : Y i₀ = r - 1 * X i₀ := by simp [Y, reflectSpace_apply_self]
  unfold depthResidual at hw0
  rw [hUX, show Y ⟨0, by omega⟩ = Y i₀ from rfl, hYi₀] at hw0
  linarith

/-- By Lemma 9.3(c) (signed permutation symmetry of `U`), `HasFlatPole` at `r e_1` transfers to
every pole `± r e_i` when `ε < r`. -/
theorem IsOdometerLimitZd.hasFlatPole_of_zero_one (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {r ε : ℝ} (hεr : ε < r)
    (h01 : HasFlatPole d U r ε ⟨0, by omega⟩ 1) (i : Fin d) :
    HasFlatPole d U r ε i 1 ∧ HasFlatPole d U r ε i (-1) := by
  let i₀ : Fin d := ⟨0, by omega⟩
  have hunit : ∀ sgn : ℤˣ, HasFlatPole d U r ε i ((sgn : ℤ) : ℝ) := by
    intro sgn X hXt hXz
    have hX0 : X ≠ 0 := by
      intro h0
      subst h0
      simp only [PiLp.zero_apply, mul_zero, sub_zero] at hXt
      have hr : |r| < ε := hXt
      have hle : r ≤ |r| := le_abs_self r
      linarith
    let σ : Equiv.Perm (Fin d) := Equiv.swap i₀ i
    let μ : Fin d → ℤˣ := fun j => if j = i₀ then sgn else 1
    let Z : Space d := signedPermSpace σ μ X
    have hZi₀ : Z i₀ = ((sgn : ℤ) : ℝ) * X i := by
      simp [Z, signedPermSpace_apply, μ, σ]
    have hZt : |r - 1 * Z i₀| < ε := by
      rw [one_mul, hZi₀]
      exact hXt
    have hZz : ∀ j : Fin d, j ≠ i₀ → |Z j| < ε := by
      intro j hj
      have hσj : σ j ≠ i := by
        intro heq
        apply hj
        exact σ.injective (by simpa [σ] using heq)
      have hZj : Z j = X (σ j) := by
        simp [Z, signedPermSpace_apply, μ, hj]
      rw [hZj]
      exact hXz (σ j) hσj
    have hUZ := h01 Z hZt hZz
    have hsymm : U Z = U X :=
      hU.comp_signedPermSpace (by omega) hu hN.tendsto_atTop hc σ μ hX0
    rw [← hsymm, hUZ, one_mul, hZi₀]
  exact ⟨by simpa using hunit 1, by simpa using hunit (-1)⟩

/-- **Proof of Theorem 1.2, Step 4 (flat poles).** Assuming the quadratic lower bound of Lemma 9.7
on `{t < t₀ / 3}`, there is `ε > 0` such that `U` has a flat pole of radius `ε` at every
`± r_K e_i`, where `r_K = poleRadius`. -/
theorem IsOdometerLimitZd.exists_hasFlatPole_of_quad (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d,
      HasFlatPole d U (poleRadius (by omega) U) ε i 1 ∧
        HasFlatPole d U (poleRadius (by omega) U) ε i (-1) := by
  obtain ⟨ε, hε, hεr, hcollar⟩ :=
    hU.exists_depthResidual_eq_zero_collar hd hu hN hc ht₀0 ht₀r hquad
  have h01 := hasFlatPole_zero_one_of_collar hd hcollar
  exact ⟨ε, hε, fun i => hU.hasFlatPole_of_zero_one hd hu hN hc hεr h01 i⟩

/-- **Proof of Theorem 1.2, Step 4 (non-ball).** Because `U` has a flat pole at `r_K e_1`,
`closure {X | 0 < U X}` meets the supporting hyperplane `{X_1 = r_K}` in a relatively open subset
(in particular, in at least two distinct points), so it is not a closed Euclidean ball. -/
theorem IsOdometerLimitZd.closure_pos_ne_closedBall_of_hasFlatPole (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {ε : ℝ} (hε : 0 < ε)
    (h01 : HasFlatPole d U (poleRadius (by omega) U) ε ⟨0, by omega⟩ 1)
    (c : Space d) (b : ℝ) :
    closure {X : Space d | 0 < U X} ≠ Metric.closedBall c b := by
  intro hEq
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := by
    intro h
    have : (1 : ℕ) = 0 := congrArg Fin.val h
    omega
  set r : ℝ := poleRadius (by omega) U
  let e₀ : Space d := toEuclidean (unitVec i₀)
  let e₁ : Space d := toEuclidean (unitVec i₁)
  -- Any point on `{Z i₀ = r}` with transverse coordinates `< ε` lies in `closure {0 < U}`.
  have hmem_closure : ∀ Z : Space d, Z i₀ = r → (∀ j : Fin d, j ≠ i₀ → |Z j| < ε) →
      Z ∈ closure {X : Space d | 0 < U X} := by
    intro Z hZi₀ hZz
    rw [Metric.mem_closure_iff]
    intro η hη
    set t : ℝ := min (ε / 2) (η / 2)
    have ht : 0 < t := lt_min (half_pos hε) (half_pos hη)
    have ht_ε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have ht_η : t < η := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hη)
    let X : Space d := Z - t • e₀
    refine ⟨X, ?_, ?_⟩
    · have hXi₀ : X i₀ = r - t := by simp [X, e₀, unitVec, hZi₀]
      have hXt : |r - 1 * X i₀| < ε := by
        rw [one_mul, hXi₀, sub_sub_cancel, abs_of_pos ht]
        exact ht_ε
      have hXz : ∀ j : Fin d, j ≠ i₀ → |X j| < ε := fun j hj => by
        have hXj : X j = Z j := by simp [X, e₀, unitVec, Pi.single_eq_of_ne hj]
        rw [hXj]
        exact hZz j hj
      have hUX := h01 X hXt hXz
      change 0 < U X
      rw [hUX, one_mul, hXi₀, sub_sub_cancel, max_eq_left ht.le]
      have hd1 : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      positivity
    · rw [dist_eq_norm, show Z - X = t • e₀ by dsimp [X]; abel, norm_smul,
        Real.norm_of_nonneg ht.le, show ‖e₀‖ = 1 from norm_toEuclidean_unitVec i₀, mul_one]
      exact ht_η
  -- Two distinct points on the flat face `{X i₀ = r}`.
  let P : Space d := r • e₀
  let Q : Space d := r • e₀ + (ε / 2) • e₁
  have hP_mem : P ∈ Metric.closedBall c b := by
    rw [← hEq]
    refine hmem_closure P (by simp [P, e₀, unitVec]) fun j hj => ?_
    have hPj : P j = 0 := by simp [P, e₀, unitVec, Pi.single_eq_of_ne hj]
    rw [hPj, abs_zero]
    exact hε
  have hQ_mem : Q ∈ Metric.closedBall c b := by
    rw [← hEq]
    refine hmem_closure Q
      (by simp [Q, e₀, e₁, unitVec, Pi.single_eq_of_ne hi₁₀.symm]) fun j hj => ?_
    by_cases hj1 : j = i₁
    · subst hj1
      have hQ1 : Q i₁ = ε / 2 := by
        simp [Q, e₀, e₁, unitVec, Pi.single_eq_of_ne hi₁₀]
      rw [hQ1, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    · have hQj : Q j = 0 := by
        simp [Q, e₀, e₁, unitVec, Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj1]
      rw [hQj, abs_zero]
      exact hε
  have hb_nn : 0 ≤ b := dist_nonneg.trans (Metric.mem_closedBall.1 hP_mem)
  -- The extreme point `c + b e₀` lies in `closedBall c b = K`, so `c i₀ + b ≤ r`.
  have hM_mem : c + b • e₀ ∈ Metric.closedBall c b := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hb_nn, show ‖e₀‖ = 1 from norm_toEuclidean_unitVec i₀, mul_one]
  have hcb_le : c i₀ + b ≤ r := by
    rw [← hEq] at hM_mem
    have hle := hU.coord_le_poleRadius hd hu hN hc hM_mem
    simpa [e₀, unitVec, r, i₀] using hle
  -- Any point `Z ∈ closedBall c b` with `Z i₀ = r` must satisfy `Z i₁ = c i₁`.
  have huniq_i1 : ∀ Z : Space d, Z ∈ Metric.closedBall c b → Z i₀ = r → Z i₁ = c i₁ := by
    intro Z hZ hZi₀
    have hnorm_le : ‖Z - c‖ ≤ b := by simpa [Metric.mem_closedBall, dist_eq_norm] using hZ
    have hcoord0 : r - c i₀ ≤ b := by
      have h1 : ‖(Z - c) i₀‖ ≤ ‖Z - c‖ := PiLp.norm_apply_le (Z - c) i₀
      rw [PiLp.sub_apply, hZi₀, Real.norm_eq_abs] at h1
      exact (le_abs_self _).trans (h1.trans hnorm_le)
    have hrc : r - c i₀ = b := by linarith
    have hsq_le : ‖Z - c‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    rw [norm_sq_eq_coord_add_erase i₀ (Z - c)] at hsq_le
    have h0eq : ((Z - c) i₀) ^ 2 = b ^ 2 := by
      simp only [PiLp.sub_apply, hZi₀, hrc]
    have hsum_le : ∑ j ∈ Finset.univ.erase i₀, ((Z - c) j) ^ 2 ≤ 0 := by linarith
    have hi1_mem : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.2 ⟨hi₁₀, Finset.mem_univ i₁⟩
    have hterm_le : ((Z - c) i₁) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ((Z - c) j)) hi1_mem).trans hsum_le
    have hterm_eq : (Z i₁ - c i₁) ^ 2 = 0 := by
      have : ((Z - c) i₁) ^ 2 = 0 := le_antisymm hterm_le (sq_nonneg _)
      simpa [PiLp.sub_apply] using this
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hterm_eq)
  have hPi1 : P i₁ = c i₁ := huniq_i1 P hP_mem (by simp [P, e₀, unitVec])
  have hQi1 : Q i₁ = c i₁ :=
    huniq_i1 Q hQ_mem (by simp [Q, e₀, e₁, unitVec, Pi.single_eq_of_ne hi₁₀.symm])
  have hP0 : P i₁ = 0 := by simp [P, e₀, unitVec, Pi.single_eq_of_ne hi₁₀]
  have hQε : Q i₁ = ε / 2 := by simp [Q, e₀, e₁, unitVec, Pi.single_eq_of_ne hi₁₀]
  linarith

/-- **Proof of Theorem 1.2, Steps 1–4.** Assuming the quadratic lower bound of Lemma 9.7 on
`{t < t₀ / 3}`, `U` has flat poles at all `2d` points `± r_K e_i` (with `r_K = poleRadius`),
and `closure {X | 0 < U X}` is not a closed Euclidean ball. -/
theorem IsOdometerLimitZd.exists_hasFlatPole_and_ne_closedBall_of_quad (hd : 2 ≤ d)
    {u : ℕ → Site d → ℕ} (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {N : ℕ → ℕ} (hN : StrictMono N) {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ)
    {t₀ : ℝ} (ht₀0 : 0 < t₀) (ht₀r : t₀ < poleRadius (by omega) U)
    (hquad : ∀ X : Space d, X ⟨0, by omega⟩ < t₀ / 3 →
      -(‖X‖ ^ 2 - (X ⟨0, by omega⟩) ^ 2) / 2 ≤ depthResidual (by omega) U X) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d,
        HasFlatPole d U (poleRadius (by omega) U) ε i 1 ∧
          HasFlatPole d U (poleRadius (by omega) U) ε i (-1)) ∧
      ∀ (c : Space d) (b : ℝ), closure {X : Space d | 0 < U X} ≠ Metric.closedBall c b := by
  obtain ⟨ε, hε, hpoles⟩ := hU.exists_hasFlatPole_of_quad hd hu hN hc ht₀0 ht₀r hquad
  exact ⟨⟨ε, hε, hpoles⟩, fun c b =>
    hU.closure_pos_ne_closedBall_of_hasFlatPole hd hu hN hc hε (hpoles ⟨0, by omega⟩).1 c b⟩

end SandpileBall
