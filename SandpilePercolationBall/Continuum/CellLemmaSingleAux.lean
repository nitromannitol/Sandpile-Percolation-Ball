import SandpilePercolationBall.Continuum.CellLemmaNewton
import SandpilePercolationBall.Continuum.CellLemmaHessian
import SandpilePercolationBall.Continuum.CellLemmaMollify

/-!
# Ingredients of the cell estimates for one function

Let `v` be a `C³` function on `ℝ^d`, `d ≥ 2`, with `|a Δ v| ≤ M` on the `r₀`-neighbourhood `T`
of a compact set `J`. This file collects the estimates behind the cell lemma for one function.

* `exists_norm_fderiv_le`, `exists_integral_norm_hessian_le`: if moreover `|v| ≤ η` and
  `∫_T |a Δ v| ≤ η` with `η` small, then `‖Dv‖` is small on the `r₀ / 2`-neighbourhood of `J`
  and `∫ ‖D²v‖` is small on the closed `r₀ / 4`-neighbourhood of `J`. The first statement is the
  interior gradient bound `norm_fderiv_le_of_laplacian` at a small scale; the second one combines
  the `L²` Hessian bound `exists_integral_hessianSq_le` with `‖D²v‖ ≤ (‖D²v‖_F² + t²) / (2t)`.
* `isNearAffine_mollifiedSlope`: on a ball `B̄_{2h}(X₀)`, `v` is close to the affine function
  `v_h(X₀) + Dv_h(X₀)(X - X₀)`, where `v_h` is the mollification at scale `h`, as soon as the
  mass of `a Δ v` on `B_{4h}(X₀)` and the integral of `‖D²v‖` around `X₀` are small. The first
  smallness bounds `v - v_h` (`abs_mollify_sub_le_of_laplacian`), the second one bounds
  `D²v_h`, an average of `D²v`.
* `sum_abs_mollifiedSlope_sub_le`: the slopes `Dv_h` at two nearby points differ by at most the
  distance times an average of `‖D²v‖`.
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ}

/-- `w` is within `t` of an affine function with slope `s` (in coordinates) on `B̄_r(X)`. -/
def IsNearAffine (w : Space d → ℝ) (X : Space d) (r t : ℝ) (s : Fin d → ℝ) : Prop :=
  ∃ c : ℝ, ∀ Y ∈ closedBall X r, |w Y - c - ∑ l, s l * (Y l - X l)| ≤ t

/-- The coordinates `D v_h(X)(e_l)` of the gradient of the mollification of `v` at scale `h`. -/
noncomputable def mollifiedSlope (v : Space d → ℝ) (h : ℝ) (X : Space d) (l : Fin d) : ℝ :=
  fderiv ℝ (mollify volume h v) X (EuclideanSpace.single l 1)

/-! ### Scalar inequalities -/

private lemma scalar_gradient {C M a ρ η G : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 < a)
    (hρ : 0 < ρ) (hρ' : ρ * (8 * (C + 1) * (M + 1)) ≤ G * a) (hη0 : 0 ≤ η)
    (hη : η * (2 * (C + 1)) ≤ G * ρ) :
    C * (η + 4 / a * M * ρ ^ 2) / ρ + 2 / a * M * ρ ≤ G := by
  have e : C * (η + 4 / a * M * ρ ^ 2) / ρ + 2 / a * M * ρ =
      (C * η * a + (4 * C + 2) * M * ρ ^ 2) / (a * ρ) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (mul_pos ha hρ)]
  have h1 : C * η * a ≤ G * a * ρ / 2 := by
    have : C * η ≤ G * ρ / 2 := by
      have : C * η ≤ (C + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη0
      linarith
    calc C * η * a ≤ G * ρ / 2 * a := mul_le_mul_of_nonneg_right this ha.le
      _ = G * a * ρ / 2 := by ring
  have h2 : (4 * C + 2) * M * ρ ^ 2 ≤ G * a * ρ / 2 := by
    have hk : (4 * C + 2) * M ≤ 8 * (C + 1) * (M + 1) / 2 := by
      have : 0 ≤ 4 * C * 1 + 2 * 1 + 2 * M := by positivity
      nlinarith [mul_nonneg hC hM]
    calc (4 * C + 2) * M * ρ ^ 2 ≤ 8 * (C + 1) * (M + 1) / 2 * ρ ^ 2 :=
          mul_le_mul_of_nonneg_right hk (sq_nonneg _)
      _ = ρ * (ρ * (8 * (C + 1) * (M + 1))) / 2 := by ring
      _ ≤ ρ * (G * a) / 2 := by gcongr
      _ = G * a * ρ / 2 := by ring
  linarith

/-! ### Smallness of the gradient and of the Hessian -/

/-- **Small gradient.** If `|a Δ v| ≤ M` on `T`, `B_{ρ₀}(X) ⊆ T` for `X ∈ S`, then for every
`G > 0` there is `η > 0` such that `|v| ≤ η` on `T` implies `‖Dv‖ ≤ G` on `S`. -/
theorem exists_norm_fderiv_le (hd : 2 ≤ d) (ha : 0 < a) (hM : 0 ≤ M)
    {S T : Set (Space d)} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hST : ∀ X ∈ S, ball X ρ₀ ⊆ T) {G : ℝ}
    (hG : 0 < G) :
    ∃ η > 0, ∀ v : Space d → ℝ, ContDiff ℝ 2 v → (∀ X ∈ T, |a * Δ v X| ≤ M) →
      (∀ X ∈ T, |v X| ≤ η) → ∀ X ∈ S, ‖fderiv ℝ v X‖ ≤ G := by
  set C := harmonicDerivConst d 1
  have hC : 0 ≤ C := harmonicDerivConst_nonneg d 1
  set ρ := min ρ₀ (G * a / (8 * (C + 1) * (M + 1)))
  have hρ : 0 < ρ := lt_min hρ₀ (by positivity)
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρ' : ρ * (8 * (C + 1) * (M + 1)) ≤ G * a :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  refine ⟨G * ρ / (2 * (C + 1)), by positivity, fun v hv hMv hηv X hX => ?_⟩
  have hball : ball X ρ ⊆ T := (ball_subset_ball hρρ₀).trans (hST X hX)
  refine (norm_fderiv_le_of_laplacian hd ha hv hρ (fun Y hY => hMv Y (hball hY))
    (fun Y hY => hηv Y (hball hY))).trans ?_
  exact scalar_gradient hC hM ha hρ hρ' (by positivity)
    ((div_mul_cancel₀ _ (by positivity)).le)

/-- The pointwise inequality `‖D²v‖ ≤ (∑ᵢⱼ (∂ᵢ∂ⱼv)² + t²) / (2t)`. -/
theorem norm_fderiv_fderiv_le_hessianSq {v : Space d → ℝ} (x : Space d) {t : ℝ} (ht : 0 < t) :
    ‖fderiv ℝ (fderiv ℝ v) x‖ ≤ hessianSq v x / (2 * t) + t / 2 := by
  have hF := norm_sq_le_sum_sum_sq (EuclideanSpace.basisFun (Fin d) ℝ)
    (fderiv ℝ (fderiv ℝ v) x)
  simp only [EuclideanSpace.basisFun_apply] at hF
  set n := ‖fderiv ℝ (fderiv ℝ v) x‖
  have key : 2 * t * n ≤ hessianSq v x + t ^ 2 := by
    have := sq_nonneg (n - t)
    have hF' : n ^ 2 ≤ hessianSq v x := hF
    nlinarith
  rw [div_add_div _ _ (by positivity) two_ne_zero, le_div_iff₀ (by positivity)]
  nlinarith

/-- **Small Hessian.** For `J` compact, `r₀ > 0` and `τ > 0` there is `η > 0` such that for every
`v` of class `C³` with `|a Δ v| ≤ M`, `|v| ≤ η` on `T = thickening r₀ J` and
`∫_T |a Δ v| ≤ η`, one has `‖Dv‖ ≤ τ` on `thickening (r₀ / 2) J` and
`∫_{cthickening (r₀ / 4) J} ‖D²v‖ ≤ τ`. -/
theorem exists_integral_norm_hessian_le (hd : 2 ≤ d) (ha : 0 < a) (hM : 0 ≤ M)
    {J : Set (Space d)} (hJ : IsCompact J) {r₀ : ℝ} (hr₀ : 0 < r₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ η > 0, ∀ v : Space d → ℝ, ContDiff ℝ 3 v →
      (∀ X ∈ thickening r₀ J, |a * Δ v X| ≤ M) →
      (∫ X in thickening r₀ J, |a * Δ v X| ≤ η) →
      (∀ X ∈ thickening r₀ J, |v X| ≤ η) →
      (∀ X ∈ thickening (r₀ / 2) J, ‖fderiv ℝ v X‖ ≤ τ) ∧
      ∫ X in cthickening (r₀ / 4) J, ‖fderiv ℝ (fderiv ℝ v) X‖ ≤ τ := by
  set K₁ := cthickening (r₀ / 4) J
  have hK₁ : IsCompact K₁ := hJ.cthickening
  obtain ⟨CH, hCH0, hCH⟩ := exists_integral_hessianSq_le hK₁ (r := r₀ / 8) (by positivity)
  set V₁ := volume.real K₁
  have hV₁ : 0 ≤ V₁ := measureReal_nonneg
  set t := τ / (1 + V₁)
  have ht : 0 < t := by positivity
  set g₀ := t * τ / (2 * (CH + 1))
  have hg₀ : 0 < g₀ := by positivity
  set Gt := min τ (min 1 g₀)
  have hGt : 0 < Gt := lt_min hτ (lt_min one_pos hg₀)
  have hGtτ : Gt ≤ τ := min_le_left _ _
  have hGt1 : Gt ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hGtg : Gt ≤ g₀ := (min_le_right _ _).trans (min_le_right _ _)
  -- the gradient
  have hST : ∀ X ∈ thickening (r₀ / 2) J, ball X (r₀ / 2) ⊆ thickening r₀ J := fun X hX =>
    (ball_subset_thickening hX _).trans ((thickening_thickening_subset _ _ _).trans
      (thickening_mono (by linarith) _))
  obtain ⟨η₁, hη₁, hgrad⟩ := exists_norm_fderiv_le hd ha hM (by positivity : 0 < r₀ / 2) hST hGt
  set η := min η₁ (t * τ * a ^ 2 / (2 * (CH + 1) * (M + 1)))
  have hη : 0 < η := lt_min hη₁ (by positivity)
  refine ⟨η, hη, fun v hv hMv hIv hηv => ?_⟩
  have hG : ∀ X ∈ thickening (r₀ / 2) J, ‖fderiv ℝ v X‖ ≤ Gt :=
    hgrad v (hv.of_le (by norm_num)) hMv fun X hX => (hηv X hX).trans (min_le_left _ _)
  refine ⟨fun X hX => (hG X hX).trans hGtτ, ?_⟩
  -- the Hessian in `L²`
  have hsub : thickening (2 * (r₀ / 8)) K₁ ⊆ thickening (r₀ / 2) J :=
    (thickening_cthickening_subset _ (by positivity) _).trans (thickening_mono (by linarith) _)
  have hsubT : thickening (r₀ / 2) J ⊆ thickening r₀ J := thickening_mono (by linarith) _
  have hΔc : Continuous fun X => |a * Δ v X| :=
    (continuous_const.mul (continuous_laplacian (hv.of_le (by norm_num)))).abs
  have hΔi : IntegrableOn (fun X => |a * Δ v X|) (thickening r₀ J) :=
    (hΔc.continuousOn.integrableOn_compact hJ.cthickening).mono_set
      (thickening_subset_cthickening _ _)
  have hA : ∀ X ∈ thickening (2 * (r₀ / 8)) K₁, |Δ v X| ≤ M / a := fun X hX => by
    rw [le_div_iff₀ ha, ← abs_of_pos ha, ← abs_mul, mul_comm]
    exact hMv X (hsubT (hsub hX))
  have hB : ∫ X in thickening (2 * (r₀ / 8)) K₁, |Δ v X| ≤ η / a := by
    have e : ∀ X, |Δ v X| = |a * Δ v X| / a := fun X => by
      rw [abs_mul, abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne']
    simp_rw [e]
    rw [integral_div]
    refine div_le_div_of_nonneg_right ((setIntegral_mono_set hΔi
      (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall (hsub.trans hsubT))).trans
      (hIv.trans le_rfl)) ha.le
  have hH := hCH v (M / a) (η / a) Gt hv hA hB fun X hX => hG X (hsub hX)
  have hHt : ∫ X in K₁, hessianSq v X ≤ t * τ := by
    refine hH.trans ?_
    have h1 : M / a * (η / a) ≤ t * τ / (2 * (CH + 1)) := by
      have hη' : η ≤ t * τ * a ^ 2 / (2 * (CH + 1) * (M + 1)) := min_le_right _ _
      have hMη : M * η ≤ t * τ * a ^ 2 / (2 * (CH + 1)) := by
        calc M * η ≤ (M + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
          _ ≤ (M + 1) * (t * τ * a ^ 2 / (2 * (CH + 1) * (M + 1))) :=
              mul_le_mul_of_nonneg_left hη' (by linarith)
          _ = t * τ * a ^ 2 / (2 * (CH + 1)) := by field_simp
      calc M / a * (η / a) = M * η / a ^ 2 := by ring
        _ ≤ t * τ * a ^ 2 / (2 * (CH + 1)) / a ^ 2 := by gcongr
        _ = t * τ / (2 * (CH + 1)) := by field_simp
    have h2 : Gt ^ 2 ≤ t * τ / (2 * (CH + 1)) := by
      calc Gt ^ 2 = Gt * Gt := sq Gt
        _ ≤ 1 * g₀ := mul_le_mul hGt1 hGtg hGt.le zero_le_one
        _ = t * τ / (2 * (CH + 1)) := one_mul _
    have h3 : CH * (t * τ / (2 * (CH + 1)) + t * τ / (2 * (CH + 1))) ≤ t * τ := by
      have e : CH * (t * τ / (2 * (CH + 1)) + t * τ / (2 * (CH + 1))) =
          CH / (CH + 1) * (t * τ) := by
        field_simp
        ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hCH0).trans h3
  -- from `L²` to `L¹`
  have hHc : Continuous (hessianSq v) := continuous_hessianSq (hv.of_le (by norm_num))
  have hD2c : Continuous fun X => ‖fderiv ℝ (fderiv ℝ v) X‖ :=
    ((hv.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)).norm
  calc ∫ X in K₁, ‖fderiv ℝ (fderiv ℝ v) X‖
      ≤ ∫ X in K₁, (hessianSq v X / (2 * t) + t / 2) := by
        refine setIntegral_mono_on (hD2c.continuousOn.integrableOn_compact hK₁)
          ((hHc.div_const _).add continuous_const |>.continuousOn.integrableOn_compact hK₁)
          hK₁.measurableSet fun X _ => norm_fderiv_fderiv_le_hessianSq X ht
    _ = (∫ X in K₁, hessianSq v X) / (2 * t) + V₁ * (t / 2) := by
        rw [integral_add ((hHc.div_const _).continuousOn.integrableOn_compact hK₁)
          (integrableOn_const hK₁.measure_lt_top.ne), integral_div, setIntegral_const,
          smul_eq_mul]
    _ ≤ t * τ / (2 * t) + V₁ * (t / 2) := by gcongr
    _ ≤ τ := by
        have e1 : t * τ / (2 * t) = τ / 2 := by field_simp
        have e2 : V₁ * (t / 2) = τ / 2 * (V₁ / (1 + V₁)) := by
          simp only [t]
          field_simp
        have e3 : V₁ / (1 + V₁) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        rw [e1, e2]
        nlinarith

/-! ### One cell -/

variable {v : Space d → ℝ}

/-- The Hessian of the mollification at scale `h` at points of `B̄_s(X₀)` is controlled by the
integral of `‖D²v‖` on a ball `B_r(X₀)` with `s + h < r`. -/
theorem norm_fderiv_fderiv_mollify_le_of_ball (hv : ContDiff ℝ 2 v) {h s r : ℝ} (hh : 0 < h)
    {X₀ Y : Space d} (hY : Y ∈ closedBall X₀ s) (hr : s + h < r) :
    ‖fderiv ℝ (fderiv ℝ (mollify volume h v)) Y‖ ≤
      mollifierMax d / h ^ d * ∫ Z in ball X₀ r, ‖fderiv ℝ (fderiv ℝ v) Z‖ := by
  have hD2c : Continuous fun X => ‖fderiv ℝ (fderiv ℝ v) X‖ :=
    ((hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm
  refine (norm_fderiv_fderiv_mollify_le hh hv Y).trans ?_
  rw [inv_integral_bumpProfile_eq hh]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ((hD2c.continuousOn.integrableOn_compact
    (isCompact_closedBall X₀ r)).mono_set ball_subset_closedBall)
    (ae_of_all _ fun _ => by dsimp only [Pi.zero_apply]; positivity)
    (Eventually.of_forall fun Z hZ => ?_))
    (div_nonneg (mollifierMax_pos d).le (by positivity))
  rw [mem_closedBall] at hY hZ
  rw [mem_ball]
  linarith [dist_triangle Z Y X₀]

/-- **Accuracy on one cell.** Let `v` be `C²` with `|a Δ v| ≤ M` on `B_{4h}(X₀)`, with small
mass `∫_{B_{4h}(X₀)} |a Δ v| ≤ τ₂ M |B_{4h}|`, and let `3h < r`. If the Newtonian error
`(4 / a) M (4h)² ω_d(τ₂)` and the Hessian error `(C / hᵈ) ∫_{B_r(X₀)} ‖D²v‖ (2h)²` are at most
`t / 2`, then on `B̄_{2h}(X₀)` the function `v` is within `t` of an affine function with slope
`D v_h(X₀)`. -/
theorem isNearAffine_mollifiedSlope (hd : 2 ≤ d) (ha : 0 < a) (hv : ContDiff ℝ 2 v)
    {τ₂ h r t : ℝ} {X₀ : Space d} (hh : 0 < h) (hτ₂ : 0 < τ₂) (hτ₂₁ : τ₂ ≤ 1) (hr : 3 * h < r)
    (hM : ∀ Y ∈ ball X₀ (4 * h), |a * Δ v Y| ≤ M)
    (hmass : ∫ Y in ball X₀ (4 * h), |a * Δ v Y| ≤ τ₂ * M * volume.real (ball X₀ (4 * h)))
    (hN : 4 / a * M * (4 * h) ^ 2 * smallChargeModulus d τ₂ ≤ t / 2)
    (hH : mollifierMax d / h ^ d * (∫ Y in ball X₀ r, ‖fderiv ℝ (fderiv ℝ v) Y‖) * (2 * h) ^ 2
      ≤ t / 2) :
    IsNearAffine v X₀ (2 * h) t (mollifiedSlope v h X₀) := by
  refine ⟨mollify volume h v X₀, fun Y hY => ?_⟩
  set vh := mollify volume h v
  have hvh : ContDiff ℝ 2 vh := contDiff_mollify hh hv.continuous.locallyIntegrable
  have hsum : ∑ l, mollifiedSlope v h X₀ l * (Y l - X₀ l) = fderiv ℝ vh X₀ (Y - X₀) := by
    rw [clm_apply_eq_sum_single]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mollifiedSlope, PiLp.sub_apply, mul_comm]
  have e1 : |v Y - vh Y| ≤ 4 / a * M * (4 * h) ^ 2 * smallChargeModulus d τ₂ := by
    rw [abs_sub_comm]
    refine abs_mollify_sub_le_of_laplacian hd ha hv (by positivity) hh hτ₂ hτ₂₁ hM hmass
      fun Z hZ => ?_
    rw [mem_closedBall] at hY hZ
    rw [mem_ball]
    linarith [dist_triangle Z Y X₀]
  have e2 : |vh Y - vh X₀ - fderiv ℝ vh X₀ (Y - X₀)| ≤
      mollifierMax d / h ^ d * (∫ Z in ball X₀ r, ‖fderiv ℝ (fderiv ℝ v) Z‖) * (2 * h) ^ 2 := by
    refine (abs_sub_sub_fderiv_le hvh (convex_closedBall X₀ (2 * h))
      (fun Z hZ => norm_fderiv_fderiv_mollify_le_of_ball (r := r) hv hh hZ (by linarith))
      (mem_closedBall_self (by positivity)) hY).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (div_nonneg (mollifierMax_pos d).le
      (by positivity)) (setIntegral_nonneg measurableSet_ball fun _ _ => by positivity))
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (mem_closedBall.1 hY) 2
  rw [hsum]
  calc |v Y - vh X₀ - fderiv ℝ vh X₀ (Y - X₀)|
      = |(v Y - vh Y) + (vh Y - vh X₀ - fderiv ℝ vh X₀ (Y - X₀))| := by ring_nf
    _ ≤ |v Y - vh Y| + |vh Y - vh X₀ - fderiv ℝ vh X₀ (Y - X₀)| := abs_add_le _ _
    _ ≤ t / 2 + t / 2 := add_le_add (e1.trans hN) (e2.trans hH)
    _ = t := add_halves t

/-- **Slopes of nearby points.** If `dist X₀ X₁ + h < r`, the slopes `D v_h(X₀)` and `D v_h(X₁)`
differ in `ℓ¹` by at most `d (C / hᵈ) (∫_{B_r(X₀)} ‖D²v‖) dist X₀ X₁`. -/
theorem sum_abs_mollifiedSlope_sub_le (hv : ContDiff ℝ 2 v) {h r : ℝ} (hh : 0 < h)
    {X₀ X₁ : Space d} (hr : dist X₀ X₁ + h < r) :
    ∑ l, |mollifiedSlope v h X₀ l - mollifiedSlope v h X₁ l| ≤
      d * (mollifierMax d / h ^ d * (∫ Z in ball X₀ r, ‖fderiv ℝ (fderiv ℝ v) Z‖) *
        dist X₀ X₁) := by
  set vh := mollify volume h v
  have hvh : ContDiff ℝ 2 vh := contDiff_mollify hh hv.continuous.locallyIntegrable
  have hX₁ : X₁ ∈ closedBall X₀ (dist X₀ X₁) := by rw [mem_closedBall, dist_comm]
  have hD := norm_fderiv_sub_fderiv_le hvh (convex_closedBall X₀ (dist X₀ X₁))
    (fun Z hZ => norm_fderiv_fderiv_mollify_le_of_ball hv hh hZ hr)
    (mem_closedBall_self dist_nonneg) hX₁
  rw [← dist_eq_norm X₁ X₀, dist_comm X₁ X₀] at hD
  have hterm : ∀ l, |mollifiedSlope v h X₀ l - mollifiedSlope v h X₁ l| ≤
      ‖fderiv ℝ vh X₁ - fderiv ℝ vh X₀‖ := fun l => by
    have h1 := (fderiv ℝ vh X₁ - fderiv ℝ vh X₀).le_opNorm (EuclideanSpace.single l (1 : ℝ))
    rw [show ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 by simp, mul_one] at h1
    rw [mollifiedSlope, mollifiedSlope, abs_sub_comm]
    simpa [Real.norm_eq_abs] using h1
  calc ∑ l, |mollifiedSlope v h X₀ l - mollifiedSlope v h X₁ l|
      ≤ ∑ _l : Fin d, ‖fderiv ℝ vh X₁ - fderiv ℝ vh X₀‖ := Finset.sum_le_sum fun l _ => hterm l
    _ = d * ‖fderiv ℝ vh X₁ - fderiv ℝ vh X₀‖ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg d)

/-- **Size of the slopes.** If `‖Dv‖ ≤ G` on `B̄_h(X)`, then `|D v_h(X)(e_l)| ≤ G`. -/
theorem abs_mollifiedSlope_le (hv : ContDiff ℝ 1 v) {h G : ℝ} (hh : 0 < h) {X : Space d}
    (hG : ∀ Y ∈ closedBall X h, ‖fderiv ℝ v Y‖ ≤ G) (l : Fin d) :
    |mollifiedSlope v h X l| ≤ G := by
  have := abs_fderiv_mollify_apply_le (μ := volume) hh hv hG (EuclideanSpace.single l 1)
  rwa [show ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 by simp, mul_one] at this

end SandpileBall
