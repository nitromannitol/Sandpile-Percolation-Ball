import SandpilePercolationBall.Continuum.HessianL2
import SandpilePercolationBall.Lattice.Basic

/-!
# `L²` bounds for the Hessian on a compact set

Let `K ⊆ ℝ^d` be compact and `r > 0`. Covering `K` by finitely many balls `B_r(x_m)`,
`x_m ∈ K`, and applying the interior estimate `interior_hessian_L2_le` on each of them gives a
constant `C`, depending only on `K` and `r`, such that for every `v` of class `C³` with
`|Δ v| ≤ A`, `∫ |Δ v| ≤ B` and `‖Dv‖ ≤ G` on the `2r`-neighbourhood of `K`,
`∫_K ∑ᵢⱼ (∂ᵢ∂ⱼv)² ≤ C (A B + G²)` (`exists_integral_sum_sq_fderiv_fderiv_le`).
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The sum of squares `∑ᵢⱼ (∂ᵢ∂ⱼv)²` of the second derivatives of `v` in the standard basis. -/
noncomputable def hessianSq (v : Space d → ℝ) (x : Space d) : ℝ :=
  ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ^ 2

theorem hessianSq_nonneg (v : Space d → ℝ) (x : Space d) : 0 ≤ hessianSq v x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_hessianSq {v : Space d → ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (hessianSq v) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (hv.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  unfold hessianSq
  fun_prop

/-- **Hessian bound on a compact set.** For `K` compact and `r > 0` there is `C ≥ 0` such that
for every `v` of class `C³` with `|Δ v| ≤ A`, `∫ |Δ v| ≤ B` and `‖Dv‖ ≤ G` on the open
`2r`-neighbourhood of `K`, `∫_K ∑ᵢⱼ (∂ᵢ∂ⱼv)² ≤ C (A B + G²)`. -/
theorem exists_integral_hessianSq_le {K : Set (Space d)} (hK : IsCompact K) {r : ℝ}
    (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v : Space d → ℝ) (A B G : ℝ), ContDiff ℝ 3 v →
      (∀ x ∈ thickening (2 * r) K, |Δ v x| ≤ A) →
      (∫ x in thickening (2 * r) K, |Δ v x| ≤ B) →
      (∀ x ∈ thickening (2 * r) K, ‖fderiv ℝ v x‖ ≤ G) →
      ∫ x in K, hessianSq v x ≤ C * (A * B + G ^ 2) := by
  obtain ⟨CH, hCH0, hCH⟩ := interior_hessian_L2_le (μ := (volume : Measure (Space d)))
    (ι := Fin d) (E := Space d)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : Space d) r)
    (fun _ => isOpen_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self hr⟩
  set V := volume.real (ball (0 : Space d) (2 * r))
  have hV : 0 ≤ V := measureReal_nonneg
  set c := CH * max 1 (V / r ^ 2)
  refine ⟨t.card * c, by positivity, fun v A B G hv hA hB hG => ?_⟩
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hb : ∀ i, b i = EuclideanSpace.single i 1 := fun i => by simp [b]
  have hHc := continuous_hessianSq (hv.of_le (by norm_num))
  have hTc : IsCompact (cthickening (2 * r) K) := hK.cthickening
  have hΔc : Continuous fun x => |Δ v x| := (continuous_laplacian (hv.of_le (by norm_num))).abs
  have hΔi : IntegrableOn (fun x => |Δ v x|) (thickening (2 * r) K) :=
    (hΔc.continuousOn.integrableOn_compact hTc).mono_set (thickening_subset_cthickening _ _)
  -- the estimate on one ball of the cover
  have hball : ∀ m ∈ t, ∫ x in ball (m : Space d) r, hessianSq v x ≤ c * (A * B + G ^ 2) := by
    intro m _
    have hsub : ball (m : Space d) (2 * r) ⊆ thickening (2 * r) K :=
      ball_subset_thickening m.2 _
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA m (hsub (mem_ball_self (by positivity))))
    have hB0 : 0 ≤ B := (setIntegral_nonneg isOpen_thickening.measurableSet fun _ _ =>
      abs_nonneg _).trans hB
    have h1 := hCH b (0 : Space d →L[ℝ] ℝ) m hr (hv.of_le le_rfl)
    simp only [hb, sub_zero] at h1
    have hI1 : ∫ x in ball (m : Space d) (2 * r), Δ v x ^ 2 ≤ A * B := by
      calc ∫ x in ball (m : Space d) (2 * r), Δ v x ^ 2
          ≤ ∫ x in ball (m : Space d) (2 * r), A * |Δ v x| := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_ball fun x hx => ?_
            · exact ((continuous_laplacian (hv.of_le (by norm_num))).pow 2).continuousOn
                |>.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
                ball_subset_closedBall
            · exact ((hΔc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
                ball_subset_closedBall).const_mul A
            · rw [← sq_abs]
              exact (pow_two _).trans_le
                (mul_le_mul_of_nonneg_right (hA x (hsub hx)) (abs_nonneg _))
        _ = A * ∫ x in ball (m : Space d) (2 * r), |Δ v x| := integral_const_mul _ _
        _ ≤ A * B := by
            refine mul_le_mul_of_nonneg_left ((setIntegral_mono_set hΔi
              (ae_of_all _ fun _ => abs_nonneg _) (Eventually.of_forall hsub)).trans hB) hA0
    have hI2 : ∫ x in ball (m : Space d) (2 * r), ‖fderiv ℝ v x‖ ^ 2 ≤ G ^ 2 * V := by
      have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG m (hsub (mem_ball_self (by positivity))))
      have hVm : volume.real (ball (m : Space d) (2 * r)) = V := by
        simp only [V, measureReal_def, Measure.addHaar_ball_center]
      calc ∫ x in ball (m : Space d) (2 * r), ‖fderiv ℝ v x‖ ^ 2
          ≤ ∫ _ in ball (m : Space d) (2 * r), G ^ 2 := by
            refine setIntegral_mono_on ?_ (integrableOn_const measure_ball_lt_top.ne)
              measurableSet_ball fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hG x (hsub hx)) 2
            exact (((hv.continuous_fderiv (by norm_num)).norm.pow 2).continuousOn
              |>.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
        _ = G ^ 2 * V := by rw [setIntegral_const, hVm, smul_eq_mul, mul_comm]
    have hmax1 : 1 ≤ max 1 (V / r ^ 2) := le_max_left _ _
    have hmax2 : V / r ^ 2 ≤ max 1 (V / r ^ 2) := le_max_right _ _
    have hAB : 0 ≤ A * B := mul_nonneg hA0 hB0
    calc ∫ x in ball (m : Space d) r, hessianSq v x
        ≤ CH * (A * B + G ^ 2 * V / r ^ 2) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add hI1 ?_) hCH0)
          rw [mul_div_assoc]
          exact div_le_div_of_nonneg_right hI2 (by positivity) |>.trans_eq (by ring)
      _ ≤ CH * (max 1 (V / r ^ 2) * (A * B) + max 1 (V / r ^ 2) * G ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hCH0
          · exact le_mul_of_one_le_left hAB hmax1
          · rw [show G ^ 2 * V / r ^ 2 = V / r ^ 2 * G ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right hmax2 (sq_nonneg _)
      _ = c * (A * B + G ^ 2) := by ring
  -- summing over the cover
  have hcov : ∫ x in K, hessianSq v x ≤ ∑ m ∈ t, ∫ x in ball (m : Space d) r, hessianSq v x := by
    have hint : ∀ m : K, Integrable ((ball (m : Space d) r).indicator (hessianSq v)) :=
      fun m => (integrable_indicator_iff measurableSet_ball).2
        ((hHc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall)
    rw [← integral_indicator hK.measurableSet]
    simp_rw [← integral_indicator measurableSet_ball]
    rw [← integral_finsetSum _ fun m _ => hint m]
    refine integral_mono_of_nonneg (ae_of_all _ fun x => ?_) (integrable_finsetSum _ fun m _ =>
      hint m) (ae_of_all _ fun x => ?_)
    · exact indicator_nonneg (fun y _ => hessianSq_nonneg v y) x
    · by_cases hx : x ∈ K
      · obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 (ht hx)
        rw [indicator_of_mem hx]
        calc hessianSq v x = (ball (m : Space d) r).indicator (hessianSq v) x := by
              rw [indicator_of_mem hxm]
          _ ≤ ∑ m ∈ t, (ball (m : Space d) r).indicator (hessianSq v) x :=
              Finset.single_le_sum (f := fun m : K => (ball (m : Space d) r).indicator
                (hessianSq v) x) (fun m _ => indicator_nonneg
                  (fun y _ => hessianSq_nonneg v y) x) hm
      · rw [indicator_of_notMem hx]
        exact Finset.sum_nonneg fun m _ => indicator_nonneg (fun y _ => hessianSq_nonneg v y) x
  calc ∫ x in K, hessianSq v x ≤ ∑ m ∈ t, ∫ x in ball (m : Space d) r, hessianSq v x := hcov
    _ ≤ ∑ _m ∈ t, c * (A * B + G ^ 2) := Finset.sum_le_sum hball
    _ = t.card * c * (A * B + G ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end SandpileBall
