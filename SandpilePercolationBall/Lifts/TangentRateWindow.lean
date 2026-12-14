import SandpilePercolationBall.Lifts.TangentRateDifferences

/-!
# Differences of solutions of `L H = t` from their values on a window

A local form of the second assertion of display `(tangent)` of the linear estimates. Let `F` be a
`C²` function on `ℝ^d` and `W = R² F(· / R)`. Let `x` be a site of the infinite cluster with
`|x| ≤ A R` all of whose scales `s ≥ T₀` are good, with `T₀ ≤ R^μ`, `μ = 1/(256 d²)`, and with
thresholds at most `R^μ` on `V ∩ B_{R η}(x)`. If `L H = t` on `V ∩ B_{R η}(x)` and
`|H - W| ≤ C_v R^{2 - 1/(16 d)}` there, then for a coordinate lift `Φ` at `x` and a site `y` of the
cluster at distance at most one from `x`,
`|H(x) - H(y) - R DF(x / R) (Φ(x) - Φ(y))| ≤ C R^{1 - 1/(64 d)}`.

Nothing here refers to the shape of the domain of `H`: only the window `V ∩ B_{R η}(x)` enters.

## Proof

As for `exists_abs_sub_sub_fderiv_tangentProfile_le`. Let `ν = 1/(64 d)`, `p = R^ν` and
`q = R^{1 - 2ν} ≤ R η`. The derivative of `W` is `R DF(· / R)` (`fderiv_sq_mul_comp_inv_smul`),
bounded by `C R` and Lipschitz with a constant independent of `R` on the window
(`exists_norm_fderiv_le_and_sub_le`). The torsion of `V ∩ B_r(x)` is at most `C r²` for
`r ∈ [p, q]` (`exists_torsion_clusterBall_le_mul_sq_of_hasDensityAt`). The comparison
`exists_abs_sub_sub_fderiv_le` bounds the difference by
`C p (R^{2 - 4ν} / q + q + R q^{-1/8} + q) ≤ C R^{1 - ν}`.

## Main results

* `exists_abs_sub_sub_fderiv_le_of_window`: the differences from the values on a window.
-/

open Metric

namespace SandpileBall

variable {d : ℕ}

/-- Scalar core of the window estimate: with `p = R^ν`, `q = R^{1 - 2ν}` and `q₈ = q^{1/8}`, the
error terms of the comparison are at most a multiple of `p q = R^{1 - ν}`. -/
private lemma window_rate_le {p q q₈ Cv B Ct M : ℝ} (hq : 0 < q) (hq₈ : 0 < q₈)
    (hpq : p ^ 2 ≤ q₈) (hB : 0 ≤ B) (hp : 0 ≤ p) :
    p * ((Cv * q ^ 2 + B * q ^ 2 + p ^ 2 * q * B * (q / q₈)) / q + Ct * M * q) ≤
      (Cv + 2 * B + Ct * M) * (p * q) := by
  have h₁ : p * ((Cv * q ^ 2 + B * q ^ 2 + p ^ 2 * q * B * (q / q₈)) / q + Ct * M * q) =
      (Cv + B + Ct * M) * (p * q) + B * (p * q) * (p ^ 2 / q₈) := by
    field_simp
    ring
  have h₂ : B * (p * q) * (p ^ 2 / q₈) ≤ B * (p * q) :=
    mul_le_of_le_one_right (by positivity) ((div_le_one hq₈).2 hpq)
  rw [h₁]
  linarith

/-- **Differences from the values on a window.** Let `d ≥ 2`, `θ, κ > 0`, let `F` be `C²` on
`ℝ^d`, and let `A`, `η > 0`, `C_v ≥ 0` and `t` be real. There are `C ≥ 0`, `R₁ ≥ 1` and `T₁`,
depending only on these data and on `C₀`, `C_g`, with the following property. Let `g` be the
normalized Green function for the conductivity `θ κ` with `(dg)` beyond the thresholds `T`. Let
`R ≥ R₁` and `T₁ ≤ T₀ ≤ R^μ`, `μ = 1/(256 d²)`. Let `x ∈ V` with `|x| ≤ A R` all of whose scales
`s ≥ T₀` are good, and suppose that the thresholds are at most `R^μ` on `V ∩ B_{R η}(x)`. Let
`L H = t` on `V ∩ B_{R η}(x)` with `|H - R² F(· / R)| ≤ C_v R^{2 - 1/(16 d)}` there. Then for a
coordinate lift `Φ` at `x` and `y ∈ V` with `|y - x| ≤ 1`,
`|H(x) - H(y) - R DF(x / R) (Φ(x) - Φ(y))| ≤ C R^{1 - 1/(64 d)}`. -/
theorem exists_abs_sub_sub_fderiv_le_of_window (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (C₀ Cg : ℝ) {F : Space d → ℝ} (hF : ContDiff ℝ 2 F) (A : ℝ) {η : ℝ}
    (hη : 0 < η) {Cv : ℝ} (hCv : 0 ≤ Cv) (t : ℝ) :
    ∃ C R₁ T₁ : ℝ, 0 ≤ C ∧ 1 ≤ R₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (R T₀ : ℝ) (x : Site d), R₁ ≤ R → T₁ ≤ T₀ → T₀ ≤ R ^ (1 / (256 * d ^ 2 : ℝ)) →
      x ∈ infiniteCluster ω → ‖toEuclidean x‖ ≤ A * R →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      (∀ y ∈ clusterBall ω x (R * η), T y ≤ R ^ (1 / (256 * d ^ 2 : ℝ))) →
      ∀ H : Site d → ℝ, (∀ w ∈ clusterBall ω x (R * η), laplacian ω H w = t) →
      (∀ w ∈ clusterBall ω x (R * η),
        |H w - R ^ 2 * F (R⁻¹ • toEuclidean w)| ≤ Cv * R ^ (2 - 1 / (16 * d : ℝ))) →
      ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ →
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        |H x - H y - R * fderiv ℝ F (R⁻¹ • toEuclidean x) (Φ x - Φ y)| ≤
          C * R ^ (1 - 1 / (64 * d : ℝ)) := by
  set a := θ * κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set ν : ℝ := 1 / (64 * d) with hν_def
  set μ : ℝ := 1 / (256 * d ^ 2) with hμ_def
  have hν0 : 0 < ν := by positivity
  have hν18 : ν ≤ 1 / 18 := by
    rw [hν_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hd4 : 1 / (4 * d : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  obtain ⟨CD, T₁D, hCD, -, hdiff⟩ := exists_abs_sub_sub_fderiv_le hd ha hθ C₀ Cg
  obtain ⟨Ct, hCt, htor⟩ := exists_torsion_clusterBall_le_mul_sq_of_hasDensityAt hd hθ hκ Cg C₀
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  set r₂ := |A| + 1 with hr₂
  obtain ⟨BP, hBP0, hBPn, hBPl⟩ := exists_norm_fderiv_le_and_sub_le hF 0 r₂
  refine ⟨CD * (Cv + 2 * BP + Ct * |t|), max 1 (max (η⁻¹ ^ (1 / (ν * 2))) (9 ^ (1 / ν))), T₁D,
    by positivity, le_max_left _ _, ?_⟩
  intro ω g T hg hasym R T₀ x hR₁ hT₀ hT₀μ hxV hxA hgoodx hthr H hH hE Φ hΦ y hy hxy
  have hR : 1 ≤ R := (le_max_left _ _).trans hR₁
  have hR0 : 0 < R := by linarith
  -- the two scales `p = R^ν ≤ q = R^{1 - 2ν}`
  set p := R ^ ν with hp_def
  set q := R ^ (1 - 2 * ν) with hq_def
  have hp0 : 0 < p := Real.rpow_pos_of_pos hR0 _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hR0 _
  have hp2 : p ^ 2 = R ^ (ν * 2) := by
    rw [hp_def, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    norm_num
  have hRpq : p ^ 2 * q = R := by
    rw [hp2, hq_def, ← Real.rpow_add hR0, show ν * 2 + (1 - 2 * ν) = 1 by ring, Real.rpow_one]
  have hq2 : R ^ (2 - 1 / (16 * d : ℝ)) = q ^ 2 := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
    congr 1
    rw [hν_def]
    push_cast
    field_simp
    ring
  have hpq : R ^ (1 - ν) = p * q := by
    rw [hp_def, hq_def, ← Real.rpow_add hR0]
    congr 1
    ring
  have hq8 : q ^ ((1 : ℝ) - 1 / 8) = q / q ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_sub hq0, Real.rpow_one]
  have hq80 : 0 < q ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hp2q8 : p ^ 2 ≤ q ^ (1 / 8 : ℝ) := by
    rw [hp2, hq_def, ← Real.rpow_mul hR0.le]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hpq_le : p ≤ q := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hp9 : 9 ≤ p := by
    have h9 : (9 : ℝ) ^ (1 / ν) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR₁)
    have h := Real.rpow_le_rpow (by positivity) h9 hν0.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hν0.ne', Real.rpow_one] at h
  have hηp : 1 ≤ p ^ 2 * η := by
    have hη₁ : η⁻¹ ^ (1 / (ν * 2)) ≤ R :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hR₁)
    have h := Real.rpow_le_rpow (by positivity) hη₁ (by positivity : (0 : ℝ) ≤ ν * 2)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one,
      ← hp2] at h
    have h' := mul_le_mul_of_nonneg_right h hη.le
    rwa [inv_mul_cancel₀ hη.ne'] at h'
  have hqη : q ≤ R * η := by
    rw [← hRpq]
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * (p ^ 2 * η) := mul_le_mul_of_nonneg_left hηp hq0.le
      _ = p ^ 2 * q * η := by ring
  have hqR : q ≤ R := by
    rw [← hRpq]
    exact le_mul_of_one_le_left hq0.le (one_le_pow₀ (by linarith))
  have hμp : R ^ μ = p ^ (1 / (4 * d : ℝ)) := by
    rw [hp_def, ← Real.rpow_mul hR0.le]
    congr 1
    rw [hμ_def, hν_def]
    field_simp
    ring
  have hT₀p : T₀ ≤ p := by
    refine hT₀μ.trans ?_
    rw [hμp]
    calc p ^ (1 / (4 * d : ℝ)) ≤ p ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hd4
      _ = p := Real.rpow_one p
  -- the window `V ∩ B_q(x)` lies in `V ∩ B_{R η}(x)`
  have hsub : clusterBall ω x q ⊆ clusterBall ω x (R * η) := by
    intro w hw
    obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
    exact mem_clusterBall.2 ⟨hwV, hwx.trans_le hqη⟩
  -- torsion upper bounds at the intermediate scales
  have htors : ∀ r, p ≤ r → r ≤ q → ∀ z, torsion ω (clusterBall ω x r) z ≤ Ct * r ^ 2 := by
    intro r hpr hrq z
    refine htor ω g T hg hasym x r 10 (hp9.trans hpr) (by norm_num) (fun y' hy' => ?_)
      (hgoodx r (hT₀p.trans hpr)).1 z
    have hy'' : y' ∈ clusterBall ω x (R * η) := by
      refine hsub (mem_clusterBall.2 ⟨(mem_clusterBall.1 hy').1, ?_⟩)
      exact (mem_clusterBall.1 hy').2.trans_le hrq
    refine (hthr y' hy'').trans ?_
    rw [hμp]
    exact Real.rpow_le_rpow hp0.le hpr (by positivity)
  -- the rescaled function `W = R² F(· / R)`
  set W : Space d → ℝ := fun V => R ^ 2 * F (R⁻¹ • V) with hW_def
  have hWd : ∀ V ∈ closedBall (toEuclidean x) q, DifferentiableAt ℝ W V :=
    fun V _ => differentiable_sq_mul_comp_inv_smul hFd R V
  have hDW : ∀ V, fderiv ℝ W V = R • fderiv ℝ F (R⁻¹ • V) :=
    fun V => fderiv_sq_mul_comp_inv_smul hFd hR0.ne' V
  have hxn : ‖toEuclidean x‖ ≤ |A| * R :=
    hxA.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hR0.le)
  have hmem : ∀ V ∈ closedBall (toEuclidean x) q, R⁻¹ • V ∈ closedBall (0 : Space d) r₂ := by
    intro V hV
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
    have hVn : ‖V‖ ≤ (|A| + 1) * R := by
      have h := norm_le_norm_add_norm_sub' V (toEuclidean x)
      rw [← dist_eq_norm] at h
      have h' := mem_closedBall.1 hV
      have : (|A| + 1) * R = |A| * R + R := by ring
      linarith
    calc R⁻¹ * ‖V‖ ≤ R⁻¹ * ((|A| + 1) * R) :=
          mul_le_mul_of_nonneg_left hVn (inv_nonneg.2 hR0.le)
      _ = r₂ := by rw [hr₂]; field_simp
  have hxm : R⁻¹ • toEuclidean x ∈ closedBall (0 : Space d) r₂ :=
    hmem _ (mem_closedBall_self hq0.le)
  have hW' : ∀ V ∈ closedBall (toEuclidean x) q,
      ‖fderiv ℝ W V - fderiv ℝ W (toEuclidean x)‖ ≤ BP * ‖V - toEuclidean x‖ := by
    intro V hV
    rw [hDW, hDW, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR0]
    calc R * ‖fderiv ℝ F (R⁻¹ • V) - fderiv ℝ F (R⁻¹ • toEuclidean x)‖
        ≤ R * (BP * ‖R⁻¹ • V - R⁻¹ • toEuclidean x‖) :=
          mul_le_mul_of_nonneg_left (hBPl _ (hmem V hV) _ hxm) hR0.le
      _ = BP * ‖V - toEuclidean x‖ := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
          field_simp
  have hDWx : ‖fderiv ℝ W (toEuclidean x)‖ ≤ p ^ 2 * q * BP := by
    rw [hDW, norm_smul, Real.norm_eq_abs, abs_of_pos hR0, hRpq]
    exact mul_le_mul_of_nonneg_left (hBPn _ hxm) hR0.le
  have hLH : ∀ z ∈ clusterBall ω x q, |laplacian ω H z| ≤ |t| := fun z hz => by
    rw [hH z (hsub hz)]
  have hE' : ∀ z ∈ clusterBall ω x q,
      |H z - W (toEuclidean z)| ≤ Cv * R ^ (2 - 1 / (16 * d : ℝ)) :=
    fun z hz => hE z (hsub hz)
  -- the comparison
  have h := hdiff ω g T hg hasym x T₀ hT₀ hgoodx hxV Φ hΦ y hy hxy
    p q Ct |t| (Cv * R ^ (2 - 1 / (16 * d : ℝ))) BP hT₀p hpq_le htors W hBP0 hWd hW' H hLH hE'
  have hlhs : fderiv ℝ W (toEuclidean x) (Φ x - Φ y) =
      R * fderiv ℝ F (R⁻¹ • toEuclidean x) (Φ x - Φ y) := by
    rw [hDW]
    rfl
  rw [hlhs] at h
  refine h.trans ?_
  rw [hpq, hq2, hq8]
  calc CD * p * ((Cv * q ^ 2 + BP * q ^ 2 + ‖fderiv ℝ W (toEuclidean x)‖ *
        (q / q ^ (1 / 8 : ℝ))) / q + Ct * |t| * q)
      ≤ CD * p * ((Cv * q ^ 2 + BP * q ^ 2 + p ^ 2 * q * BP * (q / q ^ (1 / 8 : ℝ))) / q +
          Ct * |t| * q) := by
        gcongr
    _ = CD * (p * ((Cv * q ^ 2 + BP * q ^ 2 + p ^ 2 * q * BP * (q / q ^ (1 / 8 : ℝ))) / q +
          Ct * |t| * q)) := by ring
    _ ≤ CD * ((Cv + 2 * BP + Ct * |t|) * (p * q)) :=
        mul_le_mul_of_nonneg_left (window_rate_le hq0 hq80 hp2q8 hBP0 hp0.le) hCD
    _ = CD * (Cv + 2 * BP + Ct * |t|) * (p * q) := by ring

end SandpileBall
