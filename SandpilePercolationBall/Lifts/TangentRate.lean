import SandpilePercolationBall.Lifts.TangentRateProfile
import SandpilePercolationBall.Lifts.DifferencesTangent
import SandpilePercolationBall.Green.TorsionRate

/-!
# Values of solutions of `L H = t` on scaled balls at a power rate

First assertion of display `(tangent)` of the linear estimates, in deterministic form. Let `V`
be the infinite cluster, let `P` be a harmonic polynomial of degree at most two, `X₀ ∈ ℝ^d`,
`ρ > 0`, and let `z₀` be a site within a fixed distance of `R X₀`. Let `L H = t` on
`D = V ∩ B_{R ρ}(z₀)`, with exterior values within `M R` of `R² P(· / R)`. Then on `D`,
`H = R² P_t(· / R) + O(R^{2 - 1/(16 d)})`, where
`P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)` (`tangentProfile`).

## Proof

Recenter `R² P(· / R)` at `z₀`: `Q(Y) = R² P((Y + z₀) / R)` is a harmonic polynomial of degree
at most two (`mul_comp_add_smul_mem_harmonicPolys`) with `|Q| ≤ C R²` on the ball of radius
`s = R ρ + 1`, so that `∑_k s^k ‖Q_k‖ ≤ C R²` (`sum_pow_mul_polyNorm_le`). The comparison with the
lift of `Q` (`exists_abs_sub_sub_mul_torsion_le`) gives
`|H - Q(· - z₀) - t τ_D| ≤ M R + C ∑_k ‖Q_k‖ s^{k - 1/8} ≤ M R + C R² s^{-1/8}` on `D`. The torsion
estimate with a rate (`exists_abs_torsion_clusterBall_sub_le_rpow`) replaces `τ_D` by
`((R ρ)² - |· - z₀|²) / (2 d κ)` at cost `O(R^{2 - 1/(16 d)})`, and moving the center from `z₀`
to `R X₀` costs `O(R)`.

## Main results

* `exists_abs_sub_sq_mul_tangentProfile_le`: the values in `(tangent)`.
-/

open Metric

namespace SandpileBall

variable {d : ℕ}

/-- Moving the center of the paraboloid: if `|z₀ - Z| ≤ c` and `|w - z₀| < r`, then
`||w - Z|² - |w - z₀|²| ≤ c (2 r + c)`. -/
private lemma abs_norm_sub_sq_sub_le {w z₀ Z : Space d} {r c : ℝ}
    (hz : ‖z₀ - Z‖ ≤ c) (hw : ‖w - z₀‖ < r) :
    |‖w - Z‖ ^ 2 - ‖w - z₀‖ ^ 2| ≤ c * (2 * r + c) := by
  have h₁ : |‖w - Z‖ - ‖w - z₀‖| ≤ c := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rwa [sub_sub_sub_cancel_left]
  have h₂ : |‖w - Z‖ + ‖w - z₀‖| ≤ 2 * r + c := by
    rw [abs_of_nonneg (by positivity)]
    have := (abs_le.1 h₁).2
    linarith
  rw [sq_sub_sq, abs_mul, mul_comm]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

/-- **`(tangent)`, values, at a power rate.** Let `d ≥ 2`, `θ, κ > 0`, let `P` be a harmonic
polynomial of degree at most two, `X₀ ∈ ℝ^d`, `ρ > 0`, and `t, M, C_z` real. There are `C ≥ 0`
and `T₁ ≥ 9`, depending only on `d`, `θ`, `κ`, `C₀`, `C_g`, `P`, `X₀`, `ρ`, `t`, `M` and `C_z`,
with the following property. Let `g` be the normalized Green function for the conductivity `θ κ`
with `(dg)` beyond the thresholds `T`. Let `R ≥ 1`, let `z₀` be a site with `|z₀ - R X₀| ≤ C_z`
all of whose scales `s ≥ T₀` are good, with `T₁ ≤ T₀ ≤ R ρ`, and suppose that the thresholds are
at most `(R ρ)^{1/(4d)}` on `D = V ∩ B_{R ρ}(z₀)`. If `L H = t` on `D` and
`|H - R² P(· / R)| ≤ M R` on the exit set of `D`, then on `D`
`|H - R² P_t(· / R)| ≤ C R^{2 - 1/(16 d)}`, where `P_t = tangentProfile d κ t ρ X₀ P`. -/
theorem exists_abs_sub_sq_mul_tangentProfile_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (C₀ Cg : ℝ) (P : harmonicPolys d 2) (X₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ)
    (t M Cz : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 9 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (R T₀ : ℝ) (z₀ : Site d), 1 ≤ R → T₁ ≤ T₀ → T₀ ≤ R * ρ →
      dist (toEuclidean z₀) (R • X₀) ≤ Cz → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z₀ s) →
      (∀ y ∈ clusterBall ω z₀ (R * ρ), T y ≤ (R * ρ) ^ (1 / (4 * d : ℝ))) →
      ∀ H : Site d → ℝ, (∀ w ∈ clusterBall ω z₀ (R * ρ), laplacian ω H w = t) →
      (∀ y ∈ exitSet ω (clusterBall ω z₀ (R * ρ)),
        |H y - R ^ 2 * (P : Space d → ℝ) (R⁻¹ • toEuclidean y)| ≤ M * R) →
      ∀ w ∈ clusterBall ω z₀ (R * ρ),
        |H w - R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean w)| ≤
          C * R ^ (2 - 1 / (16 * d : ℝ)) := by
  set a := θ * κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨CL, TL, hCL, hTL, hlift⟩ := exists_abs_sub_sub_mul_torsion_le hd ha hθ C₀ Cg 2
  obtain ⟨Cτ, hCτ, htors⟩ := exists_abs_torsion_clusterBall_sub_le_rpow hd hθ hκ Cg C₀
  obtain ⟨BP, hBP⟩ := P.2.2
  have hBP0 : 0 ≤ BP := by
    have h := hBP 0
    rw [norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  set r₁ := ρ + 1 + ‖X₀‖ + |Cz| with hr₁
  set Bq := BP * (1 + r₁) ^ 2 with hBq
  have hBq0 : 0 ≤ Bq := by positivity
  set C₂ := ∑ k ∈ Finset.range (2 + 1), ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k
    with hC₂
  set δ : ℝ := 1 / (16 * d) with hδ_def
  have hδ₁ : δ ≤ 1 / 32 := by
    rw [hδ_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ0 : 0 < δ := by positivity
  refine ⟨|M| + CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ + |t| * Cτ * ρ ^ (2 - δ) +
      |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ), max TL 9, by positivity, le_max_right _ _, ?_⟩
  intro ω g T hg hasym R T₀ z₀ hR hT₀ hT₀ρ hz₀ hgood hthr H hH hext w hw
  have hR0 : 0 < R := by linarith
  have hRρ9 : 9 ≤ R * ρ := (le_max_right _ _).trans (hT₀.trans hT₀ρ)
  have hCz : 0 ≤ Cz := dist_nonneg.trans hz₀
  -- the recentered polynomial `Q(Y) = R² P((Y + z₀) / R)`
  set A := R⁻¹ • toEuclidean z₀ with hA
  set Q : Space d → ℝ := fun Y => R ^ 2 * (P : Space d → ℝ) (A + R⁻¹ • Y) with hQ
  have hQmem : Q ∈ harmonicPolys d 2 := mul_comp_add_smul_mem_harmonicPolys P.2 _ _ _
  have hQw : ∀ v : Site d, Q (toEuclidean v - toEuclidean z₀) =
      R ^ 2 * (P : Space d → ℝ) (R⁻¹ • toEuclidean v) := fun v => by
    simp only [hQ, hA]
    rw [← smul_add, add_sub_cancel]
  -- the comparison with the lift of `Q`
  have h₁ := hlift ω g T hg hasym z₀ T₀ ((le_max_left _ _).trans hT₀) hgood (R * ρ) hT₀ρ
    ⟨Q, hQmem⟩ H t (M * R) hH (fun y hy => by
      change |H y - Q (toEuclidean y - toEuclidean z₀)| ≤ M * R
      rw [hQw]
      exact hext y hy) w hw
  change |H w - Q (toEuclidean w - toEuclidean z₀) - t * torsion ω (clusterBall ω z₀ (R * ρ)) w|
    ≤ M * R + CL * ∑ k ∈ Finset.range (2 + 1),
      polyNorm (homComponent k Q) * (R * ρ + 1) ^ ((k : ℝ) - 1 / 8) at h₁
  rw [hQw] at h₁
  -- the coefficients of `Q`
  set s := R * ρ + 1 with hs_def
  have hs : 0 < s := by linarith
  have hQb : ∀ Y ∈ ball (0 : Space d) s, |Q Y| ≤ R ^ 2 * Bq := by
    intro Y hY
    have hYn : ‖Y‖ < s := mem_ball_zero_iff.1 hY
    have hz₀n : ‖toEuclidean z₀‖ ≤ R * ‖X₀‖ + Cz := by
      have h := norm_le_norm_add_norm_sub' (toEuclidean z₀) (R • X₀)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0, ← dist_eq_norm] at h
      linarith
    have hXn : ‖A + R⁻¹ • Y‖ ≤ r₁ := by
      have h₂ : ‖A + R⁻¹ • Y‖ ≤ R⁻¹ * (‖toEuclidean z₀‖ + ‖Y‖) := by
        rw [hA, ← smul_add, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR0)]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.2 hR0.le)
      have h₃ : R⁻¹ * (‖toEuclidean z₀‖ + ‖Y‖) ≤ R⁻¹ * (R * (‖X₀‖ + ρ) + (Cz + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hR0.le)
        rw [hs_def] at hYn
        have : R * (‖X₀‖ + ρ) = R * ‖X₀‖ + R * ρ := by ring
        linarith
      have h₄ : R⁻¹ * (R * (‖X₀‖ + ρ) + (Cz + 1)) ≤ ‖X₀‖ + ρ + (Cz + 1) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hR0.ne', one_mul]
        have : R⁻¹ * (Cz + 1) ≤ 1 * (Cz + 1) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (by linarith)
        linarith
      rw [hr₁, abs_of_nonneg hCz]
      linarith
    calc |Q Y| = R ^ 2 * |(P : Space d → ℝ) (A + R⁻¹ • Y)| := by
          rw [hQ, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ R ^ 2 * (BP * (1 + r₁) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((hBP _).trans ?_) (by positivity)
          gcongr
      _ = R ^ 2 * Bq := rfl
  have hsum := sum_pow_mul_polyNorm_le hQmem hs hQb
  rw [← hC₂] at hsum
  have hsum' : ∑ k ∈ Finset.range (2 + 1),
      polyNorm (homComponent k Q) * s ^ ((k : ℝ) - 1 / 8) =
      (∑ k ∈ Finset.range (2 + 1), s ^ k * polyNorm (homComponent k Q)) / s ^ (1 / 8 : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Real.rpow_sub hs, Real.rpow_natCast]
    ring
  have hs8 : R ^ (1 / 8 : ℝ) * ρ ^ (1 / 8 : ℝ) ≤ s ^ (1 / 8 : ℝ) := by
    rw [← Real.mul_rpow hR0.le hρ.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hR8 : R ^ 2 / R ^ (1 / 8 : ℝ) ≤ R ^ (2 - δ) := by
    rw [← Real.rpow_two, ← Real.rpow_sub hR0]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hliftb : CL * ∑ k ∈ Finset.range (2 + 1),
      polyNorm (homComponent k Q) * s ^ ((k : ℝ) - 1 / 8) ≤
      CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ * R ^ (2 - δ) := by
    rw [hsum']
    have hρ8 : 0 < ρ ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hρ _
    have hR8' : 0 < R ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hR0 _
    have hsp : 0 < s ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hs _
    calc CL * ((∑ k ∈ Finset.range (2 + 1), s ^ k * polyNorm (homComponent k Q)) /
          s ^ (1 / 8 : ℝ))
        ≤ CL * (|C₂| * (R ^ 2 * Bq) / (R ^ (1 / 8 : ℝ) * ρ ^ (1 / 8 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCL
          refine div_le_div₀ (by positivity) (hsum.trans ?_) (by positivity) hs8
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ * (R ^ 2 / R ^ (1 / 8 : ℝ)) := by
          field_simp
      _ ≤ CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ * R ^ (2 - δ) :=
          mul_le_mul_of_nonneg_left hR8 (by positivity)
  -- the torsion estimate
  have hwV : w ∈ infiniteCluster ω := (mem_clusterBall.1 hw).1
  have hwz : dist (toEuclidean w) (toEuclidean z₀) < R * ρ := (mem_clusterBall.1 hw).2
  have h₂ := htors ω g T hg hasym z₀ (R * ρ) 10 hRρ9 (by norm_num) hthr
    (hgood (R * ρ) hT₀ρ).1 w hwV
  rw [max_eq_right (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg hwz.le 2)),
    Real.mul_rpow hR0.le hρ.le] at h₂
  -- moving the center
  have h₃ := sq_mul_tangentProfile_inv_smul hR0 κ t ρ X₀ (P : Space d → ℝ) (toEuclidean w)
  have h₄ := abs_norm_sub_sq_sub_le (w := toEuclidean w) (z₀ := toEuclidean z₀) (Z := R • X₀)
    (r := R * ρ) (c := Cz) (by rwa [← dist_eq_norm]) (by rwa [← dist_eq_norm])
  rw [← dist_eq_norm (toEuclidean w) (toEuclidean z₀)] at h₄
  have h₄' : |‖toEuclidean w - R • X₀‖ ^ 2 - dist (toEuclidean w) (toEuclidean z₀) ^ 2| ≤
      (2 * ρ * |Cz| + Cz ^ 2) * R := by
    refine h₄.trans ?_
    rw [abs_of_nonneg hCz]
    have hC2 : Cz ^ 2 ≤ Cz ^ 2 * R := le_mul_of_one_le_right (sq_nonneg _) hR
    calc Cz * (2 * (R * ρ) + Cz) = 2 * ρ * Cz * R + Cz ^ 2 := by ring
      _ ≤ 2 * ρ * Cz * R + Cz ^ 2 * R := by linarith
      _ = (2 * ρ * Cz + Cz ^ 2) * R := by ring
  -- assembling the errors
  set τw := torsion ω (clusterBall ω z₀ (R * ρ)) w
  set u := dist (toEuclidean w) (toEuclidean z₀)
  set v := ‖toEuclidean w - R • X₀‖
  have hk : 0 < 2 * (d : ℝ) * κ := by positivity
  have hid : H w - R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • toEuclidean w) =
      (H w - R ^ 2 * (P : Space d → ℝ) (R⁻¹ • toEuclidean w) - t * τw) +
        t * (τw - max 0 ((R * ρ) ^ 2 - u ^ 2) / (2 * d * κ)) + t * (v ^ 2 - u ^ 2) / (2 * d * κ) +
        t * (max 0 ((R * ρ) ^ 2 - u ^ 2) - ((R * ρ) ^ 2 - u ^ 2)) / (2 * d * κ) := by
    rw [h₃]
    field_simp
    ring
  rw [max_eq_right (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg hwz.le 2))] at hid
  rw [hid, sub_self, mul_zero, zero_div, add_zero]
  have e₂ : |t * (τw - ((R * ρ) ^ 2 - u ^ 2) / (2 * d * κ))| ≤
      |t| * Cτ * ρ ^ (2 - δ) * R ^ (2 - δ) := by
    rw [abs_mul]
    calc |t| * |τw - ((R * ρ) ^ 2 - u ^ 2) / (2 * d * κ)|
        ≤ |t| * (Cτ * (R ^ (2 - δ) * ρ ^ (2 - δ))) :=
          mul_le_mul_of_nonneg_left h₂ (abs_nonneg t)
      _ = |t| * Cτ * ρ ^ (2 - δ) * R ^ (2 - δ) := by ring
  have e₃ : |t * (v ^ 2 - u ^ 2) / (2 * d * κ)| ≤
      |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ) * R := by
    rw [abs_div, abs_mul, abs_of_pos hk]
    calc |t| * |v ^ 2 - u ^ 2| / (2 * d * κ)
        ≤ |t| * ((2 * ρ * |Cz| + Cz ^ 2) * R) / (2 * d * κ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₄' (abs_nonneg t)) hk.le
      _ = |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ) * R := by ring
  have hRpow : R ≤ R ^ (2 - δ) := by
    conv_lhs => rw [← Real.rpow_one R]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hMR : M * R ≤ |M| * R ^ (2 - δ) :=
    (mul_le_mul_of_nonneg_right (le_abs_self M) hR0.le).trans
      (mul_le_mul_of_nonneg_left hRpow (abs_nonneg M))
  have hCzR : |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ) * R ≤
      |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ) * R ^ (2 - δ) :=
    mul_le_mul_of_nonneg_left hRpow (by positivity)
  have e₄ := abs_add_le (H w - R ^ 2 * (P : Space d → ℝ) (R⁻¹ • toEuclidean w) - t * τw +
    t * (τw - ((R * ρ) ^ 2 - u ^ 2) / (2 * d * κ))) (t * (v ^ 2 - u ^ 2) / (2 * d * κ))
  have e₅ := abs_add_le (H w - R ^ 2 * (P : Space d → ℝ) (R⁻¹ • toEuclidean w) - t * τw)
    (t * (τw - ((R * ρ) ^ 2 - u ^ 2) / (2 * d * κ)))
  have hfin : (|M| + CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ + |t| * Cτ * ρ ^ (2 - δ) +
      |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ)) * R ^ (2 - δ) =
      |M| * R ^ (2 - δ) + CL * |C₂| * Bq * (ρ ^ (1 / 8 : ℝ))⁻¹ * R ^ (2 - δ) +
        |t| * Cτ * ρ ^ (2 - δ) * R ^ (2 - δ) +
        |t| * (2 * ρ * |Cz| + Cz ^ 2) / (2 * d * κ) * R ^ (2 - δ) := by ring
  rw [hfin]
  linarith

end SandpileBall
