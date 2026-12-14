import SandpilePercolationBall.Lifts.LiftHom
import SandpilePercolationBall.Lifts.ApproximationCharge
import SandpilePercolationBall.Continuum.HarmonicEstimatesPolynomial

/-!
# The Taylor step

Section 2.1 of the proof (harmonic polynomials from the Green estimate) approximates functions
harmonic on the infinite cluster `V` by lifts of harmonic polynomials, scale by scale. This file
provides one step of this approximation, at the center `z` and the scale `s`. Write
`N_s(h) = sup_{V ∩ B_s(z)} |h|` (`ballSup`), let `h` be harmonic on `V ∩ B_s(z)`, and suppose
that the homogeneous harmonic polynomials of every degree `k ≤ j` have lifts `L k` with constant
`C_L` and exponent `0 ≤ δ ≤ 1 / 2` beyond the scale `T₀ ≤ s` (`IsHomLift`).

By `exists_cutoffCharge_approximation`, `h` is within `C N_s(h) s^{-1/2}` of a continuum function
`H` on `V ∩ B_{s/4}(z)`, where `H` is harmonic on the ball of radius `s / 4` about `z` and bounded
by `C N_s(h)` there. Let `W(Y) = H(z + Y)`, which is harmonic on the ball of radius `s / 4` about
the origin, and let `P = T_j W = ∑_{k ≤ j} W_k` be the Taylor polynomial of order `j` of `W` at
the origin, a harmonic polynomial of degree at most `j`. Then:

* by the interior derivative estimates, `‖P_k‖ s^k ≤ C N_s(h)` for every `k ≤ j`;
* by the Taylor estimate for harmonic functions, `|W(Y) - P(Y)| ≤ C N_s(h) (|Y| / s)^{j+1}` for
  `|Y| ≤ s / 8`;
* by the estimate of the lifts, `|liftOf L j P(x) - P(x - z)| ≤ C_L ∑_k ‖P_k‖ s^{k - δ}` on
  `V ∩ B_s(z)`, which is at most `C C_L N_s(h) s^{-δ}`.

Hence the lift of `P` approximates `h` on `V ∩ B_{ζ s}(z)`, `0 < ζ ≤ 1 / 8`, within
`C (1 + C_L) (ζ^{j+1} + s^{-δ}) N_s(h)`, and `N_s(liftOf L j P) ≤ C (1 + C_L) N_s(h)`. The constant
`C` depends only on `d`, `a`, the constant of `(dg)` and `j`.

## Main results

* `exists_ballSup_sub_liftOf_le_taylor`: the Taylor step.
-/

open InnerProductSpace Laplacian Metric Filter Topology

namespace SandpileBall

/-! ### Translations of harmonic functions -/

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian commutes with translations: `Δ[Y ↦ f(a + Y)](X) = Δf(a + X)`. -/
private theorem laplacian_comp_add_left (f : E → ℝ) (a X : E) :
    Δ (fun Y => f (a + Y)) X = Δ f (a + X) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left]

/-- A function harmonic at `a + X` gives, after translation by `a`, a function harmonic at `X`. -/
private theorem harmonicAt_comp_add_left {f : E → ℝ} {a X : E} (hf : HarmonicAt f (a + X)) :
    HarmonicAt (fun Y => f (a + Y)) X := by
  refine ⟨hf.1.comp X (contDiffAt_const.add contDiffAt_id), ?_⟩
  have h : Δ (fun Y => f (a + Y)) = fun Y => Δ f (a + Y) :=
    funext fun Y => laplacian_comp_add_left f a Y
  have ht : Tendsto (fun Y => a + Y) (𝓝 X) (𝓝 (a + X)) :=
    (continuous_const.add continuous_id).tendsto X
  rw [h]
  exact hf.2.comp_tendsto ht

/-- If `f` is harmonic on `ball a r`, then `Y ↦ f(a + Y)` is harmonic on `ball 0 r`. -/
private theorem harmonicOnNhd_comp_add_left {f : E → ℝ} {a : E} {r : ℝ}
    (hf : HarmonicOnNhd f (ball a r)) : HarmonicOnNhd (fun Y => f (a + Y)) (ball 0 r) :=
  fun X hX => harmonicAt_comp_add_left (hf (a + X) (by
    rwa [add_mem_ball_iff_norm, ← mem_ball_zero_iff]))

end Translation

/-! ### Scalar inequalities -/

/-- `c / (s / 4)^k · s^k = c 4^k` for `s > 0`. -/
private lemma div_div_four_pow_mul_pow {s : ℝ} (hs : 0 < s) (c : ℝ) (k : ℕ) :
    c / (s / 4) ^ k * s ^ k = c * 4 ^ k := by
  rw [div_pow]
  field_simp

/-- The final combination of the three error terms of the Taylor step. -/
private lemma add_add_le_of_le {C₁ A K CL M u v e₁ e₂ e₃ : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hCL : 0 ≤ CL) (hM : 0 ≤ M) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : e₁ ≤ C₁ * M * v) (h₂ : e₂ ≤ A * (C₁ * M) * u) (h₃ : e₃ ≤ CL * (K * (C₁ * M) * v)) :
    e₁ + e₂ + e₃ ≤ C₁ * (1 + A + K) * (1 + CL) * (u + v) * M := by
  have key : C₁ * (1 + A + K) * (1 + CL) * (u + v) * M -
      (C₁ * M * v + A * (C₁ * M) * u + CL * (K * (C₁ * M) * v)) =
      C₁ * M * (u + A * v + K * u + K * v + CL * u + CL * v + A * CL * u + A * CL * v +
        K * CL * u) := by ring
  have hpos : 0 ≤ C₁ * M * (u + A * v + K * u + K * v + CL * u + CL * v + A * CL * u +
      A * CL * v + K * CL * u) := by positivity
  linarith

/-- The bound on the size of the lift: `(1 + C_L) K C₁ M ≤ C₁ (1 + A + K) (1 + C_L) M`. -/
private lemma one_add_mul_le {C₁ A K CL M : ℝ} (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A) (hCL : 0 ≤ CL)
    (hM : 0 ≤ M) : (1 + CL) * (K * (C₁ * M)) ≤ C₁ * (1 + A + K) * (1 + CL) * M := by
  have key : C₁ * (1 + A + K) * (1 + CL) * M - (1 + CL) * (K * (C₁ * M)) =
      C₁ * M * ((1 + A) * (1 + CL)) := by ring
  have hpos : 0 ≤ C₁ * M * ((1 + A) * (1 + CL)) := by positivity
  linarith

/-! ### The Taylor step -/

/-- **Taylor step.** There is a constant `C`, depending only on `d`, `a`, the constant `Cg` of
`(dg)` and `j`, with the following property. Let `L k` lift the homogeneous harmonic polynomials
of every degree `k ≤ j` with constant `C_L` and exponent `0 ≤ δ ≤ 1 / 2` beyond the scale
`T₀ ≤ s`, let `s ≥ 40` with the Green thresholds at most `s / 10` in `B_{10 s}(z)`, and let `h` be
harmonic on `V ∩ B_s(z)`. Then there is a harmonic polynomial `P` of degree at most `j` (the
Taylor polynomial of order `j` at `z` of the continuum approximation of `h`) whose lift
approximates `h` on `V ∩ B_{ζ s}(z)` for every `0 < ζ ≤ 1 / 8`,
`N_{ζ s}(h - liftOf L j P) ≤ C (1 + C_L) (ζ^{j+1} + s^{-δ}) N_s(h)`, and whose lift is
controlled at scale `s`, `N_s(liftOf L j P) ≤ C (1 + C_L) N_s(h)`. -/
theorem exists_ballSup_sub_liftOf_le_taylor {d : ℕ} {a : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (Cg : ℝ)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (T₀ CL δ : ℝ) (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)),
      (∀ k ≤ j, IsHomLift ω z T₀ CL δ k (L k)) → 0 ≤ CL → 0 ≤ δ → δ ≤ 1 / 2 →
      ∀ s, 40 ≤ s → T₀ ≤ s → GreenScaleAt ω T z s →
      ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ P : harmonicPolys d j,
        (∀ ζ, 0 < ζ → ζ ≤ 1 / 8 →
          ballSup ω z (ζ * s) (h - liftOf L j P) ≤
            C * (1 + CL) * (ζ ^ (j + 1) + s ^ (-δ)) * ballSup ω z s h) ∧
        ballSup ω z s (liftOf L j P) ≤ C * (1 + CL) * ballSup ω z s h := by
  obtain ⟨C₁, hC₁, hC₁'⟩ := exists_cutoffCharge_approximation hd ha Cg
  set K : ℝ := ∑ k ∈ Finset.range (j + 1),
    ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * 4 ^ k with hK
  set A : ℝ := harmonicTaylorConst d j * 4 ^ (j + 1) with hA
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (by positivity) (harmonicDerivConst_nonneg d k)) (by positivity)
  have hA0 : 0 ≤ A := mul_nonneg (harmonicTaylorConst_nonneg d j) (by positivity)
  refine ⟨C₁ * (1 + A + K), by positivity, ?_⟩
  intro ω g T hg hG z T₀ CL δ L hL hCL hδ hδ' s hs hT₀ hTs h hh
  set M := ballSup ω z s h
  have hM0 : 0 ≤ M := ballSup_nonneg
  have hMb : ∀ x ∈ clusterBall ω z s, |h x| ≤ M := fun x hx => abs_le_ballSup hx
  obtain ⟨-, -, -, -, hHarm, hBound, hApprox⟩ := hC₁' ω g T hg hG z s M h hs hM0 hTs hh hMb
  have hspos : 0 < s := by linarith
  have hs1 : 1 ≤ s := by linarith
  have hs4 : 0 < s / 4 := by linarith
  set H := cutoffPotential d a ω z s h
  set W : Space d → ℝ := fun Y => H (toEuclidean z + Y) with hWdef
  -- The translated continuum approximation is harmonic and bounded on `ball 0 (s / 4)`.
  have hW : HarmonicOnNhd W (ball 0 (s / 4)) :=
    (harmonicOnNhd_comp_add_left hHarm).mono (ball_subset_ball (by linarith))
  have hWB : ∀ Y ∈ ball (0 : Space d) (s / 4), |W Y| ≤ C₁ * M := fun Y hY =>
    hBound _ (by rwa [add_mem_ball_iff_norm, ← mem_ball_zero_iff])
  have hW0 : HarmonicAt W 0 := hW 0 (mem_ball_self hs4)
  -- The Taylor polynomial of `W` at the origin.
  set P₀ : Space d → ℝ := ∑ k ∈ Finset.range (j + 1), homComponent k W with hP₀def
  have hP₀ : P₀ ∈ harmonicPolys d j := Submodule.sum_mem _ fun k hk =>
    homHarmonicPolys_le_harmonicPolys (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      (homComponent_mem_homHarmonicPolys hW0 k)
  have hP₀W : ∀ Y, P₀ Y = taylorPoly W 0 j Y := fun Y => by
    rw [taylorPoly_zero_eq_sum_homComponent, hP₀def, Finset.sum_apply]
  have hcomp : ∀ k ∈ Finset.range (j + 1), homComponent k P₀ = homComponent k W := by
    intro k hk
    rw [hP₀def, homComponent_finsetSum _ fun l _ => contDiff_homComponent l W]
    simp [homComponent_homComponent, hk]
  -- Coefficient bounds.
  have hcoef : ∀ k ∈ Finset.range (j + 1), polyNorm (homComponent k P₀) * s ^ k ≤
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * 4 ^ k * (C₁ * M) := by
    intro k hk
    rw [hcomp k hk]
    have h₁ := polyNorm_homComponent_le_of_abs_le hs4 hW hWB k
    calc polyNorm (homComponent k W) * s ^ k
        ≤ ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * (C₁ * M) / (s / 4) ^ k *
            s ^ k := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = _ := by rw [div_div_four_pow_mul_pow hspos]; ring
  have hsum : ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k P₀) * s ^ k ≤
      K * (C₁ * M) := by
    rw [hK, Finset.sum_mul]
    exact Finset.sum_le_sum hcoef
  have hrp : ∀ k : ℕ, s ^ ((k : ℝ) - δ) = s ^ k * s ^ (-δ) := fun k => by
    rw [sub_eq_add_neg, Real.rpow_add hspos, Real.rpow_natCast]
  have hsumδ : ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k P₀) * s ^ ((k : ℝ) - δ) ≤
      K * (C₁ * M) * s ^ (-δ) := by
    have h₁ : ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k P₀) * s ^ ((k : ℝ) - δ) =
        (∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k P₀) * s ^ k) * s ^ (-δ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [hrp, mul_assoc]
    rw [h₁]
    exact mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hspos.le _)
  refine ⟨⟨P₀, hP₀⟩, fun ζ hζ hζ8 => ?_, ?_⟩
  · refine ballSup_le (by positivity) fun x hx => ?_
    have hζs : ζ * s ≤ s / 8 := by
      calc ζ * s ≤ 1 / 8 * s := mul_le_mul_of_nonneg_right hζ8 hspos.le
        _ = s / 8 := by ring
    have hx4 : x ∈ clusterBall ω z (s / 4) := clusterBall_mono z (by linarith) hx
    have hxs : x ∈ clusterBall ω z s := clusterBall_mono z (by linarith) hx
    set Y := toEuclidean x - toEuclidean z with hY
    have hYn : ‖Y‖ < ζ * s := by
      rw [hY, ← dist_eq_norm]
      exact (mem_clusterBall.1 hx).2
    have hWY : W Y = H (toEuclidean x) := by
      simp only [hWdef, hY, add_sub_cancel]
    -- The three error terms.
    have e₁ : |h x - H (toEuclidean x)| ≤ C₁ * M * s ^ (-δ) := by
      refine (hApprox x hx4).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have e₂ : |W Y - P₀ Y| ≤ A * (C₁ * M) * ζ ^ (j + 1) := by
      have h₁ := HarmonicOnNhd.abs_sub_taylorPoly_zero_le hs4 hW hWB j (X := Y)
        (by linarith)
      rw [finrank_euclideanSpace_fin] at h₁
      rw [hP₀W]
      refine h₁.trans ?_
      have h₂ : ‖Y‖ / (s / 4) ≤ 4 * ζ := by
        rw [div_le_iff₀ hs4]
        linarith
      calc harmonicTaylorConst d j * (C₁ * M) * (‖Y‖ / (s / 4)) ^ (j + 1)
          ≤ harmonicTaylorConst d j * (C₁ * M) * (4 * ζ) ^ (j + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ _)
              (mul_nonneg (harmonicTaylorConst_nonneg d j) (by positivity))
        _ = A * (C₁ * M) * ζ ^ (j + 1) := by rw [hA, mul_pow]; ring
    have e₃ : |P₀ Y - liftOf L j ⟨P₀, hP₀⟩ x| ≤ CL * (K * (C₁ * M) * s ^ (-δ)) := by
      rw [abs_sub_comm]
      exact (abs_liftOf_sub_le hL ⟨P₀, hP₀⟩ hT₀ hxs).trans
        (mul_le_mul_of_nonneg_left hsumδ hCL)
    have htri : |(h - liftOf L j ⟨P₀, hP₀⟩) x| ≤
        |h x - H (toEuclidean x)| + |W Y - P₀ Y| + |P₀ Y - liftOf L j ⟨P₀, hP₀⟩ x| := by
      have h₁ : (h - liftOf L j ⟨P₀, hP₀⟩) x = (h x - H (toEuclidean x)) + (W Y - P₀ Y) +
          (P₀ Y - liftOf L j ⟨P₀, hP₀⟩ x) := by
        rw [hWY, Pi.sub_apply]
        ring
      rw [h₁]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    exact htri.trans (add_add_le_of_le hC₁ hA0 hK0 hCL hM0 (by positivity)
      (Real.rpow_nonneg hspos.le _) e₁ e₂ e₃)
  · refine ballSup_le (by positivity) fun x hx => ?_
    refine (abs_liftOf_le hL hCL hδ ⟨P₀, hP₀⟩ hT₀ hs1 hx).trans ?_
    exact (mul_le_mul_of_nonneg_left hsum (by linarith)).trans
      (one_add_mul_le hC₁ hA0 hCL hM0)

end SandpileBall
