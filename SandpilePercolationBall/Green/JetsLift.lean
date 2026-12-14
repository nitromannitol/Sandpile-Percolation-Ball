import SandpilePercolationBall.LinearAlgebra.Jets
import SandpilePercolationBall.Lifts.Differences
import SandpilePercolationBall.LocalDensity.TaylorPointQuadratic

/-!
# The jets of quadratic lifts seen by a pair of dipoles

Section 4.3 of the proof, display `(jets)`, with the second-order jets given by lifts. For a
matrix `H`, `quadraticPoly H` is the harmonic part of `X ↦ Xᵀ H X / 2`; for trace-free `H` it is
`X ↦ ⟪X, H X⟫ / 2`. Let `Q_H = L₂ (quadraticPoly H)` be its lift centered at `x₁`
(`IsHomLift ω x₁ T₀ C (1/8) 2 L₂`), and write `D_i h = h x_i - h y_i` for sites `y_i` at distance at
most one from `x_i`. For trace-free symmetric `H` of operator norm at most one:

* near the center, `|D₁ Q_H| ≤ (1 + C) T₀²` (`IsHomLift.abs_sub_quadraticPoly_le`);
* at distance at most `s ≥ T₀` from the center, with lifts of degree one at `x₂`, a coordinate
  lift `Φ` at `x₂` and `ξ₂ = Φ x₂ - Φ y₂`,
  `|D₂ Q_H - ⟪ξ₂, H (x₂ - x₁)⟫| ≤ K (|ξ₂| s^{1 - 1/8} + T₀²)` with `K = 4 C³ + 8 C² + C + 1`
  (`abs_sub_sub_inner_quadraticPoly_le`).

These are the expansions `D₁ Q_H = o(s |ξ₁|)` and `D₂ Q_H = ⟪ξ₂, H (x₂ - x₁)⟫ + o(s |ξ₂|)` of the
proof, uniformly in `H`, as soon as `T₀² = o(s |ξ_i|)`; `jets_equiv_of_isLift` combines them with
`jets_equiv`.

For the second expansion put `G = H (x₂ - x₁)`. Since `H` is symmetric,
`P(X - x₁) = P(x₂ - x₁) + ⟪G, X - x₂⟫ + P(X - x₂)` for `P = quadraticPoly H`. Hence
`h = Q_H - ⟪G, Φ'⟫ - Q'_H - P(x₂ - x₁)`, with the coordinate lift `Φ'` and the quadratic lift
`Q'_H` at `x₂`, is harmonic and `N_s(h) ≤ 4 C s^{2 - 1/8}` around `x₂`, by the three lift errors.
The gradient estimate `(dif)` at `x₂` gives `|D₂ h| ≤ |ξ₂| C² N_s(h) / s + 2 C (T₀ / s)^{2 - 1/16}
N_s(h)`, and `D₂ Q'_H` is bounded as `D₁ Q_H`.
-/

open InnerProductSpace Matrix WithLp

namespace SandpileBall

variable {d : ℕ}

/-! ### The harmonic quadratics `X ↦ ⟪X, H X⟫ / 2` -/

/-- The harmonic part of `X ↦ Xᵀ H X / 2`, a homogeneous harmonic polynomial of degree two. -/
noncomputable def quadraticPoly (H : Matrix (Fin d) (Fin d) ℝ) : homHarmonicPolys d 2 :=
  ⟨harmonicQuadratic 0 0 H, (isHarmonicQuadratic_harmonicQuadratic 0 0 H).1, fun t X => by
    have h₁ : ∀ i j, H i j * (t • X) i * (t • X) j = t ^ 2 * (H i j * X i * X j) := fun i j => by
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [harmonicQuadratic, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, h₁,
      ← Finset.mul_sum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring⟩

theorem quadraticPoly_apply {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.trace = 0) (X : Space d) :
    (quadraticPoly H : Space d → ℝ) X = ⟪X, H.toEuclideanLin X⟫_ℝ / 2 := by
  have htr : ∑ i, H i i = 0 := hH
  change harmonicQuadratic 0 0 H X = _
  rw [real_inner_eq_ofLp_dotProduct, ofLp_toLpLin, toLin'_apply]
  simp only [harmonicQuadratic, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, htr,
    zero_div, zero_mul, sub_zero, dotProduct, mulVec, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem inner_toEuclideanLin_comm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm) (Y U : Space d) :
    ⟪Y, H.toEuclideanLin U⟫_ℝ = ⟪H.toEuclideanLin Y, U⟫_ℝ := by
  rw [real_inner_eq_ofLp_dotProduct, real_inner_eq_ofLp_dotProduct, ofLp_toLpLin, ofLp_toLpLin,
    toLin'_apply, toLin'_apply, dotProduct_mulVec, ← mulVec_transpose, hH.eq]

/-- For symmetric `H`, `P(Y + U) = P(Y) + ⟪H Y, U⟫ + P(U)` where `P(X) = ⟪X, H X⟫ / 2`. -/
theorem inner_toEuclideanLin_add_div_two {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (Y U : Space d) :
    ⟪Y + U, H.toEuclideanLin (Y + U)⟫_ℝ / 2 = ⟪Y, H.toEuclideanLin Y⟫_ℝ / 2 +
      ⟪H.toEuclideanLin Y, U⟫_ℝ + ⟪U, H.toEuclideanLin U⟫_ℝ / 2 := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_toEuclideanLin_comm hH Y U,
    real_inner_comm U (H.toEuclideanLin Y)]
  ring

theorem abs_quadraticPoly_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceFreeUnitBall d)
    (X : Space d) : |(quadraticPoly H : Space d → ℝ) X| ≤ ‖X‖ ^ 2 / 2 := by
  rw [quadraticPoly_apply hH.2.1, abs_div, abs_two]
  refine div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
  rw [sq]
  exact mul_le_mul_of_nonneg_left (hH.2.2 X) (norm_nonneg X)

theorem polyNorm_quadraticPoly_le {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceFreeUnitBall d) :
    polyNorm (quadraticPoly H : Space d → ℝ) ≤ 1 / 2 :=
  polyNorm_le fun X hX => (abs_quadraticPoly_le hH X).trans
    (div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg X) hX) zero_le_two)

/-! ### Differences of quadratic lifts -/

private theorem rpow_le_sq {T : ℝ} (hT : 1 ≤ T) : T ^ (((2 : ℕ) : ℝ) - 1 / 8) ≤ T ^ 2 := by
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

/-- **Differences of a quadratic lift near its center.** Let `IsHomLift ω x T₀ C (1/8) 2 L₂` with
`T₀ > 1` and `C ≥ 0`, and let `x, y` be sites of the infinite cluster at distance at most one.
For trace-free symmetric `H` of operator norm at most one, `|D Q_H| ≤ (1 + C) T₀²`, where
`Q_H = L₂ (quadraticPoly H)`. -/
theorem IsHomLift.abs_sub_quadraticPoly_le {ω : Config d} {x y : Site d} {T₀ C : ℝ}
    {L₂ : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ)} (hQ : IsHomLift ω x T₀ C (1 / 8) 2 L₂)
    (hC : 0 ≤ C) (hT₀ : 1 < T₀) (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H ∈ traceFreeUnitBall d) :
    |L₂ (quadraticPoly H) x - L₂ (quadraticPoly H) y| ≤ (1 + C) * T₀ ^ 2 := by
  set P := quadraticPoly H
  have hxB : x ∈ clusterBall ω x T₀ := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hyB : y ∈ clusterBall ω x T₀ := mem_clusterBall.2 ⟨hy, by linarith⟩
  have e₁ := hQ.abs_sub_le P T₀ le_rfl x hxB
  have e₂ := hQ.abs_sub_le P T₀ le_rfl y hyB
  rw [sub_self] at e₁
  have hP0 : (P : Space d → ℝ) 0 = 0 := by
    rw [quadraticPoly_apply hH.2.1, inner_zero_left, zero_div]
  have hPy : |(P : Space d → ℝ) (toEuclidean y - toEuclidean x)| ≤ 1 / 2 := by
    refine (abs_quadraticPoly_le hH _).trans (div_le_div_of_nonneg_right ?_ zero_le_two)
    rw [← dist_eq_norm]
    exact pow_le_one₀ dist_nonneg hxy
  have hT := rpow_le_sq hT₀.le
  have hpow : 0 ≤ T₀ ^ (((2 : ℕ) : ℝ) - 1 / 8) := Real.rpow_nonneg (by linarith) _
  have hCP : C * polyNorm (P : Space d → ℝ) * T₀ ^ (((2 : ℕ) : ℝ) - 1 / 8) ≤ C / 2 * T₀ ^ 2 :=
    calc C * polyNorm (P : Space d → ℝ) * T₀ ^ (((2 : ℕ) : ℝ) - 1 / 8)
        ≤ C * (1 / 2) * T₀ ^ 2 := mul_le_mul (mul_le_mul_of_nonneg_left
          (polyNorm_quadraticPoly_le hH) hC) hT hpow (by positivity)
      _ = C / 2 * T₀ ^ 2 := by ring
  have hT1 : 1 ≤ T₀ ^ 2 := one_le_pow₀ hT₀.le
  rw [hP0, sub_zero] at e₁
  have := abs_sub_abs_le_abs_sub (L₂ P y) ((P : Space d → ℝ) (toEuclidean y - toEuclidean x))
  calc |L₂ P x - L₂ P y| ≤ |L₂ P x| + |L₂ P y| := abs_sub _ _
    _ ≤ (1 + C) * T₀ ^ 2 := by nlinarith

/-- **Differences of a quadratic lift away from its center.** Let `IsHomLift ω z T₀ C (1/8) 2 L₂`
(quadratic lifts at `z`), and at `x` let `IsHomLift ω x T₀ C (1/8) 2 L₂'` and
`IsLift ω x T₀ C 1 L`, with `1 < T₀ ≤ s` and `|x - z| ≤ s`. Let `Φ` be a coordinate lift at `x`
and `y` a site of the infinite cluster at distance at most one from `x`. For trace-free symmetric
`H` of operator norm at most one, `Q_H = L₂ (quadraticPoly H)` satisfies
`|D Q_H - ⟪ξ, H (x - z)⟫| ≤ (4 C³ + 8 C² + C + 1) (|ξ| s^{1 - 1/8} + T₀²)`, where
`D Q_H = Q_H x - Q_H y` and `ξ = Φ x - Φ y`. -/
theorem abs_sub_sub_inner_quadraticPoly_le {ω : Config d} {z x y : Site d} {T₀ C s : ℝ}
    {L₂ L₂' : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ)}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hQ : IsHomLift ω z T₀ C (1 / 8) 2 L₂) (hQ' : IsHomLift ω x T₀ C (1 / 8) 2 L₂')
    (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀) (hs : T₀ ≤ s)
    (hxz : dist (toEuclidean x) (toEuclidean z) ≤ s) (hx : x ∈ infiniteCluster ω)
    (hy : y ∈ infiniteCluster ω) (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω x Φ) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H ∈ traceFreeUnitBall d) :
    |L₂ (quadraticPoly H) x - L₂ (quadraticPoly H) y -
        ⟪Φ x - Φ y, H.toEuclideanLin (toEuclidean x - toEuclidean z)⟫_ℝ| ≤
      (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * (‖Φ x - Φ y‖ * s ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) := by
  have hC := hL.nonneg
  have hs0 : 0 < s := by linarith
  set P := quadraticPoly H
  set f : Space d → ℝ := (P : Space d → ℝ) with hf
  set Y := toEuclidean x - toEuclidean z
  set G := H.toEuclideanLin Y
  set σ := s ^ ((1 : ℝ) - 1 / 8) with hσ
  set ξ := Φ x - Φ y
  have hσ0 : 0 ≤ σ := Real.rpow_nonneg hs0.le _
  have hG : ‖G‖ ≤ s := (hH.2.2 Y).trans (by rw [← dist_eq_norm]; exact hxz)
  have hfn := polyNorm_quadraticPoly_le hH
  -- powers of `s`
  have hS : s ^ (((2 : ℕ) : ℝ) - 1 / 8) = s * σ := by
    rw [hσ, show ((2 : ℕ) : ℝ) - 1 / 8 = 1 + (1 - 1 / 8) by norm_num, Real.rpow_add hs0,
      Real.rpow_one]
  have h2S : (2 * s) ^ (((2 : ℕ) : ℝ) - 1 / 8) ≤ 4 * (s * σ) := by
    rw [Real.mul_rpow zero_le_two hs0.le, hS]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have := Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two
      (show ((2 : ℕ) : ℝ) - 1 / 8 ≤ 2 by norm_num)
    rwa [Real.rpow_two, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  -- the harmonic function `h`
  set h : Site d → ℝ := fun w => L₂ P w - L 1 (innerPoly G) w - L₂' P w - f Y with hh
  have hharm : ∀ w ∈ clusterBall ω x s, laplacian ω h w = 0 := fun w hw => by
    have hwV := coe_clusterBall_subset x s hw
    rw [hh, laplacian_sub_apply ω (fun w => L₂ P w - L 1 (innerPoly G) w - L₂' P w),
      laplacian_sub_apply ω (fun w => L₂ P w - L 1 (innerPoly G) w), laplacian_sub_apply,
      laplacian_const, hQ.laplacian_eq_zero P w hwV, hQ'.laplacian_eq_zero P w hwV,
      (hL.isHomLift 1 le_rfl).laplacian_eq_zero _ w hwV]
    simp
  have hN : ballSup ω x s h ≤ 4 * C * (s * σ) := by
    refine ballSup_le (by positivity) fun w hw => ?_
    set U := toEuclidean w - toEuclidean x
    have hwz : w ∈ clusterBall ω z (2 * s) := by
      refine mem_clusterBall.2 ⟨(mem_clusterBall.1 hw).1, ?_⟩
      have := dist_triangle (toEuclidean w) (toEuclidean x) (toEuclidean z)
      linarith [(mem_clusterBall.1 hw).2]
    have hexp : f (toEuclidean w - toEuclidean z) = f Y + ⟪G, U⟫_ℝ + f U := by
      rw [show toEuclidean w - toEuclidean z = Y + U by simp only [Y, U]; abel, hf,
        quadraticPoly_apply hH.2.1, quadraticPoly_apply hH.2.1, quadraticPoly_apply hH.2.1,
        inner_toEuclideanLin_add_div_two hH.1]
    have e₁ : |L₂ P w - f (toEuclidean w - toEuclidean z)| ≤ C * (1 / 2) * (4 * (s * σ)) :=
      (hQ.abs_sub_le P (2 * s) (by linarith) w hwz).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hfn hC) h2S (Real.rpow_nonneg (by positivity) _)
          (by positivity))
    have e₂ : |⟪G, coordinateLift (L 1) w⟫_ℝ - ⟪G, U⟫_ℝ| ≤ C * s * σ :=
      (hL.abs_inner_coordinateLift_sub_le G hs hw).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hC) hσ0)
    have e₃ : |L₂' P w - f U| ≤ C * (1 / 2) * (s * σ) :=
      (hQ'.abs_sub_le P s hs w hw).trans (by
        rw [hS]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfn hC) (by positivity))
    have hsum : h w = (L₂ P w - f (toEuclidean w - toEuclidean z)) -
        (⟪G, coordinateLift (L 1) w⟫_ℝ - ⟪G, U⟫_ℝ) - (L₂' P w - f U) := by
      simp only [hh, apply_innerPoly, hexp]
      ring
    rw [hsum]
    have := abs_sub (L₂ P w - f (toEuclidean w - toEuclidean z) -
      (⟪G, coordinateLift (L 1) w⟫_ℝ - ⟪G, U⟫_ℝ)) (L₂' P w - f U)
    have := abs_sub (L₂ P w - f (toEuclidean w - toEuclidean z))
      (⟪G, coordinateLift (L 1) w⟫_ℝ - ⟪G, U⟫_ℝ)
    have : 0 ≤ C * (s * σ) := by positivity
    linarith
  -- `(dif)` for `h` at `x`
  obtain ⟨A, hA, hdif⟩ := hL.exists_abs_sub_sub_inner_le hT₀ (hΦ := hΦ) (coe_clusterBall_subset x s
    (mem_clusterBall.2 ⟨hx, by rw [dist_self]; exact hs0⟩)) hs hharm
  have h₁ := hdif y hy hxy
  have hNs : ballSup ω x s h / s ≤ 4 * C * σ := by
    rw [div_le_iff₀ hs0]
    linarith
  have hA' : ‖A‖ ≤ 4 * C ^ 3 * σ := hA.trans (by
    rw [mul_div_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hNs (sq_nonneg C)])
  have hT : (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * (s * σ) ≤ T₀ ^ 2 := by
    have hr0 : 0 < T₀ / s := div_pos (by linarith) hs0
    have hr1 : T₀ / s ≤ 1 := (div_le_one hs0).2 hs
    have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1
      (show ((2 : ℕ) : ℝ) - 1 / 8 ≤ (2 : ℝ) - 1 / 16 by norm_num)
    calc (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * (s * σ)
        ≤ (T₀ / s) ^ (((2 : ℕ) : ℝ) - 1 / 8) * s ^ (((2 : ℕ) : ℝ) - 1 / 8) := by
          rw [hS]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = T₀ ^ (((2 : ℕ) : ℝ) - 1 / 8) := by
          rw [Real.div_rpow (by linarith) hs0.le, div_mul_cancel₀]
          exact (Real.rpow_pos_of_pos hs0 _).ne'
      _ ≤ T₀ ^ 2 := rpow_le_sq hT₀.le
  have hdifb : 2 * C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * ballSup ω x s h ≤ 8 * C ^ 2 * T₀ ^ 2 := by
    have hp : 0 ≤ (T₀ / s) ^ ((2 : ℝ) - 1 / 16) := Real.rpow_nonneg (by positivity) _
    have := mul_le_mul_of_nonneg_left hN (mul_nonneg (mul_nonneg zero_le_two hC) hp)
    nlinarith
  -- the difference of `h`
  have hDh : h x - h y = (L₂ P x - L₂ P y) - ⟪ξ, G⟫_ℝ - (L₂' P x - L₂' P y) := by
    have hξ : coordinateLift (L 1) x - coordinateLift (L 1) y = ξ :=
      (hL.sub_eq_of_isCoordinateLift (by linarith) hΦ hx hy).symm
    simp only [hh, apply_innerPoly]
    rw [← hξ, inner_sub_left, real_inner_comm (coordinateLift (L 1) x) G,
      real_inner_comm (coordinateLift (L 1) y) G]
    ring
  have hQ'b := hQ'.abs_sub_quadraticPoly_le hC hT₀ hx hy hxy hH
  have hAξ : |⟪ξ, A⟫_ℝ| ≤ ‖ξ‖ * (4 * C ^ 3 * σ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA' (norm_nonneg _))
  have hsplit : L₂ P x - L₂ P y - ⟪ξ, G⟫_ℝ =
      (h x - h y - ⟪ξ, A⟫_ℝ) + ⟪ξ, A⟫_ℝ + (L₂' P x - L₂' P y) := by
    rw [hDh]
    ring
  rw [hsplit]
  have := abs_add_le (h x - h y - ⟪ξ, A⟫_ℝ + ⟪ξ, A⟫_ℝ) (L₂' P x - L₂' P y)
  have := abs_add_le (h x - h y - ⟪ξ, A⟫_ℝ) ⟪ξ, A⟫_ℝ
  have hξσ : 0 ≤ ‖ξ‖ * σ := by positivity
  have hT0 : 0 ≤ T₀ ^ 2 := sq_nonneg _
  have hC3 : 0 ≤ C ^ 3 := by positivity
  nlinarith

/-! ### `(jets)` for quadratic lifts -/

/-- **`(jets)` for the quadratic lifts.** Let `d ≥ 2`, and let `Q_H = L₂ (quadraticPoly H)` be the
lifts of `X ↦ ⟪X, H X⟫ / 2` centered at `x₁` (`IsHomLift ω x₁ T₀ C (1/8) 2 L₂`). At `x₂` let
`IsHomLift ω x₂ T₀ C (1/8) 2 L₂'` and `IsLift ω x₂ T₀ C 1 L`, let `Φ₂` be a coordinate lift at
`x₂` and `ξ₂ = Φ₂ x₂ - Φ₂ y₂`; let `ξ₁ ∈ ℝ^d`. Let `y_i` be sites of the infinite cluster at
distance at most one from `x_i`, `D_i(H) = Q_H x_i - Q_H y_i`, `s = |x₂ - x₁|` with
`1 < T₀ ≤ s ≤ K l`, `0 < l`, and with `K₀ = 4 C³ + 8 C² + C + 1` suppose
`12 K₀ T₀² ≤ s |ξ₁|` and `12 K₀ (|ξ₂| s^{1 - 1/8} + T₀²) ≤ s |ξ₂|`. Then, with
`B₁ = a₁ ξ₁ + a₂ ξ₂`, `B₂(H) = a₁ D₁(H) + a₂ D₂(H)` and `R = |B₁| / l + s (|a₁ ξ₁| + |a₂ ξ₂|) / l²`,
`R / (13 + 2 K) ≤ |B₁| / l + ‖B₂‖ / l² ≤ 2 R`. -/
theorem jets_equiv_of_isLift (hd : 2 ≤ d) {ω : Config d} {x₁ y₁ x₂ y₂ : Site d}
    {T₀ C s l K a₁ a₂ : ℝ} {L₂ L₂' : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ)}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hQ₁ : IsHomLift ω x₁ T₀ C (1 / 8) 2 L₂) (hQ₂ : IsHomLift ω x₂ T₀ C (1 / 8) 2 L₂')
    (hL : IsLift ω x₂ T₀ C 1 L) (hT₀ : 1 < T₀)
    (hs : dist (toEuclidean x₂) (toEuclidean x₁) = s) (hsT : T₀ ≤ s) (hl : 0 < l)
    (hsl : s ≤ K * l) (hx₁ : x₁ ∈ infiniteCluster ω) (hy₁ : y₁ ∈ infiniteCluster ω)
    (hx₂ : x₂ ∈ infiniteCluster ω) (hy₂ : y₂ ∈ infiniteCluster ω)
    (hxy₁ : dist (toEuclidean y₁) (toEuclidean x₁) ≤ 1)
    (hxy₂ : dist (toEuclidean y₂) (toEuclidean x₂) ≤ 1) {ξ₁ : Space d} {Φ₂ : Site d → Space d}
    (hΦ₂ : IsCoordinateLift ω x₂ Φ₂)
    (hξ₁ : 12 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * T₀ ^ 2 ≤ s * ‖ξ₁‖)
    (hξ₂ : 12 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) *
      (‖Φ₂ x₂ - Φ₂ y₂‖ * s ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) ≤ s * ‖Φ₂ x₂ - Φ₂ y₂‖) :
    (‖a₁ • ξ₁ + a₂ • (Φ₂ x₂ - Φ₂ y₂)‖ / l +
          s * (‖a₁ • ξ₁‖ + ‖a₂ • (Φ₂ x₂ - Φ₂ y₂)‖) / l ^ 2) / (13 + 2 * K) ≤
        ‖a₁ • ξ₁ + a₂ • (Φ₂ x₂ - Φ₂ y₂)‖ / l + traceFreeDualNorm d (fun H =>
          a₁ * (L₂ (quadraticPoly H) x₁ - L₂ (quadraticPoly H) y₁) +
            a₂ * (L₂ (quadraticPoly H) x₂ - L₂ (quadraticPoly H) y₂)) / l ^ 2 ∧
      ‖a₁ • ξ₁ + a₂ • (Φ₂ x₂ - Φ₂ y₂)‖ / l + traceFreeDualNorm d (fun H =>
          a₁ * (L₂ (quadraticPoly H) x₁ - L₂ (quadraticPoly H) y₁) +
            a₂ * (L₂ (quadraticPoly H) x₂ - L₂ (quadraticPoly H) y₂)) / l ^ 2 ≤
        2 * (‖a₁ • ξ₁ + a₂ • (Φ₂ x₂ - Φ₂ y₂)‖ / l +
          s * (‖a₁ • ξ₁‖ + ‖a₂ • (Φ₂ x₂ - Φ₂ y₂)‖) / l ^ 2) := by
  have hC := hL.nonneg
  set K₀ := 4 * C ^ 3 + 8 * C ^ 2 + C + 1 with hK₀
  have hΔ : ‖toEuclidean x₂ - toEuclidean x₁‖ = s := by rw [← dist_eq_norm, hs]
  refine jets_equiv hd hl hΔ hsl (η := 1 / 12) le_rfl (fun H hH => ?_) (fun H hH => ?_)
  · have h₁ := hQ₁.abs_sub_quadraticPoly_le hC hT₀ hx₁ hy₁ hxy₁ hH
    have h₂ : (1 + C) * T₀ ^ 2 ≤ K₀ * T₀ ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg hC 3]) (sq_nonneg _)
    linarith
  · have h₁ := abs_sub_sub_inner_quadraticPoly_le hQ₁ hQ₂ hL hT₀ hsT hs.le hx₂ hy₂ hxy₂ hΦ₂ hH
    linarith

end SandpileBall
