import SandpilePercolationBall.Green.JetsLift

/-!
# Homogeneous harmonic quadratics as multiples of bounded quadratic forms

Let `P` be a homogeneous harmonic polynomial of degree two on `ℝ^d` and
`‖P‖ = sup_{|X| ≤ 1} |P(X)|` (`polyNorm`). Then `P(X) = ⟪X, G X⟫ / 2` for the Hessian
`G = D²P(0)`, a symmetric matrix which is trace free since `P` is harmonic. Its operator norm is
controlled by `‖P‖`: by polarization and the parallelogram law,
`⟪Y, G X⟫ = (P(X + Y) - P(X - Y)) / 2 ≤ ‖P‖ (|X|² + |Y|²)`, and testing this with `|X| G X` and
`|G X| X` gives `|G X| ≤ 2 ‖P‖ |X|`. Hence `H = G / (2 ‖P‖)` lies in the trace-free unit ball and
`P = 2 ‖P‖ · quadraticPoly H` (`exists_eq_smul_quadraticPoly`).
-/

open InnerProductSpace Matrix

namespace SandpileBall

variable {d : ℕ}

/-- The matrix `(b(eᵢ, eⱼ))ᵢⱼ` of a bilinear form `b` on `ℝ^d` represents it:
`⟪X, M Y⟫ = b(X, Y)`. -/
private theorem inner_toEuclideanLin_of_bilin (b : Space d →L[ℝ] Space d →L[ℝ] ℝ)
    (X Y : Space d) :
    ⟪X, (Matrix.of fun i j => b (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ j)).toEuclideanLin Y⟫_ℝ = b X Y := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hX : ∑ i, X i • e i = X := e.sum_repr X
  have hY : ∑ j, Y j • e j = Y := e.sum_repr Y
  rw [real_inner_eq_ofLp_dotProduct, ofLp_toLpLin, toLin'_apply]
  conv_rhs => rw [← hX, ← hY]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, dotProduct,
    mulVec, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Every homogeneous harmonic quadratic `P` is `2 ‖P‖` times the harmonic quadratic
`X ↦ ⟪X, H X⟫ / 2` of a trace-free symmetric matrix `H` of operator norm at most one. -/
theorem exists_eq_smul_quadraticPoly (P : homHarmonicPolys d 2) :
    ∃ H ∈ traceFreeUnitBall d, P = (2 * polyNorm (P : Space d → ℝ)) • quadraticPoly H := by
  set f : Space d → ℝ := (P : Space d → ℝ) with hfP
  have hf : f ∈ homHarmonicPolys d 2 := P.2
  set p := polyNorm f with hp
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  set B := fderiv ℝ (fderiv ℝ f) 0
  have hB : ∀ u v, B u v = B v u :=
    (contDiff_of_mem_homHarmonicPolys hf (n := 2)).contDiffAt.isSymmSndFDerivAt (by simp)
  have hfB : ∀ X, f X = 0 + (0 : Space d →L[ℝ] ℝ) X + B X X / 2 := fun X => by
    conv_lhs => rw [← homComponent_self_of_mem_homHarmonicPolys hf]
    simp [homComponent, iteratedFDeriv_two_apply, B]
    ring
  set G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => B (e i) (e j)
  have hGf : ∀ X, f X = ⟪X, G.toEuclideanLin X⟫_ℝ / 2 := fun X => by
    rw [inner_toEuclideanLin_of_bilin, hfB]
    simp
  have hGs : G.IsSymm := IsSymm.ext fun i j => hB _ _
  have hGt : G.trace = 0 := sum_eq_zero_of_harmonicOnNhd_quadratic hf.1 hB hfB e
  -- polarization: `⟪Y, G X⟫ ≤ ‖P‖ (|X|² + |Y|²)`
  have hpol : ∀ X Y, ⟪Y, G.toEuclideanLin X⟫_ℝ ≤ p * (‖X‖ ^ 2 + ‖Y‖ ^ 2) := fun X Y => by
    have h₁ := inner_toEuclideanLin_add_div_two hGs X Y
    have h₂ := inner_toEuclideanLin_add_div_two hGs X (-Y)
    rw [map_neg, inner_neg_neg, inner_neg_right] at h₂
    rw [← hGf, ← hGf, ← hGf] at h₁ h₂
    have h₃ := (le_abs_self _).trans (abs_le_polyNorm_mul_pow hf (X + Y))
    have h₄ := (neg_le_abs _).trans (abs_le_polyNorm_mul_pow hf (X + -Y))
    have h₅ := norm_add_sq_real X Y
    have h₆ := norm_add_sq_real X (-Y)
    rw [inner_neg_right, norm_neg] at h₆
    rw [real_inner_comm]
    linear_combination (h₃ + h₄ + p * (h₅ + h₆) - h₁ + h₂) / 2
  -- the operator norm of `G` is at most `2 ‖P‖`
  have hop : ∀ X, ‖G.toEuclideanLin X‖ ≤ 2 * p * ‖X‖ := fun X => by
    rcases eq_or_ne X 0 with rfl | hX
    · simp
    set a := ‖X‖
    set g := ‖G.toEuclideanLin X‖
    have ha : 0 < a := norm_pos_iff.2 hX
    rcases (norm_nonneg (G.toEuclideanLin X)).eq_or_lt with hg | hg
    · have hg0 : g = 0 := hg.symm
      rw [hg0]
      exact mul_nonneg (mul_nonneg zero_le_two (polyNorm_nonneg f)) ha.le
    have h := hpol (g • X) (a • G.toEuclideanLin X)
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm] at h
    refine le_of_mul_le_mul_left ?_ (mul_pos ha (pow_pos hg 2) : 0 < a * g ^ 2)
    linear_combination h
  rcases (polyNorm_nonneg f).eq_or_lt with hp0 | hp0 <;> rw [← hp] at hp0
  · refine ⟨0, zero_mem_traceFreeUnitBall, Subtype.ext ?_⟩
    rw [← hp0, mul_zero, zero_smul, Submodule.coe_zero, ← hfP]
    exact eq_zero_of_polyNorm_eq_zero hf hp0.symm
  have hH : ((2 * p)⁻¹ • G).trace = 0 := by rw [trace_smul, hGt, smul_zero]
  refine ⟨(2 * p)⁻¹ • G, ⟨hGs.smul _, hH, fun X => ?_⟩, Subtype.ext (funext fun X => ?_)⟩
  · rw [LinearEquiv.map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
    exact hop X
  · rw [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, quadraticPoly_apply hH,
      LinearEquiv.map_smul, LinearMap.smul_apply, real_inner_smul_right, ← hfP, hGf,
      mul_div_assoc, mul_inv_cancel_left₀ (mul_pos two_pos hp0).ne']

end SandpileBall
