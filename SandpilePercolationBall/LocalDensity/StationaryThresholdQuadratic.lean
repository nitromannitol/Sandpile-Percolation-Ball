import SandpilePercolationBall.Lifts.LiftCoordinate
import SandpilePercolationBall.Continuum.SecondOrderQuadratic
import SandpilePercolationBall.Continuum.LaplacianCalculus

/-!
# A directional harmonic quadratic

For a unit vector `v ∈ ℝ^d`, the quadratic `X ↦ ⟪v, X⟫² - ‖X‖² / d` (`directionalQuadratic v`)
is a homogeneous harmonic polynomial of degree two: its Hessian is the trace-free symmetric form
`2 v ⊗ v - (2 / d) I`. On the closed unit ball it is bounded by `2` in absolute value, and the
coordinates `X ↦ X i` are bounded by `1`.

* `directionalQuadratic_mem_homHarmonicPolys`: `X ↦ ⟪v, X⟫² - ‖X‖² / d` belongs to
  `homHarmonicPolys d 2`.
* `polyNorm_directionalQuadratic_le`, `polyNorm_coordPoly_le`: the bounds on the norms.
-/

open InnerProductSpace Filter Laplacian
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- A unit vector of `ℝ^d` exists only in positive dimension. -/
theorem pos_of_norm_eq_one {v : Space d} (hv : ‖v‖ = 1) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim v 0, norm_zero] at hv
    exact absurd hv zero_ne_one
  · exact hd

/-- The quadratic `X ↦ ⟪v, X⟫² - ‖X‖² / d`. -/
noncomputable def directionalQuadratic (v : Space d) (X : Space d) : ℝ :=
  ⟪v, X⟫_ℝ ^ 2 - ‖X‖ ^ 2 / d

theorem directionalQuadratic_apply (v X : Space d) :
    directionalQuadratic v X = ⟪v, X⟫_ℝ ^ 2 - ‖X‖ ^ 2 / d :=
  rfl

theorem directionalQuadratic_zero (v : Space d) : directionalQuadratic v 0 = 0 := by
  simp [directionalQuadratic]

/-- The symmetric bilinear form `(u, w) ↦ 2 ⟪v, u⟫ ⟪v, w⟫ - (2 / d) ⟪u, w⟫`, the Hessian of
`directionalQuadratic v`. -/
noncomputable def directionalHessian (v : Space d) : Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ v).smulRight (innerSL ℝ v) -
    (2 / d : ℝ) • (show Space d →L[ℝ] Space d →L[ℝ] ℝ from innerSL ℝ)

theorem directionalHessian_apply (v u w : Space d) :
    directionalHessian v u w = 2 * (⟪v, u⟫_ℝ * ⟪v, w⟫_ℝ) - 2 / d * ⟪u, w⟫_ℝ :=
  rfl

theorem directionalHessian_comm (v u w : Space d) :
    directionalHessian v u w = directionalHessian v w u := by
  rw [directionalHessian_apply, directionalHessian_apply, real_inner_comm u w]
  ring

theorem directionalQuadratic_eq (v X : Space d) :
    directionalQuadratic v X = 0 + (0 : Space d →L[ℝ] ℝ) X + directionalHessian v X X / 2 := by
  rw [directionalQuadratic_apply, directionalHessian_apply, real_inner_self_eq_norm_sq]
  simp only [zero_apply]
  ring

theorem contDiff_directionalQuadratic (v : Space d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (directionalQuadratic v) :=
  ((contDiff_const.inner ℝ contDiff_id).pow 2).sub ((contDiff_norm_sq ℝ).div_const _)

/-- The Laplacian of `X ↦ ⟪v, X⟫² - ‖X‖² / d` vanishes for a unit vector `v`. -/
theorem laplacian_directionalQuadratic {v : Space d} (hv : ‖v‖ = 1) :
    Δ (directionalQuadratic v) = 0 := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pos_of_norm_eq_one hv).ne'
  funext x
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_sum_fderiv_fderiv e,
    fderiv_fderiv_quadratic (directionalHessian_comm v) (directionalQuadratic_eq v) x]
  have h₁ : ∑ i, ⟪v, e i⟫_ℝ * ⟪v, e i⟫_ℝ = 1 :=
    calc ∑ i, ⟪v, e i⟫_ℝ * ⟪v, e i⟫_ℝ = ∑ i, ⟪v, e i⟫_ℝ * ⟪e i, v⟫_ℝ :=
          Finset.sum_congr rfl fun i _ => by rw [real_inner_comm v (e i)]
      _ = ⟪v, v⟫_ℝ := e.sum_inner_mul_inner v v
      _ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have h₂ : ∑ i, ⟪e i, e i⟫_ℝ = d := by
    simp [e.orthonormal.1]
  simp only [directionalHessian_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, h₁, h₂,
    Pi.zero_apply]
  rw [div_mul_cancel₀ _ hd]
  norm_num

/-- For a unit vector `v`, `X ↦ ⟪v, X⟫² - ‖X‖² / d` is a homogeneous harmonic polynomial of
degree 2. -/
theorem directionalQuadratic_mem_homHarmonicPolys {v : Space d} (hv : ‖v‖ = 1) :
    directionalQuadratic v ∈ homHarmonicPolys d 2 := by
  refine mem_homHarmonicPolys.2 ⟨fun x _ => ⟨(contDiff_directionalQuadratic v).contDiffAt,
    Eventually.of_forall fun y => congrFun (laplacian_directionalQuadratic hv) y⟩,
    fun t X => ?_⟩
  simp only [directionalQuadratic_apply, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  ring

theorem polyNorm_directionalQuadratic_le {v : Space d} (hv : ‖v‖ = 1) :
    polyNorm (directionalQuadratic v) ≤ 2 := by
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (pos_of_norm_eq_one hv)
  refine polyNorm_le fun X hX => ?_
  have h₁ : ⟪v, X⟫_ℝ ^ 2 ≤ 1 := by
    refine (sq_le_one_iff_abs_le_one _).2 ((abs_real_inner_le_norm v X).trans ?_)
    rwa [hv, one_mul]
  have h₂ : ‖X‖ ^ 2 / d ≤ 1 :=
    (div_le_self (by positivity) hd).trans (pow_le_one₀ (norm_nonneg X) hX)
  have h₃ : 0 ≤ ‖X‖ ^ 2 / d := by positivity
  rw [directionalQuadratic_apply, abs_le]
  constructor <;> linarith [sq_nonneg ⟪v, X⟫_ℝ]

theorem polyNorm_coordPoly_le (i : Fin d) : polyNorm (coordPoly i : Space d → ℝ) ≤ 1 :=
  polyNorm_le fun X hX => by
    rw [coordPoly_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le X i).trans hX

end SandpileBall
