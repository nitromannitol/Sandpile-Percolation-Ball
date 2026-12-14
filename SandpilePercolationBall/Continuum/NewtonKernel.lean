import SandpilePercolationBall.Continuum.NewtonRadial
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The regularized fundamental solution

For `ε > 0` the regularized fundamental solution is `Γ_ε(X) = Γ(√(|X|² + ε²))`, where
`Γ = fundamentalSolution d a`. It is smooth on the whole space, and its Laplacian is explicit:

* `contDiff_regularizedFundamentalSolution`: `Γ_ε` is smooth;
* `fderiv_regularizedFundamentalSolution_apply`:
  `∂ᵥ Γ_ε(y) = -⟪v, y⟫ / (d ω_d a (|y|² + ε²)^{d/2})`;
* `laplacian_regularizedFundamentalSolution`:
  `-a Δ Γ_ε(x) = ε² / (ω_d (|x|² + ε²)^{(d+2)/2})`.

The right-hand side of the last identity is `ε^{-d} η(x / ε)`, where
`η(y) = (1 + |y|²)^{-(d+2)/2} / ω_d` is an approximate identity of total mass one
(see `SandpilePercolationBall.Continuum.NewtonFundamental`).

The statements hold in any real inner product space `E` of dimension `d`.
-/

open MeasureTheory Real Set Filter Topology Metric Module Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The regularized kernel and its derivatives -/

/-- The regularized fundamental solution `Γ_ε(X) = Γ(√(|X|² + ε²))`. -/
noncomputable def regularizedFundamentalSolution (d : ℕ) (a ε : ℝ) (X : E) : ℝ :=
  fundamentalSolution d a √(‖X‖ ^ 2 + ε ^ 2)

/-- The derivative of `y ↦ √(|y|² + ε²)` is `y ↦ ⟪x, y⟫ / √(|x|² + ε²)`. -/
theorem hasFDerivAt_sqrt_norm_sq_add {ε : ℝ} (hε : 0 < ε) (x : E) :
    HasFDerivAt (fun y : E => √(‖y‖ ^ 2 + ε ^ 2)) ((√(‖x‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  convert ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).sqrt hpos.ne' using 1
  ext v
  simp
  field_simp

/-- The regularized fundamental solution is smooth. -/
theorem contDiff_regularizedFundamentalSolution {n : WithTop ℕ∞} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ n (regularizedFundamentalSolution (E := E) d a ε) := by
  have hρ : ContDiff ℝ n (fun y : E => √(‖y‖ ^ 2 + ε ^ 2)) :=
    ((contDiff_norm_sq ℝ).add contDiff_const).sqrt fun y => by positivity
  exact contDiff_iff_contDiffAt.mpr fun y =>
    (contDiffAt_fundamentalSolution (sqrt_pos.mpr (by positivity)).ne').comp y hρ.contDiffAt

/-- The directional derivatives of the regularized kernel:
`∂ᵥ Γ_ε(y) = -⟪v, y⟫ / (d ω_d a (|y|² + ε²)^{d/2})`. -/
theorem fderiv_regularizedFundamentalSolution_apply (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε)
    (y v : E) :
    fderiv ℝ (regularizedFundamentalSolution d a ε) y v =
      ⟪v, y⟫_ℝ * (-(d * unitBallVolume d * a)⁻¹ * (√(‖y‖ ^ 2 + ε ^ 2) ^ d)⁻¹) := by
  have hρ : 0 < √(‖y‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr (by positivity)
  have h := (hasDerivAt_fundamentalSolution (a := a) hd hρ).comp_hasFDerivAt y
    (hasFDerivAt_sqrt_norm_sq_add hε y)
  rw [show regularizedFundamentalSolution d a ε =
    fundamentalSolution d a ∘ fun y : E => √(‖y‖ ^ 2 + ε ^ 2) from rfl, h.fderiv]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    Nat.add_sub_cancel, real_inner_comm v y]
  ring

/-- The second directional derivatives of the regularized kernel, in the form
`∂ᵥ(∂ᵥ Γ_ε)(x) = L v` for an explicit continuous linear map `L`. -/
theorem hasFDerivAt_fderiv_regularizedFundamentalSolution_apply (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (v x : E) :
    HasFDerivAt (fun y => fderiv ℝ (regularizedFundamentalSolution d a ε) y v)
      (⟪v, x⟫_ℝ • (-(d * unitBallVolume d * a)⁻¹ •
          ((-(d * √(‖x‖ ^ 2 + ε ^ 2) ^ (d - 1)) / (√(‖x‖ ^ 2 + ε ^ 2) ^ d) ^ 2) •
            ((√(‖x‖ ^ 2 + ε ^ 2))⁻¹ • innerSL ℝ x))) +
        (-(d * unitBallVolume d * a)⁻¹ * (√(‖x‖ ^ 2 + ε ^ 2) ^ d)⁻¹) • innerSL ℝ v) x := by
  have hρ : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr (by positivity)
  have h1 : HasFDerivAt (fun y : E => ⟪v, y⟫_ℝ) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
  have h2 := ((hasDerivAt_pow d (√(‖x‖ ^ 2 + ε ^ 2))).inv (pow_ne_zero _ hρ.ne')).comp_hasFDerivAt
    x (hasFDerivAt_sqrt_norm_sq_add hε x)
  have h3 := h1.mul (h2.const_mul (-(d * unitBallVolume d * a)⁻¹))
  rw [show (fun y => fderiv ℝ (regularizedFundamentalSolution d a ε) y v) = fun y : E =>
    ⟪v, y⟫_ℝ * (-(d * unitBallVolume d * a)⁻¹ * (√(‖y‖ ^ 2 + ε ^ 2) ^ d)⁻¹) from
    funext fun y => fderiv_regularizedFundamentalSolution_apply hd hε y v]
  exact h3

/-- Algebraic core of `laplacian_regularizedFundamentalSolution`. -/
private lemma laplacian_aux {n : ℕ} {ρ s ε w a : ℝ} (hρ : 0 < ρ) (hρs : ρ ^ 2 = s + ε ^ 2)
    (hw : w ≠ 0) (ha : a ≠ 0) :
    -(((n + 1 : ℕ) : ℝ) * w * a)⁻¹ * (-(((n + 1 : ℕ) : ℝ) * ρ ^ n) / (ρ ^ (n + 1)) ^ 2) * ρ⁻¹ *
        s + ((n + 1 : ℕ) : ℝ) * (-(((n + 1 : ℕ) : ℝ) * w * a)⁻¹ * (ρ ^ (n + 1))⁻¹) =
      -(ε ^ 2 / ρ ^ (n + 1 + 2)) / (w * a) := by
  have hs : s = ρ ^ 2 - ε ^ 2 := by linarith
  subst hs
  have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

variable [FiniteDimensional ℝ E]

/-- The Laplacian of the regularized kernel: `-a Δ Γ_ε = ε² / (ω_d (|x|² + ε²)^{(d+2)/2})`, an
approximate identity. -/
theorem laplacian_regularizedFundamentalSolution (hd : 2 ≤ d) (hE : finrank ℝ E = d)
    (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (regularizedFundamentalSolution (E := E) d a ε) x =
      -(ε ^ 2 / √(‖x‖ ^ 2 + ε ^ 2) ^ (d + 2)) / (unitBallVolume d * a) := by
  set b := stdOrthonormalBasis ℝ E
  have hC : ContDiff ℝ 2 (regularizedFundamentalSolution (E := E) d a ε) :=
    contDiff_regularizedFundamentalSolution hε
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (regularizedFundamentalSolution (E := E) d a ε)) x :=
    (hC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have key : ∀ v : E, fderiv ℝ (fderiv ℝ (regularizedFundamentalSolution d a ε)) x v v =
      fderiv ℝ (fun y => fderiv ℝ (regularizedFundamentalSolution d a ε) y v) x v := by
    intro v
    rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
    simp
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, key,
    (hasFDerivAt_fderiv_regularizedFundamentalSolution_apply hd hε _ x).fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul,
    b.inner_eq_one, mul_one]
  have hsq : √(‖x‖ ^ 2 + ε ^ 2) ^ 2 = ‖x‖ ^ 2 + ε ^ 2 := sq_sqrt (by positivity)
  have hρ : 0 < √(‖x‖ ^ 2 + ε ^ 2) := sqrt_pos.mpr (by positivity)
  set ρ := √(‖x‖ ^ 2 + ε ^ 2)
  set c := -((d : ℝ) * unitBallVolume d * a)⁻¹
  set D := -((d : ℝ) * ρ ^ (d - 1)) / (ρ ^ d) ^ 2
  have hterm : ∀ i, ⟪b i, x⟫_ℝ * (c * (D * (ρ⁻¹ * ⟪x, b i⟫_ℝ))) + c * (ρ ^ d)⁻¹ =
      c * D * ρ⁻¹ * (⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) + c * (ρ ^ d)⁻¹ := fun i => by ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.sum_inner_mul_inner, real_inner_self_eq_norm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hE]
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  simp only [c, D, Nat.add_sub_cancel]
  exact laplacian_aux hρ hsq (unitBallVolume_pos _).ne' ha.ne'

end SandpileBall
