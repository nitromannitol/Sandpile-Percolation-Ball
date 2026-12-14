import SandpilePercolationBall.Continuum.HarmonicEstimatesPolynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Harmonic polynomials of degree at most two

Let `E` be a finite-dimensional real inner product space. A function `Q : E → ℝ` is a *harmonic
quadratic* (`IsHarmonicQuadratic Q`) if it is harmonic on the whole space and has the form
`Q(X) = c + ℓ(X) + b(X, X) / 2` for a constant `c`, a continuous linear form `ℓ` and a symmetric
continuous bilinear form `b`.

* `hasFDerivAt_quadratic`: the gradient `∇Q(X) = ℓ + b(X, ·)` is affine.
* `sum_eq_zero_of_harmonicOnNhd_quadratic`: harmonicity means that `b` has trace zero,
  `∑ᵢ b(eᵢ, eᵢ) = 0` in any orthonormal basis `(eᵢ)`.
* `IsHarmonicQuadratic.add`, `isHarmonicQuadratic_zero`: harmonic quadratics form an additive
  group.
* `isHarmonicQuadratic_of_eq_sub`: the form may be centered at any point `X₁`.
* `HarmonicAt.isHarmonicQuadratic_taylorPoly`: the second-order Taylor polynomial of a function
  harmonic near a point is a harmonic quadratic.
-/

open InnerProductSpace Set Filter Topology Laplacian

namespace SandpileBall

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of `X ↦ c + ℓ(X) + b(X, X) / 2` for a symmetric bilinear form `b` is the
affine map `X ↦ ℓ + b(X, ·)`. -/
theorem hasFDerivAt_quadratic (c : ℝ) (ℓ : E →L[ℝ] ℝ) {b : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ u v, b u v = b v u) (X : E) :
    HasFDerivAt (fun Y => c + ℓ Y + b Y Y / 2) (ℓ + b X) X := by
  have h1 : HasFDerivAt (fun Y => b Y Y) ((b X).comp (ContinuousLinearMap.id ℝ E) + b.flip X) X :=
    b.hasFDerivAt.clm_apply (hasFDerivAt_id X)
  have h2 := h1.mul_const (2⁻¹ : ℝ)
  simp_rw [← div_eq_mul_inv] at h2
  refine ((ℓ.hasFDerivAt.const_add c).add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_id',
    Function.comp_apply, id_eq, ContinuousLinearMap.flip_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, hb v X]
  ring

/-- The second derivative of `X ↦ c + ℓ(X) + b(X, X) / 2` for a symmetric bilinear form `b` is
`b`. -/
theorem fderiv_fderiv_quadratic {Q : E → ℝ} {c : ℝ} {ℓ : E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ∀ u v, b u v = b v u) (hQ : ∀ X, Q X = c + ℓ X + b X X / 2) (X : E) :
    fderiv ℝ (fderiv ℝ Q) X = b := by
  have hQ' : Q = fun Y => c + ℓ Y + b Y Y / 2 := funext hQ
  have h1 : fderiv ℝ Q = fun Y => ℓ + b Y := by
    funext Y
    rw [hQ']
    exact (hasFDerivAt_quadratic c ℓ hb Y).fderiv
  rw [h1]
  exact (b.hasFDerivAt.const_add ℓ).fderiv

end Calculus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- `Q` is a harmonic polynomial of degree at most two: `Q` is harmonic on the whole space and
`Q(X) = c + ℓ(X) + b(X, X) / 2` for a constant `c`, a linear form `ℓ` and a symmetric bilinear
form `b`. Harmonicity amounts to `b` having trace zero
(`sum_eq_zero_of_harmonicOnNhd_quadratic`). -/
def IsHarmonicQuadratic (Q : E → ℝ) : Prop :=
  HarmonicOnNhd Q univ ∧ ∃ (c : ℝ) (ℓ : E →L[ℝ] ℝ) (b : E →L[ℝ] E →L[ℝ] ℝ),
    (∀ u v, b u v = b v u) ∧ ∀ X, Q X = c + ℓ X + b X X / 2

/-- A harmonic function of the form `c + ℓ(X) + b(X, X) / 2`, with `b` symmetric, has `b` of trace
zero: `∑ᵢ b(eᵢ, eᵢ) = 0` in any orthonormal basis `(eᵢ)`. -/
theorem sum_eq_zero_of_harmonicOnNhd_quadratic {Q : E → ℝ} (hQh : HarmonicOnNhd Q univ) {c : ℝ}
    {ℓ : E →L[ℝ] ℝ} {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ u v, b u v = b v u)
    (hQ : ∀ X, Q X = c + ℓ X + b X X / 2) {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) :
    ∑ i, b (e i) (e i) = 0 := by
  have h := HarmonicOnNhd.laplacian_eq_zero hQh (mem_univ (0 : E))
  rwa [laplacian_eq_sum_fderiv_fderiv e, fderiv_fderiv_quadratic hb hQ] at h

theorem isHarmonicQuadratic_zero : IsHarmonicQuadratic (fun _ : E => (0 : ℝ)) :=
  ⟨harmonicOnNhd_const 0, 0, 0, 0, fun _ _ => rfl, fun _ => by simp⟩

theorem IsHarmonicQuadratic.add {Q₁ Q₂ : E → ℝ} (h₁ : IsHarmonicQuadratic Q₁)
    (h₂ : IsHarmonicQuadratic Q₂) : IsHarmonicQuadratic (fun X => Q₁ X + Q₂ X) := by
  obtain ⟨hh₁, c₁, ℓ₁, b₁, hb₁, hQ₁⟩ := h₁
  obtain ⟨hh₂, c₂, ℓ₂, b₂, hb₂, hQ₂⟩ := h₂
  refine ⟨hh₁.add hh₂, c₁ + c₂, ℓ₁ + ℓ₂, b₁ + b₂, fun u v => ?_, fun X => ?_⟩
  · simp only [add_apply, hb₁ u v, hb₂ u v]
  · simp only [hQ₁, hQ₂, add_apply]
    ring

/-- A harmonic function of the form `c + ℓ(X - X₁) + b(X - X₁, X - X₁) / 2`, with `b` symmetric,
is a harmonic quadratic. -/
theorem isHarmonicQuadratic_of_eq_sub {Q : E → ℝ} (hQh : HarmonicOnNhd Q univ) (X₁ : E) (c : ℝ)
    (ℓ : E →L[ℝ] ℝ) {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ u v, b u v = b v u)
    (hQ : ∀ X, Q X = c + ℓ (X - X₁) + b (X - X₁) (X - X₁) / 2) : IsHarmonicQuadratic Q := by
  refine ⟨hQh, c - ℓ X₁ + b X₁ X₁ / 2, ℓ - b X₁, b, hb, fun X => ?_⟩
  rw [hQ X]
  simp only [map_sub, sub_apply]
  rw [hb X X₁]
  ring

/-- **The second-order Taylor polynomial of a harmonic function is a harmonic quadratic.** -/
theorem HarmonicAt.isHarmonicQuadratic_taylorPoly {W : E → ℝ} {x₀ : E} (hW : HarmonicAt W x₀) :
    IsHarmonicQuadratic (taylorPoly W x₀ 2) := by
  have hsymm : IsSymmSndFDerivAt ℝ W x₀ := hW.1.isSymmSndFDerivAt (by simp)
  refine isHarmonicQuadratic_of_eq_sub (HarmonicAt.harmonicOnNhd_taylorPoly hW 2) x₀ (W x₀)
    (fderiv ℝ W x₀) (b := fderiv ℝ (fderiv ℝ W) x₀) (fun u v => hsymm u v) fun X => ?_
  simp [taylorPoly, Finset.sum_range_succ, iteratedFDeriv_two_apply, iteratedFDeriv_one_apply]
  ring

end SandpileBall
