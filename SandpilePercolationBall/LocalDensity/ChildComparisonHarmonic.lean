import SandpilePercolationBall.LocalDensity.ChildComparisonPoly
import SandpilePercolationBall.Continuum.SecondOrderQuadratic
import SandpilePercolationBall.Continuum.WeakPoisson

/-!
# The harmonic part of a cell polynomial is a harmonic quadratic

For a net member `F` of class `C²` the function
`H(X) = (T₂F(X₀)(X) - F(X₀)) + τ ⟨λ, X - X₀⟩ + d_C |X - X₀|²` vanishes at `X₀` and equals
`ℓ(X - X₀) + b(X - X₀, X - X₀) / 2` with `ℓ = DF(X₀) + τ ⟨λ, ·⟩` and
`b = D²F(X₀) + 2 d_C ⟨·, ·⟩`. The form `b` is symmetric since `F` is `C²`, and its trace is
`ΔF(X₀) + 2 d d_C = 0`, so `H` is a harmonic polynomial of degree at most two.

## Main statements

* `cellHarmonic_self`: `H(X₀) = 0`.
* `isHarmonicQuadratic_cellHarmonic`: `H` is a harmonic quadratic.
-/

open Laplacian InnerProductSpace Set

namespace SandpileBall

variable {d : ℕ}

/-- The harmonic part of the polynomial of a cell vanishes at the centre. -/
theorem cellHarmonic_self (F : Space d → ℝ) (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ) :
    cellHarmonic F X₀ τ lab X₀ = 0 := by
  simp [cellHarmonic, taylorPoly, Finset.sum_range_succ, iteratedFDeriv_two_apply,
    iteratedFDeriv_one_apply]

/-- The linear form `τ ⟨λ, ·⟩`. -/
private noncomputable def labForm (τ : ℝ) (lab : Fin d → ℤ) : Space d →L[ℝ] ℝ :=
  ∑ l, (τ * (lab l : ℝ)) • EuclideanSpace.proj l

private theorem labForm_apply (τ : ℝ) (lab : Fin d → ℤ) (Y : Space d) :
    labForm τ lab Y = τ * ∑ l, (lab l : ℝ) * Y l := by
  simp [labForm, Finset.mul_sum, mul_assoc]

/-- The inner product as a bilinear form. -/
private noncomputable def innerForm : Space d →L[ℝ] Space d →L[ℝ] ℝ := innerSL ℝ

/-- The bilinear form `D²F(X₀) + 2 d_C ⟨·, ·⟩`. -/
private noncomputable def cellForm (F : Space d → ℝ) (X₀ : Space d) :
    Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) X₀ + (2 * cellCoeff F X₀) • innerForm

private theorem cellForm_apply (F : Space d → ℝ) (X₀ u v : Space d) :
    cellForm F X₀ u v = fderiv ℝ (fderiv ℝ F) X₀ u v + 2 * cellCoeff F X₀ * inner ℝ u v := by
  simp only [cellForm, innerForm, add_apply, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

private theorem cellHarmonic_eq (F : Space d → ℝ) (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ)
    (X : Space d) :
    cellHarmonic F X₀ τ lab X = 0 + (fderiv ℝ F X₀ + labForm τ lab) (X - X₀) +
      cellForm F X₀ (X - X₀) (X - X₀) / 2 := by
  have hl : ∑ l, (lab l : ℝ) * (X l - X₀ l) = ∑ l, (lab l : ℝ) * (X - X₀) l := by
    simp
  rw [cellHarmonic, hl, cellForm_apply, add_apply, labForm_apply,
    real_inner_self_eq_norm_sq]
  simp [taylorPoly, Finset.sum_range_succ, iteratedFDeriv_two_apply, iteratedFDeriv_one_apply]
  ring

private theorem sum_cellForm (F : Space d → ℝ) (X₀ : Space d) :
    ∑ i, cellForm F X₀ ((EuclideanSpace.basisFun (Fin d) ℝ) i)
      ((EuclideanSpace.basisFun (Fin d) ℝ) i) = 0 := by
  have h1 : ∑ i, fderiv ℝ (fderiv ℝ F) X₀ ((EuclideanSpace.basisFun (Fin d) ℝ) i)
      ((EuclideanSpace.basisFun (Fin d) ℝ) i) = Δ F X₀ :=
    (laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin d) ℝ) F X₀).symm
  simp only [cellForm_apply, Finset.sum_add_distrib, h1]
  have h2 : ∀ i, inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ) i)
      ((EuclideanSpace.basisFun (Fin d) ℝ) i) = (1 : ℝ) := fun i => by
    simp
  simp only [h2, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin 0) ℝ)]
  · have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    rw [cellCoeff]
    field_simp
    ring

/-- The harmonic part of the polynomial of a cell is a harmonic polynomial of degree at most
two, for a net member `F` of class `C²`. -/
theorem isHarmonicQuadratic_cellHarmonic {F : Space d → ℝ} (hF : ContDiff ℝ 2 F)
    (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ) :
    IsHarmonicQuadratic (cellHarmonic F X₀ τ lab) := by
  have hsymm : IsSymmSndFDerivAt ℝ F X₀ := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  have hb : ∀ u v, cellForm F X₀ u v = cellForm F X₀ v u := fun u v => by
    rw [cellForm_apply, cellForm_apply, hsymm u v, real_inner_comm]
  set ℓ : Space d →L[ℝ] ℝ := fderiv ℝ F X₀ + labForm τ lab
  set b := cellForm F X₀
  have hQ : ∀ X, cellHarmonic F X₀ τ lab X =
      (0 - ℓ X₀ + b X₀ X₀ / 2) + (ℓ - b X₀) X + b X X / 2 := fun X => by
    rw [cellHarmonic_eq]
    simp only [map_sub, sub_apply]
    rw [hb X X₀]
    ring
  have hfun : cellHarmonic F X₀ τ lab =
      fun X => (0 - ℓ X₀ + b X₀ X₀ / 2) + (ℓ - b X₀) X + b X X / 2 := funext hQ
  refine isHarmonicQuadratic_of_eq_sub ?_ X₀ 0 ℓ hb (cellHarmonic_eq F X₀ τ lab)
  have hcd : ContDiff ℝ 2 (cellHarmonic F X₀ τ lab) := by
    rw [hfun]
    exact (contDiff_const.add (ℓ - b X₀).contDiff).add
      (((contDiff_const.clm_apply contDiff_id).clm_apply contDiff_id).div_const 2)
  refine fun X _ => ⟨hcd.contDiffAt, Filter.Eventually.of_forall fun Y => ?_⟩
  rw [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin d) ℝ),
    fderiv_fderiv_quadratic hb hQ]
  simpa using sum_cellForm F X₀

end SandpileBall
