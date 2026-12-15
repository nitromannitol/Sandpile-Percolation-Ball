/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/ScalarAsymptotics.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.ScalarIntegral
import RandomSandpile.Periodic.Transport


set_option maxSynthPendingDepth 3

open SandpileBall

/-!
# The asymptotics of the scalar integral

For a positive definite `B` and `d ≥ 2`, the scalar integral `H₀` of `ScalarIntegral.lean` satisfies
`H₀ + c₀ = Φ + O(|X|^{-N})` for every `N` (Proposition 4.1(b) of the note on periodic digraphs,
Step 4), where `Φ = ellipticFundamentalSolution hB` is the fundamental solution (1.4) of `-B : D²`.
The proof reduces to `B = 1` by `X = B^{1/2} Y`, where `H₀` and `ψ` are radial, and integrates the
radial equation `-(r^{d-1} H₁')' = r^{d-1} ψ₁` from infinity.

## Main results

* `scalarH0_ellipticSqrt_mulVec`, `scalarH0_ellipticSqrt_eq_of_norm_eq`: reduction to `B = 1` with
  Jacobian `(det B)^{-1/2}`, and radiality of `Y ↦ H₀ (B^{1/2} Y)` and `Y ↦ ψ (B^{1/2} Y)`.
* `ellipticFundamentalSolution_toLp`: `Φ(X) = (det B)^{-1/2} Γ(√(Xᵀ B⁻¹ X))`.
* `exists_const_scalarH0_add_sub_ellipticFundamentalSolution`,
  `isBigO_scalarH0_add_sub_ellipticFundamentalSolution`: a constant `c₀` with
  `H₀ X + c₀ - Φ X = O(‖X‖^{-N})` for every `N`.
-/

open MeasureTheory Real Set Filter Topology Metric FourierTransform
open scoped Matrix ContDiff

namespace RandomSandpile

variable {d : ℕ}

/-! ### Square root of `B`, change of variables, and radiality -/

theorem dotProduct_symm_mulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (x y : Fin d → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (A *ᵥ y) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hA.apply i j]
  ring

theorem det_ellipticSqrt_ne_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB).det ≠ 0 :=
  (ellipticSqrt_posDef hB).det_pos.ne'

theorem ellipticSqrt_inv_mul_self {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB)⁻¹ * (ellipticSqrt hB)⁻¹ = B⁻¹ := by
  rw [← Matrix.mul_inv_rev, ellipticSqrt_mul_self]

theorem dotProduct_ellipticSqrt_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (Y θ : Fin d → ℝ) :
    (ellipticSqrt hB *ᵥ Y) ⬝ᵥ θ = Y ⬝ᵥ (ellipticSqrt hB *ᵥ θ) :=
  dotProduct_symm_mulVec (ellipticSqrt_isSymm hB) Y θ

theorem scalarQuadForm_ellipticSqrt_inv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (η : Fin d → ℝ) :
    scalarQuadForm B ((ellipticSqrt hB)⁻¹ *ᵥ η) = η ⬝ᵥ η := by
  set S := ellipticSqrt hB
  have hSS : S * S = B := ellipticSqrt_mul_self hB
  have hSinv : S * S⁻¹ = 1 := ellipticSqrt_mul_inv hB
  have hSsymm : S.IsSymm := ellipticSqrt_isSymm hB
  unfold scalarQuadForm
  rw [← hSS, ← Matrix.mulVec_mulVec (S⁻¹ *ᵥ η) S S, Matrix.mulVec_mulVec η S S⁻¹, hSinv,
    Matrix.one_mulVec, ← dotProduct_symm_mulVec hSsymm, Matrix.mulVec_mulVec η S S⁻¹, hSinv,
    Matrix.one_mulVec]

/-- Change of variables in a Lebesgue integral on `Fin d → ℝ` under an invertible matrix `A`:
`∫ θ, g θ = |det A| * ∫ η, g (A *ᵥ η)`. -/
theorem integral_comp_mulVec {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.det ≠ 0)
    (g : (Fin d → ℝ) → ℝ) :
    ∫ θ : Fin d → ℝ, g θ = |A.det| * ∫ η : Fin d → ℝ, g (A *ᵥ η) := by
  let L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.2 hA
  have hleft : ∀ η, A⁻¹ *ᵥ (A *ᵥ η) = η := fun η => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hAu, Matrix.one_mulVec]
  have hright : ∀ θ, A *ᵥ (A⁻¹ *ᵥ θ) = θ := fun θ => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAu, Matrix.one_mulVec]
  have hinj : Function.Injective L := fun η₁ η₂ h => by
    have := congrArg (fun v => A⁻¹ *ᵥ v) h
    simpa [L, hleft] using this
  have hsurj : Function.Surjective L := fun θ => ⟨A⁻¹ *ᵥ θ, hright θ⟩
  have himg : L '' Set.univ = Set.univ := Set.image_univ.trans hsurj.range_eq
  have hdet : L.det = A.det := by
    change LinearMap.det (Matrix.toLin' A) = A.det
    exact LinearMap.det_toLin' A
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    (f := L) (f' := fun _ => L)
    (fun η _ => L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn g
  rw [himg, Measure.restrict_univ, hdet] at hcov
  simpa [L, integral_const_mul, smul_eq_mul] using hcov

/-- Reduction of `H₀ (B^{1/2} Y)` to the identity matrix `B = 1` with Jacobian `(det B)^{-1/2}`. -/
theorem scalarH0_ellipticSqrt_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (χ : ℝ → ℝ) (Y : Fin d → ℝ) :
    scalarH0 B χ (ellipticSqrt hB *ᵥ Y) = (√B.det)⁻¹ * scalarH0 1 χ Y := by
  have hSdet : (ellipticSqrt hB).det ≠ 0 := det_ellipticSqrt_ne_zero hB
  have hinv_det : (ellipticSqrt hB)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hSdet
  have habs : |(ellipticSqrt hB)⁻¹.det| = (√B.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_ellipticSqrt hB, abs_inv,
      abs_of_pos (Real.sqrt_pos.2 hB.det_pos)]
  unfold scalarH0
  rw [integral_comp_mulVec hinv_det, habs]
  have hpoint : ∀ η : Fin d → ℝ,
      (Real.cos ((ellipticSqrt hB *ᵥ Y) ⬝ᵥ (ellipticSqrt hB)⁻¹ *ᵥ η) - 1) *
          scalarCutoff B χ ((ellipticSqrt hB)⁻¹ *ᵥ η) /
          scalarQuadForm B ((ellipticSqrt hB)⁻¹ *ᵥ η) =
        (Real.cos (Y ⬝ᵥ η) - 1) * scalarCutoff 1 χ η / scalarQuadForm 1 η := by
    intro η
    have hdot : (ellipticSqrt hB *ᵥ Y) ⬝ᵥ ((ellipticSqrt hB)⁻¹ *ᵥ η) = Y ⬝ᵥ η := by
      rw [dotProduct_ellipticSqrt_mulVec hB, Matrix.mulVec_mulVec, ellipticSqrt_mul_inv hB,
        Matrix.one_mulVec]
    have hquad : scalarQuadForm B ((ellipticSqrt hB)⁻¹ *ᵥ η) = scalarQuadForm 1 η := by
      rw [scalarQuadForm_ellipticSqrt_inv hB]
      simp [scalarQuadForm]
    rw [hdot, scalarCutoff, scalarCutoff, hquad]
  simp_rw [hpoint]
  ring

/-- Reduction of `ψ (B^{1/2} Y)` to the identity matrix `B = 1` with Jacobian `(det B)^{-1/2}`. -/
theorem scalarPsi_ellipticSqrt_mulVec {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (χ : ℝ → ℝ) (Y : Fin d → ℝ) :
    scalarPsi B χ (ellipticSqrt hB *ᵥ Y) = (√B.det)⁻¹ * scalarPsi 1 χ Y := by
  have hSdet : (ellipticSqrt hB).det ≠ 0 := det_ellipticSqrt_ne_zero hB
  have hinv_det : (ellipticSqrt hB)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hSdet
  have habs : |(ellipticSqrt hB)⁻¹.det| = (√B.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', det_ellipticSqrt hB, abs_inv,
      abs_of_pos (Real.sqrt_pos.2 hB.det_pos)]
  unfold scalarPsi
  rw [integral_comp_mulVec hinv_det, habs]
  have hpoint : ∀ η : Fin d → ℝ,
      Real.cos ((ellipticSqrt hB *ᵥ Y) ⬝ᵥ (ellipticSqrt hB)⁻¹ *ᵥ η) *
          scalarCutoff B χ ((ellipticSqrt hB)⁻¹ *ᵥ η) =
        Real.cos (Y ⬝ᵥ η) * scalarCutoff 1 χ η := by
    intro η
    have hdot : (ellipticSqrt hB *ᵥ Y) ⬝ᵥ ((ellipticSqrt hB)⁻¹ *ᵥ η) = Y ⬝ᵥ η := by
      rw [dotProduct_ellipticSqrt_mulVec hB, Matrix.mulVec_mulVec, ellipticSqrt_mul_inv hB,
        Matrix.one_mulVec]
    have hquad : scalarQuadForm B ((ellipticSqrt hB)⁻¹ *ᵥ η) = scalarQuadForm 1 η := by
      rw [scalarQuadForm_ellipticSqrt_inv hB]
      simp [scalarQuadForm]
    rw [hdot, scalarCutoff, scalarCutoff, hquad]
  simp_rw [hpoint]
  ring

/-- Given two vectors `Y₁, Y₂` with equal Euclidean squared norm `Y₁ ⬝ᵥ Y₁ = Y₂ ⬝ᵥ Y₂`, there is
a symmetric orthogonal matrix `Q` (`Qᵀ = Q`, `Q * Q = 1`) mapping `Y₁` to `Y₂` (Householder
reflection). -/
theorem exists_orthogonal_mulVec_eq {Y₁ Y₂ : Fin d → ℝ} (h : Y₁ ⬝ᵥ Y₁ = Y₂ ⬝ᵥ Y₂) :
    ∃ Q : Matrix (Fin d) (Fin d) ℝ, Q.IsSymm ∧ Q * Q = 1 ∧ Q *ᵥ Y₁ = Y₂ := by
  by_cases heq : Y₁ = Y₂
  · exact ⟨1, Matrix.isSymm_one, Matrix.one_mul 1, by simp [heq]⟩
  · set u : Fin d → ℝ := Y₁ - Y₂
    have hu : u ≠ 0 := sub_ne_zero.2 heq
    have hu_pos : 0 < u ⬝ᵥ u := by
      have hpos := (Matrix.PosDef.one (n := Fin d) (R := ℝ)).dotProduct_mulVec_pos hu
      simpa using hpos
    set α : ℝ := 2 / (u ⬝ᵥ u)
    set Q : Matrix (Fin d) (Fin d) ℝ := 1 - α • Matrix.vecMulVec u u
    have hQmulVec : ∀ v : Fin d → ℝ, Q *ᵥ v = v - (α * (u ⬝ᵥ v)) • u := by
      intro v
      simp only [Q, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      ext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
        dotProduct]
      congr 1
      calc α * ∑ j, u i * u j * v j
          = α * ∑ j, u i * (u j * v j) := by
            congr 1; exact Finset.sum_congr rfl fun j _ => by ring
        _ = α * (u i * ∑ j, u j * v j) := by rw [← Finset.mul_sum]
        _ = (α * ∑ j, u j * v j) * u i := by ring
    refine ⟨Q, ?_, ?_, ?_⟩
    · ext i j
      simp only [Q, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm (u j) (u i)]
    · ext i j
      have hcalc : (Q * Q) *ᵥ Pi.single j (1 : ℝ) = Pi.single j (1 : ℝ) := by
        rw [← Matrix.mulVec_mulVec, hQmulVec, hQmulVec]
        have hu_dot : u ⬝ᵥ (Pi.single j (1 : ℝ) - (α * (u ⬝ᵥ Pi.single j (1 : ℝ))) • u) =
            -(u ⬝ᵥ Pi.single j (1 : ℝ)) := by
          rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
          have hα : α * (u ⬝ᵥ u) = 2 := div_mul_cancel₀ 2 hu_pos.ne'
          calc u ⬝ᵥ Pi.single j 1 - α * (u ⬝ᵥ Pi.single j 1) * (u ⬝ᵥ u)
              = u ⬝ᵥ Pi.single j 1 - (α * (u ⬝ᵥ u)) * (u ⬝ᵥ Pi.single j 1) := by ring
            _ = -(u ⬝ᵥ Pi.single j 1) := by rw [hα]; ring
        rw [hu_dot]
        ext k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hcongr := congrFun hcalc i
      simpa [Matrix.mulVec_single, Pi.single_apply, Matrix.one_apply, eq_comm] using hcongr
    · rw [hQmulVec]
      have hdot : u ⬝ᵥ Y₁ = (u ⬝ᵥ u) / 2 := by
        have h1 : u ⬝ᵥ u = Y₁ ⬝ᵥ Y₁ - 2 * (Y₁ ⬝ᵥ Y₂) + Y₂ ⬝ᵥ Y₂ := by
          simp only [u, sub_dotProduct, dotProduct_sub]
          rw [dotProduct_comm Y₂ Y₁]
          ring
        have h2 : u ⬝ᵥ Y₁ = Y₁ ⬝ᵥ Y₁ - Y₁ ⬝ᵥ Y₂ := by
          simp only [u, sub_dotProduct]
          rw [dotProduct_comm Y₂ Y₁]
        linarith
      have hα1 : α * (u ⬝ᵥ Y₁) = 1 := by
        rw [hdot]
        unfold α
        field_simp [hu_pos.ne']
      rw [hα1, one_smul]
      simp [u]

/-- For `B = 1`, `H₀ Y` depends only on `Y ⬝ᵥ Y`. -/
theorem scalarH0_one_eq_of_dotProduct_eq (χ : ℝ → ℝ) {Y₁ Y₂ : Fin d → ℝ}
    (h : Y₁ ⬝ᵥ Y₁ = Y₂ ⬝ᵥ Y₂) :
    scalarH0 1 χ Y₁ = scalarH0 1 χ Y₂ := by
  obtain ⟨Q, hQsymm, hQsq, hQY⟩ := exists_orthogonal_mulVec_eq h
  have hQdet_sq : Q.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, hQsq, Matrix.det_one]
  have hQabs : |Q.det| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hQdet_sq, one_pow]
  have hQdet_ne : Q.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hQabs
    norm_num at hQabs
  rw [← hQY]
  unfold scalarH0
  congr 1
  rw [integral_comp_mulVec hQdet_ne, hQabs, one_mul]
  congr 1
  funext η
  have hdot : Y₁ ⬝ᵥ (Q *ᵥ η) = (Q *ᵥ Y₁) ⬝ᵥ η := (dotProduct_symm_mulVec hQsymm Y₁ η).symm
  have hquad : scalarQuadForm 1 (Q *ᵥ η) = scalarQuadForm 1 η := by
    simp only [scalarQuadForm, Matrix.one_mulVec]
    rw [dotProduct_symm_mulVec hQsymm, Matrix.mulVec_mulVec, hQsq, Matrix.one_mulVec]
  rw [hdot, scalarCutoff, scalarCutoff, hquad]

/-- For `B = 1`, `ψ Y` depends only on `Y ⬝ᵥ Y`. -/
theorem scalarPsi_one_eq_of_dotProduct_eq (χ : ℝ → ℝ) {Y₁ Y₂ : Fin d → ℝ}
    (h : Y₁ ⬝ᵥ Y₁ = Y₂ ⬝ᵥ Y₂) :
    scalarPsi 1 χ Y₁ = scalarPsi 1 χ Y₂ := by
  obtain ⟨Q, hQsymm, hQsq, hQY⟩ := exists_orthogonal_mulVec_eq h
  have hQdet_sq : Q.det ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, hQsq, Matrix.det_one]
  have hQabs : |Q.det| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hQdet_sq, one_pow]
  have hQdet_ne : Q.det ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hQabs
    norm_num at hQabs
  rw [← hQY]
  unfold scalarPsi
  congr 1
  rw [integral_comp_mulVec hQdet_ne, hQabs, one_mul]
  congr 1
  funext η
  have hdot : Y₁ ⬝ᵥ (Q *ᵥ η) = (Q *ᵥ Y₁) ⬝ᵥ η := (dotProduct_symm_mulVec hQsymm Y₁ η).symm
  have hquad : scalarQuadForm 1 (Q *ᵥ η) = scalarQuadForm 1 η := by
    simp only [scalarQuadForm, Matrix.one_mulVec]
    rw [dotProduct_symm_mulVec hQsymm, Matrix.mulVec_mulVec, hQsq, Matrix.one_mulVec]
  rw [hdot, scalarCutoff, scalarCutoff, hquad]

/-- Radiality of `H₀ (B^{1/2} Y)`: `scalarH0 B χ (B^{1/2} Y)` depends only on the Euclidean
norm `‖Y‖` of `Y : Space d`. -/
theorem scalarH0_ellipticSqrt_eq_of_norm_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (χ : ℝ → ℝ) {Y₁ Y₂ : Space d} (h : ‖Y₁‖ = ‖Y₂‖) :
    scalarH0 B χ (ellipticSqrt hB *ᵥ WithLp.ofLp Y₁) =
      scalarH0 B χ (ellipticSqrt hB *ᵥ WithLp.ofLp Y₂) := by
  rw [scalarH0_ellipticSqrt_mulVec hB, scalarH0_ellipticSqrt_mulVec hB]
  congr 1
  refine scalarH0_one_eq_of_dotProduct_eq χ ?_
  have h1 : WithLp.ofLp Y₁ ⬝ᵥ WithLp.ofLp Y₁ = ‖Y₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have h2 : WithLp.ofLp Y₂ ⬝ᵥ WithLp.ofLp Y₂ = ‖Y₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [h1, h2, h]

/-- Radiality of `ψ (B^{1/2} Y)`: `scalarPsi B χ (B^{1/2} Y)` depends only on the Euclidean
norm `‖Y‖` of `Y : Space d`. -/
theorem scalarPsi_ellipticSqrt_eq_of_norm_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (χ : ℝ → ℝ) {Y₁ Y₂ : Space d} (h : ‖Y₁‖ = ‖Y₂‖) :
    scalarPsi B χ (ellipticSqrt hB *ᵥ WithLp.ofLp Y₁) =
      scalarPsi B χ (ellipticSqrt hB *ᵥ WithLp.ofLp Y₂) := by
  rw [scalarPsi_ellipticSqrt_mulVec hB, scalarPsi_ellipticSqrt_mulVec hB]
  congr 1
  refine scalarPsi_one_eq_of_dotProduct_eq χ ?_
  have h1 : WithLp.ofLp Y₁ ⬝ᵥ WithLp.ofLp Y₁ = ‖Y₁‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have h2 : WithLp.ofLp Y₂ ⬝ᵥ WithLp.ofLp Y₂ = ‖Y₂‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  rw [h1, h2, h]

/-! ### Radial ODE and asymptotic expansion of `H₀` -/

/-- The fundamental solution `Φ` of `-(B : D²)` ((1.4) of the note) at `X : Fin d → ℝ`: with
`s = |B^{-1/2} X| = √(Xᵀ B⁻¹ X)` and `b = (det B)^{-1/2}`, `Φ(X) = b Γ(s)`. -/
theorem ellipticFundamentalSolution_toLp {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (X : Fin d → ℝ) :
    ellipticFundamentalSolution hB (WithLp.toLp 2 X) =
      (√B.det)⁻¹ * fundamentalSolution d 1 √(X ⬝ᵥ B⁻¹ *ᵥ X) := by
  unfold ellipticFundamentalSolution
  congr 2
  set S := ellipticSqrt hB
  have hsymm : (ellipticSqrtEquiv hB).symm (WithLp.toLp 2 X) = WithLp.toLp 2 (S⁻¹ *ᵥ X) := by
    apply (ellipticSqrtEquiv hB).injective
    rw [LinearEquiv.apply_symm_apply, ellipticSqrtEquiv_apply]
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, S, ellipticSqrt_mul_inv hB]
  have hquad : (S⁻¹ *ᵥ X) ⬝ᵥ (S⁻¹ *ᵥ X) = X ⬝ᵥ B⁻¹ *ᵥ X := by
    rw [dotProduct_symm_mulVec (ellipticSqrt_inv_isSymm hB), Matrix.mulVec_mulVec,
      ellipticSqrt_inv_mul_self hB]
  rw [hsymm, ← hquad, EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

/-- `Φ (B^{1/2} Y) = (det B)^{-1/2} Γ(|Y|)`. -/
theorem ellipticFundamentalSolution_ellipticSqrt_mulVec {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (Y : Space d) :
    ellipticFundamentalSolution hB (WithLp.toLp 2 (ellipticSqrt hB *ᵥ WithLp.ofLp Y)) =
      (√B.det)⁻¹ * fundamentalSolution d 1 ‖Y‖ := by
  have h : WithLp.toLp 2 (ellipticSqrt hB *ᵥ WithLp.ofLp Y) = ellipticSqrtEquiv hB Y := by
    rw [ellipticSqrtEquiv_apply]
    ext i
    simp [Matrix.toLpLin_apply]
  unfold ellipticFundamentalSolution
  rw [h, LinearEquiv.symm_apply_apply]

/-- The radial profile `H₁(r) = H₀^{(I)}(r e₀)` of `scalarH0 1 χ`. -/
noncomputable def radialH0 (hd : 2 ≤ d) (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ (r • Pi.single ⟨0, by omega⟩ (1 : ℝ))

/-- The radial profile `ψ₁(r) = ψ^{(I)}(r e₀)` of `scalarPsi 1 χ`. -/
noncomputable def radialPsi (hd : 2 ≤ d) (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  scalarPsi (1 : Matrix (Fin d) (Fin d) ℝ) χ (r • Pi.single ⟨0, by omega⟩ (1 : ℝ))

theorem scalarH0_one_eq_radialH0 (hd : 2 ≤ d) (χ : ℝ → ℝ) (Y : Space d) :
    scalarH0 1 χ (WithLp.ofLp Y) = radialH0 hd χ ‖Y‖ := by
  refine scalarH0_one_eq_of_dotProduct_eq χ ?_
  have h1 : WithLp.ofLp Y ⬝ᵥ WithLp.ofLp Y = ‖Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have h2 : (‖Y‖ • Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⬝ᵥ
      (‖Y‖ • Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = ‖Y‖ ^ 2 := by
    simp [dotProduct_smul, sq]
  rw [h1, h2]

theorem scalarPsi_one_eq_radialPsi (hd : 2 ≤ d) (χ : ℝ → ℝ) (Y : Space d) :
    scalarPsi 1 χ (WithLp.ofLp Y) = radialPsi hd χ ‖Y‖ := by
  refine scalarPsi_one_eq_of_dotProduct_eq χ ?_
  have h1 : WithLp.ofLp Y ⬝ᵥ WithLp.ofLp Y = ‖Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp
  have h2 : (‖Y‖ • Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) ⬝ᵥ
      (‖Y‖ • Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)) = ‖Y‖ ^ 2 := by
    simp [dotProduct_smul, sq]
  rw [h1, h2]

theorem radialH0_neg (hd : 2 ≤ d) (χ : ℝ → ℝ) (r : ℝ) :
    radialH0 hd χ (-r) = radialH0 hd χ r := by
  refine scalarH0_one_eq_of_dotProduct_eq χ ?_
  simp [dotProduct_smul]

theorem contDiff_two_radialH0 (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    ContDiff ℝ 2 (radialH0 hd χ) := by
  have h1 : ContDiff ℝ 2 (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) :=
    contDiff_two_scalarH0 Matrix.PosDef.one hχ hχc
  exact h1.comp (contDiff_id.smul contDiff_const)

theorem hasDerivAt_radialH0 (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (r : ℝ) :
    HasDerivAt (radialH0 hd χ)
      (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ)
        (r • Pi.single ⟨0, by omega⟩ (1 : ℝ)) (Pi.single ⟨0, by omega⟩ (1 : ℝ))) r := by
  set e₀ : Fin d → ℝ := Pi.single ⟨0, by omega⟩ (1 : ℝ)
  have h1 : HasFDerivAt (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ)
      (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) (r • e₀)) (r • e₀) :=
    ((contDiff_two_scalarH0 Matrix.PosDef.one hχ hχc).differentiable (by norm_num) _).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • e₀) e₀ r := by
    simpa using (hasDerivAt_id r).smul_const e₀
  exact h1.comp_hasDerivAt r h2

theorem hasDerivAt_deriv_radialH0 (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) (r : ℝ) :
    HasDerivAt (deriv (radialH0 hd χ))
      (fderiv ℝ (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ))
        (r • Pi.single ⟨0, by omega⟩ (1 : ℝ))
        (Pi.single ⟨0, by omega⟩ (1 : ℝ)) (Pi.single ⟨0, by omega⟩ (1 : ℝ))) r := by
  set e₀ : Fin d → ℝ := Pi.single ⟨0, by omega⟩ (1 : ℝ)
  have hfun : deriv (radialH0 hd χ) =
      fun s => fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) (s • e₀) e₀ :=
    funext fun s => (hasDerivAt_radialH0 hd hχ hχc s).deriv
  rw [hfun]
  have hdiff : HasFDerivAt (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ))
      (fderiv ℝ (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ)) (r • e₀)) (r • e₀) :=
    ((hasFDerivAt_fderiv_scalarH0 Matrix.PosDef.one hχ hχc (r • e₀)).differentiableAt).hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => s • e₀) e₀ r := by
    simpa using (hasDerivAt_id r).smul_const e₀
  have hcomp := hdiff.comp_hasDerivAt r h2
  have heval := (ContinuousLinearMap.apply ℝ ℝ e₀).hasFDerivAt.comp_hasDerivAt r hcomp
  exact heval

theorem deriv_radialH0_zero (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) :
    deriv (radialH0 hd χ) 0 = 0 := by
  have h1 : HasDerivAt (radialH0 hd χ) (deriv (radialH0 hd χ) 0) 0 :=
    (hasDerivAt_radialH0 hd hχ hχc 0).congr_deriv (hasDerivAt_radialH0 hd hχ hχc 0).deriv.symm
  have h1' : HasDerivAt (radialH0 hd χ) (deriv (radialH0 hd χ) 0) (-(0 : ℝ)) := by
    simpa using h1
  have h2 : HasDerivAt (fun r => radialH0 hd χ (-r)) (-deriv (radialH0 hd χ) 0) 0 := by
    have hcomp := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using hcomp
  have heq : (fun r => radialH0 hd χ (-r)) = radialH0 hd χ := funext (radialH0_neg hd χ)
  rw [heq] at h2
  have hu := h1.unique h2
  linarith

/-- Transverse second partial derivative at `r • e₀` (`r > 0`, `i ≠ 0`):
`∂ᵢ² H₀^{(I)}(r e₀) = H₁'(r) / r`. -/
theorem fderiv_fderiv_scalarH0_one_transverse (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {r : ℝ} (hr : 0 < r) {i : Fin d}
    (hi : i ≠ ⟨0, by omega⟩) :
    fderiv ℝ (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ))
      (r • Pi.single ⟨0, by omega⟩ (1 : ℝ)) (Pi.single i 1) (Pi.single i 1) =
      deriv (radialH0 hd χ) r / r := by
  set e₀ : Fin d → ℝ := Pi.single ⟨0, by omega⟩ (1 : ℝ)
  set eᵢ : Fin d → ℝ := Pi.single i (1 : ℝ)
  have horth : e₀ ⬝ᵥ eᵢ = 0 := by
    simp [e₀, eᵢ, hi.symm]
  have heq_line : ∀ t : ℝ,
      scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ (r • e₀ + t • eᵢ) =
        radialH0 hd χ √(r ^ 2 + t ^ 2) := by
    intro t
    refine scalarH0_one_eq_of_dotProduct_eq χ ?_
    have hlhs : (r • e₀ + t • eᵢ) ⬝ᵥ (r • e₀ + t • eᵢ) = r ^ 2 + t ^ 2 := by
      have h00 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      have hii : eᵢ ⬝ᵥ eᵢ = 1 := by simp [eᵢ]
      have h10 : eᵢ ⬝ᵥ e₀ = 0 := by rw [dotProduct_comm, horth]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h00, hii, horth, h10]
      ring
    have hrhs : (√(r ^ 2 + t ^ 2) • e₀) ⬝ᵥ (√(r ^ 2 + t ^ 2) • e₀) = r ^ 2 + t ^ 2 := by
      have h00 : e₀ ⬝ᵥ e₀ = 1 := by simp [e₀]
      simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h00, mul_one]
      exact Real.mul_self_sqrt (by positivity)
    rw [hlhs, hrhs]
  have hg_pos : ∀ t : ℝ, 0 < r ^ 2 + t ^ 2 := fun t => by positivity
  have hg_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => √(r ^ 2 + s ^ 2)) (t / √(r ^ 2 + t ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => r ^ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add (r ^ 2)
    convert h1.sqrt (hg_pos t).ne' using 1
    field_simp
  have hfirst_lhs : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ (r • e₀ + s • eᵢ))
        (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) (r • e₀ + t • eᵢ) eᵢ) t := by
    intro t
    have h1 := ((contDiff_two_scalarH0 Matrix.PosDef.one hχ hχc).differentiable
      (by norm_num) (r • e₀ + t • eᵢ)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => r • e₀ + s • eᵢ) eᵢ t := by
      simpa using ((hasDerivAt_id t).smul_const eᵢ).const_add (r • e₀)
    exact h1.comp_hasDerivAt t h2
  have hfirst_rhs : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => radialH0 hd χ √(r ^ 2 + s ^ 2))
        (deriv (radialH0 hd χ) √(r ^ 2 + t ^ 2) * (t / √(r ^ 2 + t ^ 2))) t := by
    intro t
    have hH := (hasDerivAt_radialH0 hd hχ hχc √(r ^ 2 + t ^ 2)).congr_deriv
      (hasDerivAt_radialH0 hd hχ hχc √(r ^ 2 + t ^ 2)).deriv.symm
    exact HasDerivAt.comp (h₂ := radialH0 hd χ) (h := fun s => √(r ^ 2 + s ^ 2)) t hH (hg_deriv t)
  have hfirst_eq : (fun t : ℝ =>
      fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) (r • e₀ + t • eᵢ) eᵢ) =
      fun t : ℝ => deriv (radialH0 hd χ) √(r ^ 2 + t ^ 2) * (t / √(r ^ 2 + t ^ 2)) := by
    funext t
    have hL := hfirst_lhs t
    rw [show (fun s : ℝ => scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ (r • e₀ + s • eᵢ)) =
        fun s : ℝ => radialH0 hd χ √(r ^ 2 + s ^ 2) from funext heq_line] at hL
    exact hL.unique (hfirst_rhs t)
  have hsec_lhs : HasDerivAt
      (fun t : ℝ => fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ) (r • e₀ + t • eᵢ) eᵢ)
      (fderiv ℝ (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ)) (r • e₀) eᵢ eᵢ) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ))
        (fderiv ℝ (fderiv ℝ (scalarH0 (1 : Matrix (Fin d) (Fin d) ℝ) χ)) (r • e₀))
        (r • e₀ + (0 : ℝ) • eᵢ) := by
      have hf := (hasFDerivAt_fderiv_scalarH0 Matrix.PosDef.one hχ hχc (r • e₀)).differentiableAt
      simpa using hf.hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => r • e₀ + s • eᵢ) eᵢ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const eᵢ).const_add (r • e₀)
    have hcomp := h1.comp_hasDerivAt (0 : ℝ) h2
    exact (ContinuousLinearMap.apply ℝ ℝ eᵢ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have hsec_rhs : HasDerivAt
      (fun t : ℝ => deriv (radialH0 hd χ) √(r ^ 2 + t ^ 2) * (t / √(r ^ 2 + t ^ 2)))
      (deriv (radialH0 hd χ) r / r) 0 := by
    have hsq0 : √(r ^ 2 + (0 : ℝ) ^ 2) = r := by simp [Real.sqrt_sq hr.le]
    have hA : HasDerivAt (fun t : ℝ => deriv (radialH0 hd χ) √(r ^ 2 + t ^ 2)) 0 0 := by
      have hH0 := hasDerivAt_deriv_radialH0 hd hχ hχc r
      rw [← hsq0] at hH0
      have hH' := HasDerivAt.comp (h₂ := deriv (radialH0 hd χ)) (h := fun s => √(r ^ 2 + s ^ 2))
        (0 : ℝ) hH0 (hg_deriv 0)
      simpa [Function.comp_def, hsq0] using hH'
    have hB : HasDerivAt (fun t : ℝ => t / √(r ^ 2 + t ^ 2)) (1 / r) 0 := by
      have hdiv := (hasDerivAt_id' (0 : ℝ)).div (hg_deriv 0) (by rw [hsq0]; exact hr.ne')
      convert hdiv using 1
      rw [hsq0]
      field_simp [hr.ne']
      ring
    have hmul := hA.mul hB
    convert hmul using 1
    rw [hsq0]
    ring
  rw [hfirst_eq] at hsec_lhs
  exact hsec_lhs.unique hsec_rhs

/-- The radial ODE: `d/dr (r^{d-1} H₁'(r)) = -r^{d-1} ψ₁(r)` for all `r ≥ 0`. -/
theorem hasDerivAt_pow_mul_deriv_radialH0 (hd : 2 ≤ d) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hχc : HasCompactSupport χ) {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun s : ℝ => s ^ (d - 1) * deriv (radialH0 hd χ) s)
      (-(r ^ (d - 1) * radialPsi hd χ r)) r := by
  have hpow : HasDerivAt (fun s : ℝ => s ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * r ^ (d - 1 - 1)) r :=
    hasDerivAt_pow (d - 1) r
  have hH' := hasDerivAt_deriv_radialH0 hd hχ hχc r
  have hprod := hpow.mul hH'
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hd1 : d - 1 ≠ 0 := by omega
    have hH0 : deriv (radialH0 hd χ) 0 = 0 := deriv_radialH0_zero hd hχ hχc
    convert hprod using 1
    simp [zero_pow hd1, hH0]
  · set e₀ : Fin d → ℝ := Pi.single ⟨0, by omega⟩ (1 : ℝ)
    have hpde := neg_sum_mul_fderiv_fderiv_scalarH0 (by omega : 1 ≤ d)
      (Matrix.PosDef.one (n := Fin d) (R := ℝ)) hχ hχc (r • e₀)
    have hdiag : ∑ i : Fin d, ∑ j : Fin d,
        (1 : Matrix (Fin d) (Fin d) ℝ) i j *
          fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) (Pi.single i 1) (Pi.single j 1) =
        ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) (Pi.single i 1) (Pi.single i 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.one_apply]
    rw [hdiag] at hpde
    have hsplit : ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) (Pi.single i 1) (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) e₀ e₀ +
          ((d - 1 : ℕ) : ℝ) * (deriv (radialH0 hd χ) r / r) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
      congr 1
      have hcongr : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d),
          fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) (Pi.single i 1) (Pi.single i 1) =
          ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin d), deriv (radialH0 hd χ) r / r := by
        refine Finset.sum_congr rfl fun i hi => ?_
        exact fderiv_fderiv_scalarH0_one_transverse hd hχ hχc hr_pos (Finset.ne_of_mem_erase hi)
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsplit] at hpde
    have hrad_ode : fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) e₀ e₀ +
        ((d - 1 : ℕ) : ℝ) * (deriv (radialH0 hd χ) r / r) = -radialPsi hd χ r := by
      unfold radialPsi
      linarith
    convert hprod using 1
    have hpow_eq : r ^ (d - 1) = r ^ (d - 1 - 1) * r := by
      conv_lhs => rw [show d - 1 = (d - 1 - 1) + 1 by omega, pow_succ]
    calc -(r ^ (d - 1) * radialPsi hd χ r)
        = r ^ (d - 1) * (-radialPsi hd χ r) := by ring
      _ = r ^ (d - 1) * (fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) e₀ e₀ +
            ((d - 1 : ℕ) : ℝ) * (deriv (radialH0 hd χ) r / r)) := by rw [hrad_ode]
      _ = ((d - 1 : ℕ) : ℝ) * r ^ (d - 1 - 1) * deriv (radialH0 hd χ) r +
            r ^ (d - 1) * fderiv ℝ (fderiv ℝ (scalarH0 1 χ)) (r • e₀) e₀ e₀ := by
          rw [mul_add, hpow_eq]
          field_simp [hr_pos.ne']
          ring

/-- Integrated radial ODE: `s^{d-1} H₁'(s) = -∫_0^s r^{d-1} ψ₁(r) dr` for `s ≥ 0`. -/
theorem pow_mul_deriv_radialH0_eq_neg_integral (hd : 2 ≤ d) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ (d - 1) * deriv (radialH0 hd χ) s =
      -∫ r in (0 : ℝ)..s, r ^ (d - 1) * radialPsi hd χ r := by
  have hψ_cont : Continuous (radialPsi hd χ) :=
    (contDiff_scalarPsi (Matrix.PosDef.one (n := Fin d) (R := ℝ)) hχ hχc).continuous.comp
      (continuous_id.smul continuous_const)
  have hint : IntervalIntegrable (fun r : ℝ => -(r ^ (d - 1) * radialPsi hd χ r)) volume 0 s :=
    ((continuous_pow (d - 1)).mul hψ_cont).neg.intervalIntegrable 0 s
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := s)
    (f := fun r => r ^ (d - 1) * deriv (radialH0 hd χ) r)
    (f' := fun r => -(r ^ (d - 1) * radialPsi hd χ r))
    (fun r hr => by
      rw [Set.uIcc_of_le hs] at hr
      exact hasDerivAt_pow_mul_deriv_radialH0 hd hχ.continuous hχc hr.1)
    hint
  rw [intervalIntegral.integral_neg] at hftc
  have hd1 : d - 1 ≠ 0 := by omega
  simp only [zero_pow hd1, zero_mul, sub_zero] at hftc
  exact hftc.symm

/-- Tail integral of `r^{-(k+1)}` on `(s, ∞)` for `k ≥ 1` and `s > 0`. -/
theorem integrableOn_Ioi_inv_pow {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => (r ^ (k + 1))⁻¹) (Ioi s) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hderiv : ∀ r ∈ Ioi s,
      HasDerivAt (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) ((r ^ (k + 1))⁻¹) r := by
    intro r hr
    have hr' : 0 < r := hs.trans hr
    have h1 := ((hasDerivAt_pow k r).const_mul (k : ℝ)).inv (by positivity)
    convert h1.neg using 1
    have hpow : r ^ k = r ^ (k - 1) * r := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [pow_succ, hpow]
    field_simp [hk_pos.ne', hr'.ne']
  have hcont : ContinuousWithinAt (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) (Ici s) s :=
    (((continuousAt_id.pow k).const_mul (k : ℝ)).inv₀
      (show (k : ℝ) * id s ^ k ≠ 0 by simp only [id_eq]; positivity)).neg.continuousWithinAt
  have htend : Tendsto (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (k : ℝ) * t ^ k) atTop atTop :=
      Tendsto.const_mul_atTop hk_pos (tendsto_pow_atTop (by omega))
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  exact integrableOn_Ioi_deriv_of_nonneg hcont hderiv (fun r hr => by
    have hr' : 0 < r := hs.trans hr; positivity) htend

theorem integral_Ioi_inv_pow {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    ∫ r in Ioi s, (r ^ (k + 1))⁻¹ = ((k : ℝ) * s ^ k)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hderiv : ∀ r ∈ Ioi s,
      HasDerivAt (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) ((r ^ (k + 1))⁻¹) r := by
    intro r hr
    have hr' : 0 < r := hs.trans hr
    have h1 := ((hasDerivAt_pow k r).const_mul (k : ℝ)).inv (by positivity)
    convert h1.neg using 1
    have hpow : r ^ k = r ^ (k - 1) * r := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [pow_succ, hpow]
    field_simp [hk_pos.ne', hr'.ne']
  have hcont : ContinuousWithinAt (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) (Ici s) s :=
    (((continuousAt_id.pow k).const_mul (k : ℝ)).inv₀
      (show (k : ℝ) * id s ^ k ≠ 0 by simp only [id_eq]; positivity)).neg.continuousWithinAt
  have htend : Tendsto (fun t : ℝ => -((k : ℝ) * t ^ k)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (k : ℝ) * t ^ k) atTop atTop :=
      Tendsto.const_mul_atTop hk_pos (tendsto_pow_atTop (by omega))
    simpa using (tendsto_inv_atTop_zero.comp h1).neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
    (fun r hr => by have hr' : 0 < r := hs.trans hr; positivity) htend]
  ring

/-- Polar mass identity: `∫_0^∞ r^{d-1} ψ₁(r) dr = (d ω_d)⁻¹` when `χ 0 = 1`. -/
theorem integral_Ioi_pow_mul_radialPsi (hd : 2 ≤ d) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1) :
    IntegrableOn (fun r : ℝ => r ^ (d - 1) * radialPsi hd χ r) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * radialPsi hd χ r = ((d : ℝ) * unitBallVolume d)⁻¹ := by
  have : Nontrivial (Space d) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  have hmp : MeasurePreserving (WithLp.ofLp : Space d → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space d → Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
  have hint_space : Integrable (fun Y : Space d => radialPsi hd χ ‖Y‖) volume := by
    have h1 := (hmp.integrable_comp_emb hemb).2
      (integrable_scalarPsi (Matrix.PosDef.one (n := Fin d) (R := ℝ)) hχ hχc)
    refine h1.congr (Eventually.of_forall fun Y => ?_)
    exact scalarPsi_one_eq_radialPsi hd χ Y
  have hint_rad : IntegrableOn (fun r : ℝ => r ^ (d - 1) * radialPsi hd χ r) (Ioi 0) := by
    have h := (integrable_fun_norm_addHaar (μ := (volume : Measure (Space d)))
      (f := radialPsi hd χ)).1 hint_space
    simpa [finrank_euclideanSpace_fin, smul_eq_mul] using h
  refine ⟨hint_rad, ?_⟩
  have hmass : ∫ Y : Space d, radialPsi hd χ ‖Y‖ = 1 := by
    have h1 := hmp.integral_comp hemb (scalarPsi (1 : Matrix (Fin d) (Fin d) ℝ) χ)
    have h2 : ∫ Y : Space d, radialPsi hd χ ‖Y‖ =
        ∫ Y : Space d, scalarPsi (1 : Matrix (Fin d) (Fin d) ℝ) χ (WithLp.ofLp Y) :=
      integral_congr_ae (Eventually.of_forall fun Y => (scalarPsi_one_eq_radialPsi hd χ Y).symm)
    rw [h2, h1, integral_scalarPsi_eq_one Matrix.PosDef.one hχ hχc hχ0]
  have hpolar := integral_fun_norm_addHaar (μ := (volume : Measure (Space d))) (radialPsi hd χ)
  rw [hmass, finrank_euclideanSpace_fin] at hpolar
  simp only [smul_eq_mul, nsmul_eq_mul] at hpolar
  have hvol : (volume : Measure (Space d)).real (ball 0 1) = unitBallVolume d := rfl
  rw [hvol] at hpolar
  rw [← mul_assoc] at hpolar
  exact eq_inv_of_mul_eq_one_right hpolar.symm

/-- Derivative of `H₁(s) - fundamentalSolution d 1 s` for `s > 0`: it equals the rapidly decaying
tail integral `E(s) = s^{-(d-1)} ∫_s^∞ r^{d-1} ψ₁(r) dr`. -/
theorem hasDerivAt_radialH0_sub_fundamentalSolution (hd : 2 ≤ d) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ => radialH0 hd χ r - fundamentalSolution d 1 r)
      ((s ^ (d - 1))⁻¹ * ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r) s := by
  have hH := (hasDerivAt_radialH0 hd hχ.continuous hχc s).congr_deriv
    (hasDerivAt_radialH0 hd hχ.continuous hχc s).deriv.symm
  have hΦ := hasDerivAt_fundamentalSolution (a := 1) hd hs
  obtain ⟨hint_rad, hmass_rad⟩ := integral_Ioi_pow_mul_radialPsi hd hχ hχc hχ0
  have hunion : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs.le).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) s) (Ioi s) := Ioc_disjoint_Ioi_same
  have hsplit : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * radialPsi hd χ r =
      (∫ r in Ioc 0 s, r ^ (d - 1) * radialPsi hd χ r) +
        ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r := by
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi
      (hint_rad.mono_set Ioc_subset_Ioi_self)
      (hint_rad.mono_set (Ioi_subset_Ioi hs.le))]
  rw [← intervalIntegral.integral_of_le hs.le] at hsplit
  have hode := pow_mul_deriv_radialH0_eq_neg_integral hd hχ hχc hs.le
  have hsd_ne : s ^ (d - 1) ≠ 0 := pow_ne_zero _ hs.ne'
  have hderiv_eq : deriv (radialH0 hd χ) s -
      (-1 / ((d : ℝ) * unitBallVolume d * 1 * s ^ (d - 1))) =
      (s ^ (d - 1))⁻¹ * ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r := by
    have h1 : s ^ (d - 1) * deriv (radialH0 hd χ) s =
        -((d : ℝ) * unitBallVolume d)⁻¹ + ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r := by
      linarith
    have h2 : deriv (radialH0 hd χ) s =
        (s ^ (d - 1))⁻¹ * (-((d : ℝ) * unitBallVolume d)⁻¹ +
          ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r) := by
      rw [← h1, inv_mul_cancel_left₀ hsd_ne]
    rw [h2]
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hω_ne : unitBallVolume d ≠ 0 := (unitBallVolume_pos d).ne'
    field_simp [hsd_ne, hd_ne, hω_ne]
    ring
  rw [← hderiv_eq]
  exact hH.sub hΦ

/-- Rapid decay of the radial tail derivative `E(s) = s^{-(d-1)} ∫_s^∞ r^{d-1} ψ₁(r) dr` for
`s ≥ 1`. -/
theorem exists_abs_radialTailDeriv_le (hd : 2 ≤ d) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (N : ℕ) :
    ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s →
      |(s ^ (d - 1))⁻¹ * ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r| ≤
        C * (s ^ (N + 2))⁻¹ := by
  obtain ⟨C, hCnn, hC⟩ := exists_abs_scalarPsi_le_div_pow
    (Matrix.PosDef.one (n := Fin d) (R := ℝ)) hχ hχc (N + d + 2)
  refine ⟨C, hCnn, fun s hs => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hsd_ge : (1 : ℝ) ≤ s ^ (d - 1) := one_le_pow₀ hs
  have hsd_pos : 0 < s ^ (d - 1) := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.2 hsd_pos)]
  have hint_inv : IntegrableOn (fun r : ℝ => C * (r ^ (N + 3))⁻¹) (Ioi s) :=
    (integrableOn_Ioi_inv_pow (k := N + 2) (by omega) hs_pos).const_mul C
  have hbound : ∀ r ∈ Ioi s,
      ‖r ^ (d - 1) * radialPsi hd χ r‖ ≤ C * (r ^ (N + 3))⁻¹ := by
    intro r hr
    have hr_pos : 0 < r := hs_pos.trans hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hr_pos _)]
    have hnorm : ‖r • Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ)‖ = r := by
      rw [norm_smul, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hr_pos.le]
    have hψ := hC (r • Pi.single ⟨0, by omega⟩ (1 : ℝ))
    rw [hnorm] at hψ
    have hpow_le : r ^ (N + d + 2) ≤ (1 + r) ^ (N + d + 2) :=
      pow_le_pow_left₀ hr_pos.le (by linarith) _
    have hψ' : |radialPsi hd χ r| ≤ C / r ^ (N + d + 2) :=
      hψ.trans (div_le_div_of_nonneg_left hCnn (pow_pos hr_pos _) hpow_le)
    calc r ^ (d - 1) * |radialPsi hd χ r|
        ≤ r ^ (d - 1) * (C / r ^ (N + d + 2)) :=
          mul_le_mul_of_nonneg_left hψ' (pow_nonneg hr_pos.le _)
      _ = C * (r ^ (N + 3))⁻¹ := by
          have hexp : N + d + 2 = (d - 1) + (N + 3) := by omega
          rw [hexp, pow_add]
          field_simp [hr_pos.ne']
  have hnorm_int : |∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r| ≤
      ∫ r in Ioi s, C * (r ^ (N + 3))⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le hint_inv ?_)
    exact (ae_restrict_mem measurableSet_Ioi).mono hbound
  rw [integral_const_mul, integral_Ioi_inv_pow (k := N + 2) (by omega) hs_pos] at hnorm_int
  have hinv_le : ((s ^ (d - 1))⁻¹ : ℝ) ≤ 1 := inv_le_one_of_one_le₀ hsd_ge
  have hN2 : (1 : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 2)
  have hfrac : (((N + 2 : ℕ) : ℝ) * s ^ (N + 2))⁻¹ ≤ (s ^ (N + 2))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    nlinarith [pow_pos hs_pos (N + 2)]
  calc (s ^ (d - 1))⁻¹ * |∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r|
      ≤ 1 * (C * (((N + 2 : ℕ) : ℝ) * s ^ (N + 2))⁻¹) :=
        mul_le_mul hinv_le hnorm_int (abs_nonneg _) zero_le_one
    _ ≤ C * (s ^ (N + 2))⁻¹ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hfrac hCnn

/-- Radial asymptotic expansion for `B = 1`: there exists `c₁ : ℝ` such that for every `N : ℕ`,
`radialH0 hd χ s + c₁ - fundamentalSolution d 1 s = O(s^{-N})` for `s ≥ 1`. -/
theorem exists_const_radialH0_add_sub_fundamentalSolution (hd : 2 ≤ d) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1) :
    ∃ c₁ : ℝ, ∀ N : ℕ, ∃ C ≥ 0, ∀ s : ℝ, 1 ≤ s →
      |radialH0 hd χ s + c₁ - fundamentalSolution d 1 s| ≤ C / s ^ N := by
  set E : ℝ → ℝ := fun s => (s ^ (d - 1))⁻¹ * ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r
  obtain ⟨hint_rad, hmass_rad⟩ := integral_Ioi_pow_mul_radialPsi hd hχ hχc hχ0
  have hψ_cont : Continuous (radialPsi hd χ) :=
    (contDiff_scalarPsi (Matrix.PosDef.one (n := Fin d) (R := ℝ)) hχ hχc).continuous.comp
      (continuous_id.smul continuous_const)
  have hE_contOn : ContinuousOn E (Ioi 0) := by
    have hEq : Set.EqOn E (fun s => (s ^ (d - 1))⁻¹ *
        (((d : ℝ) * unitBallVolume d)⁻¹ - ∫ r in (0 : ℝ)..s, r ^ (d - 1) * radialPsi hd χ r))
        (Ioi 0) := by
      intro s hs
      have hs' : 0 < s := hs
      have hunion : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs'.le).symm
      have hsplit : ∫ r in Ioi (0 : ℝ), r ^ (d - 1) * radialPsi hd χ r =
          (∫ r in Ioc 0 s, r ^ (d - 1) * radialPsi hd χ r) +
            ∫ r in Ioi s, r ^ (d - 1) * radialPsi hd χ r := by
        rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_rad.mono_set Ioc_subset_Ioi_self)
          (hint_rad.mono_set (Ioi_subset_Ioi hs'.le))]
      rw [← intervalIntegral.integral_of_le hs'.le, hmass_rad] at hsplit
      simp only [E]
      congr 1
      linarith
    refine ContinuousOn.congr ?_ hEq
    have hprim : Continuous fun s : ℝ => ∫ r in (0 : ℝ)..s, r ^ (d - 1) * radialPsi hd χ r :=
      intervalIntegral.continuous_primitive
        (fun a b => ((continuous_pow (d - 1)).mul hψ_cont).intervalIntegrable a b) 0
    refine ContinuousOn.mul ?_ (continuousOn_const.sub hprim.continuousOn)
    exact ((continuous_pow (d - 1)).continuousOn).inv₀ fun s hs =>
      pow_ne_zero _ (ne_of_gt hs)
  have hE_int : IntegrableOn E (Ioi 1) := by
    obtain ⟨C₀, hC₀nn, hC₀⟩ := exists_abs_radialTailDeriv_le hd hχ hχc 0
    refine ((integrableOn_Ioi_inv_pow (k := 1) le_rfl zero_lt_one).const_mul C₀).mono'
      ((hE_contOn.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
      rw [Real.norm_eq_abs]
      exact hC₀ s (le_of_lt hs)
  set c₁ : ℝ := -(radialH0 hd χ 1 - fundamentalSolution d 1 1 + ∫ t in Ioi (1 : ℝ), E t)
  refine ⟨c₁, fun N => ?_⟩
  obtain ⟨C, hCnn, hC⟩ := exists_abs_radialTailDeriv_le hd hχ hχc N
  refine ⟨C, hCnn, fun s hs => ?_⟩
  have hs_pos : 0 < s := by linarith
  have hftc : ∫ t in (1 : ℝ)..s, E t =
      (radialH0 hd χ s - fundamentalSolution d 1 s) -
        (radialH0 hd χ 1 - fundamentalSolution d 1 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := s)
      (f := fun r => radialH0 hd χ r - fundamentalSolution d 1 r)
      (fun t ht => ?_) ?_
    · rw [Set.uIcc_of_le hs] at ht
      exact hasDerivAt_radialH0_sub_fundamentalSolution hd hχ hχc hχ0 (by linarith [ht.1])
    · refine (hE_contOn.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hs]
      intro t ht
      change (0 : ℝ) < t
      linarith [ht.1]
  have hunion : Ioi (1 : ℝ) = Ioc 1 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs).symm
  have hsplit : ∫ t in Ioi (1 : ℝ), E t = (∫ t in Ioc 1 s, E t) + ∫ t in Ioi s, E t := by
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hE_int.mono_set Ioc_subset_Ioi_self)
      (hE_int.mono_set (Ioi_subset_Ioi hs))]
  rw [← intervalIntegral.integral_of_le hs] at hsplit
  have hdiff : radialH0 hd χ s + c₁ - fundamentalSolution d 1 s = -∫ t in Ioi s, E t := by
    simp only [c₁]
    linarith
  rw [hdiff, abs_neg]
  have hbound : |∫ t in Ioi s, E t| ≤ ∫ t in Ioi s, C * (t ^ (N + 2))⁻¹ := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((integrableOn_Ioi_inv_pow (k := N + 1) (by omega) hs_pos).const_mul C) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun t ht => by
      rw [Real.norm_eq_abs]
      exact hC t (hs.trans (le_of_lt ht))
  rw [integral_const_mul, integral_Ioi_inv_pow (k := N + 1) (by omega) hs_pos] at hbound
  have hN1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
  have hpow_le : s ^ N ≤ ((N + 1 : ℕ) : ℝ) * s ^ (N + 1) := by
    have h1 : s ^ N ≤ s ^ (N + 1) := by
      rw [pow_succ]
      nlinarith [pow_nonneg hs_pos.le N]
    nlinarith [pow_nonneg hs_pos.le (N + 1)]
  calc |∫ t in Ioi s, E t|
      ≤ C * (((N + 1 : ℕ) : ℝ) * s ^ (N + 1))⁻¹ := hbound
    _ ≤ C * (s ^ N)⁻¹ := mul_le_mul_of_nonneg_left
        (inv_anti₀ (pow_pos hs_pos N) hpow_le) hCnn
    _ = C / s ^ N := (div_eq_mul_inv C (s ^ N)).symm

/-- Asymptotic expansion of `H₀` for general positive definite `B` (Proposition 4.1(b) of the
note, Step 4): there exists a constant `c₀ : ℝ` such that for every `N : ℕ`,
`|H₀ X + c₀ - Φ X| ≤ C / ‖X‖^N` for all `‖X‖ ≥ 1`. -/
theorem exists_const_scalarH0_add_sub_ellipticFundamentalSolution (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1) :
    ∃ c₀ : ℝ, ∀ N : ℕ, ∃ C ≥ 0, ∀ X : Fin d → ℝ, 1 ≤ ‖X‖ →
      |scalarH0 B χ X + c₀ - ellipticFundamentalSolution hB (WithLp.toLp 2 X)| ≤
        C / ‖X‖ ^ N := by
  obtain ⟨c₁, hc₁⟩ := exists_const_radialH0_add_sub_fundamentalSolution hd hχ hχc hχ0
  set b : ℝ := (√B.det)⁻¹
  have hb_pos : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
  refine ⟨b * c₁, fun N => ?_⟩
  obtain ⟨C₁, hC₁nn, hC₁⟩ := hc₁ N
  obtain ⟨m, hm_pos, hm⟩ := exists_pos_le_scalarQuadForm hB.inv
  set cB : ℝ := √m
  have hcB_pos : 0 < cB := Real.sqrt_pos.2 hm_pos
  have hs_ge : ∀ X : Fin d → ℝ, cB * ‖X‖ ≤ √(X ⬝ᵥ B⁻¹ *ᵥ X) := by
    intro X
    have h1 : (cB * ‖X‖) ^ 2 ≤ X ⬝ᵥ B⁻¹ *ᵥ X := by
      rw [mul_pow, Real.sq_sqrt hm_pos.le]
      exact hm X
    calc cB * ‖X‖ = √((cB * ‖X‖) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(X ⬝ᵥ B⁻¹ *ᵥ X) := Real.sqrt_le_sqrt h1
  -- Representation in terms of `radialH0` and `fundamentalSolution`:
  have hrep : ∀ X : Fin d → ℝ,
      scalarH0 B χ X + b * c₁ - ellipticFundamentalSolution hB (WithLp.toLp 2 X) =
        b * (radialH0 hd χ √(X ⬝ᵥ B⁻¹ *ᵥ X) + c₁ -
          fundamentalSolution d 1 √(X ⬝ᵥ B⁻¹ *ᵥ X)) := by
    intro X
    set Y : Space d := WithLp.toLp 2 ((ellipticSqrt hB)⁻¹ *ᵥ X)
    have hXY : ellipticSqrt hB *ᵥ WithLp.ofLp Y = X := by
      change ellipticSqrt hB *ᵥ ((ellipticSqrt hB)⁻¹ *ᵥ X) = X
      rw [Matrix.mulVec_mulVec, ellipticSqrt_mul_inv hB, Matrix.one_mulVec]
    have hYnorm : ‖Y‖ = √(X ⬝ᵥ B⁻¹ *ᵥ X) := by
      have hsq : ‖Y‖ ^ 2 = X ⬝ᵥ B⁻¹ *ᵥ X := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, Y]
        change ((ellipticSqrt hB)⁻¹ *ᵥ X) ⬝ᵥ ((ellipticSqrt hB)⁻¹ *ᵥ X) = X ⬝ᵥ B⁻¹ *ᵥ X
        rw [dotProduct_symm_mulVec (ellipticSqrt_inv_isSymm hB), Matrix.mulVec_mulVec,
          ellipticSqrt_inv_mul_self hB]
      rw [← hsq, Real.sqrt_sq (norm_nonneg Y)]
    have hH0 : scalarH0 B χ X = b * radialH0 hd χ √(X ⬝ᵥ B⁻¹ *ᵥ X) := by
      calc scalarH0 B χ X
          = scalarH0 B χ (ellipticSqrt hB *ᵥ WithLp.ofLp Y) := by rw [hXY]
        _ = b * scalarH0 1 χ (WithLp.ofLp Y) := scalarH0_ellipticSqrt_mulVec hB χ (WithLp.ofLp Y)
        _ = b * radialH0 hd χ ‖Y‖ := by rw [scalarH0_one_eq_radialH0 hd χ Y]
        _ = b * radialH0 hd χ √(X ⬝ᵥ B⁻¹ *ᵥ X) := by rw [hYnorm]
    rw [hH0, ellipticFundamentalSolution_toLp hB]
    ring
  -- Bound on the compact annulus `1 ≤ ‖X‖ ≤ max 1 cB⁻¹`
  set R : ℝ := max 1 cB⁻¹
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set K : Set (Fin d → ℝ) := closedBall 0 R \ ball 0 1
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin d → ℝ) R).diff isOpen_ball
  have hcont_K : ContinuousOn
      (fun X : Fin d → ℝ =>
        |scalarH0 B χ X + b * c₁ - ellipticFundamentalSolution hB (WithLp.toLp 2 X)| *
          ‖X‖ ^ N) K := by
    have hH0_cont : Continuous (scalarH0 B χ) :=
      (contDiff_two_scalarH0 hB hχ.continuous hχc).continuous
    have hs_cont : Continuous (fun X : Fin d → ℝ => √(X ⬝ᵥ B⁻¹ *ᵥ X)) :=
      Real.continuous_sqrt.comp (continuous_scalarQuadForm B⁻¹)
    have hΦ_contOn :
        ContinuousOn (fun X : Fin d → ℝ => ellipticFundamentalSolution hB (WithLp.toLp 2 X)) K := by
      rw [show (fun X : Fin d → ℝ => ellipticFundamentalSolution hB (WithLp.toLp 2 X)) =
          fun X => (√B.det)⁻¹ * fundamentalSolution d 1 √(X ⬝ᵥ B⁻¹ *ᵥ X) from
        funext (ellipticFundamentalSolution_toLp hB)]
      intro X hX
      have hX_norm : 1 ≤ ‖X‖ := by
        have := hX.2
        rw [mem_ball_zero_iff, not_lt] at this
        exact this
      have hs_pos : 0 < √(X ⬝ᵥ B⁻¹ *ᵥ X) := lt_of_lt_of_le (by positivity) (hs_ge X)
      have h1 := (contDiffAt_fundamentalSolution (d := d) (a := 1) (n := 0) hs_pos.ne').continuousAt
      have h2 : ContinuousAt (fun Z : Fin d → ℝ => fundamentalSolution d 1 √(Z ⬝ᵥ B⁻¹ *ᵥ Z)) X :=
        ContinuousAt.comp (g := fundamentalSolution d 1) (f := fun Z => √(Z ⬝ᵥ B⁻¹ *ᵥ Z))
          h1 hs_cont.continuousAt
      exact (continuousAt_const.mul h2).continuousWithinAt
    exact ((hH0_cont.continuousOn.add continuousOn_const).sub hΦ_contOn).abs.mul
      (continuous_norm.pow N).continuousOn
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn hcont_K
  set C := max (b * C₁ / cB ^ N) (max M 0)
  refine ⟨C, le_trans (le_max_right M 0) (le_max_right _ _), fun X hX => ?_⟩
  have hX_pos : 0 < ‖X‖ := lt_of_lt_of_le zero_lt_one hX
  by_cases hbig : R < ‖X‖
  · have hs_ge1 : 1 ≤ √(X ⬝ᵥ B⁻¹ *ᵥ X) := by
      have hcB_inv : cB⁻¹ ≤ R := le_max_right _ _
      have h1 : 1 ≤ cB * ‖X‖ := by
        have : cB⁻¹ ≤ ‖X‖ := hcB_inv.trans hbig.le
        calc (1 : ℝ) = cB * cB⁻¹ := (mul_inv_cancel₀ hcB_pos.ne').symm
          _ ≤ cB * ‖X‖ := mul_le_mul_of_nonneg_left this hcB_pos.le
      exact h1.trans (hs_ge X)
    rw [hrep X, abs_mul, abs_of_pos hb_pos]
    have htail := hC₁ √(X ⬝ᵥ B⁻¹ *ᵥ X) hs_ge1
    have hpow_ge : (cB * ‖X‖) ^ N ≤ √(X ⬝ᵥ B⁻¹ *ᵥ X) ^ N :=
      pow_le_pow_left₀ (by positivity) (hs_ge X) N
    calc b * |radialH0 hd χ √(X ⬝ᵥ B⁻¹ *ᵥ X) + c₁ -
            fundamentalSolution d 1 √(X ⬝ᵥ B⁻¹ *ᵥ X)|
        ≤ b * (C₁ / √(X ⬝ᵥ B⁻¹ *ᵥ X) ^ N) := mul_le_mul_of_nonneg_left htail hb_pos.le
      _ ≤ b * (C₁ / (cB * ‖X‖) ^ N) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hC₁nn (by positivity) hpow_ge) hb_pos.le
      _ = (b * C₁ / cB ^ N) / ‖X‖ ^ N := by rw [mul_pow]; ring
      _ ≤ C / ‖X‖ ^ N := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · rw [not_lt] at hbig
    have hX_mem : X ∈ K :=
      ⟨mem_closedBall_zero_iff.2 hbig, by rw [mem_ball_zero_iff, not_lt]; exact hX⟩
    have hMb := hM X hX_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hMb
    rw [le_div_iff₀ (pow_pos hX_pos N)]
    exact hMb.trans ((le_max_left M 0).trans (le_max_right _ _))

/-- `Asymptotics.IsBigO` form of the asymptotic expansion: for every `N : ℕ`,
`H₀ X + c₀ - Φ X = O(‖X‖^{-N})` as `X → ∞` (`cocompact`). -/
theorem isBigO_scalarH0_add_sub_ellipticFundamentalSolution (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1) :
    ∃ c₀ : ℝ, ∀ N : ℕ,
      (fun X : Fin d → ℝ =>
          scalarH0 B χ X + c₀ - ellipticFundamentalSolution hB (WithLp.toLp 2 X))
        =O[cocompact (Fin d → ℝ)] fun X : Fin d → ℝ => (‖X‖ ^ N)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ :=
    exists_const_scalarH0_add_sub_ellipticFundamentalSolution hd hB hχ hχc hχ0
  refine ⟨c₀, fun N => ?_⟩
  obtain ⟨C, hCnn, hC⟩ := hc₀ N
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have hmem : (closedBall (0 : Fin d → ℝ) 1)ᶜ ∈ cocompact (Fin d → ℝ) :=
    mem_cocompact.2 ⟨closedBall 0 1, isCompact_closedBall 0 1, Subset.rfl⟩
  filter_upwards [hmem] with X hX
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hX
  have h1 : 1 ≤ ‖X‖ := hX.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (‖X‖ ^ N)⁻¹ by positivity), ← div_eq_mul_inv]
  exact hC X h1

end RandomSandpile
