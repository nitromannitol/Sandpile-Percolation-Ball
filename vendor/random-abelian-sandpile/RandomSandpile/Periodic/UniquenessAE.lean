/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/UniquenessAE.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.AlmostEverywhere
import RandomSandpile.Periodic.Comparison
import RandomSandpile.Periodic.ChangeOfVariables
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff


open SandpileBall

/-!
# Uniqueness for the almost-everywhere characterization (Theorem 1.2)

This file proves the uniqueness part of Theorem 1.2 of the note on periodic digraphs (the second
paragraph of §7.5), using Lemma 7.1 (`ContactSet.lean`) in place of PS13 Proposition 2.5:

* `IsTwiceDifferentiableAt.neg_posSemidef_of_isLocalMax_sub_inner`: if `g` is twice differentiable
  at `Y` with Hessian `H` and `g - ⟪p, ·⟫` has a local maximum at `Y`, then `-H` is positive
  semidefinite.
* `IsLimitPotential.le_off_zero_of_ae_mem_symBoundary`: comparison inequality `u₁ ≤ u₂` off `0`
  for two limit potentials satisfying the almost-everywhere Hessian boundary condition.
* `IsLimitPotential.eq_of_ae_mem_symBoundary` and
  `PeriodicGraph.eq_of_satisfiesQuadraticTests_of_ae_mem_symBoundary`: uniqueness of `(U, f)`
  (`U' = U` off `0` and `f' = f` almost everywhere), the uniqueness clause of
  `PeriodicSandpileAEStatement`.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace Matrix

variable {d : ℕ}

/-! ### 1. Second-derivative test at a local maximum -/

/-- A quadratic polynomial with symmetric Hessian `S` is twice differentiable everywhere with
Hessian `S` (Theorem 1.2). -/
theorem isTwiceDifferentiableAt_quadPolyOn {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (v : Fin d → ℝ) (a : ℝ) (X : Space d) :
    IsTwiceDifferentiableAt (quadPolyOn S v a) X S :=
  ⟨hS, v, a, by simpa only [sub_self] using (Asymptotics.isLittleO_zero _ _)⟩

/-- **Local maximum second-derivative test (Theorem 1.2).** If `g` is twice differentiable at `Y`
with Hessian `H` and `Z ↦ g Z - ⟪p, Z⟫` has a local maximum at `Y`, then `-H` is positive
semidefinite. -/
theorem IsTwiceDifferentiableAt.neg_posSemidef_of_isLocalMax_sub_inner {g : Space d → ℝ}
    {Y p : Space d} {H : Matrix (Fin d) (Fin d) ℝ}
    (hg : IsTwiceDifferentiableAt g Y H) (hmax : IsLocalMax (fun Z => g Z - ⟪p, Z⟫) Y) :
    (-H).PosSemidef := by
  let P : Space d → ℝ := quadPolyOn 0 (WithLp.ofLp p) (g Y - ⟪p, Y⟫)
  have hP_eval : ∀ Z : Space d, P Z = ⟪p, Z⟫ + (g Y - ⟪p, Y⟫) := by
    intro Z
    have hinner : WithLp.ofLp p ⬝ᵥ WithLp.ofLp Z = ⟪p, Z⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, mul_comm]
    simp [P, quadPolyOn, PeriodicGraph.quadForm, hinner]
  have hU_td : IsTwiceDifferentiableAt (fun Z => -g Z + P Z) Y (-H) := by
    simpa only [add_zero] using
      IsTwiceDifferentiableAt.add (IsTwiceDifferentiableAt.neg hg)
        (isTwiceDifferentiableAt_quadPolyOn Matrix.isSymm_zero (WithLp.ofLp p)
          (g Y - ⟪p, Y⟫) Y)
  have hU0 : -g Y + P Y = 0 := by
    rw [hP_eval Y]
    ring
  have hnonneg : ∀ᶠ Z in 𝓝 Y, 0 ≤ -g Z + P Z := by
    filter_upwards [hmax] with Z hZ
    rw [hP_eval Z]
    linarith
  exact IsTwiceDifferentiableAt.posSemidef_of_nonneg hU_td hU0 hnonneg

/-! ### 2. Comparison under the almost-everywhere boundary condition -/

/-- If `Γ` is a downward closed set of real symmetric matrices, `S` is symmetric,
`S' ∈ closure Γ`, and `S' - S` is positive definite, then `S ∈ symInterior Γ` (Theorem 1.2). -/
theorem mem_symInterior_of_posDef_sub_of_mem_closure {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ)
    (hΓsymm : ∀ T ∈ Γ, T.IsSymm)
    {S S' : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (hS'cl : S' ∈ closure Γ) (hpos : (S' - S).PosDef) :
    S ∈ symInterior Γ := by
  by_cases hd : d = 0
  · subst hd
    have hΓne : Γ.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty.1 hne, closure_empty] at hS'cl
      exact hS'cl
    obtain ⟨T, hT⟩ := hΓne
    have hposT : (T - S).PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.IsHermitian.ext fun i _ => Fin.elim0 i)
      (fun x hx => (hx (funext fun i => Fin.elim0 i)).elim)
    exact mem_symInterior_of_posDef_sub hΓ hS (hΓsymm T hT) hT hposT
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
  have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
  obtain ⟨lam, hlam, hlam_le⟩ := exists_pos_mul_dotProduct_le_of_posDef hd_pos hpos
  set η : ℝ := lam / (2 * d) with hη_def
  have hη : 0 < η := by positivity
  set U : Set (Matrix (Fin d) (Fin d) ℝ) :=
    ⋂ i : Fin d, ⋂ j : Fin d, {T : Matrix (Fin d) (Fin d) ℝ | |T i j - S' i j| < η} with hU_def
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => by
      have hproj : Continuous (fun T : Matrix (Fin d) (Fin d) ℝ => T i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact isOpen_lt ((hproj.sub continuous_const).abs) continuous_const
  have hS'U : S' ∈ U := by
    simp only [hU_def, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, abs_zero]
    intro _ _
    exact hη
  obtain ⟨T, hTU, hTΓ⟩ := mem_closure_iff.1 hS'cl U hU_open hS'U
  have hT_symm : T.IsSymm := hΓsymm T hTΓ
  have hT_close : ∀ i j : Fin d, |T i j - S' i j| < η := by
    simpa only [hU_def, Set.mem_iInter, Set.mem_ofPred_eq] using hTU
  have hposT : (T - S).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
    · refine Matrix.IsHermitian.ext fun i j => ?_
      rw [star_trivial]
      simp only [Matrix.sub_apply]
      rw [hT_symm.apply i j, hS.apply i j]
    · intro x hx
      have hstar : star x = x := by ext i; simp
      rw [hstar]
      have hdiff : x ⬝ᵥ (T - S) *ᵥ x = x ⬝ᵥ (S' - S) *ᵥ x - x ⬝ᵥ (S' - T) *ᵥ x := by
        rw [show T - S = (S' - S) - (S' - T) by abel, Matrix.sub_mulVec, dotProduct_sub]
      rw [hdiff]
      have hbound : x ⬝ᵥ (S' - T) *ᵥ x ≤ (lam / 2) * (x ⬝ᵥ x) := by
        have h1 : x ⬝ᵥ (S' - T) *ᵥ x = ∑ i, ∑ j, (S' i j - T i j) * (x i * x j) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ i, ∑ j, (S' i j - T i j) * (x i * x j) ≤
            ∑ i, ∑ j, η * (|x i| * |x j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          calc (S' i j - T i j) * (x i * x j)
              ≤ |(S' i j - T i j) * (x i * x j)| := le_abs_self _
            _ = |T i j - S' i j| * (|x i| * |x j|) := by rw [abs_mul, abs_mul, abs_sub_comm]
            _ ≤ η * (|x i| * |x j|) :=
                mul_le_mul_of_nonneg_right (hT_close i j).le
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h3 : ∑ i : Fin d, ∑ j : Fin d, η * (|x i| * |x j|) =
            η * (∑ i : Fin d, |x i|) ^ 2 := by
          simp_rw [← Finset.mul_sum, sq, Finset.sum_mul]
        have h4 : (∑ i : Fin d, |x i|) ^ 2 ≤ (d : ℝ) * (x ⬝ᵥ x) := by
          have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2 :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
          have hexp : ∑ i : Fin d, ∑ j : Fin d, (|x i| - |x j|) ^ 2 =
              2 * ((d : ℝ) * (x ⬝ᵥ x) - (∑ i : Fin d, |x i|) ^ 2) := by
            have hterm : ∀ i j : Fin d, (|x i| - |x j|) ^ 2 =
                x i * x i + x j * x j - 2 * (|x i| * |x j|) := fun i j => by
              have hsq : ∀ t : ℝ, |t| ^ 2 = t * t := fun t => by rw [sq_abs, sq]
              nlinarith [hsq (x i), hsq (x j)]
            simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
            simp only [dotProduct, sq]
            ring
          linarith
        have h5 : η * ((d : ℝ) * (x ⬝ᵥ x)) = (lam / 2) * (x ⬝ᵥ x) := by
          rw [hη_def]
          field_simp
        calc x ⬝ᵥ (S' - T) *ᵥ x
            = ∑ i, ∑ j, (S' i j - T i j) * (x i * x j) := h1
          _ ≤ ∑ i, ∑ j, η * (|x i| * |x j|) := h2
          _ = η * (∑ i, |x i|) ^ 2 := h3
          _ ≤ η * ((d : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left h4 hη.le
          _ = (lam / 2) * (x ⬝ᵥ x) := h5
      have hxx : 0 < x ⬝ᵥ x := by
        obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hx (funext hall)
        have hpos_i : 0 < x i * x i := mul_self_pos.2 hi
        have hle_sum : x i * x i ≤ ∑ j : Fin d, x j * x j :=
          Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
        simpa [dotProduct] using lt_of_lt_of_le hpos_i hle_sum
      have hhalf : 0 < (lam / 2) * (x ⬝ᵥ x) := by positivity
      linarith [hlam_le x]
  exact mem_symInterior_of_posDef_sub hΓ hS hT_symm hTΓ hposT

/-- The homeomorphism `A ↦ B^{1/2} A B^{1/2}` on `Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def matConjHomeomorph {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Matrix (Fin d) (Fin d) ℝ ≃ₜ Matrix (Fin d) (Fin d) ℝ where
  toFun A := ellipticSqrt hB * A * ellipticSqrt hB
  invFun M := (ellipticSqrt hB)⁻¹ * M * (ellipticSqrt hB)⁻¹
  left_inv A := by
    simp only [Matrix.mul_assoc, ellipticSqrt_mul_inv, Matrix.mul_one,
      ← Matrix.mul_assoc ((ellipticSqrt hB)⁻¹), ellipticSqrt_inv_mul, Matrix.one_mul]
  right_inv M := by
    simp only [Matrix.mul_assoc, ellipticSqrt_inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (ellipticSqrt hB), ellipticSqrt_mul_inv, Matrix.one_mul]
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- Conjugation `A ↦ B^{1/2} A B^{1/2}` preserves membership in `closure Γ`. -/
theorem conj_mem_closure_conjGammaSet_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} {A : Matrix (Fin d) (Fin d) ℝ} :
    ellipticSqrt hB * A * ellipticSqrt hB ∈ closure (conjGammaSet hB Γ) ↔ A ∈ closure Γ := by
  let e := matConjHomeomorph hB
  change e A ∈ closure (e '' Γ) ↔ A ∈ closure Γ
  rw [← e.image_closure Γ]
  exact e.injective.mem_set_image

/-- Conjugation `A ↦ B^{1/2} A B^{1/2}` preserves `symBoundary` (Theorem 1.2). -/
theorem conj_mem_symBoundary_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} {A : Matrix (Fin d) (Fin d) ℝ} :
    ellipticSqrt hB * A * ellipticSqrt hB ∈ symBoundary (conjGammaSet hB Γ) ↔
      A ∈ symBoundary Γ := by
  have hsymm : (ellipticSqrt hB * A * ellipticSqrt hB).IsSymm ↔ A.IsSymm := by
    constructor
    · intro h
      have hA : A = (ellipticSqrt hB)⁻¹ * (ellipticSqrt hB * A * ellipticSqrt hB) *
          (ellipticSqrt hB)⁻¹ := by
        simp only [Matrix.mul_assoc, ellipticSqrt_mul_inv, Matrix.mul_one,
          ← Matrix.mul_assoc ((ellipticSqrt hB)⁻¹), ellipticSqrt_inv_mul, Matrix.one_mul]
      rw [hA]
      exact isSymm_conj_ellipticSqrt_inv hB h
    · exact isSymm_conj_ellipticSqrt hB
  have hint : ellipticSqrt hB * A * ellipticSqrt hB ∈ symInterior (conjGammaSet hB Γ) ↔
      A ∈ symInterior Γ := by
    rw [← image_symInterior_eq_symInterior_conjGammaSet hB Γ]
    exact (conj_ellipticSqrt_injective hB).mem_set_image
  simp only [symBoundary, Set.mem_sdiff, Set.mem_ofPred_eq, hsymm,
    conj_mem_closure_conjGammaSet_iff hB, hint]

/-- If every matrix in `Γ` is symmetric, so is every matrix in `conjGammaSet hB Γ`. -/
theorem isSymm_of_mem_conjGammaSet {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} (hΓsymm : ∀ T ∈ Γ, T.IsSymm)
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M ∈ conjGammaSet hB Γ) : M.IsSymm := by
  rcases hM with ⟨A, hA, rfl⟩
  exact isSymm_conj_ellipticSqrt hB (hΓsymm A hA)

/-- If `S₂ - S₁ - ε I` is positive semidefinite with `ε > 0` and `S₁, S₂` are symmetric, then
`S₂ - S₁` is positive definite. -/
theorem posDef_sub_of_posSemidef_sub_smul_one {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₁ : S₁.IsSymm) (hS₂ : S₂.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hpsd : (S₂ - S₁ - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef) :
    (S₂ - S₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    simp only [Matrix.sub_apply]
    rw [hS₂.apply i j, hS₁.apply i j]
  · intro x hx
    have hstar : star x = x := by ext i; simp
    rw [hstar]
    have hnn := hpsd.dotProduct_mulVec_nonneg x
    rw [hstar] at hnn
    have hsplit : x ⬝ᵥ (S₂ - S₁) *ᵥ x =
        x ⬝ᵥ (S₂ - S₁ - ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x + ε * (x ⬝ᵥ x) := by
      conv_lhs =>
        rw [show S₂ - S₁ = (S₂ - S₁ - ε • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          ε • (1 : Matrix (Fin d) (Fin d) ℝ) by abel]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul]
    have hxx : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx (funext hall)
      have hpos_i : 0 < x i * x i := mul_self_pos.2 hi
      have hle_sum : x i * x i ≤ ∑ j : Fin d, x j * x j :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      simpa [dotProduct] using lt_of_lt_of_le hpos_i hle_sum
    have hεx : 0 < ε * (x ⬝ᵥ x) := mul_pos hε hxx
    linarith

/-- **Theorem 1.2, comparison inequality (via Lemma 7.1).** Let `d ≥ 2`, let `B` be positive
definite, and let `Γ` be a downward closed set of real symmetric matrices containing `0`. If
`(u₁, f₁)` and `(u₂, f₂)` satisfy condition (i) (`IsLimitPotential hB K`) and, for almost every
`X ≠ 0` where `u_l X > 0`, `u_l` is twice differentiable at `X` with Hessian in `∂Γ`, then
`u₁ ≤ u₂` off the origin. -/
theorem IsLimitPotential.le_off_zero_of_ae_mem_symBoundary (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ)
    (hΓsymm : ∀ T ∈ Γ, T.IsSymm)
    (hΓ0 : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ Γ)
    {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ}
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂)
    (hb₁ : ∀ᵐ X ∂volume, X ≠ 0 → 0 < u₁ X →
      ∃ S, IsTwiceDifferentiableAt u₁ X S ∧ S ∈ symBoundary Γ)
    (hb₂ : ∀ᵐ X ∂volume, X ≠ 0 → 0 < u₂ X →
      ∃ S, IsTwiceDifferentiableAt u₂ X S ∧ S ∈ symBoundary Γ)
    {X₀ : Space d} (hX₀ : X₀ ≠ 0) : u₁ X₀ ≤ u₂ X₀ := by
  set Y₀ : Space d := (ellipticSqrtEquiv hB).symm X₀
  have hY₀ : Y₀ ≠ 0 := by
    intro h0
    apply hX₀
    simpa [Y₀] using congrArg (ellipticSqrtEquiv hB) h0
  suffices hle : (u₁ ∘ ellipticSqrtEquiv hB) Y₀ ≤ (u₂ ∘ ellipticSqrtEquiv hB) Y₀ by
    simpa [Y₀] using hle
  by_contra hlt
  push Not at hlt
  set F₀ : Space d → ℝ := fun Y =>
    newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
      newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y
  have hF₀Y₀ : 0 < F₀ Y₀ := by
    simp only [F₀]
    rw [h₁.sub_newtonPotential_eq_sub_comp_sqrtEquiv h₂ hY₀]
    linarith
  have hGood_X : ∀ᵐ X ∂volume,
      (∃ S, IsTwiceDifferentiableAt u₁ X S) ∧
      (∃ S, IsTwiceDifferentiableAt u₂ X S) ∧
      (X ≠ 0 → 0 < u₁ X → ∃ S, IsTwiceDifferentiableAt u₁ X S ∧ S ∈ symBoundary Γ) ∧
      (X ≠ 0 → 0 < u₂ X → ∃ S, IsTwiceDifferentiableAt u₂ X S ∧ S ∈ symBoundary Γ) ∧
      (X ≠ 0 → u₂ X = 0 → ∀ S, IsTwiceDifferentiableAt u₂ X S → S = 0) := by
    filter_upwards [h₁.ae_exists_isTwiceDifferentiableAt hd,
      h₂.ae_exists_isTwiceDifferentiableAt hd, hb₁, hb₂,
      h₂.ae_eq_zero_of_isTwiceDifferentiableAt] with X h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  have hGood := ae_comp_linearEquiv (ellipticSqrtEquiv hB) hGood_X
  set N : Set (Space d) :=
    {Y | ¬ ((∃ S, IsTwiceDifferentiableAt u₁ (ellipticSqrtEquiv hB Y) S) ∧
      (∃ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB Y) S) ∧
      (ellipticSqrtEquiv hB Y ≠ 0 → 0 < u₁ (ellipticSqrtEquiv hB Y) →
        ∃ S, IsTwiceDifferentiableAt u₁ (ellipticSqrtEquiv hB Y) S ∧ S ∈ symBoundary Γ) ∧
      (ellipticSqrtEquiv hB Y ≠ 0 → 0 < u₂ (ellipticSqrtEquiv hB Y) →
        ∃ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB Y) S ∧ S ∈ symBoundary Γ) ∧
      (ellipticSqrtEquiv hB Y ≠ 0 → u₂ (ellipticSqrtEquiv hB Y) = 0 →
        ∀ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB Y) S → S = 0))} with hN_def
  have hN : volume N = 0 := ae_iff.1 hGood
  -- Apply Lemma 7.1 (via `exists_contact_point_of_pos`) to obtain a good contact point `a ≠ 0`.
  obtain ⟨a, ε, ρ₀, v, c, ha_ne, ha_notN, hε, hρ₀, hF₀a_pos, hF₀a_eq, hF₀_le⟩ :=
    exists_contact_point_of_pos hd h₁.nonneg_bound
      (h₁.continuous_sub_newtonPotential hd h₂)
      (h₁.exists_eq_zero_sub_newtonPotential h₂)
      (h₁.isWeakSubharmonicOn_sub_newtonPotential_add_sq hd h₂)
      ⟨Y₀, hF₀Y₀⟩ hN
  have ha_good :
      (∃ S, IsTwiceDifferentiableAt u₁ (ellipticSqrtEquiv hB a) S) ∧
      (∃ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB a) S) ∧
      (ellipticSqrtEquiv hB a ≠ 0 → 0 < u₁ (ellipticSqrtEquiv hB a) →
        ∃ S, IsTwiceDifferentiableAt u₁ (ellipticSqrtEquiv hB a) S ∧ S ∈ symBoundary Γ) ∧
      (ellipticSqrtEquiv hB a ≠ 0 → 0 < u₂ (ellipticSqrtEquiv hB a) →
        ∃ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB a) S ∧ S ∈ symBoundary Γ) ∧
      (ellipticSqrtEquiv hB a ≠ 0 → u₂ (ellipticSqrtEquiv hB a) = 0 →
        ∀ S, IsTwiceDifferentiableAt u₂ (ellipticSqrtEquiv hB a) S → S = 0) := by
    simpa only [hN_def, Set.mem_ofPred_eq, not_not] using ha_notN
  obtain ⟨-, ⟨A₂, hA₂_td⟩, ha_bd₁, ha_bd₂, ha_zero₂⟩ := ha_good
  have ha_Xne : ellipticSqrtEquiv hB a ≠ 0 := by
    intro h0
    exact ha_ne ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  have hu₂a_nonneg : 0 ≤ u₂ (ellipticSqrtEquiv hB a) := h₂.nonneg_comp_sqrtEquiv ha_ne
  have hF₀a_sub : F₀ a = u₁ (ellipticSqrtEquiv hB a) - u₂ (ellipticSqrtEquiv hB a) :=
    h₁.sub_newtonPotential_eq_sub_comp_sqrtEquiv h₂ ha_ne
  have hu₁a_pos : 0 < u₁ (ellipticSqrtEquiv hB a) := by linarith
  obtain ⟨A₁, hA₁_td, hA₁_bd⟩ := ha_bd₁ ha_Xne hu₁a_pos
  have hA₂_cl : A₂ ∈ closure Γ := by
    rcases lt_or_eq_of_le hu₂a_nonneg with hpos₂ | hzero₂
    · obtain ⟨A₂', hA₂'_td, hA₂'_bd⟩ := ha_bd₂ ha_Xne hpos₂
      rw [IsTwiceDifferentiableAt.unique hA₂_td hA₂'_td]
      exact hA₂'_bd.1.2
    · rw [ha_zero₂ ha_Xne hzero₂.symm A₂ hA₂_td]
      exact subset_closure hΓ0
  set S₁ : Matrix (Fin d) (Fin d) ℝ := ellipticSqrt hB * A₁ * ellipticSqrt hB
  set S₂ : Matrix (Fin d) (Fin d) ℝ := ellipticSqrt hB * A₂ * ellipticSqrt hB
  have hS₁_td : IsTwiceDifferentiableAt (u₁ ∘ ellipticSqrtEquiv hB) a S₁ :=
    IsTwiceDifferentiableAt.comp_sqrtEquiv hB hA₁_td
  have hS₂_td : IsTwiceDifferentiableAt (u₂ ∘ ellipticSqrtEquiv hB) a S₂ :=
    IsTwiceDifferentiableAt.comp_sqrtEquiv hB hA₂_td
  have hS₁_bd : S₁ ∈ symBoundary (conjGammaSet hB Γ) := (conj_mem_symBoundary_iff hB).2 hA₁_bd
  have hS₂_cl : S₂ ∈ closure (conjGammaSet hB Γ) :=
    (conj_mem_closure_conjGammaSet_iff hB).2 hA₂_cl
  -- `g = F₀ + (ε/2) |·|²` is twice differentiable at `a` with Hessian `S₁ - S₂ + ε I`.
  have hF₀_eq : F₀ =ᶠ[𝓝 a] fun Y =>
      (u₁ ∘ ellipticSqrtEquiv hB) Y - (u₂ ∘ ellipticSqrtEquiv hB) Y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds ha_ne] with Y hY
    exact h₁.sub_newtonPotential_eq_sub_comp_sqrtEquiv h₂ hY
  have hF₀_td : IsTwiceDifferentiableAt F₀ a (S₁ - S₂) :=
    IsTwiceDifferentiableAt.congr_eventuallyEq (IsTwiceDifferentiableAt.sub hS₁_td hS₂_td) hF₀_eq
  have hsq_eq : (fun Y : Space d => ε / 2 * ‖Y‖ ^ 2) =
      quadPolyOn (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 := by
    funext Y
    rw [quadPolyOn_smul_one]
    simp
  have hsq_td : IsTwiceDifferentiableAt (fun Y : Space d => ε / 2 * ‖Y‖ ^ 2) a
      (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [hsq_eq]
    exact isTwiceDifferentiableAt_quadPolyOn (Matrix.isSymm_one.smul ε) 0 0 a
  set g : Space d → ℝ := fun Y => F₀ Y + ε / 2 * ‖Y‖ ^ 2
  have hg_td : IsTwiceDifferentiableAt g a (S₁ - S₂ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) :=
    IsTwiceDifferentiableAt.add hF₀_td hsq_td
  -- `g - ⟪p, ·⟫` has a local maximum at `a` for `p = toLp 2 v`.
  set p : Space d := WithLp.toLp 2 v
  have hquad_eval : ∀ Y : Space d,
      quadPolyOn ((-ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) v c Y =
        -(ε / 2 * ‖Y‖ ^ 2) + ⟪p, Y⟫ + c := by
    intro Y
    rw [quadPolyOn_smul_one]
    have hinner : v ⬝ᵥ WithLp.ofLp Y = ⟪p, Y⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [p, dotProduct, mul_comm]
    rw [hinner]
    ring
  have hmax : IsLocalMax (fun Z => g Z - ⟪p, Z⟫) a := by
    filter_upwards [Metric.closedBall_mem_nhds a hρ₀] with Z hZ
    have h1 := hF₀_le Z hZ
    rw [hquad_eval Z] at h1
    rw [hquad_eval a] at hF₀a_eq
    simp only [g]
    linarith
  have hpsd_neg : (-(S₁ - S₂ + ε • (1 : Matrix (Fin d) (Fin d) ℝ))).PosSemidef :=
    IsTwiceDifferentiableAt.neg_posSemidef_of_isLocalMax_sub_inner hg_td hmax
  have hpsd : (S₂ - S₁ - ε • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef := by
    simpa only [show -(S₁ - S₂ + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      S₂ - S₁ - ε • (1 : Matrix (Fin d) (Fin d) ℝ) by abel] using hpsd_neg
  have hpos : (S₂ - S₁).PosDef :=
    posDef_sub_of_posSemidef_sub_smul_one hS₁_td.1 hS₂_td.1 hε hpsd
  exact hS₁_bd.2 (mem_symInterior_of_posDef_sub_of_mem_closure
    (fun T₁ T₂ hT₂ hsub => conjGammaSet_downward_closed hB hΓ hT₂ hsub)
    (fun T hT => isSymm_of_mem_conjGammaSet hB hΓsymm hT)
    hS₁_td.1 hS₂_cl hpos)

/-! ### 3. Uniqueness clause of `PeriodicSandpileAEStatement` (Theorem 1.2) -/

/-- If two limit potentials `(u₁, f₁)` and `(u₂, f₂)` have `u₁ = u₂` off the origin, then
`f₁ = f₂` almost everywhere (as in Proposition 7.3 and Theorem 1.2). -/
theorem IsLimitPotential.ae_eq_density_of_eq_off_zero (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ}
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂)
    (hu : ∀ X, X ≠ 0 → u₁ X = u₂ X) : f₁ =ᵐ[volume] f₂ := by
  have hb₁ : ∃ C, ∀ Y, |f₁ Y| ≤ C := ⟨K, h₁.abs_density_le⟩
  have hb₂ : ∃ C, ∀ Y, |f₂ Y| ≤ C := ⟨K, h₂.abs_density_le⟩
  have hN : ellipticNewtonPotential hB f₁ = ellipticNewtonPotential hB f₂ := by
    have hc₁ := (contDiff_one_ellipticNewtonPotential hd hB h₁.1 hb₁
      h₁.hasCompactSupport_density).continuous
    have hc₂ := (contDiff_one_ellipticNewtonPotential hd hB h₂.1 hb₂
      h₂.hasCompactSupport_density).continuous
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Space d) := inferInstance
    refine Continuous.ext_on (dense_compl_singleton (0 : Space d)) hc₁ hc₂ fun X hX => ?_
    have e₁ := h₁.2.2.2.2.1 X hX
    have e₂ := h₂.2.2.2.2.1 X hX
    rw [hu X hX] at e₁
    linarith
  have hw₁ := isWeakEllipticEqOn_ellipticNewtonPotential hd hB h₁.1 hb₁
    h₁.hasCompactSupport_density
  have hw₂ := isWeakEllipticEqOn_ellipticNewtonPotential hd hB h₂.1 hb₂
    h₂.hasCompactSupport_density
  have hloc : ∀ f : Space d → ℝ, Measurable f → (∀ Y, |f Y| ≤ K) →
      LocallyIntegrable f volume := by
    intro f hf hfK
    refine locallyIntegrable_iff.2 fun s hs => ?_
    refine Integrable.mono' (integrableOn_const (C := K) hs.measure_lt_top.ne)
      hf.aestronglyMeasurable.restrict (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs]
    exact hfK Y
  refine ae_eq_of_integral_contDiff_smul_eq (hloc f₁ h₁.1 h₁.abs_density_le)
    (hloc f₂ h₂.1 h₂.abs_density_le) fun φ hφ hφc => ?_
  have e₁ := hw₁ φ hφ hφc (Set.subset_univ _)
  have e₂ := hw₂ φ hφ hφc (Set.subset_univ _)
  rw [hN] at e₁
  have hneg : ∀ f : Space d → ℝ, ∫ X, (-f) X * φ X = -∫ X, φ X • f X := fun f => by
    rw [← integral_neg]
    congr 1
    funext X
    simp only [Pi.neg_apply, smul_eq_mul]
    ring
  rw [hneg] at e₁ e₂
  linarith

/-- **Theorem 1.2, uniqueness (via Lemma 7.1).** If `(u₁, f₁)` and `(u₂, f₂)` satisfy condition (i)
and the almost-everywhere Hessian boundary condition for a downward closed set `Γ` of real
symmetric matrices containing `0`, then `u₁ = u₂` off the origin and `f₁ = f₂` almost
everywhere. -/
theorem IsLimitPotential.eq_of_ae_mem_symBoundary (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ)
    (hΓsymm : ∀ T ∈ Γ, T.IsSymm)
    (hΓ0 : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ Γ)
    {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ}
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂)
    (hb₁ : ∀ᵐ X ∂volume, X ≠ 0 → 0 < u₁ X →
      ∃ S, IsTwiceDifferentiableAt u₁ X S ∧ S ∈ symBoundary Γ)
    (hb₂ : ∀ᵐ X ∂volume, X ≠ 0 → 0 < u₂ X →
      ∃ S, IsTwiceDifferentiableAt u₂ X S ∧ S ∈ symBoundary Γ) :
    (∀ X, X ≠ 0 → u₁ X = u₂ X) ∧ f₁ =ᵐ[volume] f₂ := by
  have hu : ∀ X, X ≠ 0 → u₁ X = u₂ X := fun X hX =>
    le_antisymm (h₁.le_off_zero_of_ae_mem_symBoundary hd hΓ hΓsymm hΓ0 h₂ hb₁ hb₂ hX)
      (h₂.le_off_zero_of_ae_mem_symBoundary hd hΓ hΓsymm hΓ0 h₁ hb₂ hb₁ hX)
  exact ⟨hu, h₁.ae_eq_density_of_eq_off_zero hd h₂ hu⟩

/-- **Theorem 1.2, uniqueness clause of `PeriodicSandpileAEStatement` (via Lemma 7.1).** On a
connected, balanced, zero-drift `ℤ^d`-periodic digraph (`d ≥ 2`), a pair `(U, f)` satisfying
conditions (i) and (ii) of Theorem 1.1 is the only pair `(U', f')` satisfying condition (i) and
the almost-everywhere Hessian boundary condition on `{X ≠ 0 : U' X > 0}`: `U' = U` off the origin
and `f' = f` almost everywhere. -/
theorem PeriodicGraph.eq_of_satisfiesQuadraticTests_of_ae_mem_symBoundary
    {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A] (G : PeriodicGraph d F A)
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} {hB : (G.bMatrix c).PosDef}
    {U f U' f' : Space d → ℝ}
    (hU : IsLimitPotential hB (G.totalThreshold : ℝ) U f)
    (tU : SatisfiesQuadraticTests (G.gammaSet c) U)
    (hU' : IsLimitPotential hB (G.totalThreshold : ℝ) U' f')
    (hb' : ∀ᵐ X ∂volume, X ≠ 0 → 0 < U' X →
      ∃ S, IsTwiceDifferentiableAt U' X S ∧ S ∈ symBoundary (G.gammaSet c)) :
    (∀ X, X ≠ 0 → U' X = U X) ∧ f' =ᵐ[volume] f := by
  have hΓ : ∀ S₁ S₂, S₂ ∈ G.gammaSet c → (S₂ - S₁).PosSemidef → S₁ ∈ G.gammaSet c :=
    fun _ _ h hsub => G.mem_gammaSet_of_posSemidef_sub h hsub
  have hΓsymm : ∀ T ∈ G.gammaSet c, T.IsSymm := fun _ h => G.isSymm_of_mem_gammaSet h
  have hdeg : ∀ i : F, 1 ≤ G.outDeg i := fun i => by
    have : Nonempty F := ⟨i⟩
    exact G.one_le_outDeg_of_pos hc hb hd_drift (by omega) i
  have hΓ0 : (0 : Matrix (Fin d) (Fin d) ℝ) ∈ G.gammaSet c := G.zero_mem_gammaSet c hdeg
  have hbU : ∀ᵐ X ∂volume, X ≠ 0 → 0 < U X →
      ∃ S, IsTwiceDifferentiableAt U X S ∧ S ∈ symBoundary (G.gammaSet c) := by
    filter_upwards [hU.ae_exists_isTwiceDifferentiableAt hd] with X ⟨S, hS⟩ hX hpos
    exact ⟨S, hS, IsTwiceDifferentiableAt.mem_symBoundary_of_satisfiesQuadraticTests tU hX hpos hS⟩
  exact hU'.eq_of_ae_mem_symBoundary hd hΓ hΓsymm hΓ0 hU hb' hbU

end RandomSandpile
