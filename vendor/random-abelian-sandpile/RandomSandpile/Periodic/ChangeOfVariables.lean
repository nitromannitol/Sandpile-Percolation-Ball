/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/ChangeOfVariables.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Tests


open SandpileBall

/-!
# Change of variables `X = B^{1/2} Y` for the uniqueness proof

This file implements the change of variables `g̃(Y) = g(B^{1/2} Y)` from Section 7 of the note on
periodic digraphs, where `S = B^{1/2} = ellipticSqrt hB` (`ellipticSqrtEquiv hB`).

## Contents

1. **The quadratic tests under the change of variables**:
   * `quadPolyOn_apply_sqrtEquiv`: `quadPolyOn A v a (S Y) = quadPolyOn (S A S) (S v) a Y`;
   * `conjGammaSet`: the conjugated matrix set `Γ̃ = {S A S : A ∈ Γ}`;
   * `conjGammaSet_downward_closed`: downward closedness of `Γ` passes to `Γ̃`;
   * `image_symInterior_eq_symInterior_conjGammaSet`: `A ↦ S A S` maps `symInterior Γ` onto
     `symInterior Γ̃`;
2. **The transformed potentials and weak equations** (for `(u, f)` with `IsLimitPotential hB K u f`
   and `2 ≤ d`):
   * `IsLimitPotential.comp_sqrtEquiv_eq`: `ũ = (det B)^{-1/2} Φ_I - Ñ` off `0`, where
     `Ñ = newtonPotential d 1 (f ∘ S) = (Φ_B * f) ∘ S`;
   * `IsLimitPotential.contDiff_one_newtonPotential`, `IsLimitPotential.isWeakLaplacianEqOn_newtonPotential`:
     `Ñ` is `C¹` and `Δ Ñ = -f̃` weakly on `univ`;
   * `IsLimitPotential.continuousOn_comp_sqrtEquiv`, `IsLimitPotential.nonneg_comp_sqrtEquiv`,
     `IsLimitPotential.exists_eq_zero_comp_sqrtEquiv`, `IsLimitPotential.isWeakLaplacianEqOn_comp_sqrtEquiv`;
   * for two pairs `(u₁, f₁)` and `(u₂, f₂)`, `F₀ = Ñ₂ - Ñ₁` is `C¹` (hence continuous), vanishes
     outside a bounded set, equals `ũ₁ - ũ₂` off `0`, solves `Δ F₀ = f̃₁ - f̃₂` weakly on `univ`,
     and `F₀ + K / (2 * d) * ‖·‖²` is weakly subharmonic on `univ`
     (`IsLimitPotential.isWeakSubharmonicOn_sub_newtonPotential_add_sq`).
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Set Metric Matrix Laplacian Module
open scoped Matrix

variable {d : ℕ}

/-! ### 1. Quadratic polynomials, matrix sets, and tests under `X = S Y` -/

/-- The conjugated matrix set `Γ̃ = {S A S : A ∈ Γ}` under the change of variables `X = S Y`,
where `S = ellipticSqrt hB`. -/
def conjGammaSet {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (Γ : Set (Matrix (Fin d) (Fin d) ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  (fun A => ellipticSqrt hB * A * ellipticSqrt hB) '' Γ

/-- Conjugation by `S = ellipticSqrt hB` preserves symmetry. -/
theorem isSymm_conj_ellipticSqrt {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    (ellipticSqrt hB * A * ellipticSqrt hB).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (ellipticSqrt_isSymm hB).eq, hA.eq, Matrix.mul_assoc]

/-- Conjugation by `S⁻¹` preserves symmetry. -/
theorem isSymm_conj_ellipticSqrt_inv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ((ellipticSqrt hB)⁻¹ * A * (ellipticSqrt hB)⁻¹).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    (ellipticSqrt_inv_isSymm hB).eq, hA.eq, Matrix.mul_assoc]

/-- Conjugation by `S = ellipticSqrt hB` is injective. -/
theorem conj_ellipticSqrt_injective {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Function.Injective (fun A : Matrix (Fin d) (Fin d) ℝ =>
      ellipticSqrt hB * A * ellipticSqrt hB) := by
  intro A₁ A₂ h
  have h1 := congrArg (fun M => (ellipticSqrt hB)⁻¹ * M * (ellipticSqrt hB)⁻¹) h
  simpa only [Matrix.mul_assoc, ellipticSqrt_mul_inv, Matrix.mul_one,
    ← Matrix.mul_assoc ((ellipticSqrt hB)⁻¹), ellipticSqrt_inv_mul, Matrix.one_mul] using h1

/-- Membership in `conjGammaSet hB Γ`: `S A S ∈ Γ̃ ↔ A ∈ Γ`. -/
theorem conj_mem_conjGammaSet_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} {A : Matrix (Fin d) (Fin d) ℝ} :
    ellipticSqrt hB * A * ellipticSqrt hB ∈ conjGammaSet hB Γ ↔ A ∈ Γ :=
  (conj_ellipticSqrt_injective hB).mem_set_image

/-- Membership in `conjGammaSet hB Γ`: `M ∈ Γ̃ ↔ S⁻¹ M S⁻¹ ∈ Γ`. -/
theorem mem_conjGammaSet_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} {M : Matrix (Fin d) (Fin d) ℝ} :
    M ∈ conjGammaSet hB Γ ↔ (ellipticSqrt hB)⁻¹ * M * (ellipticSqrt hB)⁻¹ ∈ Γ := by
  have hM : ellipticSqrt hB * ((ellipticSqrt hB)⁻¹ * M * (ellipticSqrt hB)⁻¹) *
      ellipticSqrt hB = M := by
    simp only [Matrix.mul_assoc, ellipticSqrt_inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (ellipticSqrt hB), ellipticSqrt_mul_inv, Matrix.one_mul]
  conv_lhs => rw [← hM]
  exact conj_mem_conjGammaSet_iff hB

/-- Under `X = S Y`, `quadPolyOn A v a (S Y) = quadPolyOn (S A S) (S v) a Y`. -/
theorem quadPolyOn_apply_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ) (Y : Space d) :
    quadPolyOn A v a (ellipticSqrtEquiv hB Y) =
      quadPolyOn (ellipticSqrt hB * A * ellipticSqrt hB) (ellipticSqrt hB *ᵥ v) a Y := by
  set S := ellipticSqrt hB
  have hS : Sᵀ = S := (ellipticSqrt_isSymm hB).eq
  have hSY : WithLp.ofLp (ellipticSqrtEquiv hB Y) = S *ᵥ WithLp.ofLp Y := rfl
  simp only [quadPolyOn, PeriodicGraph.quadForm, hSY]
  have hq : (S *ᵥ WithLp.ofLp Y) ⬝ᵥ A *ᵥ (S *ᵥ WithLp.ofLp Y) =
      WithLp.ofLp Y ⬝ᵥ (S * A * S) *ᵥ WithLp.ofLp Y := by
    conv_lhs =>
      arg 1
      rw [← Matrix.vecMul_transpose, hS]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hl : v ⬝ᵥ S *ᵥ WithLp.ofLp Y = (S *ᵥ v) ⬝ᵥ WithLp.ofLp Y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS]
  rw [hq, hl]

/-- Composition form of `quadPolyOn_apply_sqrtEquiv`. -/
theorem quadPolyOn_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (A : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ) :
    quadPolyOn A v a ∘ ellipticSqrtEquiv hB =
      quadPolyOn (ellipticSqrt hB * A * ellipticSqrt hB) (ellipticSqrt hB *ᵥ v) a :=
  funext (quadPolyOn_apply_sqrtEquiv hB A v a)

/-- If `Γ` is downward closed, so is `Γ̃ = conjGammaSet hB Γ`. -/
theorem conjGammaSet_downward_closed {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hΓ : ∀ S₁ S₂, S₂ ∈ Γ → (S₂ - S₁).PosSemidef → S₁ ∈ Γ)
    {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (hS₂ : S₂ ∈ conjGammaSet hB Γ) (hsub : (S₂ - S₁).PosSemidef) :
    S₁ ∈ conjGammaSet hB Γ := by
  rw [mem_conjGammaSet_iff hB] at hS₂ ⊢
  refine hΓ _ _ hS₂ ?_
  have heq : (ellipticSqrt hB)⁻¹ * S₂ * (ellipticSqrt hB)⁻¹ -
        (ellipticSqrt hB)⁻¹ * S₁ * (ellipticSqrt hB)⁻¹ =
      (ellipticSqrt hB)⁻¹ᴴ * (S₂ - S₁) * (ellipticSqrt hB)⁻¹ := by
    have hstar : (ellipticSqrt hB)⁻¹ᴴ = (ellipticSqrt hB)⁻¹ := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (ellipticSqrt_inv_isSymm hB).eq
    rw [hstar, Matrix.mul_sub, Matrix.sub_mul]
  rw [heq]
  exact hsub.conjTranspose_mul_mul_same _

/-- The homeomorphism `A ↦ S A S` on the space of real symmetric `d × d` matrices. -/
noncomputable def symConjHomeomorph {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} ≃ₜ {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} where
  toFun A := ⟨ellipticSqrt hB * A.1 * ellipticSqrt hB, isSymm_conj_ellipticSqrt hB A.2⟩
  invFun M := ⟨(ellipticSqrt hB)⁻¹ * M.1 * (ellipticSqrt hB)⁻¹, isSymm_conj_ellipticSqrt_inv hB M.2⟩
  left_inv A := by
    ext i j
    have : (ellipticSqrt hB)⁻¹ * (ellipticSqrt hB * A.1 * ellipticSqrt hB) *
        (ellipticSqrt hB)⁻¹ = A.1 := by
      simp only [Matrix.mul_assoc, ellipticSqrt_mul_inv, Matrix.mul_one,
        ← Matrix.mul_assoc ((ellipticSqrt hB)⁻¹), ellipticSqrt_inv_mul, Matrix.one_mul]
    exact congrFun (congrFun this i) j
  right_inv M := by
    ext i j
    have : ellipticSqrt hB * ((ellipticSqrt hB)⁻¹ * M.1 * (ellipticSqrt hB)⁻¹) *
        ellipticSqrt hB = M.1 := by
      simp only [Matrix.mul_assoc, ellipticSqrt_inv_mul, Matrix.mul_one,
        ← Matrix.mul_assoc (ellipticSqrt hB), ellipticSqrt_mul_inv, Matrix.one_mul]
    exact congrFun (congrFun this i) j
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- `A ↦ S A S` maps `symInterior Γ` onto `symInterior (conjGammaSet hB Γ)`. -/
theorem image_symInterior_eq_symInterior_conjGammaSet {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (Γ : Set (Matrix (Fin d) (Fin d) ℝ)) :
    (fun A => ellipticSqrt hB * A * ellipticSqrt hB) '' symInterior Γ =
      symInterior (conjGammaSet hB Γ) := by
  let e := symConjHomeomorph hB
  let s : Set {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} := {T | T.1 ∈ Γ}
  have himg : e '' s = {T : {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} |
      T.1 ∈ conjGammaSet hB Γ} := by
    ext T
    constructor
    · rintro ⟨A, hA, rfl⟩
      exact ⟨A.1, hA, rfl⟩
    · rintro ⟨A, hA, hTA⟩
      have hAsymm : A.IsSymm := by
        have hAeq : A = (ellipticSqrt hB)⁻¹ * T.1 * (ellipticSqrt hB)⁻¹ := by
          rw [← hTA]
          simp only [Matrix.mul_assoc, ellipticSqrt_mul_inv, Matrix.mul_one,
            ← Matrix.mul_assoc ((ellipticSqrt hB)⁻¹), ellipticSqrt_inv_mul, Matrix.one_mul]
        rw [hAeq]
        exact isSymm_conj_ellipticSqrt_inv hB T.2
      exact ⟨⟨A, hAsymm⟩, hA, Subtype.ext hTA⟩
  rw [symInterior, symInterior, ← himg, ← e.image_interior s, Set.image_image, Set.image_image]
  rfl

/-- `TouchesBelow` transports through `X = S Y`. -/
theorem touchesBelow_comp_sqrtEquiv_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {P u : Space d → ℝ} {Y : Space d} :
    TouchesBelow (P ∘ ellipticSqrtEquiv hB) (u ∘ ellipticSqrtEquiv hB) Y ↔
      TouchesBelow P u (ellipticSqrtEquiv hB Y) := by
  constructor
  · rintro ⟨heq, hle⟩
    refine ⟨heq, ?_⟩
    have hmap := (ellipticSqrtCLE hB).symm.continuous.continuousAt
      (x := ellipticSqrtEquiv hB Y) |>.tendsto
    have hpt : (ellipticSqrtCLE hB).symm (ellipticSqrtEquiv hB Y) = Y :=
      (ellipticSqrtEquiv hB).symm_apply_apply Y
    rw [hpt] at hmap
    filter_upwards [hmap.eventually hle] with X hX
    simpa only [Function.comp_apply, ellipticSqrtCLE_symm_apply,
      LinearEquiv.apply_symm_apply] using hX
  · rintro ⟨heq, hle⟩
    refine ⟨heq, ?_⟩
    have hmap := ((ellipticSqrtCLE hB).continuous.continuousAt (x := Y)).tendsto
    filter_upwards [hmap.eventually hle] with Z hZ
    exact hZ

/-- `TouchesAbove` transports through `X = S Y`. -/
theorem touchesAbove_comp_sqrtEquiv_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {P u : Space d → ℝ} {Y : Space d} :
    TouchesAbove (P ∘ ellipticSqrtEquiv hB) (u ∘ ellipticSqrtEquiv hB) Y ↔
      TouchesAbove P u (ellipticSqrtEquiv hB Y) := by
  constructor
  · rintro ⟨heq, hle⟩
    refine ⟨heq, ?_⟩
    have hmap := (ellipticSqrtCLE hB).symm.continuous.continuousAt
      (x := ellipticSqrtEquiv hB Y) |>.tendsto
    have hpt : (ellipticSqrtCLE hB).symm (ellipticSqrtEquiv hB Y) = Y :=
      (ellipticSqrtEquiv hB).symm_apply_apply Y
    rw [hpt] at hmap
    filter_upwards [hmap.eventually hle] with X hX
    simpa only [Function.comp_apply, ellipticSqrtCLE_symm_apply,
      LinearEquiv.apply_symm_apply] using hX
  · rintro ⟨heq, hle⟩
    refine ⟨heq, ?_⟩
    have hmap := ((ellipticSqrtCLE hB).continuous.continuousAt (x := Y)).tendsto
    filter_upwards [hmap.eventually hle] with Z hZ
    exact hZ

/-- If `u` satisfies `SatisfiesQuadraticTests Γ u`, then `ũ = u ∘ S` satisfies
`SatisfiesQuadraticTests (conjGammaSet hB Γ) ũ` (Section 7 of the note on periodic digraphs). -/
theorem SatisfiesQuadraticTests.comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {Γ : Set (Matrix (Fin d) (Fin d) ℝ)} {u : Space d → ℝ}
    (hu : SatisfiesQuadraticTests Γ u) :
    SatisfiesQuadraticTests (conjGammaSet hB Γ) (u ∘ ellipticSqrtEquiv hB) := by
  intro Y hY M w a hM
  set S := ellipticSqrt hB
  set A := S⁻¹ * M * S⁻¹
  set v := S⁻¹ *ᵥ w
  have hA : A.IsSymm := isSymm_conj_ellipticSqrt_inv hB hM
  have hSAS : S * A * S = M := by
    simp only [A, S, Matrix.mul_assoc, ellipticSqrt_inv_mul, Matrix.mul_one,
      ← Matrix.mul_assoc (ellipticSqrt hB), ellipticSqrt_mul_inv, Matrix.one_mul]
  have hSv : S *ᵥ v = w := by
    simp only [v, S, Matrix.mulVec_mulVec, ellipticSqrt_mul_inv, Matrix.one_mulVec]
  have hpoly : quadPolyOn A v a ∘ ellipticSqrtEquiv hB = quadPolyOn M w a := by
    rw [quadPolyOn_comp_sqrtEquiv hB, hSAS, hSv]
  have hX : ellipticSqrtEquiv hB Y ≠ 0 := by
    intro h0
    exact hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  have htests := hu (ellipticSqrtEquiv hB Y) hX A v a hA
  constructor
  · intro hbelow
    rw [← hpoly, touchesBelow_comp_sqrtEquiv_iff hB] at hbelow
    have hAΓ : A ∈ Γ := htests.1 hbelow
    rw [← hSAS]
    exact ⟨A, hAΓ, rfl⟩
  · intro hpos habove
    rw [← hpoly, touchesAbove_comp_sqrtEquiv_iff hB] at habove
    have hAnot : A ∉ symInterior Γ := htests.2 hpos habove
    intro hMin
    rw [← image_symInterior_eq_symInterior_conjGammaSet hB] at hMin
    rcases hMin with ⟨A', hA'in, hA'eq⟩
    have hEq : A' = A := conj_ellipticSqrt_injective hB (hA'eq.trans hSAS.symm)
    exact hAnot (hEq ▸ hA'in)

/-! ### 2. The transformed potentials and weak subharmonicity -/

namespace IsLimitPotential

theorem nonneg_bound {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) : 0 ≤ K :=
  (h.2.1 0).1.trans (h.2.1 0).2

theorem abs_density_le {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) (X : Space d) : |f X| ≤ K := by
  rw [abs_of_nonneg (h.2.1 X).1]
  exact (h.2.1 X).2

theorem hasCompactSupport_density {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) : HasCompactSupport f := by
  obtain ⟨ρ, hρ⟩ := h.2.2.2.1
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) ρ) fun X hX => hρ X ?_
  rw [mem_closedBall_zero_iff, not_le] at hX
  exact hX

theorem measurable_density_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) :
    Measurable (f ∘ ellipticSqrtEquiv hB) :=
  h.1.comp (ellipticSqrtCLE hB).continuous.measurable

theorem abs_density_comp_sqrtEquiv_le {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) (Y : Space d) :
    |(f ∘ ellipticSqrtEquiv hB) Y| ≤ K :=
  h.abs_density_le _

theorem hasCompactSupport_density_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {K : ℝ} {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) :
    HasCompactSupport (f ∘ ellipticSqrtEquiv hB) :=
  h.hasCompactSupport_density.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph

/-- Off the origin, `ũ(Y) = (det B)^{-1/2} Φ_I(Y) - Ñ(Y)`, where `Ñ` is the Laplacian Newtonian
potential of `f̃ = f ∘ S` (Section 7 of the note on periodic digraphs). -/
theorem comp_sqrtEquiv_eq {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) {Y : Space d} (hY : Y ≠ 0) :
    (u ∘ ellipticSqrtEquiv hB) Y =
      (√(B.det))⁻¹ * fundamentalSolution d 1 ‖Y‖ -
        newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) Y := by
  have hSY : ellipticSqrtEquiv hB Y ≠ 0 := fun h0 =>
    hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  simp only [Function.comp_apply]
  rw [h.2.2.2.2.1 _ hSY, ellipticFundamentalSolution_apply_sqrtEquiv,
    ellipticNewtonPotential_apply_sqrtEquiv]

/-- The transformed Newtonian potential `Ñ = (Φ_B * f) ∘ S` is `C¹` on `ℝ^d`. -/
theorem contDiff_one_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    ContDiff ℝ 1 (newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB)) :=
  SandpileBall.contDiff_one_newtonPotential hd one_pos h.measurable_density_comp_sqrtEquiv
    ⟨K, h.abs_density_comp_sqrtEquiv_le⟩ h.hasCompactSupport_density_comp_sqrtEquiv

/-- The transformed Newtonian potential `Ñ = (Φ_B * f) ∘ S` is continuous on `ℝ^d`. -/
theorem continuous_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    Continuous (newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB)) :=
  (h.contDiff_one_newtonPotential hd).continuous

/-- `Δ Ñ = -f̃` weakly on `ℝ^d` (Section 7 of the note on periodic digraphs). -/
theorem isWeakLaplacianEqOn_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    IsWeakLaplacianEqOn 1 (newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB))
      (fun Y => -(f ∘ ellipticSqrtEquiv hB) Y) Set.univ := by
  have hw := isWeakEllipticEqOn_ellipticNewtonPotential hd hB h.1 ⟨K, h.abs_density_le⟩
    h.hasCompactSupport_density
  rw [isWeakEllipticEqOn_iff hB, ellipticNewtonPotential_comp_sqrtEquiv,
    Set.image_univ_of_surjective (ellipticSqrtEquiv hB).symm.surjective] at hw
  exact hw

/-- `ũ` is continuous away from the origin. -/
theorem continuousOn_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    ContinuousOn (u ∘ ellipticSqrtEquiv hB) {0}ᶜ := by
  have hΦ : ContinuousOn (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB) {0}ᶜ := by
    refine (continuousOn_ellipticFundamentalSolution hB).comp
      (ellipticSqrtCLE hB).continuous.continuousOn fun Y hY => ?_
    intro h0
    exact hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  have hdiff : ContinuousOn (fun Y => ellipticFundamentalSolution hB (ellipticSqrtEquiv hB Y) -
      newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) Y) {0}ᶜ :=
    hΦ.sub (h.continuous_newtonPotential hd).continuousOn
  refine hdiff.congr fun Y hY => ?_
  dsimp only
  rw [h.comp_sqrtEquiv_eq hY, ellipticFundamentalSolution_apply_sqrtEquiv]

/-- `ũ ≥ 0` away from the origin. -/
theorem nonneg_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) {Y : Space d} (hY : Y ≠ 0) :
    0 ≤ (u ∘ ellipticSqrtEquiv hB) Y := by
  have hSY : ellipticSqrtEquiv hB Y ≠ 0 := fun h0 =>
    hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  exact h.2.2.2.2.2.1 _ hSY

/-- `ũ` vanishes outside a bounded set. -/
theorem exists_eq_zero_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (h : IsLimitPotential hB K u f) :
    ∃ ρ, ∀ Y : Space d, ρ < ‖Y‖ → (u ∘ ellipticSqrtEquiv hB) Y = 0 := by
  obtain ⟨ρ, hρ⟩ := h.2.2.2.2.2.2
  refine ⟨‖(ellipticSqrtCLE hB).symm.toContinuousLinearMap‖ * max ρ 0, fun Y hY => ?_⟩
  apply hρ
  have hle : ‖Y‖ ≤ ‖(ellipticSqrtCLE hB).symm.toContinuousLinearMap‖ * ‖ellipticSqrtEquiv hB Y‖ := by
    have h1 := (ellipticSqrtCLE hB).symm.toContinuousLinearMap.le_opNorm (ellipticSqrtEquiv hB Y)
    simpa only [ContinuousLinearEquiv.coe_coe, ellipticSqrtCLE_symm_apply,
      LinearEquiv.symm_apply_apply] using h1
  have hgt : max ρ 0 < ‖ellipticSqrtEquiv hB Y‖ := by
    by_contra hle'
    have hmul := mul_le_mul_of_nonneg_left (not_lt.1 hle')
      (norm_nonneg (ellipticSqrtCLE hB).symm.toContinuousLinearMap)
    linarith
  exact lt_of_le_of_lt (le_max_left ρ 0) hgt

/-- `Δ ũ = f̃` weakly away from the origin. -/
theorem isWeakLaplacianEqOn_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u f : Space d → ℝ} (hd : 2 ≤ d) (h : IsLimitPotential hB K u f) :
    IsWeakLaplacianEqOn 1 (u ∘ ellipticSqrtEquiv hB) (f ∘ ellipticSqrtEquiv hB) {0}ᶜ := by
  have hΦ_weak : IsWeakLaplacianEqOn 1 (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB)
      0 {0}ᶜ := by
    have hw := (isWeakEllipticEqOn_iff hB).1
      (isWeakEllipticEqOn_ellipticFundamentalSolution_compl_zero hd hB)
    have himg : (ellipticSqrtEquiv hB).symm '' ({0}ᶜ : Set (Space d)) = {0}ᶜ := by
      ext Y
      constructor
      · rintro ⟨X, hX, rfl⟩ h0
        exact hX ((ellipticSqrtEquiv hB).symm.injective (h0.trans (map_zero _).symm))
      · intro hY
        refine ⟨ellipticSqrtEquiv hB Y, ?_, (ellipticSqrtEquiv hB).symm_apply_apply Y⟩
        intro h0
        exact hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
    rw [himg] at hw
    exact hw
  have hΦ_cont : ContinuousOn (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB) {0}ᶜ := by
    refine (continuousOn_ellipticFundamentalSolution hB).comp
      (ellipticSqrtCLE hB).continuous.continuousOn fun Y hY h0 =>
        hY ((ellipticSqrtEquiv hB).injective (h0.trans (map_zero _).symm))
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔO : tsupport (Δ φ) ⊆ {0}ᶜ := (tsupport_laplacian_subset φ).trans hφO
  have hintΦ : Integrable (fun Y =>
      (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y)) := by
    simpa only [one_mul] using integrable_mul_of_continuousOn hΦ_cont hΔc hΔcs hΔO
  have hintN : Integrable (fun Y =>
      newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y)) := by
    simpa only [one_mul] using
      integrable_mul_of_continuousOn (h.continuous_newtonPotential hd).continuousOn hΔc hΔcs
        (subset_univ _)
  have hcongr : ∀ Y, (u ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y) =
      (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y) -
        newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y) := by
    intro Y
    by_cases hY : Y = 0
    · have h0 : Y ∉ tsupport φ := fun hmem => hφO hmem hY
      simp [laplacian_eq_zero_of_notMem_tsupport h0]
    · rw [h.comp_sqrtEquiv_eq hY, Function.comp_apply, ellipticFundamentalSolution_apply_sqrtEquiv,
        sub_mul]
  rw [integral_congr_ae (Eventually.of_forall hcongr), integral_sub hintΦ hintN,
    hΦ_weak φ hφ hφc hφO, h.isWeakLaplacianEqOn_newtonPotential hd φ hφ hφc (subset_univ _)]
  simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, neg_mul, integral_neg, neg_neg]

/-- For two pairs `(u₁, f₁)` and `(u₂, f₂)`, `F₀ = Ñ₂ - Ñ₁` is `C¹` on `ℝ^d`. -/
theorem contDiff_one_sub_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u₁ f₁ u₂ f₂ : Space d → ℝ} (hd : 2 ≤ d)
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂) :
    ContDiff ℝ 1 (fun Y => newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
      newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y) :=
  (h₂.contDiff_one_newtonPotential hd).sub (h₁.contDiff_one_newtonPotential hd)

/-- For two pairs `(u₁, f₁)` and `(u₂, f₂)`, `F₀ = Ñ₂ - Ñ₁` is continuous on `ℝ^d`. -/
theorem continuous_sub_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u₁ f₁ u₂ f₂ : Space d → ℝ} (hd : 2 ≤ d)
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂) :
    Continuous (fun Y => newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
      newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y) :=
  (h₁.contDiff_one_sub_newtonPotential hd h₂).continuous

/-- Off the origin, `F₀ = Ñ₂ - Ñ₁` equals `ũ₁ - ũ₂` (the singularities at zero cancel). -/
theorem sub_newtonPotential_eq_sub_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ}
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂)
    {Y : Space d} (hY : Y ≠ 0) :
    newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
        newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y =
      (u₁ ∘ ellipticSqrtEquiv hB) Y - (u₂ ∘ ellipticSqrtEquiv hB) Y := by
  rw [h₁.comp_sqrtEquiv_eq hY, h₂.comp_sqrtEquiv_eq hY]
  ring

/-- `F₀ = Ñ₂ - Ñ₁` vanishes outside a bounded set. -/
theorem exists_eq_zero_sub_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef} {K : ℝ}
    {u₁ f₁ u₂ f₂ : Space d → ℝ}
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂) :
    ∃ ρ, ∀ Y : Space d, ρ < ‖Y‖ →
      newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
        newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y = 0 := by
  obtain ⟨ρ₁, hρ₁⟩ := h₁.exists_eq_zero_comp_sqrtEquiv
  obtain ⟨ρ₂, hρ₂⟩ := h₂.exists_eq_zero_comp_sqrtEquiv
  refine ⟨max (max ρ₁ ρ₂) 0, fun Y hY => ?_⟩
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hY
    exact not_lt_of_ge (le_max_right _ _) hY
  rw [h₁.sub_newtonPotential_eq_sub_comp_sqrtEquiv h₂ hY0,
    hρ₁ Y (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hY),
    hρ₂ Y (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hY), sub_self]

/-- `Δ F₀ = f̃₁ - f̃₂` weakly on `ℝ^d` (Section 7 of the note on periodic digraphs). -/
theorem isWeakLaplacianEqOn_sub_newtonPotential {B : Matrix (Fin d) (Fin d) ℝ} {hB : B.PosDef}
    {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ} (hd : 2 ≤ d)
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂) :
    IsWeakLaplacianEqOn 1
      (fun Y => newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
        newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y)
      (fun Y => (f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y)
      Set.univ := by
  intro φ hφ hφc _
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hintN₁ : Integrable (fun Y =>
      newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y)) := by
    simpa only [one_mul] using
      integrable_mul_of_continuousOn (h₁.continuous_newtonPotential hd).continuousOn hΔc hΔcs
        (subset_univ _)
  have hintN₂ : Integrable (fun Y =>
      newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y)) := by
    simpa only [one_mul] using
      integrable_mul_of_continuousOn (h₂.continuous_newtonPotential hd).continuousOn hΔc hΔcs
        (subset_univ _)
  have hφi : Integrable (fun Y => K * |φ Y|) :=
    (continuous_const.mul (continuous_abs.comp hφ.continuous)).integrable_of_hasCompactSupport
      (hφc.comp_left abs_zero).mul_left
  have hintf₁ : Integrable (fun Y => -(f₁ ∘ ellipticSqrtEquiv hB) Y * φ Y) := by
    refine Integrable.mono' hφi
      (h₁.measurable_density_comp_sqrtEquiv.neg.mul hφ.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (h₁.abs_density_comp_sqrtEquiv_le Y) (abs_nonneg _)
  have hintf₂ : Integrable (fun Y => -(f₂ ∘ ellipticSqrtEquiv hB) Y * φ Y) := by
    refine Integrable.mono' hφi
      (h₂.measurable_density_comp_sqrtEquiv.neg.mul hφ.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_right (h₂.abs_density_comp_sqrtEquiv_le Y) (abs_nonneg _)
  have hsub1 : (fun Y => (newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
        newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y) * (1 * Δ φ Y)) =
      fun Y => newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y) -
        newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y * (1 * Δ φ Y) :=
    funext fun Y => sub_mul _ _ _
  have hsub2 : (fun Y => ((f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y) * φ Y) =
      fun Y => -(f₂ ∘ ellipticSqrtEquiv hB) Y * φ Y - -(f₁ ∘ ellipticSqrtEquiv hB) Y * φ Y :=
    funext fun Y => by ring
  rw [hsub1, integral_sub hintN₂ hintN₁,
    h₂.isWeakLaplacianEqOn_newtonPotential hd φ hφ hφc (subset_univ _),
    h₁.isWeakLaplacianEqOn_newtonPotential hd φ hφ hφc (subset_univ _),
    hsub2, integral_sub hintf₂ hintf₁]

/-- `F₀ + K / (2 d) ‖·‖²` is weakly subharmonic on `ℝ^d` (Section 7 of the note on periodic
digraphs). -/
theorem isWeakSubharmonicOn_sub_newtonPotential_add_sq {B : Matrix (Fin d) (Fin d) ℝ}
    {hB : B.PosDef} {K : ℝ} {u₁ f₁ u₂ f₂ : Space d → ℝ} (hd : 2 ≤ d)
    (h₁ : IsLimitPotential hB K u₁ f₁) (h₂ : IsLimitPotential hB K u₂ f₂) :
    IsWeakSubharmonicOn
      (fun Y => (newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
          newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y) +
        K / (2 * (d : ℝ)) * ‖Y‖ ^ 2)
      Set.univ := by
  intro φ hφ hφc _ hφ0
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    exact this.ne'
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  set F₀ : Space d → ℝ := fun Y =>
    newtonPotential d 1 (f₂ ∘ ellipticSqrtEquiv hB) Y -
      newtonPotential d 1 (f₁ ∘ ellipticSqrtEquiv hB) Y
  have hintF : Integrable (fun Y => F₀ Y * Δ φ Y) :=
    ((h₁.continuous_sub_newtonPotential hd h₂).mul hΔc).integrable_of_hasCompactSupport
      hΔcs.mul_left
  have hintQ : Integrable (fun Y => (K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) * Δ φ Y) :=
    ((continuous_const.mul (continuous_norm.pow 2)).mul hΔc).integrable_of_hasCompactSupport
      hΔcs.mul_left
  have hFweak : ∫ Y, F₀ Y * Δ φ Y =
      ∫ Y, ((f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y) * φ Y := by
    simpa only [one_mul] using
      h₁.isWeakLaplacianEqOn_sub_newtonPotential hd h₂ φ hφ hφc (subset_univ _)
  have hQweak : ∫ Y, (K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) * Δ φ Y = ∫ Y, K * φ Y := by
    have hnorm : (fun Y : Space d => (K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) * Δ φ Y) =
        fun Y => (K / (2 * (d : ℝ))) * (‖(0 : Space d) - Y‖ ^ 2 * Δ φ Y) := by
      funext Y
      simp [mul_assoc]
    rw [hnorm, integral_const_mul, integral_norm_sub_sq_mul_laplacian (0 : Space d) hφ2 hφc,
      finrank_euclideanSpace_fin, ← mul_assoc, integral_const_mul]
    congr 1
    field_simp
  have hφi : Integrable (fun Y => K * φ Y) :=
    (continuous_const.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hintdiff : Integrable (fun Y =>
      ((f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y) * φ Y) := by
    have hbound : Integrable (fun Y => (2 * K) * |φ Y|) :=
      (continuous_const.mul (continuous_abs.comp hφ.continuous)).integrable_of_hasCompactSupport
        (hφc.comp_left abs_zero).mul_left
    refine Integrable.mono' hbound
      ((h₁.measurable_density_comp_sqrtEquiv.sub h₂.measurable_density_comp_sqrtEquiv).mul
        hφ.continuous.measurable).aestronglyMeasurable
      (Eventually.of_forall fun Y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |(f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y|
        ≤ |(f₁ ∘ ellipticSqrtEquiv hB) Y| + |(f₂ ∘ ellipticSqrtEquiv hB) Y| := abs_sub _ _
      _ ≤ K + K := add_le_add (h₁.abs_density_comp_sqrtEquiv_le Y)
          (h₂.abs_density_comp_sqrtEquiv_le Y)
      _ = 2 * K := by ring
  have hadd : (fun Y => (F₀ Y + K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) * Δ φ Y) =
      fun Y => F₀ Y * Δ φ Y + (K / (2 * (d : ℝ)) * ‖Y‖ ^ 2) * Δ φ Y :=
    funext fun Y => add_mul _ _ _
  rw [hadd, integral_add hintF hintQ, hFweak, hQweak, ← integral_add hintdiff hφi]
  refine integral_nonneg fun Y => ?_
  change 0 ≤ ((f₁ ∘ ellipticSqrtEquiv hB) Y - (f₂ ∘ ellipticSqrtEquiv hB) Y) * φ Y + K * φ Y
  have h1 : 0 ≤ (f₁ ∘ ellipticSqrtEquiv hB) Y := (h₁.2.1 _).1
  have h2 : (f₂ ∘ ellipticSqrtEquiv hB) Y ≤ K := (h₂.2.1 _).2
  have h3 : 0 ≤ φ Y := hφ0 Y
  nlinarith

end IsLimitPotential

end RandomSandpile
