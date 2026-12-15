/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Transport.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import SandpilePercolationBall.Continuum.Profile
import SandpilePercolationBall.Continuum.IdentificationGrowth
import SandpilePercolationBall.Continuum.WeakHarmonic
import SandpilePercolationBall.Continuum.Weyl
import SandpilePercolationBall.Continuum.NewtonPotential
import SandpilePercolationBall.Continuum.NewtonC1Weak
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace


open SandpileBall

/-!
# Transport of the Laplacian to `B : D²`

Let `d ≥ 2` and `B : Matrix (Fin d) (Fin d) ℝ` be positive definite, with positive definite square
root `S = B^{1/2}` (`ellipticSqrt hB`). Under the linear change of variables `X = S Y`
(`ellipticSqrtEquiv hB`), the elliptic operator `𝓛 W = B : D² W = ∑ i j, B i j ∂ᵢ∂ⱼ W`
(`ellipticOp B W`) transports to the standard Laplacian `Δ`:

* `det_ellipticSqrt`: `det S = √(det B)` and `0 < det S`;
* `ellipticOp_apply_sqrtEquiv`: `𝓛 W (S Y) = Δ (W ∘ S) Y` for `C²` functions;
* `isWeakEllipticEqOn_iff`: `IsWeakEllipticEqOn B W f O` is equivalent to
  `IsWeakLaplacianEqOn 1 (W ∘ S) (f ∘ S) (S⁻¹ '' O)`;
* `IsWeakEllipticEqOn.contDiffOn_of_eq_zero`: Weyl's lemma for `𝓛`;
* `ellipticFundamentalSolution`: `Φ_B X = (det B)^{-1/2} Γ(|S⁻¹ X|)` (equation (4) of the
  periodic scaling-limit write-up), with `𝓛 Φ_B = 0` off the origin and `∫ Φ_B 𝓛φ = -φ 0`;
* `ellipticNewtonPotential`: `N_B f = Φ_B * f` for bounded measurable `f` with compact support,
  solving `-𝓛 N_B f = f` weakly, of class `C¹`, and differing from any continuous weak solution of
  `-𝓛 W = f` on an open set by a smooth `𝓛`-harmonic function. -/

open MeasureTheory Real Set Filter Topology Metric Module Laplacian InnerProductSpace Matrix

namespace RandomSandpile

variable {d : ℕ}

/-! ### 1. The positive definite square root `S` and the operator `B : D²` -/

/-- The elliptic differential operator `𝓛 W (X) = B : D² W (X) = ∑ i j, B i j ∂ᵢ∂ⱼ W (X)`. -/
noncomputable def ellipticOp (B : Matrix (Fin d) (Fin d) ℝ) (W : Space d → ℝ) (X : Space d) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    B i j * fderiv ℝ (fderiv ℝ W) X
      (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j)

/-- The positive definite square root `S = B^{1/2}` of a positive definite real matrix `B`,
constructed spectrally as `U diag(√μ) Uᵀ`. -/
noncomputable def ellipticSqrt {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Matrix (Fin d) (Fin d) ℝ :=
  (hB.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
    diagonal (fun i => √(hB.isHermitian.eigenvalues i)) *
    star (hB.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)

theorem ellipticSqrt_posDef {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB).PosDef := by
  set U : Matrix (Fin d) (Fin d) ℝ := hB.isHermitian.eigenvectorUnitary.1
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem hB.isHermitian.eigenvectorUnitary.2
  have hU' : U * star U = 1 := Unitary.mul_star_self_of_mem hB.isHermitian.eigenvectorUnitary.2
  exact (Matrix.IsUnit.posDef_star_right_conjugate_iff ⟨⟨U, star U, hU', hU⟩, rfl⟩).2
    (PosDef.diagonal fun i => Real.sqrt_pos.2 (hB.eigenvalues_pos i))

theorem ellipticSqrt_isHermitian {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB).IsHermitian :=
  (ellipticSqrt_posDef hB).isHermitian

theorem ellipticSqrt_isSymm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB).IsSymm :=
  (ellipticSqrt_isHermitian hB).isSymm

theorem ellipticSqrt_mul_self {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ellipticSqrt hB * ellipticSqrt hB = B := by
  set H := hB.isHermitian
  set U : Matrix (Fin d) (Fin d) ℝ := H.eigenvectorUnitary.1
  have hU : star U * U = 1 := Unitary.star_mul_self_of_mem H.eigenvectorUnitary.2
  have hBU : B = U * diagonal H.eigenvalues * star U := by
    conv_lhs => rw [H.spectral_theorem]
    simp [U, RCLike.ofReal_real_eq_id]
  have hdiag : diagonal (fun i => √(H.eigenvalues i)) * diagonal (fun i => √(H.eigenvalues i)) =
      diagonal H.eigenvalues := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hB.eigenvalues_pos i).le
  calc ellipticSqrt hB * ellipticSqrt hB
      = U * diagonal (fun i => √(H.eigenvalues i)) * (star U * U) *
          diagonal (fun i => √(H.eigenvalues i)) * star U := by
        simp only [ellipticSqrt, U, Matrix.mul_assoc]
    _ = U * (diagonal (fun i => √(H.eigenvalues i)) * diagonal (fun i => √(H.eigenvalues i))) *
          star U := by
        rw [hU, Matrix.mul_one, Matrix.mul_assoc U]
    _ = B := by
        rw [hdiag, ← hBU]

theorem det_ellipticSqrt_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    0 < (ellipticSqrt hB).det :=
  (ellipticSqrt_posDef hB).det_pos

/-- The Jacobian identity `det S = √(det B)`. -/
theorem det_ellipticSqrt {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB).det = √(B.det) := by
  have hpos : 0 ≤ (ellipticSqrt hB).det := (det_ellipticSqrt_pos hB).le
  have hsq : (ellipticSqrt hB).det ^ 2 = B.det := by
    rw [sq, ← Matrix.det_mul, ellipticSqrt_mul_self]
  rw [← hsq, Real.sqrt_sq hpos]

/-- `(ellipticSqrt hB)⁻¹` is symmetric. -/
theorem ellipticSqrt_inv_isSymm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (ellipticSqrt_isSymm hB).eq]

/-- `S * S⁻¹ = 1` for `S = ellipticSqrt hB`. -/
theorem ellipticSqrt_mul_inv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ellipticSqrt hB * (ellipticSqrt hB)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (det_ellipticSqrt_pos hB).ne'.isUnit

/-- `S⁻¹ * S = 1` for `S = ellipticSqrt hB`. -/
theorem ellipticSqrt_inv_mul {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    (ellipticSqrt hB)⁻¹ * ellipticSqrt hB = 1 :=
  Matrix.nonsing_inv_mul _ (det_ellipticSqrt_pos hB).ne'.isUnit

/-- The linear equivalence `Y ↦ S Y` of `Space d`. -/
noncomputable def ellipticSqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Space d ≃ₗ[ℝ] Space d :=
  LinearEquiv.ofLinearMap
    (ellipticSqrt hB).toEuclideanLin
    (ellipticSqrt hB)⁻¹.toEuclideanLin
    (by
      ext x i
      have hu : IsUnit (ellipticSqrt hB).det := (det_ellipticSqrt_pos hB).ne'.isUnit
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu])
    (by
      ext x i
      have hu : IsUnit (ellipticSqrt hB).det := (det_ellipticSqrt_pos hB).ne'.isUnit
      simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu])

/-- The continuous linear equivalence `Y ↦ S Y` of `Space d`. -/
noncomputable def ellipticSqrtCLE {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Space d ≃L[ℝ] Space d :=
  (ellipticSqrtEquiv hB).toContinuousLinearEquiv

theorem ellipticSqrtEquiv_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (Y : Space d) :
    ellipticSqrtEquiv hB Y = (ellipticSqrt hB).toEuclideanLin Y := rfl

@[simp]
theorem ellipticSqrtCLE_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (Y : Space d) :
    ellipticSqrtCLE hB Y = ellipticSqrtEquiv hB Y := rfl

@[simp]
theorem ellipticSqrtCLE_symm_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (X : Space d) :
    (ellipticSqrtCLE hB).symm X = (ellipticSqrtEquiv hB).symm X := rfl

/-- The determinant of `Y ↦ S Y` on `Space d` is `det S = √(det B)`. -/
theorem det_ellipticSqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    LinearMap.det (ellipticSqrtEquiv hB).toLinearMap = √(B.det) := by
  have h1 : LinearMap.det (ellipticSqrt hB).toEuclideanLin = (ellipticSqrt hB).det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.toLpLin_apply]
  rw [show (ellipticSqrtEquiv hB).toLinearMap = (ellipticSqrt hB).toEuclideanLin from rfl, h1,
    det_ellipticSqrt hB]

/-- Pushforward of Lebesgue measure under `Y ↦ S Y`:
`map S volume = (√(det B))⁻¹ • volume`. -/
theorem map_ellipticSqrtEquiv_volume {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    Measure.map (ellipticSqrtEquiv hB) (volume : Measure (Space d)) =
      ENNReal.ofReal (√(B.det))⁻¹ • (volume : Measure (Space d)) := by
  have hpos : 0 < √(B.det) := Real.sqrt_pos.2 hB.det_pos
  have hdet : LinearMap.det (ellipticSqrtEquiv hB).toLinearMap ≠ 0 := by
    rw [det_ellipticSqrtEquiv]
    exact hpos.ne'
  have hm : Measurable (ellipticSqrtEquiv hB) := (ellipticSqrtCLE hB).continuous.measurable
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hm hs, Measure.smul_apply, smul_eq_mul]
  change volume ((ellipticSqrtEquiv hB).toLinearMap ⁻¹' s) = _
  rw [Measure.addHaar_preimage_linearMap volume hdet s, det_ellipticSqrtEquiv,
    abs_of_pos (inv_pos.2 hpos)]

/-- Change of variables for integrals along `X = S Y`: `∫ X, g X = √(det B) * ∫ Y, g (S Y)`. -/
theorem integral_eq_sqrt_det_mul_integral_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (g : Space d → ℝ) :
    ∫ X, g X = √(B.det) * ∫ Y, g (ellipticSqrtEquiv hB Y) := by
  have hpos : 0 < √(B.det) := Real.sqrt_pos.2 hB.det_pos
  have hme : MeasurableEmbedding (ellipticSqrtEquiv hB) :=
    (ellipticSqrtCLE hB).toHomeomorph.measurableEmbedding
  have hmap : ∫ Y, g (ellipticSqrtEquiv hB Y) =
      ∫ X, g X ∂(Measure.map (ellipticSqrtEquiv hB) (volume : Measure (Space d))) :=
    (hme.integral_map g).symm
  rw [hmap, map_ellipticSqrtEquiv_volume hB, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.2 hpos.le), smul_eq_mul]
  field_simp

/-- Transport of the elliptic operator `B : D²` to the Laplacian under `X = S Y` at a point where
`W` is `C²`. -/
theorem ellipticOp_apply_sqrtEquiv_of_contDiffAt {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {W : Space d → ℝ} {Y : Space d} (hW : ContDiffAt ℝ 2 W (ellipticSqrtEquiv hB Y)) :
    ellipticOp B W (ellipticSqrtEquiv hB Y) = Δ (W ∘ ellipticSqrtEquiv hB) Y := by
  set T : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).toContinuousLinearMap
  set S : Matrix (Fin d) (Fin d) ℝ := ellipticSqrt hB
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hcomp : (W ∘ ellipticSqrtEquiv hB) = W ∘ T := rfl
  have h1 : ∀ᶠ y in 𝓝 Y, fderiv ℝ (W ∘ T) y = (fderiv ℝ W (T y)).comp T := by
    have hdiff : ∀ᶠ x in 𝓝 (T Y), DifferentiableAt ℝ W x :=
      (hW.eventually (by simp : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun x hx =>
        hx.differentiableAt (by norm_num)
    filter_upwards [T.continuous.continuousAt.eventually hdiff] with y hy
    exact (hy.hasFDerivAt.comp y T.hasFDerivAt).fderiv
  have hW1 : DifferentiableAt ℝ (fderiv ℝ W) (T Y) :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let hL : (Space d →L[ℝ] ℝ) →L[ℝ] (Space d →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (Space d) (Space d) ℝ).flip T
  have h2 : fderiv ℝ (fderiv ℝ (W ∘ T)) Y =
      hL.comp ((fderiv ℝ (fderiv ℝ W) (T Y)).comp T) := by
    rw [Filter.EventuallyEq.fderiv_eq h1]
    have hA : HasFDerivAt (fun y => fderiv ℝ W (T y)) ((fderiv ℝ (fderiv ℝ W) (T Y)).comp T) Y :=
      hW1.hasFDerivAt.comp Y T.hasFDerivAt
    exact (hL.hasFDerivAt.comp Y hA).fderiv
  have h2_apply : ∀ u v : Space d,
      fderiv ℝ (fderiv ℝ (W ∘ T)) Y u v = fderiv ℝ (fderiv ℝ W) (T Y) (T u) (T v) := by
    intro u v
    rw [h2]
    rfl
  have hTe : ∀ k : Fin d, T (e k) = ∑ i : Fin d, S i k • e i := by
    intro k
    ext i
    simp [T, S, e, ellipticSqrtEquiv_apply, Matrix.toLpLin_apply, Pi.single_apply]
  rw [hcomp, laplacian_eq_sum_fderiv_fderiv e]
  simp_rw [h2_apply, hTe, map_sum, _root_.sum_apply, map_smul, _root_.smul_apply, smul_eq_mul]
  symm
  calc ∑ k : Fin d, ∑ j : Fin d, ∑ i : Fin d,
          S j k * (S i k * fderiv ℝ (fderiv ℝ W) (T Y) (e i) (e j))
      = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d,
          (S i k * S j k) * fderiv ℝ (fderiv ℝ W) (T Y) (e i) (e j) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
          (S i k * S j k) * fderiv ℝ (fderiv ℝ W) (T Y) (e i) (e j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : Fin d, ∑ j : Fin d,
          B i j * fderiv ℝ (fderiv ℝ W) (T Y) (e i) (e j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul]
        congr 1
        have hsymm : ∀ k, S j k = S k j := fun k => (ellipticSqrt_isSymm hB).apply k j
        simp_rw [hsymm]
        change (S * S) i j = B i j
        rw [ellipticSqrt_mul_self]
    _ = ellipticOp B W (ellipticSqrtEquiv hB Y) := rfl

/-- Transport of the elliptic operator `B : D²` to the Laplacian under `X = S Y` for `C²`
functions. -/
theorem ellipticOp_apply_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {W : Space d → ℝ} (hW : ContDiff ℝ 2 W) (Y : Space d) :
    ellipticOp B W (ellipticSqrtEquiv hB Y) = Δ (W ∘ ellipticSqrtEquiv hB) Y :=
  ellipticOp_apply_sqrtEquiv_of_contDiffAt hB hW.contDiffAt

/-! ### 2. Weak elliptic equations and Weyl's lemma -/

/-- `B : D² W = f` in the sense of distributions on `O`:
`∫ W · (B : D² φ) = ∫ f φ` for every smooth `φ` with compact support in `O`.
This uses the same sign convention as `IsWeakLaplacianEqOn`. -/
def IsWeakEllipticEqOn (B : Matrix (Fin d) (Fin d) ℝ) (W f : Space d → ℝ) (O : Set (Space d)) :
    Prop :=
  ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ O →
    ∫ X, W X * ellipticOp B φ X = ∫ X, f X * φ X

theorem IsWeakEllipticEqOn.mono {B : Matrix (Fin d) (Fin d) ℝ} {W f : Space d → ℝ}
    {O O' : Set (Space d)} (h : IsWeakEllipticEqOn B W f O) (hO : O' ⊆ O) :
    IsWeakEllipticEqOn B W f O' :=
  fun φ hφ hφc hφO => h φ hφ hφc (hφO.trans hO)

private lemma tsupport_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (φ : Space d → ℝ) :
    tsupport (φ ∘ ellipticSqrtEquiv hB) = (ellipticSqrtEquiv hB).symm '' tsupport φ := by
  have h1 : Function.support (φ ∘ ellipticSqrtEquiv hB) =
      (ellipticSqrtCLE hB).toHomeomorph ⁻¹' Function.support φ := rfl
  rw [tsupport, h1, ← (ellipticSqrtCLE hB).toHomeomorph.preimage_closure]
  exact ((ellipticSqrtEquiv hB).toEquiv.image_symm_eq_preimage (tsupport φ)).symm

private lemma tsupport_comp_sqrtEquiv_symm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (ψ : Space d → ℝ) :
    tsupport (ψ ∘ (ellipticSqrtEquiv hB).symm) = ellipticSqrtEquiv hB '' tsupport ψ := by
  have h1 : Function.support (ψ ∘ (ellipticSqrtEquiv hB).symm) =
      (ellipticSqrtCLE hB).symm.toHomeomorph ⁻¹' Function.support ψ := rfl
  rw [tsupport, h1, ← (ellipticSqrtCLE hB).symm.toHomeomorph.preimage_closure]
  exact ((ellipticSqrtEquiv hB).symm.toEquiv.image_symm_eq_preimage (tsupport ψ)).symm

/-- Change of variables for the weak elliptic pairing:
`∫ W (B : D² φ) = √(det B) ∫ (W ∘ S) Δ(φ ∘ S)`. -/
theorem integral_mul_ellipticOp_eq {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (W : Space d → ℝ) {φ : Space d → ℝ} (hφ : ContDiff ℝ 2 φ) :
    ∫ X, W X * ellipticOp B φ X =
      √(B.det) * ∫ Y, (W ∘ ellipticSqrtEquiv hB) Y * (1 * Δ (φ ∘ ellipticSqrtEquiv hB) Y) := by
  rw [integral_eq_sqrt_det_mul_integral_comp_sqrtEquiv hB (fun X => W X * ellipticOp B φ X)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp [ellipticOp_apply_sqrtEquiv hB hφ Y]

/-- Equivalence of `IsWeakEllipticEqOn B W f O` with `IsWeakLaplacianEqOn 1 (W ∘ S) (f ∘ S)
(S⁻¹ '' O)`. -/
theorem isWeakEllipticEqOn_iff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {W f : Space d → ℝ} {O : Set (Space d)} :
    IsWeakEllipticEqOn B W f O ↔
      IsWeakLaplacianEqOn 1 (W ∘ ellipticSqrtEquiv hB) (f ∘ ellipticSqrtEquiv hB)
        ((ellipticSqrtEquiv hB).symm '' O) := by
  have hdet_ne : √(B.det) ≠ 0 := (Real.sqrt_pos.2 hB.det_pos).ne'
  constructor
  · intro hW ψ hψ hψc hψO
    set φ : Space d → ℝ := ψ ∘ (ellipticSqrtEquiv hB).symm
    have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ :=
      hψ.comp (ellipticSqrtCLE hB).symm.contDiff
    have hφc : HasCompactSupport φ :=
      hψc.comp_homeomorph (ellipticSqrtCLE hB).symm.toHomeomorph
    have hφO : tsupport φ ⊆ O := by
      rw [tsupport_comp_sqrtEquiv_symm hB]
      rintro X ⟨Y, hY, rfl⟩
      rcases hψO hY with ⟨X', hX', hEq⟩
      rw [← hEq, LinearEquiv.apply_symm_apply]
      exact hX'
    have hφcomp : φ ∘ ellipticSqrtEquiv hB = ψ := by
      funext Y
      simp [φ]
    have hEq := hW φ hφ hφc hφO
    rw [integral_mul_ellipticOp_eq hB W (hφ.of_le (WithTop.coe_le_coe.mpr le_top)),
      integral_eq_sqrt_det_mul_integral_comp_sqrtEquiv hB (fun X => f X * φ X),
      hφcomp] at hEq
    have hR : (fun Y => f (ellipticSqrtEquiv hB Y) * φ (ellipticSqrtEquiv hB Y)) =
        fun Y => (f ∘ ellipticSqrtEquiv hB) Y * ψ Y := by
      funext Y
      simp [φ]
    rw [hR] at hEq
    exact mul_left_cancel₀ hdet_ne hEq
  · intro hW φ hφ hφc hφO
    set ψ : Space d → ℝ := φ ∘ ellipticSqrtEquiv hB
    have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
      hφ.comp (ellipticSqrtCLE hB).contDiff
    have hψc : HasCompactSupport ψ :=
      hφc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
    have hψO : tsupport ψ ⊆ (ellipticSqrtEquiv hB).symm '' O := by
      rw [tsupport_comp_sqrtEquiv hB]
      exact image_mono hφO
    rw [integral_mul_ellipticOp_eq hB W (hφ.of_le (WithTop.coe_le_coe.mpr le_top)),
      integral_eq_sqrt_det_mul_integral_comp_sqrtEquiv hB (fun X => f X * φ X)]
    exact congrArg (√(B.det) * ·) (hW ψ hψ hψc hψO)

/-- A weakly `𝓛`-harmonic function transports to a weakly harmonic function under `X = S Y`. -/
theorem IsWeakEllipticEqOn.isWeakHarmonicOn_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {W : Space d → ℝ} {O : Set (Space d)} (hW : IsWeakEllipticEqOn B W 0 O) :
    IsWeakHarmonicOn (W ∘ ellipticSqrtEquiv hB) ((ellipticSqrtEquiv hB).symm '' O) := by
  have h := (isWeakEllipticEqOn_iff hB).1 hW
  intro φ hφ hφc hφO
  simpa using h φ hφ hφc hφO

/-- **Weyl's lemma for `B : D²`.** A function that is continuous on an open set `O` and weakly
`𝓛`-harmonic on `O` is smooth on `O`. -/
theorem IsWeakEllipticEqOn.contDiffOn_of_eq_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {W : Space d → ℝ} {O : Set (Space d)} (hO : IsOpen O) (hWc : ContinuousOn W O)
    (hW : IsWeakEllipticEqOn B W 0 O) {n : ℕ∞} : ContDiffOn ℝ n W O := by
  set O' : Set (Space d) := (ellipticSqrtEquiv hB).symm '' O
  have hO'eq : O' = (ellipticSqrtCLE hB) ⁻¹' O :=
    (ellipticSqrtEquiv hB).toEquiv.image_symm_eq_preimage O
  have hO' : IsOpen O' := hO'eq ▸ hO.preimage (ellipticSqrtCLE hB).continuous
  have hcont : ContinuousOn (W ∘ ellipticSqrtEquiv hB) O' :=
    hWc.comp (ellipticSqrtCLE hB).continuous.continuousOn fun _ hY => by
      rcases hY with ⟨X, hX, rfl⟩
      simpa using hX
  have hsmooth : ContDiffOn ℝ n (W ∘ ellipticSqrtEquiv hB) O' :=
    (hW.isWeakHarmonicOn_comp_sqrtEquiv hB).contDiffOn hO' hcont (n := n)
  have hcomp : ContDiffOn ℝ n ((W ∘ ellipticSqrtEquiv hB) ∘ (ellipticSqrtCLE hB).symm) O :=
    hsmooth.comp (ellipticSqrtCLE hB).symm.contDiff.contDiffOn (fun X hX => ⟨X, hX, rfl⟩)
  exact hcomp.congr fun X _ => by simp

/-- A continuous weakly `𝓛`-harmonic function on an open set `O` satisfies `𝓛 W = 0` pointwise on
`O`. -/
theorem IsWeakEllipticEqOn.ellipticOp_eq_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {W : Space d → ℝ} {O : Set (Space d)} (hO : IsOpen O) (hWc : ContinuousOn W O)
    (hW : IsWeakEllipticEqOn B W 0 O) {X : Space d} (hX : X ∈ O) :
    ellipticOp B W X = 0 := by
  set O' : Set (Space d) := (ellipticSqrtEquiv hB).symm '' O
  have hO'eq : O' = (ellipticSqrtCLE hB) ⁻¹' O :=
    (ellipticSqrtEquiv hB).toEquiv.image_symm_eq_preimage O
  have hO' : IsOpen O' := hO'eq ▸ hO.preimage (ellipticSqrtCLE hB).continuous
  have hcont : ContinuousOn (W ∘ ellipticSqrtEquiv hB) O' :=
    hWc.comp (ellipticSqrtCLE hB).continuous.continuousOn fun _ hY => by
      rcases hY with ⟨X, hX, rfl⟩
      simpa using hX
  have hharm : HarmonicOnNhd (W ∘ ellipticSqrtEquiv hB) O' :=
    (hW.isWeakHarmonicOn_comp_sqrtEquiv hB).harmonicOnNhd hO' hcont
  have hC2 : ContDiffAt ℝ 2 W X :=
    (hW.contDiffOn_of_eq_zero hB hO hWc (n := 2)).contDiffAt (hO.mem_nhds hX)
  have hY : (ellipticSqrtEquiv hB).symm X ∈ O' := ⟨X, hX, rfl⟩
  have hXeq : ellipticSqrtEquiv hB ((ellipticSqrtEquiv hB).symm X) = X :=
    (ellipticSqrtEquiv hB).apply_symm_apply X
  rw [← hXeq, ellipticOp_apply_sqrtEquiv_of_contDiffAt hB (hXeq.symm ▸ hC2)]
  exact (hharm _ hY).2.eq_of_nhds

/-! ### 3. The fundamental solution `Φ_B` of `-(B : D²)` -/

/-- The fundamental solution `Φ_B(X) = (det B)^{-1/2} Γ(|S⁻¹ X|)` of `-(B : D²)`, equation (4)
of the periodic scaling-limit write-up. -/
noncomputable def ellipticFundamentalSolution {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (X : Space d) : ℝ :=
  (√(B.det))⁻¹ * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm X‖

/-- `Φ_B(X) = (det B)^{-1/2} Γ(|S⁻¹ X|)` written with a real power. -/
theorem ellipticFundamentalSolution_eq_rpow {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (X : Space d) :
    ellipticFundamentalSolution hB X =
      (B.det) ^ (-(1 / 2 : ℝ)) * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm X‖ := by
  rw [ellipticFundamentalSolution, Real.rpow_neg hB.det_pos.le, ← Real.sqrt_eq_rpow]

/-- Under `X = S Y`, `Φ_B(S Y) = (det B)^{-1/2} Γ(|Y|)`. -/
theorem ellipticFundamentalSolution_apply_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (Y : Space d) :
    ellipticFundamentalSolution hB (ellipticSqrtEquiv hB Y) =
      (√(B.det))⁻¹ * fundamentalSolution d 1 ‖Y‖ := by
  simp [ellipticFundamentalSolution]

/-- `Φ_B` is continuous away from the origin. -/
theorem continuousOn_ellipticFundamentalSolution {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ContinuousOn (ellipticFundamentalSolution hB) {0}ᶜ := by
  intro X hX
  have hX' : (ellipticSqrtEquiv hB).symm X ≠ 0 := by
    intro h0
    apply hX
    have := congrArg (ellipticSqrtEquiv hB) h0
    simpa using this
  have h1 : ContinuousAt (fun Z : Space d => ‖(ellipticSqrtEquiv hB).symm Z‖) X :=
    (continuous_norm.comp (ellipticSqrtCLE hB).symm.continuous).continuousAt
  have h2 : ContinuousAt (fundamentalSolution d 1) ‖(ellipticSqrtEquiv hB).symm X‖ :=
    continuousAt_fundamentalSolution (norm_ne_zero_iff.mpr hX')
  have h3 : ContinuousAt (fun Z : Space d =>
      fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm Z‖) X :=
    ContinuousAt.comp (f := fun Z : Space d => ‖(ellipticSqrtEquiv hB).symm Z‖) h2 h1
  exact (continuousAt_const.mul h3).continuousWithinAt

/-- **Fundamental solution identity** for `C²` test functions: `∫ Φ_B (B : D² φ) = -φ(0)`. -/
theorem integral_ellipticFundamentalSolution_mul_ellipticOp_of_contDiff_two (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {φ : Space d → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) :
    ∫ X, ellipticFundamentalSolution hB X * ellipticOp B φ X = -φ 0 := by
  have hdet_pos : 0 < √(B.det) := Real.sqrt_pos.2 hB.det_pos
  rw [integral_mul_ellipticOp_eq hB (ellipticFundamentalSolution hB) hφ]
  have hfun : (fun Y => (ellipticFundamentalSolution hB ∘ ellipticSqrtEquiv hB) Y *
        (1 * Δ (φ ∘ ellipticSqrtEquiv hB) Y)) =
      fun Y => (√(B.det))⁻¹ *
        (fundamentalSolution d 1 ‖Y‖ * (1 * Δ (φ ∘ ellipticSqrtEquiv hB) Y)) := by
    funext Y
    simp only [Function.comp_apply, ellipticFundamentalSolution_apply_sqrtEquiv]
    ring
  rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
  have hψ : ContDiff ℝ 2 (φ ∘ ellipticSqrtEquiv hB) :=
    hφ.comp (ellipticSqrtCLE hB).contDiff
  have hψc : HasCompactSupport (φ ∘ ellipticSqrtEquiv hB) :=
    hφc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  have h := integral_fundamentalSolution_mul_laplacian_of_finrank_eq hd
    finrank_euclideanSpace_fin rfl one_pos hψ hψc
  simpa using h

/-- **Fundamental solution identity** for smooth test functions: `∫ Φ_B (B : D² φ) = -φ(0)`. -/
theorem integral_ellipticFundamentalSolution_mul_ellipticOp (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {φ : Space d → ℝ}
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ X, ellipticFundamentalSolution hB X * ellipticOp B φ X = -φ 0 :=
  integral_ellipticFundamentalSolution_mul_ellipticOp_of_contDiff_two hd hB
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc

/-- `Φ_B` is weakly `𝓛`-harmonic away from the origin. -/
theorem isWeakEllipticEqOn_ellipticFundamentalSolution_compl_zero (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    IsWeakEllipticEqOn B (ellipticFundamentalSolution hB) 0 {0}ᶜ := by
  intro φ hφ hφc hφO
  have h0 : (0 : Space d) ∉ tsupport φ := fun h => hφO h rfl
  rw [integral_ellipticFundamentalSolution_mul_ellipticOp hd hB hφ hφc,
    image_eq_zero_of_notMem_tsupport h0, neg_zero]
  simp

/-- `Φ_B` is smooth away from the origin. -/
theorem contDiffOn_ellipticFundamentalSolution (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {n : ℕ∞} : ContDiffOn ℝ n (ellipticFundamentalSolution hB) {0}ᶜ :=
  (isWeakEllipticEqOn_ellipticFundamentalSolution_compl_zero hd hB).contDiffOn_of_eq_zero hB
    isOpen_compl_singleton (continuousOn_ellipticFundamentalSolution hB)

/-- `B : D² Φ_B = 0` away from the origin. -/
theorem ellipticOp_ellipticFundamentalSolution (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {X : Space d} (hX : X ≠ 0) :
    ellipticOp B (ellipticFundamentalSolution hB) X = 0 :=
  (isWeakEllipticEqOn_ellipticFundamentalSolution_compl_zero hd hB).ellipticOp_eq_zero hB
    isOpen_compl_singleton (continuousOn_ellipticFundamentalSolution hB) hX

/-! ### 4. The elliptic Newtonian potential `N_B f = Φ_B * f` -/

/-- The elliptic Newtonian potential `N_B f (X) = (Φ_B * f)(X) = ∫ Φ_B(X - Y) f(Y) dY`. -/
noncomputable def ellipticNewtonPotential {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (f : Space d → ℝ) (X : Space d) : ℝ :=
  ∫ Y, ellipticFundamentalSolution hB (X - Y) * f Y

/-- Under `X = S Z`, the elliptic Newtonian potential transports directly to the isotropic
Newtonian potential: `N_B f (S Z) = N₁ (f ∘ S) Z`. -/
theorem ellipticNewtonPotential_apply_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (f : Space d → ℝ) (Z : Space d) :
    ellipticNewtonPotential hB f (ellipticSqrtEquiv hB Z) =
      newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) Z := by
  have hdet_pos : 0 < √(B.det) := Real.sqrt_pos.2 hB.det_pos
  rw [ellipticNewtonPotential,
    integral_eq_sqrt_det_mul_integral_comp_sqrtEquiv hB
      (fun Y => ellipticFundamentalSolution hB (ellipticSqrtEquiv hB Z - Y) * f Y)]
  have hfun : (fun W => ellipticFundamentalSolution hB
        (ellipticSqrtEquiv hB Z - ellipticSqrtEquiv hB W) * f (ellipticSqrtEquiv hB W)) =
      fun W => (√(B.det))⁻¹ *
        (fundamentalSolution d 1 ‖Z - W‖ * (f ∘ ellipticSqrtEquiv hB) W) := by
    funext W
    rw [← map_sub, ellipticFundamentalSolution_apply_sqrtEquiv]
    simp [mul_assoc]
  rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hdet_pos.ne', one_mul]
  rfl

theorem ellipticNewtonPotential_comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (f : Space d → ℝ) :
    ellipticNewtonPotential hB f ∘ ellipticSqrtEquiv hB =
      newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) :=
  funext (ellipticNewtonPotential_apply_sqrtEquiv hB f)

theorem ellipticNewtonPotential_eq_newtonPotential_comp_symm {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) (f : Space d → ℝ) :
    ellipticNewtonPotential hB f =
      newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB) ∘ (ellipticSqrtEquiv hB).symm := by
  funext X
  have h := ellipticNewtonPotential_apply_sqrtEquiv hB f ((ellipticSqrtEquiv hB).symm X)
  simpa using h

/-- The elliptic Newtonian potential of a bounded measurable density with compact support is
continuous. -/
theorem continuous_ellipticNewtonPotential (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {f : Space d → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C)
    (hfc : HasCompactSupport f) : Continuous (ellipticNewtonPotential hB f) := by
  rw [ellipticNewtonPotential_eq_newtonPotential_comp_symm hB f]
  have hfS : Measurable (f ∘ ellipticSqrtEquiv hB) :=
    hf.comp (ellipticSqrtCLE hB).continuous.measurable
  have hfbS : ∃ C, ∀ Y, |(f ∘ ellipticSqrtEquiv hB) Y| ≤ C :=
    let ⟨C, hC⟩ := hfb; ⟨C, fun Y => hC _⟩
  have hfcS : HasCompactSupport (f ∘ ellipticSqrtEquiv hB) :=
    hfc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  exact (continuous_newtonPotential hd one_pos hfS hfbS hfcS).comp
    (ellipticSqrtCLE hB).symm.continuous

/-- The elliptic Newtonian potential of a bounded measurable density with compact support is
`C¹`. -/
theorem contDiff_one_ellipticNewtonPotential (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {f : Space d → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C)
    (hfc : HasCompactSupport f) : ContDiff ℝ 1 (ellipticNewtonPotential hB f) := by
  rw [ellipticNewtonPotential_eq_newtonPotential_comp_symm hB f]
  have hfS : Measurable (f ∘ ellipticSqrtEquiv hB) :=
    hf.comp (ellipticSqrtCLE hB).continuous.measurable
  have hfbS : ∃ C, ∀ Y, |(f ∘ ellipticSqrtEquiv hB) Y| ≤ C :=
    let ⟨C, hC⟩ := hfb; ⟨C, fun Y => hC _⟩
  have hfcS : HasCompactSupport (f ∘ ellipticSqrtEquiv hB) :=
    hfc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  exact (contDiff_one_newtonPotential hd one_pos hfS hfbS hfcS).comp
    (ellipticSqrtCLE hB).symm.contDiff

/-- **Weak equation for the elliptic Newtonian potential**: `-B : D² (N_B f) = f` in the sense of
distributions on `ℝ^d`. -/
theorem isWeakEllipticEqOn_ellipticNewtonPotential (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {f : Space d → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C)
    (hfc : HasCompactSupport f) :
    IsWeakEllipticEqOn B (ellipticNewtonPotential hB f) (-f) Set.univ := by
  rw [isWeakEllipticEqOn_iff hB, ellipticNewtonPotential_comp_sqrtEquiv]
  have hfS : Measurable (f ∘ ellipticSqrtEquiv hB) :=
    hf.comp (ellipticSqrtCLE hB).continuous.measurable
  have hfbS : ∃ C, ∀ Y, |(f ∘ ellipticSqrtEquiv hB) Y| ≤ C :=
    let ⟨C, hC⟩ := hfb; ⟨C, fun Y => hC _⟩
  have hfcS : HasCompactSupport (f ∘ ellipticSqrtEquiv hB) :=
    hfc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  intro ψ hψ hψc _
  rw [integral_newtonPotential_mul_laplacian hd one_pos hfS hfbS hfcS hψ hψc, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
  simp [neg_mul]

/-- Integral form of `-B : D² (N_B f) = f`: `∫ (N_B f) (B : D² φ) = -∫ f φ` for smooth `φ` with
compact support. -/
theorem integral_ellipticNewtonPotential_mul_ellipticOp (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {f : Space d → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C)
    (hfc : HasCompactSupport f) {φ : Space d → ℝ} (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    ∫ X, ellipticNewtonPotential hB f X * ellipticOp B φ X = -∫ X, f X * φ X := by
  have h := isWeakEllipticEqOn_ellipticNewtonPotential hd hB hf hfb hfc φ hφ hφc (subset_univ _)
  simpa [neg_mul, integral_neg] using h

/-- If `-B : D² W = f` weakly on `O` and `W` is continuous on `O`, then `W - N_B f` is weakly
`𝓛`-harmonic on `O`. -/
theorem IsWeakEllipticEqOn.isWeakEllipticEqOn_sub_ellipticNewtonPotential (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {W f : Space d → ℝ} {O : Set (Space d)}
    (hWc : ContinuousOn W O) (hW : IsWeakEllipticEqOn B W (-f) O) (hf : Measurable f)
    (hfb : ∃ C, ∀ Y, |f Y| ≤ C) (hfc : HasCompactSupport f) :
    IsWeakEllipticEqOn B (fun X => W X - ellipticNewtonPotential hB f X) 0 O := by
  rw [isWeakEllipticEqOn_iff hB]
  set O' : Set (Space d) := (ellipticSqrtEquiv hB).symm '' O
  have hW' : IsWeakLaplacianEqOn 1 (W ∘ ellipticSqrtEquiv hB) ((-f) ∘ ellipticSqrtEquiv hB) O' :=
    (isWeakEllipticEqOn_iff hB).1 hW
  have hWc' : ContinuousOn (W ∘ ellipticSqrtEquiv hB) O' :=
    hWc.comp (ellipticSqrtCLE hB).continuous.continuousOn fun _ hY => by
      rcases hY with ⟨X, hX, rfl⟩
      simpa using hX
  have hτ : Measurable ((-f) ∘ ellipticSqrtEquiv hB) :=
    hf.neg.comp (ellipticSqrtCLE hB).continuous.measurable
  have hτb : ∃ C, ∀ Y, |((-f) ∘ ellipticSqrtEquiv hB) Y| ≤ C :=
    let ⟨C, hC⟩ := hfb; ⟨C, fun Y => by simpa using hC (ellipticSqrtEquiv hB Y)⟩
  have hτc : HasCompactSupport ((-f) ∘ ellipticSqrtEquiv hB) :=
    hfc.neg.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  have hharm := hW'.isWeakHarmonicOn_add_newtonPotential hd one_pos hWc' hτ hτb hτc subset_rfl
    (Eventually.of_forall fun _ _ => rfl)
  have hEq : (fun X => W X - ellipticNewtonPotential hB f X) ∘ ellipticSqrtEquiv hB =
      fun Y => (W ∘ ellipticSqrtEquiv hB) Y +
        newtonPotential d 1 ((-f) ∘ ellipticSqrtEquiv hB) Y := by
    funext Y
    simp only [Function.comp_apply, ellipticNewtonPotential_apply_sqrtEquiv, newtonPotential,
      Pi.neg_apply, mul_neg, integral_neg, sub_eq_add_neg]
  rw [hEq]
  intro ψ hψ hψc hψO
  simpa using hharm ψ hψ hψc hψO

/-- If `-B : D² W = f` weakly on an open set `O` and `W` is continuous on `O`, then `W - N_B f`
is smooth on `O`. -/
theorem IsWeakEllipticEqOn.contDiffOn_sub_ellipticNewtonPotential (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {W f : Space d → ℝ} {O : Set (Space d)}
    (hO : IsOpen O) (hWc : ContinuousOn W O) (hW : IsWeakEllipticEqOn B W (-f) O)
    (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C) (hfc : HasCompactSupport f) {n : ℕ∞} :
    ContDiffOn ℝ n (fun X => W X - ellipticNewtonPotential hB f X) O :=
  (hW.isWeakEllipticEqOn_sub_ellipticNewtonPotential hd hB hWc hf hfb hfc).contDiffOn_of_eq_zero hB
    hO (hWc.sub (continuous_ellipticNewtonPotential hd hB hf hfb hfc).continuousOn)

/-- **Decomposition of weak solutions of `-B : D² W = f` on an open set.** Every continuous weak
solution of `-B : D² W = f` on an open set `O` equals `N_B f` plus a smooth `𝓛`-harmonic function
on `O`. -/
theorem IsWeakEllipticEqOn.exists_smooth_add_ellipticNewtonPotential (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {W f : Space d → ℝ} {O : Set (Space d)}
    (hO : IsOpen O) (hWc : ContinuousOn W O) (hW : IsWeakEllipticEqOn B W (-f) O)
    (hf : Measurable f) (hfb : ∃ C, ∀ Y, |f Y| ≤ C) (hfc : HasCompactSupport f) :
    ∃ H : Space d → ℝ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H O ∧
      (∀ X ∈ O, ellipticOp B H X = 0) ∧
      ∀ X, W X = ellipticNewtonPotential hB f X + H X := by
  set H : Space d → ℝ := fun X => W X - ellipticNewtonPotential hB f X
  have hHc : ContinuousOn H O :=
    hWc.sub (continuous_ellipticNewtonPotential hd hB hf hfb hfc).continuousOn
  have hHw : IsWeakEllipticEqOn B H 0 O :=
    hW.isWeakEllipticEqOn_sub_ellipticNewtonPotential hd hB hWc hf hfb hfc
  refine ⟨H, hHw.contDiffOn_of_eq_zero hB hO hHc (n := ⊤),
    fun X hX => hHw.ellipticOp_eq_zero hB hO hHc hX, fun X => by simp [H]⟩

/-- Continuous weak solutions of `B : D² W = f` on an open set `O` with bounded measurable `f`
(compactly supported) are `C¹` on `O`. -/
theorem IsWeakEllipticEqOn.contDiffOn_one_of_neg (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {W f : Space d → ℝ} {O : Set (Space d)} (hO : IsOpen O)
    (hWc : ContinuousOn W O) (hW : IsWeakEllipticEqOn B W (-f) O) (hf : Measurable f)
    (hfb : ∃ C, ∀ Y, |f Y| ≤ C) (hfc : HasCompactSupport f) : ContDiffOn ℝ 1 W O := by
  have h1 := hW.contDiffOn_sub_ellipticNewtonPotential hd hB hO hWc hf hfb hfc (n := 1)
  have h2 : ContDiffOn ℝ 1 (ellipticNewtonPotential hB f) O :=
    (contDiff_one_ellipticNewtonPotential hd hB hf hfb hfc).contDiffOn
  exact (h1.add h2).congr fun X _ => by simp

end RandomSandpile
