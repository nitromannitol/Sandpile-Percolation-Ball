/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/ScalarIntegral.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import SandpilePercolationBall.Continuum.NewtonRadial
import SandpilePercolationBall.Lattice.Basic


set_option maxSynthPendingDepth 3

open SandpileBall

/-!
# The scalar integrals of the periodic Green matrix

For a positive definite real symmetric matrix `B : Matrix (Fin d) (Fin d) ℝ` with `d ≥ 2`, let
`p θ = θᵀ B θ` be the associated quadratic form and `dμ = (2π)^{-d} dθ` the normalized Lebesgue
measure on `ℝ^d`. Given a smooth compactly supported radial profile `χ : ℝ → ℝ` with `χ = 1`
near `0`, the cutoff `ρ θ = χ (p θ)` is smooth with compact support, and for a small enough cutoff
radius its closed support lies in the open cube `(-π, π)^d`.

The scalar integrals of the Green function (Proposition 4.1 of the note on periodic digraphs,
Steps 3 and 4) are
* `scalarPsi B χ X = ψ X = ∫ cos (X · θ) ρ θ dμ`,
* `scalarH0 B χ X = H₀ X = ∫ (cos (X · θ) - 1) ρ θ / p θ dμ`.

## Main definitions

* `scalarQuadForm`: the quadratic form `p θ = θ ⬝ᵥ B *ᵥ θ`.
* `scalarCutoff`: the cutoff `ρ θ = χ (p θ)`.
* `scalarCutoffBump`, `scalarCutoffProfile`: an explicit smooth bump `χ` equal to `1` near `0`
  whose induced cutoff `ρ` is supported in the open cube `(-π, π)^d`.
* `scalarPsi`: the integral `ψ X = (2π)^{-d} ∫ cos (X · θ) ρ θ dθ`.
* `scalarH0`: the integral `H₀ X = (2π)^{-d} ∫ (cos (X · θ) - 1) ρ θ / p θ dθ`.

## Main results

* `contDiff_scalarCutoff`, `hasCompactSupport_scalarCutoff`,
  `tsupport_scalarCutoff_profile_subset_openCube`: `ρ` is smooth with compact support inside
  `(-π, π)^d`.
* `scalarPsi_eq_fourier_re`, `contDiff_scalarPsi`, `exists_abs_scalarPsi_le_div_pow`: `ψ` is
  `(2π)^{-d}` times the real part of the Fourier transform of `ρ` at `X / (2π)`, hence smooth and
  rapidly decaying: `|ψ X| ≤ C / (1 + ‖X‖)^N` for every `N`.
* `integrable_scalarPsi`, `integral_scalarPsi`, `integral_scalarPsi_eq_one`: `ψ` is integrable
  and `∫ ψ = χ 0` (so `∫ ψ = 1` when `χ 0 = 1`), by Fourier inversion at `0`.
* `contDiff_two_scalarH0`, `neg_sum_mul_fderiv_fderiv_scalarH0`, `neg_trace_mul_hessian_scalarH0`:
  `H₀` is `C²` and satisfies `-(B : D² H₀) = ψ`.
-/

open MeasureTheory Real Set Filter Topology Metric FourierTransform
open scoped Matrix ContDiff

namespace RandomSandpile

variable {d : ℕ}

/-! ### The quadratic form and cutoff -/

/-- The quadratic form `p θ = θᵀ B θ` associated to a real matrix `B`. -/
def scalarQuadForm (B : Matrix (Fin d) (Fin d) ℝ) (θ : Fin d → ℝ) : ℝ :=
  θ ⬝ᵥ B *ᵥ θ

/-- The cutoff `ρ θ = χ (p θ)` depending only on `p θ = θᵀ B θ`. -/
def scalarCutoff (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ) (θ : Fin d → ℝ) : ℝ :=
  χ (scalarQuadForm B θ)

/-- The scalar integral `ψ X = (2π)^{-d} ∫ cos (X · θ) ρ θ dθ`. -/
noncomputable def scalarPsi (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ) (X : Fin d → ℝ) : ℝ :=
  ((2 * π) ^ d)⁻¹ * ∫ θ : Fin d → ℝ, Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ

/-- The scalar integral `H₀ X = (2π)^{-d} ∫ (cos (X · θ) - 1) ρ θ / p θ dθ`. -/
noncomputable def scalarH0 (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ) (X : Fin d → ℝ) : ℝ :=
  ((2 * π) ^ d)⁻¹ * ∫ θ : Fin d → ℝ,
    (Real.cos (X ⬝ᵥ θ) - 1) * scalarCutoff B χ θ / scalarQuadForm B θ

@[simp]
theorem scalarQuadForm_zero (B : Matrix (Fin d) (Fin d) ℝ) :
    scalarQuadForm B 0 = 0 := by
  simp [scalarQuadForm]

theorem scalarQuadForm_smul (B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (θ : Fin d → ℝ) :
    scalarQuadForm B (t • θ) = t ^ 2 * scalarQuadForm B θ := by
  simp only [scalarQuadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem scalarQuadForm_neg (B : Matrix (Fin d) (Fin d) ℝ) (θ : Fin d → ℝ) :
    scalarQuadForm B (-θ) = scalarQuadForm B θ := by
  have := scalarQuadForm_smul B (-1) θ
  simpa using this

theorem scalarQuadForm_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {θ : Fin d → ℝ}
    (hθ : θ ≠ 0) : 0 < scalarQuadForm B θ := by
  have h := hB.dotProduct_mulVec_pos hθ
  simpa [scalarQuadForm] using h

theorem scalarQuadForm_nonneg {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (θ : Fin d → ℝ) :
    0 ≤ scalarQuadForm B θ := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · exact (scalarQuadForm_pos hB hθ).le

theorem contDiff_scalarQuadForm (B : Matrix (Fin d) (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (scalarQuadForm B) := by
  have hfun : scalarQuadForm B =
      fun θ : Fin d → ℝ => ∑ i, θ i * ∑ j, B i j * θ j := by
    funext θ
    simp [scalarQuadForm, dotProduct, Matrix.mulVec]
  rw [hfun]
  refine ContDiff.sum fun i _ => ?_
  refine (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff.mul ?_
  refine ContDiff.sum fun j _ => ?_
  exact contDiff_const.mul
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff

theorem continuous_scalarQuadForm (B : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (scalarQuadForm B) :=
  (contDiff_scalarQuadForm B (n := 0)).continuous

/-- Coercivity of a positive definite quadratic form with respect to the sup norm on `ℝ^d`:
there exists `m > 0` such that `m ‖θ‖² ≤ θᵀ B θ` for all `θ`. -/
theorem exists_pos_le_scalarQuadForm {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ∃ m > 0, ∀ θ : Fin d → ℝ, m * ‖θ‖ ^ 2 ≤ scalarQuadForm B θ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, one_pos, fun θ => ?_⟩
    have hθ : θ = 0 := Subsingleton.elim _ _
    rw [hθ, norm_zero, scalarQuadForm_zero]
    norm_num
  · have hne : (sphere (0 : Fin d → ℝ) 1).Nonempty := by
      refine ⟨Pi.single ⟨0, hd⟩ (1 : ℝ), ?_⟩
      rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]
    obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne
        (continuous_scalarQuadForm B).continuousOn
    have hθ₀_ne : θ₀ ≠ 0 := by
      intro h
      rw [h, mem_sphere_zero_iff_norm, norm_zero] at hθ₀_mem
      norm_num at hθ₀_mem
    refine ⟨scalarQuadForm B θ₀, scalarQuadForm_pos hB hθ₀_ne, fun θ => ?_⟩
    by_cases hθ : θ = 0
    · simp [hθ]
    · have hnorm : 0 < ‖θ‖ := norm_pos_iff.2 hθ
      have hu : ‖θ‖⁻¹ • θ ∈ sphere (0 : Fin d → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm.ne']
      have hle : scalarQuadForm B θ₀ ≤ scalarQuadForm B (‖θ‖⁻¹ • θ) := hθ₀_min hu
      rw [scalarQuadForm_smul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖θ‖)
      have hcancel : (‖θ‖⁻¹) ^ 2 * scalarQuadForm B θ * ‖θ‖ ^ 2 = scalarQuadForm B θ := by
        field_simp
      linarith

theorem scalarCutoff_zero (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ) :
    scalarCutoff B χ 0 = χ 0 := by
  simp [scalarCutoff]

theorem scalarCutoff_neg (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ) (θ : Fin d → ℝ) :
    scalarCutoff B χ (-θ) = scalarCutoff B χ θ := by
  simp [scalarCutoff, scalarQuadForm_neg]

/-- The cutoff `ρ θ = χ (θᵀ B θ)` is smooth whenever `χ` is smooth. -/
theorem contDiff_scalarCutoff {B : Matrix (Fin d) (Fin d) ℝ} {χ : ℝ → ℝ} {n : WithTop ℕ∞}
    (hχ : ContDiff ℝ n χ) : ContDiff ℝ n (scalarCutoff B χ) :=
  hχ.comp (contDiff_scalarQuadForm B)

/-- The cutoff `ρ θ = χ (θᵀ B θ)` has compact support whenever `B` is positive definite and `χ`
has compact support. -/
theorem hasCompactSupport_scalarCutoff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (scalarCutoff B χ) := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  obtain ⟨R, hRpos, hR⟩ := hχc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) √(R / m)) fun θ hθ => ?_
  rw [mem_closedBall_zero_iff, not_le] at hθ
  have hsq : R / m < ‖θ‖ ^ 2 := by
    have h1 := pow_lt_pow_left₀ hθ (sqrt_nonneg _) two_ne_zero
    rwa [sq_sqrt (div_nonneg hRpos.le hm.le)] at h1
  have hp : R < scalarQuadForm B θ := by
    have h1 : R < m * ‖θ‖ ^ 2 := (div_lt_iff₀' hm).1 hsq
    exact h1.trans_le (hcoerc θ)
  have hnotmem : scalarQuadForm B θ ∉ tsupport χ := by
    intro hmem
    have hle := mem_closedBall_zero_iff.1 (hR hmem)
    rw [Real.norm_eq_abs, abs_of_nonneg (scalarQuadForm_nonneg hB θ)] at hle
    linarith
  unfold scalarCutoff
  exact image_eq_zero_of_notMem_tsupport hnotmem

/-- A positive cutoff threshold `c` such that `θᵀ B θ ≤ c` implies `θ ∈ (-π, π)^d`. -/
noncomputable def scalarCutoffRadius {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) : ℝ :=
  (exists_pos_le_scalarQuadForm hB).choose * π ^ 2 / 2

theorem scalarCutoffRadius_pos {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    0 < scalarCutoffRadius hB := by
  have hm : 0 < (exists_pos_le_scalarQuadForm hB).choose :=
    (exists_pos_le_scalarQuadForm hB).choose_spec.1
  unfold scalarCutoffRadius
  positivity

/-- A `ContDiffBump` at `0 : ℝ` with inner radius `c / 2` and outer radius `c`, where `c` is
`scalarCutoffRadius hB`. -/
noncomputable def scalarCutoffBump {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ContDiffBump (0 : ℝ) where
  rIn := scalarCutoffRadius hB / 2
  rOut := scalarCutoffRadius hB
  rIn_pos := half_pos (scalarCutoffRadius_pos hB)
  rIn_lt_rOut := half_lt_self (scalarCutoffRadius_pos hB)

/-- The canonical smooth cutoff profile `χ : ℝ → ℝ` equal to `1` near `0` and supported in
`[-c, c]` with `c = scalarCutoffRadius hB`. -/
noncomputable def scalarCutoffProfile {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) : ℝ → ℝ :=
  scalarCutoffBump hB

theorem contDiff_scalarCutoffProfile {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarCutoffProfile hB) :=
  (scalarCutoffBump hB).contDiff

theorem hasCompactSupport_scalarCutoffProfile {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    HasCompactSupport (scalarCutoffProfile hB) :=
  (scalarCutoffBump hB).hasCompactSupport

theorem scalarCutoffProfile_zero {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    scalarCutoffProfile hB 0 = 1 :=
  (scalarCutoffBump hB).one_of_mem_closedBall (mem_closedBall_self (scalarCutoffBump hB).rIn_pos.le)

theorem scalarCutoffProfile_eventuallyEq_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    scalarCutoffProfile hB =ᶠ[𝓝 0] 1 :=
  (scalarCutoffBump hB).eventuallyEq_one_of_mem_ball (mem_ball_self (scalarCutoffBump hB).rIn_pos)

theorem scalarCutoff_profile_eventuallyEq_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    scalarCutoff B (scalarCutoffProfile hB) =ᶠ[𝓝 0] 1 := by
  have hcont : Tendsto (scalarQuadForm B) (𝓝 0) (𝓝 0) := by
    have h := (continuous_scalarQuadForm B).continuousAt (x := (0 : Fin d → ℝ)).tendsto
    rwa [scalarQuadForm_zero] at h
  exact hcont.eventually (scalarCutoffProfile_eventuallyEq_one hB)

/-- The closed support of the canonical cutoff `ρ θ = χ (θᵀ B θ)` lies inside the open cube
`(-π, π)^d` (which is `Metric.ball 0 π` in the sup norm). -/
theorem tsupport_scalarCutoff_profile_subset_openCube {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) :
    tsupport (scalarCutoff B (scalarCutoffProfile hB)) ⊆ Metric.ball (0 : Fin d → ℝ) π := by
  set m := (exists_pos_le_scalarQuadForm hB).choose
  have hm : 0 < m := (exists_pos_le_scalarQuadForm hB).choose_spec.1
  have hcoerc : ∀ θ : Fin d → ℝ, m * ‖θ‖ ^ 2 ≤ scalarQuadForm B θ :=
    (exists_pos_le_scalarQuadForm hB).choose_spec.2
  have hsub : tsupport (scalarCutoff B (scalarCutoffProfile hB)) ⊆
      closedBall (0 : Fin d → ℝ) (π / √2) := by
    refine closure_minimal (fun θ hθ => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hsq : π ^ 2 / 2 < ‖θ‖ ^ 2 := by
      have h1 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
      rwa [div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hrad : scalarCutoffRadius hB < scalarQuadForm B θ := by
      have h1 : m * (π ^ 2 / 2) < m * ‖θ‖ ^ 2 := mul_lt_mul_of_pos_left hsq hm
      have h2 : scalarCutoffRadius hB = m * (π ^ 2 / 2) := by
        unfold scalarCutoffRadius
        ring
      linarith [hcoerc θ]
    have hzero : scalarCutoff B (scalarCutoffProfile hB) θ = 0 := by
      apply (scalarCutoffBump hB).zero_of_le_dist
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (scalarQuadForm_nonneg hB θ)]
      exact hrad.le
    exact hθ hzero
  refine hsub.trans fun θ hθ => ?_
  rw [mem_closedBall_zero_iff] at hθ
  rw [mem_ball_zero_iff]
  have hrt : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdiv : π / √2 < π := div_lt_self pi_pos hrt
  exact hθ.trans_lt hdiv

theorem mem_Ioo_pi_of_mem_tsupport_scalarCutoff_profile {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {θ : Fin d → ℝ}
    (hθ : θ ∈ tsupport (scalarCutoff B (scalarCutoffProfile hB))) (j : Fin d) :
    θ j ∈ Set.Ioo (-π) π := by
  have hball := tsupport_scalarCutoff_profile_subset_openCube hB hθ
  rw [mem_ball_zero_iff] at hball
  have hj : |θ j| < π := (norm_le_pi_norm θ j).trans_lt hball
  exact abs_lt.1 hj

/-! ### Schwartz-space Fourier representation of `ψ` -/

/-- The cutoff `ρ` lifted to `Space d = EuclideanSpace ℝ (Fin d)` and valued in `ℂ`. -/
noncomputable def scalarCutoffComplex (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (θ : Space d) : ℂ :=
  (scalarCutoff B χ (WithLp.ofLp θ) : ℂ)

theorem contDiff_scalarCutoffComplex {B : Matrix (Fin d) (Fin d) ℝ} {χ : ℝ → ℝ}
    {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ) :
    ContDiff ℝ n (scalarCutoffComplex B χ) :=
  Complex.ofRealCLM.contDiff.comp
    ((contDiff_scalarCutoff hχ).comp (EuclideanSpace.equiv (Fin d) ℝ).contDiff)

theorem hasCompactSupport_scalarCutoffComplex {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχc : HasCompactSupport χ) :
    HasCompactSupport (scalarCutoffComplex B χ) := by
  have h1 : HasCompactSupport (fun θ : Space d => scalarCutoff B χ (WithLp.ofLp θ)) :=
    (hasCompactSupport_scalarCutoff hB hχc).comp_homeomorph
      (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  exact h1.comp_left Complex.ofReal_zero

/-- The cutoff `ρ` as a complex-valued Schwartz function on `Space d`. -/
noncomputable def scalarCutoffSchwartz {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    SchwartzMap (Space d) ℂ :=
  (hasCompactSupport_scalarCutoffComplex hB hχc).toSchwartzMap (contDiff_scalarCutoffComplex hχ)

/-- `ψ X` is `(2π)^{-d}` times the real part of the Fourier transform of `ρ` at `X / (2π)`. -/
theorem scalarPsi_eq_fourier_re {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    scalarPsi B χ X =
      ((2 * π) ^ d)⁻¹ *
        (𝓕 (scalarCutoffComplex B χ) ((2 * π)⁻¹ • WithLp.toLp 2 X)).re := by
  unfold scalarPsi
  congr 1
  rw [Real.fourier_eq]
  have hint : Integrable
      (fun v : Space d =>
        𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v) volume := by
    have hcont : Continuous (fun v : Space d =>
        𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v) := by
      have h1 : Continuous fun v : Space d => 𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) :=
        Continuous.comp (by fun_prop) (continuous_id.inner continuous_const).neg
      exact h1.smul (contDiff_scalarCutoffComplex hχ).continuous
    have hsupp : HasCompactSupport (fun v : Space d =>
        𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v) :=
      (hasCompactSupport_scalarCutoffComplex hB hχc).smul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hre : (∫ v : Space d,
      𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v).re =
      ∫ v : Space d,
        (𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  have hpoint : ∀ v : Space d,
      (𝐞 (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) • scalarCutoffComplex B χ v).re =
        Real.cos (X ⬝ᵥ WithLp.ofLp v) * scalarCutoff B χ (WithLp.ofLp v) := by
    intro v
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, scalarCutoffComplex]
    have hinner : 2 * π * (-inner ℝ v ((2 * π)⁻¹ • WithLp.toLp 2 X)) =
        -(X ⬝ᵥ WithLp.ofLp v) := by
      rw [inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
      field_simp [two_pi_pos.ne']
    rw [hinner, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.cos_neg]
  simp_rw [hpoint]
  have hmp : MeasurePreserving (WithLp.ofLp : Space d → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space d → Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
  exact (hmp.integral_comp hemb
    (fun θ : Fin d → ℝ => Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ)).symm

/-- `ψ` is smooth on `ℝ^d`. -/
theorem contDiff_scalarPsi {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ (⊤ : ℕ∞) (scalarPsi B χ) := by
  let gS : SchwartzMap (Space d) ℂ :=
    SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)
  have hfun : scalarPsi B χ = fun X : Fin d → ℝ =>
      ((2 * π) ^ d)⁻¹ *
        Complex.reCLM (gS ((2 * π)⁻¹ • (EuclideanSpace.equiv (Fin d) ℝ).symm X)) := by
    funext X
    rw [scalarPsi_eq_fourier_re hB hχ hχc]
    have hcoe : ⇑gS = 𝓕 (scalarCutoffComplex B χ) := by
      change ⇑(SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)) = _
      rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      rfl
    rw [hcoe]
    rfl
  rw [hfun]
  exact contDiff_const.mul
    (Complex.reCLM.contDiff.comp
      ((gS.smooth ⊤).comp
        (((EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff).const_smul (2 * π)⁻¹)))

/-- Rapid decay of `ψ`: for every `N : ℕ` there exists `C ≥ 0` such that
`|ψ X| ≤ C / (1 + ‖X‖)^N` for all `X ∈ ℝ^d`. -/
theorem exists_abs_scalarPsi_le_div_pow {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (N : ℕ) :
    ∃ C ≥ 0, ∀ X : Fin d → ℝ, |scalarPsi B χ X| ≤ C / (1 + ‖X‖) ^ N := by
  let gS : SchwartzMap (Space d) ℂ :=
    SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)
  obtain ⟨C₀, hC₀⟩ := gS.decay' 0 0
  obtain ⟨C₁, hC₁⟩ := gS.decay' N 0
  have hC₀' : ∀ w : Space d, ‖gS w‖ ≤ C₀ := fun w => by
    have h := hC₀ w
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h
    exact h
  have hC₁' : ∀ w : Space d, ‖w‖ ^ N * ‖gS w‖ ≤ C₁ := fun w => by
    have h := hC₁ w
    simp only [norm_iteratedFDeriv_zero] at h
    exact h
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀' 0)
  have hC₁_nn : 0 ≤ C₁ := by
    have := hC₁' 0
    have hnn : 0 ≤ ‖(0 : Space d)‖ ^ N * ‖gS 0‖ := by positivity
    exact hnn.trans this
  set C := ((2 * π) ^ d)⁻¹ * (4 * π) ^ N * (C₀ + C₁)
  refine ⟨C, by positivity, fun X => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  set w : Space d := (2 * π)⁻¹ • WithLp.toLp 2 X
  have hpsi : |scalarPsi B χ X| ≤ ((2 * π) ^ d)⁻¹ * ‖gS w‖ := by
    rw [scalarPsi_eq_fourier_re hB hχ hχc, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((2 * π) ^ d)⁻¹)]
    have hcoe : ⇑gS = 𝓕 (scalarCutoffComplex B χ) := by
      change ⇑(SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)) = _
      rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
      rfl
    rw [← hcoe]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
  have hnorm_le : ‖X‖ ≤ ‖WithLp.toLp 2 X‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    exact PiLp.norm_apply_le (WithLp.toLp 2 X) i
  have hw_norm : ‖X‖ ≤ (2 * π) * ‖w‖ := by
    have hw : ‖w‖ = (2 * π)⁻¹ * ‖WithLp.toLp 2 X‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    rw [hw]
    calc ‖X‖ ≤ ‖WithLp.toLp 2 X‖ := hnorm_le
      _ = (2 * π) * ((2 * π)⁻¹ * ‖WithLp.toLp 2 X‖) := by field_simp [two_pi_pos.ne']
  have h1X : 1 + ‖X‖ ≤ (2 * π) * (1 + ‖w‖) := by
    have h2pi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
    linarith
  have hpow : (1 + ‖w‖) ^ N ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
    rcases le_total ‖w‖ 1 with hle | hge
    · calc (1 + ‖w‖) ^ N ≤ (1 + 1) ^ N := by gcongr
        _ = 2 ^ N * 1 := by ring
        _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by
            gcongr
            linarith [pow_nonneg (norm_nonneg w) N]
    · calc (1 + ‖w‖) ^ N ≤ (‖w‖ + ‖w‖) ^ N := by gcongr
        _ = 2 ^ N * ‖w‖ ^ N := by ring
        _ ≤ 2 ^ N * (1 + ‖w‖ ^ N) := by gcongr; linarith
  calc |scalarPsi B χ X| * (1 + ‖X‖) ^ N
      ≤ (((2 * π) ^ d)⁻¹ * ‖gS w‖) * ((2 * π) * (1 + ‖w‖)) ^ N := by
        gcongr
    _ ≤ (((2 * π) ^ d)⁻¹ * ‖gS w‖) * ((2 * π) ^ N * (2 ^ N * (1 + ‖w‖ ^ N))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = ((2 * π) ^ d)⁻¹ * (4 * π) ^ N * (‖gS w‖ + ‖w‖ ^ N * ‖gS w‖) := by
        have h4 : (2 * π) ^ N * 2 ^ N = (4 * π) ^ N := by
          rw [← mul_pow]; congr 1; ring
        calc (((2 * π) ^ d)⁻¹ * ‖gS w‖) * ((2 * π) ^ N * (2 ^ N * (1 + ‖w‖ ^ N)))
            = ((2 * π) ^ d)⁻¹ * ((2 * π) ^ N * 2 ^ N) * (‖gS w‖ * (1 + ‖w‖ ^ N)) := by ring
          _ = ((2 * π) ^ d)⁻¹ * (4 * π) ^ N * (‖gS w‖ + ‖w‖ ^ N * ‖gS w‖) := by
              rw [h4]; ring
    _ ≤ ((2 * π) ^ d)⁻¹ * (4 * π) ^ N * (C₀ + C₁) := by
        gcongr
        · exact hC₀' w
        · exact hC₁' w

/-! ### Total mass `∫ ψ = 1` by Fourier inversion -/

/-- `ψ` is integrable on `ℝ^d`. -/
theorem integrable_scalarPsi {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    Integrable (scalarPsi B χ) volume := by
  let gS : SchwartzMap (Space d) ℂ :=
    SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)
  have hre : Integrable (fun w : Space d => (gS w).re) volume :=
    Complex.reCLM.integrable_comp (gS.integrable (μ := volume))
  have hsmul : Integrable (fun Y : Space d => (gS ((2 * π)⁻¹ • Y)).re) volume :=
    hre.comp_smul (inv_ne_zero two_pi_pos.ne')
  have hscaled : Integrable (fun Y : Space d => ((2 * π) ^ d)⁻¹ * (gS ((2 * π)⁻¹ • Y)).re) volume :=
    hsmul.const_mul _
  have hcoe : ⇑gS = 𝓕 (scalarCutoffComplex B χ) := by
    change ⇑(SchwartzMap.fourierTransformCLM ℂ (scalarCutoffSchwartz hB hχ hχc)) = _
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
    rfl
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin d → ℝ) → Space d) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin d → ℝ) → Space d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toHomeomorph.measurableEmbedding
  have hcomp := (hmp.integrable_comp_emb hemb).2 hscaled
  refine hcomp.congr (Eventually.of_forall fun X => ?_)
  rw [scalarPsi_eq_fourier_re hB hχ hχc, ← hcoe]
  rfl

/-- Total mass of `ψ`: `∫ ψ = χ 0`, proved by Fourier inversion at `0`. -/
theorem integral_scalarPsi {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) :
    ∫ X : Fin d → ℝ, scalarPsi B χ X = χ 0 := by
  let fS : SchwartzMap (Space d) ℂ := scalarCutoffSchwartz hB hχ hχc
  let gS : SchwartzMap (Space d) ℂ := SchwartzMap.fourierTransformCLM ℂ fS
  have hcoe : ⇑gS = 𝓕 (scalarCutoffComplex B χ) := by
    change ⇑(SchwartzMap.fourierTransformCLM ℂ fS) = _
    rw [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe]
    rfl
  have hf_int : Integrable (scalarCutoffComplex B χ) volume := fS.integrable (μ := volume)
  have hg_int : Integrable (𝓕 (scalarCutoffComplex B χ)) volume := by
    rw [← hcoe]
    exact gS.integrable (μ := volume)
  have hinv := hf_int.fourierInv_fourier_eq hg_int
    (contDiff_scalarCutoffComplex hχ).continuous.continuousAt (v := (0 : Space d))
  rw [Real.fourierInv_eq] at hinv
  have hzero : ∫ w : Space d, 𝓕 (scalarCutoffComplex B χ) w = (χ 0 : ℂ) := by
    simpa [scalarCutoffComplex, scalarCutoff_zero] using hinv
  have hre : ∫ w : Space d, (𝓕 (scalarCutoffComplex B χ) w).re = χ 0 := by
    have := Complex.reCLM.integral_comp_comm hg_int
    change ∫ w : Space d, (𝓕 (scalarCutoffComplex B χ) w).re =
      (∫ w : Space d, 𝓕 (scalarCutoffComplex B χ) w).re at this
    rw [this, hzero, Complex.ofReal_re]
  have hmp : MeasurePreserving (WithLp.ofLp : Space d → Fin d → ℝ) volume volume :=
    PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding (WithLp.ofLp : Space d → Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hemb (scalarPsi B χ)]
  simp_rw [scalarPsi_eq_fourier_re hB hχ hχc]
  rw [integral_const_mul,
    Measure.integral_comp_smul volume
      (fun w : Space d => (𝓕 (scalarCutoffComplex B χ) w).re) (2 * π)⁻¹]
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos two_pi_pos d),
    smul_eq_mul, hre]
  field_simp [two_pi_pos.ne']

/-- When `χ 0 = 1`, `∫ ψ = 1`. -/
theorem integral_scalarPsi_eq_one {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ) (hχ0 : χ 0 = 1) :
    ∫ X : Fin d → ℝ, scalarPsi B χ X = 1 := by
  rw [integral_scalarPsi hB hχ hχc, hχ0]

/-- For the canonical cutoff profile `scalarCutoffProfile hB`, `∫ ψ = 1`. -/
theorem integral_scalarPsi_profile {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ∫ X : Fin d → ℝ, scalarPsi B (scalarCutoffProfile hB) X = 1 :=
  integral_scalarPsi_eq_one hB (contDiff_scalarCutoffProfile hB)
    (hasCompactSupport_scalarCutoffProfile hB) (scalarCutoffProfile_zero hB)

/-! ### Regularity and PDE for `H₀` -/

/-- The continuous linear functional `v ↦ v ⬝ᵥ θ` on `Fin d → ℝ`. -/
noncomputable def dotProductCLM (θ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin d, θ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i

@[simp]
theorem dotProductCLM_apply (θ v : Fin d → ℝ) : dotProductCLM θ v = v ⬝ᵥ θ := by
  simp only [dotProductCLM, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem norm_dotProductCLM_le (θ : Fin d → ℝ) : ‖dotProductCLM θ‖ ≤ (d : ℝ) * ‖θ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [dotProductCLM_apply, Real.norm_eq_abs, dotProduct]
  calc |∑ i : Fin d, v i * θ i|
      ≤ ∑ i : Fin d, |v i * θ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ * ‖θ‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm θ i) (abs_nonneg _) (norm_nonneg _)
    _ = (d : ℝ) * ‖θ‖ * ‖v‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

theorem abs_dotProduct_le_dim_mul_norm (v θ : Fin d → ℝ) : |v ⬝ᵥ θ| ≤ (d : ℝ) * ‖v‖ * ‖θ‖ := by
  have h := (dotProductCLM θ).le_opNorm v
  rw [dotProductCLM_apply, Real.norm_eq_abs] at h
  calc |v ⬝ᵥ θ| ≤ ‖dotProductCLM θ‖ * ‖v‖ := h
    _ ≤ (d : ℝ) * ‖θ‖ * ‖v‖ := mul_le_mul_of_nonneg_right (norm_dotProductCLM_le θ) (norm_nonneg v)
    _ = (d : ℝ) * ‖v‖ * ‖θ‖ := by ring

theorem abs_cos_sub_one_le (t : ℝ) : |Real.cos t - 1| ≤ t ^ 2 / 2 := by
  have h1 : Real.cos t - 1 = -(2 * Real.sin (t / 2) ^ 2) := by
    have h := Real.cos_two_mul' (t / 2)
    have ht : 2 * (t / 2) = t := by ring
    rw [ht] at h
    have hsq : Real.cos (t / 2) ^ 2 = 1 - Real.sin (t / 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    linarith
  rw [h1, abs_neg, abs_mul, abs_of_pos two_pos, abs_pow]
  have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
  have hsq : |Real.sin (t / 2)| ^ 2 ≤ (t / 2) ^ 2 := by
    calc |Real.sin (t / 2)| ^ 2 ≤ |t / 2| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsin 2
      _ = (t / 2) ^ 2 := sq_abs _
  linarith

theorem continuous_dotProductCLM : Continuous (dotProductCLM (d := d)) := by
  unfold dotProductCLM
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem hasFDerivAt_dotProduct_left (X θ : Fin d → ℝ) :
    HasFDerivAt (fun Y : Fin d → ℝ => Y ⬝ᵥ θ) (dotProductCLM θ) X := by
  have hfun : (fun Y : Fin d → ℝ => Y ⬝ᵥ θ) = ⇑(dotProductCLM θ) :=
    funext fun Y => (dotProductCLM_apply θ Y).symm
  rw [hfun]
  exact (dotProductCLM θ).hasFDerivAt

theorem continuous_dotProduct_right (X : Fin d → ℝ) :
    Continuous (fun θ : Fin d → ℝ => X ⬝ᵥ θ) := by
  have hfun : (fun θ : Fin d → ℝ => X ⬝ᵥ θ) = ⇑(dotProductCLM X) :=
    funext fun θ => by rw [dotProductCLM_apply, dotProduct_comm]
  rw [hfun]
  exact (dotProductCLM X).continuous

/-- The integrand of `H₀`: `(cos (X · θ) - 1) ρ θ / p θ`. -/
noncomputable def scalarH0Integrand (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (X θ : Fin d → ℝ) : ℝ :=
  (Real.cos (X ⬝ᵥ θ) - 1) * scalarCutoff B χ θ / scalarQuadForm B θ

/-- First `X`-derivative of `scalarH0Integrand`. -/
noncomputable def scalarH0IntegrandDeriv1 (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (X θ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] ℝ :=
  (-Real.sin (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) • dotProductCLM θ

/-- Second `X`-derivative of `scalarH0Integrand`. -/
noncomputable def scalarH0IntegrandDeriv2 (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (X θ : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ :=
  (-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) •
    (dotProductCLM θ).smulRight (dotProductCLM θ)

theorem hasFDerivAt_scalarH0Integrand (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (X θ : Fin d → ℝ) :
    HasFDerivAt (fun Y => scalarH0Integrand B χ Y θ)
      (scalarH0IntegrandDeriv1 B χ X θ) X := by
  have hdot := hasFDerivAt_dotProduct_left X θ
  have hcos := ((Real.hasDerivAt_cos (X ⬝ᵥ θ)).comp_hasFDerivAt X hdot).sub_const 1
  have hmul := (hcos.mul_const (scalarCutoff B χ θ)).mul_const (scalarQuadForm B θ)⁻¹
  have hfun : (fun Y => scalarH0Integrand B χ Y θ) =
      fun Y => (Real.cos (Y ⬝ᵥ θ) - 1) * scalarCutoff B χ θ * (scalarQuadForm B θ)⁻¹ :=
    funext fun Y => div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v
  simp only [scalarH0IntegrandDeriv1, smul_apply, dotProductCLM_apply, smul_eq_mul, div_eq_mul_inv]
  ring

theorem hasFDerivAt_scalarH0IntegrandDeriv1 (B : Matrix (Fin d) (Fin d) ℝ) (χ : ℝ → ℝ)
    (X θ : Fin d → ℝ) :
    HasFDerivAt (fun Y => scalarH0IntegrandDeriv1 B χ Y θ)
      (scalarH0IntegrandDeriv2 B χ X θ) X := by
  have hdot := hasFDerivAt_dotProduct_left X θ
  have hsin : HasFDerivAt (fun Y : Fin d → ℝ => -Real.sin (Y ⬝ᵥ θ))
      ((-Real.cos (X ⬝ᵥ θ)) • dotProductCLM θ) X := by
    refine ((Real.hasDerivAt_sin (X ⬝ᵥ θ)).comp_hasFDerivAt X hdot).neg.congr_fderiv ?_
    ext v
    simp
  have hscal : HasFDerivAt
      (fun Y : Fin d → ℝ => -Real.sin (Y ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ)
      ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) • dotProductCLM θ) X := by
    have hfun :
        (fun Y : Fin d → ℝ => -Real.sin (Y ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) =
        fun Y => -Real.sin (Y ⬝ᵥ θ) * scalarCutoff B χ θ * (scalarQuadForm B θ)⁻¹ :=
      funext fun Y => div_eq_mul_inv _ _
    rw [hfun]
    refine ((hsin.mul_const (scalarCutoff B χ θ)).mul_const (scalarQuadForm B θ)⁻¹).congr_fderiv ?_
    ext v
    simp only [smul_apply, dotProductCLM_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hsmul := hscal.smul_const (dotProductCLM θ)
  refine hsmul.congr_fderiv ?_
  ext v w
  simp only [scalarH0IntegrandDeriv2, smul_apply, ContinuousLinearMap.smulRight_apply,
    dotProductCLM_apply, smul_eq_mul]
  ring

theorem norm_scalarH0Integrand_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {m : ℝ} (hm : 0 < m) (hcoerc : ∀ θ : Fin d → ℝ, m * ‖θ‖ ^ 2 ≤ scalarQuadForm B θ)
    (χ : ℝ → ℝ) (X θ : Fin d → ℝ) :
    ‖scalarH0Integrand B χ X θ‖ ≤
      ((d : ℝ) ^ 2 / (2 * m)) * ‖X‖ ^ 2 * |scalarCutoff B χ θ| := by
  by_cases hθ : θ = 0
  · simp only [scalarH0Integrand, hθ, scalarQuadForm_zero, div_zero, norm_zero]
    positivity
  · have hp : 0 < scalarQuadForm B θ := scalarQuadForm_pos hB hθ
    have hnorm : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    rw [scalarH0Integrand, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hp]
    have hcos : |Real.cos (X ⬝ᵥ θ) - 1| ≤ ((d : ℝ) * ‖X‖ * ‖θ‖) ^ 2 / 2 := by
      refine (abs_cos_sub_one_le _).trans ?_
      have hdot := abs_dotProduct_le_dim_mul_norm X θ
      have hsq : (X ⬝ᵥ θ) ^ 2 ≤ ((d : ℝ) * ‖X‖ * ‖θ‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdot 2
      linarith
    have h1 : |Real.cos (X ⬝ᵥ θ) - 1| * |scalarCutoff B χ θ| / scalarQuadForm B θ ≤
        (((d : ℝ) * ‖X‖ * ‖θ‖) ^ 2 / 2) * |scalarCutoff B χ θ| / (m * ‖θ‖ ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hcos (abs_nonneg _))
        (by positivity) (hcoerc θ)
    refine h1.trans_eq ?_
    field_simp [hm.ne', hnorm.ne']

theorem norm_scalarH0IntegrandDeriv1_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {m : ℝ} (hm : 0 < m) (hcoerc : ∀ θ : Fin d → ℝ, m * ‖θ‖ ^ 2 ≤ scalarQuadForm B θ)
    (χ : ℝ → ℝ) (X θ : Fin d → ℝ) :
    ‖scalarH0IntegrandDeriv1 B χ X θ‖ ≤
      ((d : ℝ) ^ 2 / m) * ‖X‖ * |scalarCutoff B χ θ| := by
  by_cases hθ : θ = 0
  · simp only [scalarH0IntegrandDeriv1, hθ, scalarQuadForm_zero, div_zero, zero_smul, norm_zero]
    positivity
  · have hp : 0 < scalarQuadForm B θ := scalarQuadForm_pos hB hθ
    have hnorm : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    rw [scalarH0IntegrandDeriv1, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos hp]
    have hsin : |Real.sin (X ⬝ᵥ θ)| ≤ (d : ℝ) * ‖X‖ * ‖θ‖ :=
      Real.abs_sin_le_abs.trans (abs_dotProduct_le_dim_mul_norm X θ)
    have hdiv : |Real.sin (X ⬝ᵥ θ)| * |scalarCutoff B χ θ| / scalarQuadForm B θ ≤
        ((d : ℝ) * ‖X‖ * ‖θ‖) * |scalarCutoff B χ θ| / (m * ‖θ‖ ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right hsin (abs_nonneg _))
        (by positivity) (hcoerc θ)
    have h1 : |Real.sin (X ⬝ᵥ θ)| * |scalarCutoff B χ θ| / scalarQuadForm B θ * ‖dotProductCLM θ‖ ≤
        ((d : ℝ) * ‖X‖ * ‖θ‖) * |scalarCutoff B χ θ| / (m * ‖θ‖ ^ 2) * ((d : ℝ) * ‖θ‖) :=
      mul_le_mul hdiv (norm_dotProductCLM_le θ) (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    field_simp [hm.ne', hnorm.ne']

theorem norm_scalarH0IntegrandDeriv2_le {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {m : ℝ} (hm : 0 < m) (hcoerc : ∀ θ : Fin d → ℝ, m * ‖θ‖ ^ 2 ≤ scalarQuadForm B θ)
    (χ : ℝ → ℝ) (X θ : Fin d → ℝ) :
    ‖scalarH0IntegrandDeriv2 B χ X θ‖ ≤
      ((d : ℝ) ^ 2 / m) * |scalarCutoff B χ θ| := by
  by_cases hθ : θ = 0
  · simp only [scalarH0IntegrandDeriv2, hθ, scalarQuadForm_zero, div_zero, zero_smul, norm_zero]
    positivity
  · have hp : 0 < scalarQuadForm B θ := scalarQuadForm_pos hB hθ
    have hnorm : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    rw [scalarH0IntegrandDeriv2, norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_neg,
      abs_of_pos hp]
    have hsmul : ‖(dotProductCLM θ).smulRight (dotProductCLM θ)‖ ≤ ((d : ℝ) * ‖θ‖) ^ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      calc |dotProductCLM θ v| * ‖dotProductCLM θ‖
          ≤ ((d : ℝ) * ‖θ‖ * ‖v‖) * ((d : ℝ) * ‖θ‖) := by
            refine mul_le_mul ?_ (norm_dotProductCLM_le θ) (norm_nonneg _) (by positivity)
            exact ((dotProductCLM θ).le_opNorm v).trans
              (mul_le_mul_of_nonneg_right (norm_dotProductCLM_le θ) (norm_nonneg v))
        _ = ((d : ℝ) * ‖θ‖) ^ 2 * ‖v‖ := by ring
    have hdiv : |Real.cos (X ⬝ᵥ θ)| * |scalarCutoff B χ θ| / scalarQuadForm B θ ≤
        1 * |scalarCutoff B χ θ| / (m * ‖θ‖ ^ 2) :=
      div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
        (by positivity) (hcoerc θ)
    have h1 : |Real.cos (X ⬝ᵥ θ)| * |scalarCutoff B χ θ| / scalarQuadForm B θ *
        ‖(dotProductCLM θ).smulRight (dotProductCLM θ)‖ ≤
        1 * |scalarCutoff B χ θ| / (m * ‖θ‖ ^ 2) * ((d : ℝ) * ‖θ‖) ^ 2 :=
      mul_le_mul hdiv hsmul (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    field_simp [hm.ne', hnorm.ne']

theorem integrable_abs_scalarCutoff {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    Integrable (fun θ : Fin d → ℝ => |scalarCutoff B χ θ|) volume := by
  have hcont : Continuous (fun θ : Fin d → ℝ => |scalarCutoff B χ θ|) :=
    (hχ.comp (continuous_scalarQuadForm B)).abs
  have hsupp : HasCompactSupport (fun θ : Fin d → ℝ => |scalarCutoff B χ θ|) :=
    (hasCompactSupport_scalarCutoff hB hχc).comp_left abs_zero
  exact hcont.integrable_of_hasCompactSupport hsupp

theorem aestronglyMeasurable_scalarH0Integrand {B : Matrix (Fin d) (Fin d) ℝ}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (X : Fin d → ℝ) :
    AEStronglyMeasurable (scalarH0Integrand B χ X) volume := by
  have hmeas : Measurable (scalarH0Integrand B χ X) := by
    unfold scalarH0Integrand
    exact (((Real.continuous_cos.comp (continuous_dotProduct_right X)).sub continuous_const).mul
      (hχ.comp (continuous_scalarQuadForm B))).measurable.div
      (continuous_scalarQuadForm B).measurable
  exact hmeas.aestronglyMeasurable

theorem aestronglyMeasurable_scalarH0IntegrandDeriv1 {B : Matrix (Fin d) (Fin d) ℝ}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (X : Fin d → ℝ) :
    AEStronglyMeasurable (scalarH0IntegrandDeriv1 B χ X) volume := by
  have hmeas : Measurable (scalarH0IntegrandDeriv1 B χ X) := by
    unfold scalarH0IntegrandDeriv1
    exact (((Real.continuous_sin.comp (continuous_dotProduct_right X)).neg.mul
      (hχ.comp (continuous_scalarQuadForm B))).measurable.div
      (continuous_scalarQuadForm B).measurable).smul continuous_dotProductCLM.measurable
  exact hmeas.aestronglyMeasurable

theorem aestronglyMeasurable_scalarH0IntegrandDeriv2 {B : Matrix (Fin d) (Fin d) ℝ}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (X : Fin d → ℝ) :
    AEStronglyMeasurable (scalarH0IntegrandDeriv2 B χ X) volume := by
  have hmeas : Measurable (scalarH0IntegrandDeriv2 B χ X) := by
    unfold scalarH0IntegrandDeriv2
    have hbil : Continuous fun θ : Fin d → ℝ => (dotProductCLM θ).smulRight (dotProductCLM θ) := by
      have h1 : Continuous (fun p : ((Fin d → ℝ) →L[ℝ] ℝ) × ((Fin d → ℝ) →L[ℝ] ℝ) =>
          p.1.smulRight p.2) :=
        (ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ)
          ((Fin d → ℝ) →L[ℝ] ℝ)).isBoundedBilinearMap.continuous
      exact h1.comp (continuous_dotProductCLM.prodMk continuous_dotProductCLM)
    exact (((Real.continuous_cos.comp (continuous_dotProduct_right X)).neg.mul
      (hχ.comp (continuous_scalarQuadForm B))).measurable.div
      (continuous_scalarQuadForm B).measurable).smul hbil.measurable
  exact hmeas.aestronglyMeasurable

theorem integrable_scalarH0Integrand {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    Integrable (scalarH0Integrand B χ X) volume := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  refine ((integrable_abs_scalarCutoff hB hχ hχc).const_mul
    (((d : ℝ) ^ 2 / (2 * m)) * ‖X‖ ^ 2)).mono'
    (aestronglyMeasurable_scalarH0Integrand hχ X) (Eventually.of_forall fun θ => ?_)
  exact norm_scalarH0Integrand_le hB hm hcoerc χ X θ

theorem integrable_scalarH0IntegrandDeriv1 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    Integrable (scalarH0IntegrandDeriv1 B χ X) volume := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  refine ((integrable_abs_scalarCutoff hB hχ hχc).const_mul
    (((d : ℝ) ^ 2 / m) * ‖X‖)).mono'
    (aestronglyMeasurable_scalarH0IntegrandDeriv1 hχ X) (Eventually.of_forall fun θ => ?_)
  exact norm_scalarH0IntegrandDeriv1_le hB hm hcoerc χ X θ

theorem integrable_scalarH0IntegrandDeriv2 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    Integrable (scalarH0IntegrandDeriv2 B χ X) volume := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  refine ((integrable_abs_scalarCutoff hB hχ hχc).const_mul ((d : ℝ) ^ 2 / m)).mono'
    (aestronglyMeasurable_scalarH0IntegrandDeriv2 hχ X) (Eventually.of_forall fun θ => ?_)
  exact norm_scalarH0IntegrandDeriv2_le hB hm hcoerc χ X θ

/-- First Fréchet derivative of `H₀`, obtained by differentiating under the integral sign. -/
theorem hasFDerivAt_scalarH0 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    HasFDerivAt (scalarH0 B χ)
      (((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv1 B χ X θ) X := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := X)
    (F := scalarH0Integrand B χ) (F' := scalarH0IntegrandDeriv1 B χ)
    (bound := fun θ => ((d : ℝ) ^ 2 / m) * (‖X‖ + 1) * |scalarCutoff B χ θ|)
    (Metric.ball_mem_nhds X zero_lt_one)
    (Eventually.of_forall fun Y => aestronglyMeasurable_scalarH0Integrand hχ Y)
    (integrable_scalarH0Integrand hB hχ hχc X)
    (aestronglyMeasurable_scalarH0IntegrandDeriv1 hχ X)
    (Eventually.of_forall fun θ Y hY => by
      have hnorm : ‖Y‖ ≤ ‖X‖ + 1 := by
        rw [mem_ball_iff_norm] at hY
        calc ‖Y‖ = ‖(Y - X) + X‖ := by abel_nf
          _ ≤ ‖Y - X‖ + ‖X‖ := norm_add_le _ _
          _ ≤ 1 + ‖X‖ := by linarith
          _ = ‖X‖ + 1 := by ring
      exact (norm_scalarH0IntegrandDeriv1_le hB hm hcoerc χ Y θ).trans (by gcongr))
    ((integrable_abs_scalarCutoff hB hχ hχc).const_mul (((d : ℝ) ^ 2 / m) * (‖X‖ + 1)))
    (Eventually.of_forall fun θ Y _ => hasFDerivAt_scalarH0Integrand B χ Y θ)
  have hmul := hmain.const_mul (((2 * π) ^ d)⁻¹)
  exact hmul

theorem fderiv_scalarH0 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    fderiv ℝ (scalarH0 B χ) X =
      ((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv1 B χ X θ :=
  (hasFDerivAt_scalarH0 hB hχ hχc X).fderiv

/-- Second Fréchet derivative of `H₀`, obtained by differentiating under the integral sign. -/
theorem hasFDerivAt_fderiv_scalarH0 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    HasFDerivAt (fderiv ℝ (scalarH0 B χ))
      (((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv2 B χ X θ) X := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (x₀ := X)
    (F := scalarH0IntegrandDeriv1 B χ) (F' := scalarH0IntegrandDeriv2 B χ)
    (bound := fun θ => ((d : ℝ) ^ 2 / m) * |scalarCutoff B χ θ|)
    (Metric.ball_mem_nhds X zero_lt_one)
    (Eventually.of_forall fun Y => aestronglyMeasurable_scalarH0IntegrandDeriv1 hχ Y)
    (integrable_scalarH0IntegrandDeriv1 hB hχ hχc X)
    (aestronglyMeasurable_scalarH0IntegrandDeriv2 hχ X)
    (Eventually.of_forall fun θ Y _ => norm_scalarH0IntegrandDeriv2_le hB hm hcoerc χ Y θ)
    ((integrable_abs_scalarCutoff hB hχ hχc).const_mul ((d : ℝ) ^ 2 / m))
    (Eventually.of_forall fun θ Y _ => hasFDerivAt_scalarH0IntegrandDeriv1 B χ Y θ)
  have hfun : fderiv ℝ (scalarH0 B χ) =
      fun Y => ((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv1 B χ Y θ :=
    funext (fderiv_scalarH0 hB hχ hχc)
  rw [hfun]
  exact hmain.const_smul (((2 * π) ^ d)⁻¹)

theorem fderiv_fderiv_scalarH0 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) (X : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (scalarH0 B χ)) X =
      ((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv2 B χ X θ :=
  (hasFDerivAt_fderiv_scalarH0 hB hχ hχc X).fderiv

/-- `H₀` is `C²` on `ℝ^d`. -/
theorem contDiff_two_scalarH0 {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    ContDiff ℝ 2 (scalarH0 B χ) := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_le_scalarQuadForm hB
  have hcont2 : Continuous (fderiv ℝ (fderiv ℝ (scalarH0 B χ))) := by
    rw [show fderiv ℝ (fderiv ℝ (scalarH0 B χ)) =
        fun X => ((2 * π) ^ d)⁻¹ • ∫ θ : Fin d → ℝ, scalarH0IntegrandDeriv2 B χ X θ from
      funext (fderiv_fderiv_scalarH0 hB hχ hχc)]
    refine Continuous.const_smul ?_ (((2 * π) ^ d)⁻¹)
    refine continuous_of_dominated
      (F := scalarH0IntegrandDeriv2 B χ)
      (bound := fun θ => ((d : ℝ) ^ 2 / m) * |scalarCutoff B χ θ|)
      (fun X => aestronglyMeasurable_scalarH0IntegrandDeriv2 hχ X)
      (fun X => Eventually.of_forall fun θ => norm_scalarH0IntegrandDeriv2_le hB hm hcoerc χ X θ)
      ((integrable_abs_scalarCutoff hB hχ hχc).const_mul ((d : ℝ) ^ 2 / m))
      (Eventually.of_forall fun θ => ?_)
    unfold scalarH0IntegrandDeriv2
    have hdot : Continuous (fun X : Fin d → ℝ => X ⬝ᵥ θ) :=
      continuous_iff_continuousAt.2 fun X => (hasFDerivAt_dotProduct_left X θ).continuousAt
    exact (((Real.continuous_cos.comp hdot).neg.mul continuous_const).div_const _).smul
      continuous_const
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun X => (hasFDerivAt_scalarH0 hB hχ hχc X).differentiableAt,
    fun h => absurd h (by simp), ?_⟩
  rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_fderiv]
  exact ⟨fun X => (hasFDerivAt_fderiv_scalarH0 hB hχ hχc X).differentiableAt,
    fun h => absurd h (by simp), contDiff_zero.2 hcont2⟩

/-- The second partial derivative `∂ᵢ ∂ⱼ H₀(X)` as an integral. -/
theorem fderiv_fderiv_scalarH0_apply {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (X v w : Fin d → ℝ) :
    fderiv ℝ (fderiv ℝ (scalarH0 B χ)) X v w =
      ((2 * π) ^ d)⁻¹ * ∫ θ : Fin d → ℝ,
        (-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (v ⬝ᵥ θ) * (w ⬝ᵥ θ) := by
  have hint := integrable_scalarH0IntegrandDeriv2 hB hχ hχc X
  rw [fderiv_fderiv_scalarH0 hB hχ hχc, smul_apply, smul_apply, smul_eq_mul]
  congr 1
  have h1 := ContinuousLinearMap.integral_apply hint v
  have h2 := ContinuousLinearMap.integral_apply
    ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) v).integrable_comp hint) w
  simp only [ContinuousLinearMap.apply_apply] at h2
  rw [h1, h2]
  refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
  simp only [scalarH0IntegrandDeriv2, smul_apply, ContinuousLinearMap.smulRight_apply,
    dotProductCLM_apply, smul_eq_mul]
  ring

/-- The PDE `-(B : D² H₀) = ψ` in coordinates. -/
theorem neg_sum_mul_fderiv_fderiv_scalarH0 (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (X : Fin d → ℝ) :
    -(∑ i : Fin d, ∑ j : Fin d,
        B i j * fderiv ℝ (fderiv ℝ (scalarH0 B χ)) X (Pi.single i 1) (Pi.single j 1)) =
      scalarPsi B χ X := by
  have hterm : ∀ i j : Fin d,
      Integrable (fun θ : Fin d → ℝ =>
        B i j * ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ))) volume := by
    intro i j
    have hint := integrable_scalarH0IntegrandDeriv2 hB hχ hχc X
    have h1 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).integrable_comp
      ((ContinuousLinearMap.apply ℝ ((Fin d → ℝ) →L[ℝ] ℝ) (Pi.single i (1 : ℝ))).integrable_comp
        hint)
    refine (h1.const_mul (B i j)).congr (Eventually.of_forall fun θ => ?_)
    simp only [ContinuousLinearMap.apply_apply, scalarH0IntegrandDeriv2,
      smul_apply, ContinuousLinearMap.smulRight_apply, dotProductCLM_apply, smul_eq_mul]
    ring
  have hstep : ∀ i j : Fin d,
      B i j * fderiv ℝ (fderiv ℝ (scalarH0 B χ)) X (Pi.single i 1) (Pi.single j 1) =
      ((2 * π) ^ d)⁻¹ * ∫ θ : Fin d → ℝ, B i j *
        ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) := fun i j => by
    rw [fderiv_fderiv_scalarH0_apply hB hχ hχc, ← mul_assoc, mul_comm (B i j), mul_assoc,
      ← integral_const_mul]
  simp_rw [hstep, ← Finset.mul_sum]
  rw [show -(((2 * π) ^ d)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
      ∫ θ : Fin d → ℝ, B i j *
        ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ))) =
      ((2 * π) ^ d)⁻¹ * -(∑ i : Fin d, ∑ j : Fin d,
        ∫ θ : Fin d → ℝ, B i j *
          ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
            (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ))) by ring]
  unfold scalarPsi
  congr 1
  have hsum : ∑ i : Fin d, ∑ j : Fin d,
      ∫ θ : Fin d → ℝ, B i j *
        ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) =
      ∫ θ : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, B i j *
        ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
          (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) := by
    calc ∑ i : Fin d, ∑ j : Fin d,
          ∫ θ : Fin d → ℝ, B i j *
            ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
              (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ))
        = ∑ i : Fin d, ∫ θ : Fin d → ℝ, ∑ j : Fin d, B i j *
            ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
              (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) :=
          Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hterm i j).symm
      _ = ∫ θ : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, B i j *
            ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
              (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) :=
          (integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j).symm
  rw [hsum, ← integral_neg]
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    exact measure_singleton (0 : Fin d → ℝ)
  refine integral_congr_ae ?_
  filter_upwards [hne] with θ hθ
  have hp : scalarQuadForm B θ ≠ 0 := (scalarQuadForm_pos hB hθ).ne'
  have hquad : ∑ i : Fin d, ∑ j : Fin d, B i j * (θ i * θ j) = scalarQuadForm B θ := by
    simp only [scalarQuadForm, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsimp : ∑ i : Fin d, ∑ j : Fin d, B i j *
      ((-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
        (Pi.single i (1 : ℝ) ⬝ᵥ θ) * (Pi.single j (1 : ℝ) ⬝ᵥ θ)) =
      (-Real.cos (X ⬝ᵥ θ) * scalarCutoff B χ θ / scalarQuadForm B θ) *
        scalarQuadForm B θ := by
    rw [← hquad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [single_dotProduct, one_mul]
    ring
  rw [hsimp, div_mul_cancel₀ _ hp]
  ring

/-- The PDE `-(tr (B · D² H₀)) = ψ` in matrix trace form. -/
theorem neg_trace_mul_hessian_scalarH0 (hd : 1 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (X : Fin d → ℝ) :
    -Matrix.trace (B * Matrix.of fun i j : Fin d =>
        fderiv ℝ (fderiv ℝ (scalarH0 B χ)) X (Pi.single i 1) (Pi.single j 1)) =
      scalarPsi B χ X := by
  have hsymm : B.IsSymm := by
    ext i j
    have h := hB.isHermitian.apply i j
    simpa using h
  rw [← neg_sum_mul_fderiv_fderiv_scalarH0 hd hB hχ hχc X]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm.apply i j]

end RandomSandpile
