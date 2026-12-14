import SandpilePercolationBall.Continuum.LaplacianCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# `L²` bounds for the Hessian

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and let
`(eᵢ)` be an orthonormal basis of `E`. Write `∂ᵢ∂ⱼv = D²v(eᵢ, eⱼ)` for the second derivatives of a
function `v : E → ℝ`. This file proves the two elementary `L²` estimates for the Hessian which
replace the Calderón–Zygmund theory.

* `integral_sum_sq_secondDeriv_eq`: for `u` of class `C³` with compact support,
  `∑ᵢⱼ ∫ (∂ᵢ∂ⱼu)² = ∫ (Δu)²`.
* `interior_hessian_L2_le`: there is a constant `C`, depending only on `E`, such that for every
  `v` of class `C³`, every ball `B_ρ(X₀)` and every linear form `A`,
  `∫_{B_ρ(X₀)} ∑ᵢⱼ (∂ᵢ∂ⱼv)² ≤ C (∫_{B_{2ρ}(X₀)} (Δv)² + ρ⁻² ∫_{B_{2ρ}(X₀)} ‖Dv - A‖²)`.

## Proof

Both statements rest on the following identity, obtained by two integrations by parts: for `v` of
class `C³`, a weight `φ` of class `C¹` with compact support, a linear form `A`, two vectors
`p, q`, and `w = Dv(p) - A(p)`,
`∫ φ (∂ₚ∂_q v)² = ∫ (∂ₚφ w ∂_q∂_q v + φ ∂ₚ∂ₚv ∂_q∂_q v - ∂_qφ ∂ₚ∂_q v w)`
(`integral_mul_sq_fderiv_fderiv_eq`). Integrate by parts first in the direction `q`, writing
`∂ₚ∂_q v = ∂_q w`, then in the direction `p`, using the symmetry `∂_q∂ₚ∂_q v = ∂ₚ∂_q∂_q v` of
third derivatives. The unweighted version (`φ = 1`, `A = 0`, `u` with compact support) reads
`∫ (∂ₚ∂_q u)² = ∫ ∂ₚ∂ₚu ∂_q∂_q u`, and summing over an orthonormal basis gives the first statement.

For the second one take `φ = χ²` with a cutoff `χ` equal to `1` on `B_ρ(X₀)`, supported in
`B_{2ρ}(X₀)`, with `|Dχ| ≤ K / ρ`. Summing the identity over `p = eᵢ`, `q = eⱼ`, the cross terms
are bounded by Young's and Cauchy–Schwarz' inequalities by
`½ χ² |D²v|² + 2 χ² (Δv)² + 3 |Dχ|² |Dv - A|²` (`sum_sum_weighted_le`); absorbing the first term
gives `∫ χ² |D²v|² ≤ 4 ∫ χ² (Δv)² + 6 ∫ |Dχ|² |Dv - A|²`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric

namespace SandpileBall

/-! ### An elementary inequality -/

/-- The pointwise inequality behind the interior Hessian estimate: for reals `c`, `aᵢ`, `gᵢ`,
`Hᵢⱼ` indexed by a finite type,
`∑ᵢⱼ (2c aᵢ gᵢ Hⱼⱼ + c² Hᵢᵢ Hⱼⱼ - 2c aⱼ Hᵢⱼ gᵢ)
  ≤ c² (½ ∑ᵢⱼ Hᵢⱼ² + 2 (∑ᵢ Hᵢᵢ)²) + 3 (∑ᵢ aᵢ²)(∑ᵢ gᵢ²)`. -/
theorem sum_sum_weighted_le {ι : Type*} [Fintype ι] (a g : ι → ℝ) (H : ι → ι → ℝ) (c : ℝ) :
    ∑ i, ∑ j, (2 * c * a i * g i * H j j + c * c * H i i * H j j - 2 * c * a j * H i j * g i) ≤
      c * c * (1 / 2 * ∑ i, ∑ j, H i j ^ 2 + 2 * (∑ i, H i i) ^ 2) +
        3 * ((∑ i, a i ^ 2) * ∑ i, g i ^ 2) := by
  set p := ∑ i, a i * g i
  set L := ∑ i, H i i
  set S := ∑ i, ∑ j, H i j ^ 2
  set P := (∑ i, a i ^ 2) * ∑ i, g i ^ 2
  have hsplit : ∑ i, ∑ j, (2 * c * a i * g i * H j j + c * c * H i i * H j j -
      2 * c * a j * H i j * g i) =
      (2 * c * p + c * c * L) * L + ∑ i, ∑ j, -(2 * c * a j * H i j * g i) := by
    have hX : ∑ i, (2 * c * a i * g i + c * c * H i i) = 2 * c * p + c * c * L := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hX, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hcross : ∑ i, ∑ j, -(2 * c * a j * H i j * g i) ≤ c * c * (1 / 2 * S) + 2 * P := by
    have hP : P = ∑ i, ∑ j, g i ^ 2 * a j ^ 2 := by
      rw [show P = (∑ i, a i ^ 2) * ∑ i, g i ^ 2 from rfl, mul_comm, Finset.sum_mul_sum]
    have hS : c * c * (1 / 2 * S) = ∑ i, ∑ j, c * c * (1 / 2) * H i j ^ 2 := by
      simp only [S, Finset.mul_sum, mul_assoc]
    rw [hP, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (c * H i j + 2 * a j * g i)]
  have hcs : p ^ 2 ≤ P := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a g
  rw [hsplit]
  nlinarith [sq_nonneg (c * L - p)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Symmetry of third derivatives -/

/-- Symmetry of third derivatives: `∂_z (D²v(u, w)) = ∂_u (D²v(z, w))` for `v` of class `C³`. -/
theorem fderiv_fderiv_fderiv_apply_comm {v : E → ℝ} (hv : ContDiff ℝ 3 v) (x u w z : E) :
    fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y u w) x z =
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y z w) x u := by
  have hv1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hg : ContDiff ℝ 2 fun y => fderiv ℝ v y w := hv1.clm_apply contDiff_const
  have hd : Differentiable ℝ (fderiv ℝ v) := hv1.differentiable (by norm_num)
  have hgd : Differentiable ℝ (fderiv ℝ fun y => fderiv ℝ v y w) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have key : ∀ a : E, (fun y => fderiv ℝ (fderiv ℝ v) y a w) =
      fun y => fderiv ℝ (fun y' => fderiv ℝ v y' w) y a :=
    fun a => funext fun y => (fderiv_fderiv_apply_eq (hd y) w a).symm
  rw [key u, key z, fderiv_fderiv_apply_eq (hgd x) u z, fderiv_fderiv_apply_eq (hgd x) z u]
  exact ContDiffAt.isSymmSndFDerivAt hg.contDiffAt (by simp) z u

variable [FiniteDimensional ℝ E]

/-! ### Cutoff functions -/

/-- **Cutoff functions with scale-invariant gradient bound.** There is `K ≥ 0` such that for
every ball `B_ρ(X₀)` there is a smooth `χ` with compact support, `0 ≤ χ ≤ 1`, `χ = 1` on
`B_ρ(X₀)`, `χ = Dχ = 0` outside `B_{2ρ}(X₀)`, and `‖Dχ‖ ≤ K / ρ`. -/
theorem exists_cutoff_norm_fderiv_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X₀ : E) {ρ : ℝ}, 0 < ρ → ∃ χ : E → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball X₀ ρ, χ x = 1) ∧
      (∀ x ∉ ball X₀ (2 * ρ), χ x = 0 ∧ fderiv ℝ χ x = 0) ∧
      ∀ x, ‖fderiv ℝ χ x‖ ≤ K / ρ := by
  obtain ⟨f, hfin, hfout⟩ : ∃ f : ContDiffBump (0 : E), f.rIn = 1 ∧ f.rOut = 3 / 2 :=
    ⟨⟨1, 3 / 2, one_pos, by norm_num⟩, rfl, rfl⟩
  obtain ⟨K, hK⟩ := ((f.contDiff (n := 1)).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support (f.hasCompactSupport.fderiv ℝ)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine ⟨K, hK0, fun X₀ ρ hρ => ?_⟩
  have hnorm : ∀ x : E, ‖ρ⁻¹ • (x - X₀)‖ = ‖x - X₀‖ / ρ := fun x => by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  set χ : E → ℝ := fun x => f (ρ⁻¹ • (x - X₀)) with hχ_def
  have hsupp : tsupport χ ⊆ closedBall X₀ (3 / 2 * ρ) := by
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    refine hx (f.zero_of_le_dist ?_)
    rw [dist_zero_right, hnorm, hfout, le_div_iff₀ hρ]
    exact (not_le.mp h).le
  refine ⟨χ, f.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹),
    (isCompact_closedBall X₀ _).of_isClosed_subset (isClosed_tsupport _) hsupp,
    fun x => ⟨f.nonneg, f.le_one⟩, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall, dist_zero_right, hnorm, hfin, div_le_one hρ, ← dist_eq_norm]
    exact (mem_ball.mp hx).le
  · have hx' : x ∉ tsupport χ := fun h => hx (by
      have := mem_closedBall.mp (hsupp h)
      rw [mem_ball]
      linarith)
    exact ⟨image_eq_zero_of_notMem_tsupport hx', fderiv_of_notMem_tsupport ℝ hx'⟩
  · have hg : HasFDerivAt (fun x => ρ⁻¹ • (x - X₀)) (ρ⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      ((hasFDerivAt_id x).sub_const X₀).const_smul ρ⁻¹
    have hfd := ((f.contDiff (n := 1)).differentiable one_ne_zero
      (ρ⁻¹ • (x - X₀))).hasFDerivAt
    have hD : fderiv ℝ χ x = (fderiv ℝ f (ρ⁻¹ • (x - X₀))).comp
        (ρ⁻¹ • ContinuousLinearMap.id ℝ E) := by
      rw [hχ_def]
      exact (HasFDerivAt.comp x hfd hg).fderiv
    rw [hD, div_eq_mul_inv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK _) ?_
      (norm_nonneg _) hK0)
    refine (norm_smul_le ρ⁻¹ (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ)]
    exact mul_le_of_le_one_right (inv_pos.mpr hρ).le ContinuousLinearMap.norm_id_le

/-! ### Integration by parts -/

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Integration by parts along a direction `e` for `C¹` functions `F`, `G`, where `F` has compact
support: `∫ F ∂ₑG = -∫ ∂ₑF G`. -/
theorem integral_mul_fderiv_apply_eq_neg {F G : E → ℝ} (hF : ContDiff ℝ 1 F)
    (hG : ContDiff ℝ 1 G) (hFc : HasCompactSupport F) (e : E) :
    ∫ x, F x * fderiv ℝ G x e ∂μ = -∫ x, fderiv ℝ F x e * G x ∂μ :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hG.continuous).integrable_of_hasCompactSupport (hFc.fderiv_apply ℝ e).mul_right)
    ((hF.continuous.mul ((hG.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hFc.mul_right)
    ((hF.continuous.mul hG.continuous).integrable_of_hasCompactSupport hFc.mul_right)
    (fun x _ => hF.differentiable one_ne_zero x) (fun x _ => hG.differentiable one_ne_zero x)

/-- **Unweighted Hessian identity.** For `u` of class `C³` with compact support and vectors
`p, q`: `∫ (∂ₚ∂_q u)² = ∫ ∂ₚ∂ₚu ∂_q∂_q u`. -/
theorem integral_sq_fderiv_fderiv_eq {u : E → ℝ} (hu : ContDiff ℝ 3 u) (hc : HasCompactSupport u)
    (p q : E) :
    ∫ x, fderiv ℝ (fderiv ℝ u) x p q ^ 2 ∂μ =
      ∫ x, fderiv ℝ (fderiv ℝ u) x p p * fderiv ℝ (fderiv ℝ u) x q q ∂μ := by
  have hu1 : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hu2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) := hu1.fderiv_right (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ u) := hu1.differentiable (by norm_num)
  have hsymm : ∀ x a c, fderiv ℝ (fderiv ℝ u) x a c = fderiv ℝ (fderiv ℝ u) x c a :=
    fun x => ContDiffAt.isSymmSndFDerivAt hu.contDiffAt (by norm_num)
  have hH : ∀ a c, ContDiff ℝ 1 fun x => fderiv ℝ (fderiv ℝ u) x a c :=
    fun a c => (hu2.clm_apply contDiff_const).clm_apply contDiff_const
  have hup : ContDiff ℝ 1 fun x => fderiv ℝ u x p :=
    (hu1.clm_apply contDiff_const).of_le (by norm_num)
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (hc.fderiv ℝ).fderiv ℝ
  have hHc : HasCompactSupport fun x => fderiv ℝ (fderiv ℝ u) x p q :=
    hc2.mono' fun x hx => subset_tsupport _ fun h => hx (by simp [h])
  have hD : ∀ x a, fderiv ℝ (fun y => fderiv ℝ u y p) x a = fderiv ℝ (fderiv ℝ u) x p a :=
    fun x a => by rw [fderiv_fderiv_apply_eq (hd1 x), hsymm]
  -- first integration by parts, in the direction `q`
  have I1 : ∫ x, fderiv ℝ (fderiv ℝ u) x p q * fderiv ℝ (fun y => fderiv ℝ u y p) x q ∂μ =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y p q) x q * fderiv ℝ u x p ∂μ :=
    integral_mul_fderiv_apply_eq_neg (hH p q) hup hHc q
  -- second integration by parts, in the direction `p`
  have I2 : ∫ x, fderiv ℝ u x p * fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y q q) x p ∂μ =
      -∫ x, fderiv ℝ (fun y => fderiv ℝ u y p) x p * fderiv ℝ (fderiv ℝ u) x q q ∂μ :=
    integral_mul_fderiv_apply_eq_neg hup (hH q q) (hc.fderiv_apply ℝ p) p
  simp_rw [hD, fderiv_fderiv_fderiv_apply_comm hu _ p q q] at I1
  simp_rw [hD] at I2
  simp_rw [sq, I1, mul_comm _ (fderiv ℝ u _ p), I2, neg_neg]

/-- **Weighted Hessian identity.** For `v` of class `C³`, a weight `φ` of class `C¹` with compact
support, a linear form `A`, vectors `p, q`, and `w = ∂ₚv - A(p)`:
`∫ φ (∂ₚ∂_q v)² = ∫ (∂ₚφ w ∂_q∂_q v + φ ∂ₚ∂ₚv ∂_q∂_q v - ∂_qφ ∂ₚ∂_q v w)`. -/
theorem integral_mul_sq_fderiv_fderiv_eq {v φ : E → ℝ} (hv : ContDiff ℝ 3 v)
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (A : E →L[ℝ] ℝ) (p q : E) :
    ∫ x, φ x * fderiv ℝ (fderiv ℝ v) x p q ^ 2 ∂μ =
      ∫ x, (fderiv ℝ φ x p * (fderiv ℝ v x p - A p) * fderiv ℝ (fderiv ℝ v) x q q +
        φ x * fderiv ℝ (fderiv ℝ v) x p p * fderiv ℝ (fderiv ℝ v) x q q -
        fderiv ℝ φ x q * fderiv ℝ (fderiv ℝ v) x p q * (fderiv ℝ v x p - A p)) ∂μ := by
  have hv1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have hv2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ v)) := hv1.fderiv_right (by norm_num)
  have hd1 : Differentiable ℝ (fderiv ℝ v) := hv1.differentiable (by norm_num)
  have hsymm : ∀ x a c, fderiv ℝ (fderiv ℝ v) x a c = fderiv ℝ (fderiv ℝ v) x c a :=
    fun x => ContDiffAt.isSymmSndFDerivAt hv.contDiffAt (by norm_num)
  have hH : ∀ a c, ContDiff ℝ 1 fun x => fderiv ℝ (fderiv ℝ v) x a c :=
    fun a c => (hv2.clm_apply contDiff_const).clm_apply contDiff_const
  have hw : ContDiff ℝ 1 fun x => fderiv ℝ v x p - A p :=
    ((hv1.clm_apply contDiff_const).sub contDiff_const).of_le (by norm_num)
  have hDw : ∀ x a, fderiv ℝ (fun y => fderiv ℝ v y p - A p) x a =
      fderiv ℝ (fderiv ℝ v) x p a := fun x a => by
    rw [fderiv_sub_const, fderiv_fderiv_apply_eq (hd1 x), hsymm]
  have hDφH : ∀ x, fderiv ℝ (fun y => φ y * fderiv ℝ (fderiv ℝ v) y p q) x q =
      φ x * fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p +
        fderiv ℝ (fderiv ℝ v) x p q * fderiv ℝ φ x q := fun x => by
    rw [fderiv_fun_mul (hφ.differentiable one_ne_zero x) ((hH p q).differentiable one_ne_zero x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      fderiv_fderiv_fderiv_apply_comm hv x p q q]
  have hDφw : ∀ x, fderiv ℝ (fun y => φ y * (fderiv ℝ v y p - A p)) x p =
      φ x * fderiv ℝ (fderiv ℝ v) x p p + (fderiv ℝ v x p - A p) * fderiv ℝ φ x p := fun x => by
    rw [fderiv_fun_mul (hφ.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hDw]
  -- integrability of continuous functions vanishing off the support of `φ`
  have hint : ∀ f : E → ℝ, Continuous f → (∀ x ∉ tsupport φ, f x = 0) → Integrable f μ :=
    fun f hf h => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hφc h)
  have hz : ∀ x ∉ tsupport φ, φ x = 0 ∧ fderiv ℝ φ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have cφ : Continuous φ := hφ.continuous
  have cDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cv2 : Continuous (fderiv ℝ (fderiv ℝ v)) := hv2.continuous
  have cv3 : Continuous fun x => fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p :=
    ((hH q q).continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- first integration by parts, in the direction `q`
  have I1 : ∫ x, φ x * fderiv ℝ (fderiv ℝ v) x p q *
        fderiv ℝ (fun y => fderiv ℝ v y p - A p) x q ∂μ =
      -∫ x, fderiv ℝ (fun y => φ y * fderiv ℝ (fderiv ℝ v) y p q) x q *
        (fderiv ℝ v x p - A p) ∂μ :=
    integral_mul_fderiv_apply_eq_neg (hφ.mul (hH p q)) hw hφc.mul_right q
  -- second integration by parts, in the direction `p`
  have I2 : ∫ x, φ x * (fderiv ℝ v x p - A p) *
        fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p ∂μ =
      -∫ x, fderiv ℝ (fun y => φ y * (fderiv ℝ v y p - A p)) x p *
        fderiv ℝ (fderiv ℝ v) x q q ∂μ :=
    integral_mul_fderiv_apply_eq_neg (hφ.mul hw) (hH q q) hφc.mul_right p
  simp_rw [hDw, hDφH] at I1
  simp_rw [hDφw] at I2
  have J1 : Integrable (fun x => φ x * (fderiv ℝ v x p - A p) *
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have J2 : Integrable (fun x => fderiv ℝ φ x q * fderiv ℝ (fderiv ℝ v) x p q *
      (fderiv ℝ v x p - A p)) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).2]
  have J3 : Integrable (fun x => fderiv ℝ φ x p * (fderiv ℝ v x p - A p) *
      fderiv ℝ (fderiv ℝ v) x q q + φ x * fderiv ℝ (fderiv ℝ v) x p p *
      fderiv ℝ (fderiv ℝ v) x q q) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1, (hz x hx).2]
  have E1 : ∫ x, (φ x * fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p +
        fderiv ℝ (fderiv ℝ v) x p q * fderiv ℝ φ x q) * (fderiv ℝ v x p - A p) ∂μ =
      ∫ x, φ x * (fderiv ℝ v x p - A p) *
        fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ v) y q q) x p ∂μ +
      ∫ x, fderiv ℝ φ x q * fderiv ℝ (fderiv ℝ v) x p q * (fderiv ℝ v x p - A p) ∂μ := by
    rw [← integral_add J1 J2]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have E2 : ∫ x, (φ x * fderiv ℝ (fderiv ℝ v) x p p + (fderiv ℝ v x p - A p) *
        fderiv ℝ φ x p) * fderiv ℝ (fderiv ℝ v) x q q ∂μ =
      ∫ x, (fderiv ℝ φ x p * (fderiv ℝ v x p - A p) * fderiv ℝ (fderiv ℝ v) x q q +
        φ x * fderiv ℝ (fderiv ℝ v) x p p * fderiv ℝ (fderiv ℝ v) x q q) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [integral_sub J3 J2, ← E2]
  calc ∫ x, φ x * fderiv ℝ (fderiv ℝ v) x p q ^ 2 ∂μ
      = ∫ x, φ x * fderiv ℝ (fderiv ℝ v) x p q * fderiv ℝ (fderiv ℝ v) x p q ∂μ := by
        simp_rw [sq, mul_assoc]
    _ = _ := I1
    _ = _ := by rw [E1, I2]; ring

/-! ### The global identity -/

/-- **`L²` identity for the Hessian.** For `u` of class `C³` with compact support and an
orthonormal basis `(eᵢ)`: `∑ᵢⱼ ∫ (∂ᵢ∂ⱼu)² = ∫ (Δu)²`. -/
theorem integral_sum_sq_secondDeriv_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) (hc : HasCompactSupport u) :
    ∑ i, ∑ j, ∫ x, fderiv ℝ (fderiv ℝ u) x (b i) (b j) ^ 2 ∂μ = ∫ x, Δ u x ^ 2 ∂μ := by
  have hu2 : Continuous (fderiv ℝ (fderiv ℝ u)) :=
    (hu.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)
  have hc2 : HasCompactSupport (fderiv ℝ (fderiv ℝ u)) := (hc.fderiv ℝ).fderiv ℝ
  have hint : ∀ i j, Integrable (fun x => fderiv ℝ (fderiv ℝ u) x (b i) (b i) *
      fderiv ℝ (fderiv ℝ u) x (b j) (b j)) μ := fun i j =>
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (hc2.mono' fun x hx => subset_tsupport _ fun h => hx (by simp [h]))
  simp_rw [integral_sq_fderiv_fderiv_eq hu hc, laplacian_eq_sum_fderiv_fderiv b, sq,
    Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => hint i j).symm

/-! ### The interior estimate -/

/-- **Weighted Hessian inequality.** For `v` of class `C³`, a cutoff `χ` of class `C¹` with
compact support and a linear form `A`:
`∫ χ² ∑ᵢⱼ (∂ᵢ∂ⱼv)² ≤ 4 ∫ χ² (Δv)² + 6 ∫ ‖Dχ‖² ‖Dv - A‖²`. -/
theorem integral_sq_mul_sum_sq_fderiv_fderiv_le {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {v χ : E → ℝ} (hv : ContDiff ℝ 3 v) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) (A : E →L[ℝ] ℝ) :
    ∫ x, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ ≤
      4 * ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ +
        6 * ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2 ∂μ := by
  obtain ⟨φ, hφx⟩ : ∃ φ : E → ℝ, ∀ x, φ x = χ x * χ x := ⟨fun x => χ x * χ x, fun _ => rfl⟩
  have hφeq : φ = fun x => χ x * χ x := funext hφx
  have hφ : ContDiff ℝ 1 φ := hφeq ▸ hχ.mul hχ
  have hφc : HasCompactSupport φ := hφeq ▸ hχc.mul_right
  have hDφ : ∀ x e, fderiv ℝ φ x e = 2 * χ x * fderiv ℝ χ x e := fun x e => by
    rw [hφeq, fderiv_fun_mul (hχ.differentiable one_ne_zero x)
      (hχ.differentiable one_ne_zero x), add_apply, smul_apply, smul_eq_mul]
    ring
  have hv1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cv2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (hv1.fderiv_right (m := 1) (by norm_num)).continuous
  have cχ : Continuous χ := hχ.continuous
  have cφ : Continuous φ := hφ.continuous
  have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv one_ne_zero
  have cDφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  have cΔ : Continuous (Δ v) := continuous_laplacian (hv.of_le (by norm_num))
  have hz : ∀ x ∉ tsupport χ, χ x = 0 ∧ fderiv ℝ χ x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx⟩
  have hint : ∀ f : E → ℝ, Continuous f → (∀ x ∉ tsupport χ, f x = 0) → Integrable f μ :=
    fun f hf h => hf.integrable_of_hasCompactSupport (HasCompactSupport.intro hχc h)
  have JS : ∀ i j, Integrable (fun x => φ x * fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2) μ :=
    fun i j => hint _ (by fun_prop) fun x hx => by simp [hφx, (hz x hx).1]
  have JR : ∀ i j, Integrable (fun x => fderiv ℝ φ x (b i) * (fderiv ℝ v x (b i) - A (b i)) *
      fderiv ℝ (fderiv ℝ v) x (b j) (b j) + φ x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) *
      fderiv ℝ (fderiv ℝ v) x (b j) (b j) - fderiv ℝ φ x (b j) *
      fderiv ℝ (fderiv ℝ v) x (b i) (b j) * (fderiv ℝ v x (b i) - A (b i))) μ :=
    fun i j => hint _ (by fun_prop) fun x hx => by simp [hφx, hDφ, (hz x hx).1]
  -- the weighted identity, summed over the basis
  have key : ∫ x, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ =
      ∫ x, ∑ i, ∑ j, (fderiv ℝ φ x (b i) * (fderiv ℝ v x (b i) - A (b i)) *
        fderiv ℝ (fderiv ℝ v) x (b j) (b j) + φ x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) *
        fderiv ℝ (fderiv ℝ v) x (b j) (b j) - fderiv ℝ φ x (b j) *
        fderiv ℝ (fderiv ℝ v) x (b i) (b j) * (fderiv ℝ v x (b i) - A (b i))) ∂μ := by
    have h1 : ∀ x, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 =
        ∑ i, ∑ j, φ x * fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 := fun x => by
      simp only [hφx, Finset.mul_sum, sq]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => JS i j,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => JR i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => JS i j, integral_finsetSum _ fun j _ => JR i j]
    exact Finset.sum_congr rfl fun j _ => integral_mul_sq_fderiv_fderiv_eq hv hφ hφc A _ _
  -- the pointwise bound
  have hpt : ∀ x, ∑ i, ∑ j, (fderiv ℝ φ x (b i) * (fderiv ℝ v x (b i) - A (b i)) *
        fderiv ℝ (fderiv ℝ v) x (b j) (b j) + φ x * fderiv ℝ (fderiv ℝ v) x (b i) (b i) *
        fderiv ℝ (fderiv ℝ v) x (b j) (b j) - fderiv ℝ φ x (b j) *
        fderiv ℝ (fderiv ℝ v) x (b i) (b j) * (fderiv ℝ v x (b i) - A (b i))) ≤
      1 / 2 * (χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2) +
        2 * (χ x ^ 2 * Δ v x ^ 2) + 3 * (‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2) := by
    intro x
    have h := sum_sum_weighted_le (fun i => fderiv ℝ χ x (b i))
      (fun i => fderiv ℝ v x (b i) - A (b i)) (fun i j => fderiv ℝ (fderiv ℝ v) x (b i) (b j))
      (χ x)
    rw [laplacian_eq_sum_fderiv_fderiv b, b.norm_dual, b.norm_dual]
    simp only [hDφ, hφx, sub_apply]
    refine h.trans (le_of_eq ?_)
    ring
  have JL : Integrable (fun x => χ x ^ 2 * ∑ i, ∑ j,
      fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have JΔ : Integrable (fun x => χ x ^ 2 * Δ v x ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).1]
  have JD : Integrable (fun x => ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2) μ :=
    hint _ (by fun_prop) fun x hx => by simp [(hz x hx).2]
  have hmono := integral_mono (integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => JR i j) (((JL.const_mul (1 / 2)).add
      (JΔ.const_mul 2)).add (JD.const_mul 3)) hpt
  have hsplit : ∫ x, (1 / 2 * (χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2) +
        2 * (χ x ^ 2 * Δ v x ^ 2) + 3 * (‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2)) ∂μ =
      1 / 2 * ∫ x, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ +
        2 * ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ +
        3 * ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2 ∂μ := by
    rw [integral_add, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    all_goals first
      | exact JL.const_mul _ | exact JΔ.const_mul _ | exact JD.const_mul _
      | exact (JL.const_mul _).add (JΔ.const_mul _)
  rw [← key] at hmono
  have := hmono.trans_eq hsplit
  linarith

/-- **Interior `L²` estimate for the Hessian.** There is a constant `C`, depending only on `E`,
such that for every orthonormal basis `(eᵢ)`, every `v` of class `C³`, every linear form `A`
and every ball `B_ρ(X₀)`:
`∫_{B_ρ(X₀)} ∑ᵢⱼ (∂ᵢ∂ⱼv)² ≤ C (∫_{B_{2ρ}(X₀)} (Δv)² + ρ⁻² ∫_{B_{2ρ}(X₀)} ‖Dv - A‖²)`. -/
theorem interior_hessian_L2_le {ι : Type*} [Fintype ι] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b : OrthonormalBasis ι ℝ E) {v : E → ℝ} (A : E →L[ℝ] ℝ) (X₀ : E)
      {ρ : ℝ}, 0 < ρ → ContDiff ℝ 3 v →
      ∫ x in ball X₀ ρ, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ ≤
        C * (∫ x in ball X₀ (2 * ρ), Δ v x ^ 2 ∂μ +
          (∫ x in ball X₀ (2 * ρ), ‖fderiv ℝ v x - A‖ ^ 2 ∂μ) / ρ ^ 2) := by
  obtain ⟨K, hK0, hK⟩ := exists_cutoff_norm_fderiv_le (E := E)
  refine ⟨4 + 6 * K ^ 2, by positivity, fun b v A X₀ ρ hρ hv => ?_⟩
  obtain ⟨χ, hχ, hχc, hχ01, hχ1, hχ0, hDχ⟩ := hK X₀ hρ
  have hW := integral_sq_mul_sum_sq_fderiv_fderiv_le (μ := μ) b hv (hχ.of_le (by simp)) hχc A
  have hv1 : ContDiff ℝ 2 (fderiv ℝ v) := hv.fderiv_right (by norm_num)
  have cv1 : Continuous (fderiv ℝ v) := hv1.continuous
  have cv2 : Continuous (fderiv ℝ (fderiv ℝ v)) :=
    (hv1.fderiv_right (m := 1) (by norm_num)).continuous
  have cχ : Continuous χ := hχ.continuous
  have cΔ : Continuous (Δ v) := continuous_laplacian (hv.of_le (by norm_num))
  have hion : ∀ f : E → ℝ, Continuous f → IntegrableOn f (ball X₀ (2 * ρ)) μ := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall X₀ (2 * ρ))).mono_set
      ball_subset_closedBall
  set I₁ := ∫ x in ball X₀ (2 * ρ), Δ v x ^ 2 ∂μ
  set I₂ := ∫ x in ball X₀ (2 * ρ), ‖fderiv ℝ v x - A‖ ^ 2 ∂μ
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg measurableSet_ball fun x _ => sq_nonneg _
  -- the left-hand side
  have hL : ∫ x in ball X₀ ρ, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ ≤
      ∫ x, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ := by
    have h1 : ∫ x in ball X₀ ρ, ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ =
        ∫ x in ball X₀ ρ, χ x ^ 2 * ∑ i, ∑ j, fderiv ℝ (fderiv ℝ v) x (b i) (b j) ^ 2 ∂μ :=
      setIntegral_congr_fun measurableSet_ball fun x hx => by
        simp only [hχ1 x hx, one_pow, one_mul]
    rw [h1]
    exact setIntegral_le_integral ((by fun_prop : Continuous _).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hχc fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]))
      (ae_of_all _ fun x => by positivity)
  -- the Laplacian term
  have hR₁ : ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ ≤ I₁ := by
    have h1 : ∫ x in ball X₀ (2 * ρ), χ x ^ 2 * Δ v x ^ 2 ∂μ = ∫ x, χ x ^ 2 * Δ v x ^ 2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hχ0 x hx).1]
    rw [← h1]
    refine setIntegral_mono_on (hion _ (by fun_prop)) (hion _ (by fun_prop)) measurableSet_ball
      fun x _ => mul_le_of_le_one_left (sq_nonneg _) ?_
    exact pow_le_one₀ (hχ01 x).1 (hχ01 x).2
  -- the gradient term
  have hR₂ : ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2 ∂μ ≤ K ^ 2 / ρ ^ 2 * I₂ := by
    have h1 : ∫ x in ball X₀ (2 * ρ), ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2 ∂μ =
        ∫ x, ‖fderiv ℝ χ x‖ ^ 2 * ‖fderiv ℝ v x - A‖ ^ 2 ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [(hχ0 x hx).2]
    rw [← h1, ← integral_const_mul]
    have cDχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
    refine setIntegral_mono_on (hion _ (by fun_prop)) (hion _ (by fun_prop)) measurableSet_ball
      fun x _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← div_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDχ x) 2
  have hρ2 : 0 < ρ ^ 2 := by positivity
  calc _ ≤ 4 * I₁ + 6 * (K ^ 2 / ρ ^ 2 * I₂) := by linarith
    _ ≤ (4 + 6 * K ^ 2) * (I₁ + I₂ / ρ ^ 2) := by
      have h : 0 ≤ I₂ / ρ ^ 2 := div_nonneg hI₂ hρ2.le
      rw [div_mul_eq_mul_div, mul_div_assoc]
      nlinarith [sq_nonneg K]

end SandpileBall
