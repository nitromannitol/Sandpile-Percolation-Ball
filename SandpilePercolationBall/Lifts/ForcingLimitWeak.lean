import Mathlib.Geometry.Manifold.PartitionOfUnity
import SandpilePercolationBall.Continuum.HarmonicEstimates
import SandpilePercolationBall.Continuum.HarmonicEstimatesPolynomial
import SandpilePercolationBall.Continuum.BallPotentialRadial
import SandpilePercolationBall.Continuum.Weyl

/-!
# Stability properties of weakly harmonic functions

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`, and
let `O ⊆ E`. Recall that `W` is weakly harmonic on `O` (`IsWeakHarmonicOn W O μ`) if
`∫ W Δφ dμ = 0` for every smooth `φ` with compact support in `O`. This file collects elementary
stability properties of this notion.

* `exists_contDiff_cutoff_of_isCompact`: for a compact `K` inside an open `O` there is a smooth
  cutoff `0 ≤ ψ ≤ 1` with compact support in `O` and equal to `1` on an open neighbourhood of `K`.
* `HarmonicOnNhd.isWeakHarmonicOn`: a harmonic function on an open set `O` is weakly harmonic on
  `O`. After multiplying by a cutoff equal to `1` near the support of the test function, this is
  Green's identity `∫ W Δφ = ∫ Δ W φ`.
* `IsWeakHarmonicOn.const_mul`, `IsWeakHarmonicOn.comp_smul`: weak harmonicity is preserved by
  constant multiples and by dilations `X ↦ W (t X)`, `t > 0`. For the latter, the change of
  variables `z = t X` turns a test function `φ` into `φ(z / t)`, whose Laplacian is
  `t⁻² (Δφ)(z / t)`.
* `IsWeakHarmonicOn.of_tendsto`: a locally uniform limit of continuous weakly harmonic functions is
  weakly harmonic, since `|∫ (H - G_k) Δφ| ≤ ε ∫ |Δφ|` once `|G_k - H| ≤ ε` on `tsupport φ`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function

namespace SandpileBall

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A **smooth cutoff** around a compact set: if `K` is compact and `K ⊆ O` with `O` open, there
is a smooth `ψ` with `0 ≤ ψ ≤ 1`, compact support contained in `O`, and `ψ = 1` on an open
neighbourhood `U` of `K`. -/
theorem exists_contDiff_cutoff_of_isCompact {K O : Set E} (hK : IsCompact K) (hO : IsOpen O)
    (hKO : K ⊆ O) : ∃ (ψ : E → ℝ) (U : Set E), IsOpen U ∧ K ⊆ U ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
      (∀ X, 0 ≤ ψ X ∧ ψ X ≤ 1) ∧ ∀ X ∈ U, ψ X = 1 := by
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hO hKO
  obtain ⟨ψ, hψ, hψr, hψs, hψ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (by linarith) K)
  have hts : tsupport ψ ⊆ cthickening δ K := by
    rw [tsupport, hψs]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨ψ, thickening (δ / 2) K, isOpen_thickening, self_subset_thickening (by positivity) K,
    hψ, hK.cthickening.of_isClosed_subset (isClosed_tsupport ψ) hts, hts.trans hδO,
    fun X => hψr (mem_range_self X),
    fun X hX => (hψ1 X).1 (thickening_subset_cthickening _ _ hX)⟩

end Cutoff

section ConstMul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E}

/-- Constant multiples of weakly harmonic functions are weakly harmonic. -/
theorem IsWeakHarmonicOn.const_mul {F : E → ℝ} {O : Set E} (hF : IsWeakHarmonicOn F O μ)
    (c : ℝ) : IsWeakHarmonicOn (fun X => c * F X) O μ := by
  intro φ hφ hφc hφO
  simp only [mul_assoc, integral_const_mul, hF φ hφ hφc hφO, mul_zero]

end ConstMul

section Haar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A function harmonic on (a neighbourhood of each point of) an open set `O` is weakly harmonic
on `O`. -/
theorem HarmonicOnNhd.isWeakHarmonicOn {W : E → ℝ} {O : Set E} (hO : IsOpen O)
    (h : HarmonicOnNhd W O) : IsWeakHarmonicOn W O μ := by
  intro φ hφ hφc hφO
  obtain ⟨ψ, U, hU, hKU, hψ, -, hψO, -, hψ1⟩ :=
    exists_contDiff_cutoff_of_isCompact hφc.isCompact hO hφO
  set F : E → ℝ := fun X => ψ X * W X
  have hF : ContDiff ℝ 2 F := by
    rw [contDiff_iff_contDiffAt]
    intro X
    by_cases hX : X ∈ O
    · exact (hψ.of_le (by simp)).contDiffAt.mul (h X hX).1
    · have h0 : F =ᶠ[𝓝 X] fun _ => 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp fun hX' => hX (hψO hX')).mono fun Y hY => by
          simp [F, hY]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  have hFW : ∀ X ∈ U, F =ᶠ[𝓝 X] W := fun X hX =>
    eventually_of_mem (hU.mem_nhds hX) fun Y hY => by simp [F, hψ1 Y hY]
  have e1 : ∫ X, W X * Δ φ X ∂μ = ∫ X, F X * Δ φ X ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    by_cases hX : X ∈ tsupport φ
    · simp [F, hψ1 X (hKU hX)]
    · simp [laplacian_eq_zero_of_notMem_tsupport hX]
  rw [e1, integral_mul_laplacian_eq hF (hφ.of_le (by simp)) hφc]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun X => ?_)
  by_cases hX : X ∈ tsupport φ
  · change Δ F X * φ X = 0
    rw [(laplacian_congr_nhds (hFW X (hKU hX))).eq_of_nhds, (h X (hφO hX)).2.eq_of_nhds]
    simp
  · simp [image_eq_zero_of_notMem_tsupport hX]

/-- Weak harmonicity is preserved by dilations: if `F` is weakly harmonic on `O` and `t > 0`, then
`X ↦ F (t X)` is weakly harmonic on `t⁻¹ O`. -/
theorem IsWeakHarmonicOn.comp_smul {F : E → ℝ} {O : Set E} (hF : IsWeakHarmonicOn F O μ)
    {t : ℝ} (ht : 0 < t) :
    IsWeakHarmonicOn (fun X => F (t • X)) ((fun X => t • X) ⁻¹' O) μ := by
  intro φ hφ hφc hφO
  set e : E ≃ₜ E := Homeomorph.smulOfNeZero t⁻¹ (inv_ne_zero ht.ne')
  set φ' : E → ℝ := fun Z => φ (t⁻¹ • Z)
  have hts : tsupport φ' = e ⁻¹' tsupport φ := tsupport_comp_eq_preimage φ e
  have hφ' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ' := hφ.comp (contDiff_const_smul t⁻¹)
  have hφ'c : HasCompactSupport φ' := hφc.comp_homeomorph e
  have hφ'O : tsupport φ' ⊆ O := by
    rw [hts]
    intro Z hZ
    simpa [e, smul_smul, mul_inv_cancel₀ ht.ne'] using hφO hZ
  have hΔ : ∀ Z, Δ φ (t⁻¹ • Z) = t ^ 2 * Δ φ' Z := by
    intro Z
    have h1 := laplacian_comp_add_smul (hφ.of_le (by simp)) 0 t⁻¹ Z
    simp only [zero_add] at h1
    rw [h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht.ne', one_pow, one_mul]
  have h2 : ∫ Z, F Z * Δ φ (t⁻¹ • Z) ∂μ = t ^ 2 * ∫ Z, F Z * Δ φ' Z ∂μ := by
    rw [← integral_const_mul]
    congr 1
    ext Z
    rw [hΔ]
    ring
  change ∫ X, F (t • X) * Δ φ X ∂μ = 0
  rw [integral_comp_smul_mul_eq ht, h2, hF φ' hφ' hφ'c hφ'O]
  simp

/-- A **locally uniform limit** of continuous weakly harmonic functions on `O` is weakly harmonic
on `O`, provided it is continuous on `O`. -/
theorem IsWeakHarmonicOn.of_tendsto {G : ℕ → E → ℝ} {H : E → ℝ} {O : Set E}
    (hG : ∀ᶠ k in atTop, IsWeakHarmonicOn (G k) O μ ∧ ContinuousOn (G k) O)
    (hH : ContinuousOn H O)
    (hlim : ∀ K, IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, ∀ X ∈ K, |G k X - H X| ≤ ε) :
    IsWeakHarmonicOn H O μ := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hΔO : tsupport (Δ φ) ⊆ O := (tsupport_laplacian_subset φ).trans hφO
  have hHi : Integrable (fun X => H X * Δ φ X) μ :=
    integrable_mul_of_continuousOn hH hΔc hΔcs hΔO
  have hΔi : Integrable (fun X => |Δ φ X|) μ := (hΔc.integrable_of_hasCompactSupport hΔcs).abs
  set C := ∫ X, |Δ φ X| ∂μ
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have key : ∀ ε, 0 < ε → |∫ X, H X * Δ φ X ∂μ| ≤ ε * C := by
    intro ε hε
    obtain ⟨k, hk1, hk2⟩ := (hG.and (hlim _ hφc.isCompact hφO ε hε)).exists
    have hGi : Integrable (fun X => G k X * Δ φ X) μ :=
      integrable_mul_of_continuousOn hk1.2 hΔc hΔcs hΔO
    have hsub : ∫ X, H X * Δ φ X ∂μ = ∫ X, (H X - G k X) * Δ φ X ∂μ := by
      simp_rw [sub_mul]
      rw [integral_sub hHi hGi, hk1.1 φ hφ hφc hφO, sub_zero]
    rw [hsub, ← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hΔi.const_mul ε) (Eventually.of_forall fun X => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hX : X ∈ tsupport φ
    · exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact hk2 X hX) (abs_nonneg _)
    · simp [laplacian_eq_zero_of_notMem_tsupport hX]
  have hle : |∫ X, H X * Δ φ X ∂μ| ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := key (ε / (C + 1)) (by positivity)
    have h2 : ε / (C + 1) * C ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) hε.le
    linarith
  exact abs_nonpos_iff.mp hle

end Haar

end SandpileBall
