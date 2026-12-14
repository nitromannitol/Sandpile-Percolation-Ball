import SandpilePercolationBall.Continuum.SecondOrder
import SandpilePercolationBall.Continuum.CriticalSetAux
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# The forcing density vanishes on the critical set

Let `d ≥ 2`, `κ > 0`, let `O ⊆ ℝ^d` be open and let `W` be continuous on `O` with `-κ Δ W = g`
weakly on `O`, where `g` is measurable with `|g| ≤ M` almost everywhere on `O`. Then `W` is `C¹` on
`O` (`IsWeakLaplacianEqOn.contDiffOn_one`), and:

* `ae_eq_zero_of_fderiv_eq_zero`: `g = 0` almost everywhere on the critical set
  `Z = {X ∈ O | ∇W(X) = 0}`;
* `volume_fderiv_eq_zero_of_ne_zero`, `volume_fderiv_eq_zero_of_ge`: if `g ≠ 0` (for instance
  `g ≥ 1 / 2`) almost everywhere on `O`, then `Z` is a null set.

## Proof

Let `X₀` be a Lebesgue point of `g` at which `Z` has density one (`eq_zero_of_tendsto_density`);
almost every point of `Z` is such a point (`ae_tendsto_average_abs_sub_ball`,
`Besicovitch.ae_tendsto_measure_inter_div`). Suppose `g(X₀) ≠ 0`. For a small radius `r`, the
second-order expansion (`exists_harmonic_quadratic_approx`) gives a harmonic quadratic
`Q(X) = c + ℓ(X) + b(X, X) / 2` with `|F - Q| ≤ ε r²` on `B_r(X₀)`, where
`F = W + g(X₀) |X - X₀|² / (2 d κ)`. The gradient bound (`IsWeakLaplacianEqOn.norm_fderiv_sub_le`)
gives `|∇(F - Q)| ≤ r T(ε)` on `B_{r/2}(X₀)`, with `T(ε) → 0` as `ε → 0`. On `Z`, `∇W = 0`, so the
affine map `X ↦ ∇(F - Q)(X) = v + L (X - X₀)`, `L = (g(X₀) / (d κ)) ⟪·, ·⟫ - b`, is bounded by
`r T(ε)` on `Z ∩ B_{r/2}(X₀)`. Since `Z` has density close to one, it meets every ball of radius
`r / 16` centered in `B̄_{r/4}(X₀)` (`nonempty_inter_ball_of_lt_measure_inter_div`), hence
`‖L‖ ≤ 16 T(ε)` (`mul_opNorm_le_of_forall_mem_ball`). Taking the trace in an orthonormal basis and
using that `b` has trace zero, `|g(X₀)| / κ = |∑ᵢ L(eᵢ, eᵢ)| ≤ d ‖L‖ ≤ 16 d T(ε)`, which is
impossible for `ε` small.
-/

open MeasureTheory Set Filter Topology Metric Module InnerProductSpace Laplacian
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ} {κ M : ℝ} {W g : Space d → ℝ} {O : Set (Space d)}

private lemma nontrivial_space_of_two_le (hd : 2 ≤ d) : Nontrivial (Space d) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)

/-- The modulus `T(ε) = 2 C (ε + K ω_d(ε)) + M ε^{1/d}` of the gradient bound tends to `0` as
`ε → 0⁺`. -/
private lemma tendsto_gradientModulus (hd : 2 ≤ d) (C K M : ℝ) :
    Tendsto (fun ε : ℝ => 2 * C * (ε + K * smallChargeModulus d ε) + M * ε ^ (1 / (d : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 := tendsto_smallChargeModulus hd
  have hq : 0 < 1 / (d : ℝ) := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have h3 : Tendsto (fun ε : ℝ => ε ^ (1 / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (Real.continuousAt_rpow_const 0 (1 / (d : ℝ)) (Or.inr hq.le)).tendsto
    rw [Real.zero_rpow hq.ne'] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h := ((h1.add (h2.const_mul K)).const_mul (2 * C)).add (h3.const_mul M)
  simpa using h

/-- The derivative of `q(X) = γ |X - X₀|² / (2 d κ)`. -/
theorem hasFDerivAt_sq_norm_sub_div (γ : ℝ) (X₀ X : Space d) :
    HasFDerivAt (fun Y : Space d => γ * ‖Y - X₀‖ ^ 2 / (2 * d * κ))
      ((γ / (2 * d * κ)) • (2 • (innerSL ℝ (X - X₀)).comp (ContinuousLinearMap.id ℝ _))) X := by
  have h1 := ((hasFDerivAt_id X).sub_const X₀).norm_sq.const_mul (γ / (2 * d * κ))
  simp only [id_eq] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun Y => ?_)
  simp only
  ring

/-- **The density vanishes at density points of the critical set.** Let `X₀ ∈ O` be a Lebesgue
point of `g` at which the critical set `Z = {X ∈ O | ∇W(X) = 0}` has density one. Then
`g(X₀) = 0`. -/
theorem eq_zero_of_tendsto_density (hd : 2 ≤ d) (hκ : 0 < κ) (hO : IsOpen O)
    (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M) {X₀ : Space d}
    (hX₀ : X₀ ∈ O) (hleb : Tendsto (fun r => ⨍ X in ball X₀ r, |g X - g X₀|) (𝓝[>] 0) (𝓝 0))
    (hdens : Tendsto (fun r => volume ({X | X ∈ O ∧ fderiv ℝ W X = 0} ∩ closedBall X₀ r) /
      volume (closedBall X₀ r)) (𝓝[>] 0) (𝓝 1)) :
    g X₀ = 0 := by
  by_contra hne
  have := nontrivial_space_of_two_le hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Z := {X | X ∈ O ∧ fderiv ℝ W X = 0}
  -- regularity of `W`
  have hgM' : ∀ᵐ X, X ∈ O → |(fun X => -g X) X| ≤ M := by
    filter_upwards [hg] with X hX hXO
    rw [abs_neg]
    exact hX hXO
  have hC1 : ContDiffOn ℝ 1 W O := hW.contDiffOn_one hd hκ hO hc hgm.neg hgM'
  -- the function `F = W + q` and its equation `κ Δ F = σ = -(g - g(X₀))`
  set F : Space d → ℝ := fun X => W X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ)
  set σ : Space d → ℝ := fun X => -(g X - g X₀)
  have hF : IsWeakLaplacianEqOn κ F σ O := hW.add_sq_norm_sub (by omega) hκ hc hgm hg X₀
  have hFc : ContinuousOn F O := hc.add (by fun_prop)
  have hσm : AEStronglyMeasurable σ := (hgm.sub aestronglyMeasurable_const).neg
  set M' := |M| + |g X₀| + 1
  have hM' : 0 < M' := by positivity
  have hσM : ∀ᵐ X, X ∈ O → |σ X| ≤ M' := ae_abs_neg_sub_le hg X₀
  -- the smallness parameter `ε₁`
  set γ := |g X₀| / (16 * d * κ) with hγdef
  have hγ : 0 < γ := by
    have := abs_pos.2 hne
    positivity
  set T : ℝ → ℝ := fun ε =>
    2 * harmonicDerivConst d 1 * (ε + 4 / κ * M' * smallChargeModulus d ε) +
      2 / κ * M' * ε ^ (1 / (d : ℝ)) with hTdef
  obtain ⟨ε₁, hε₁T, hε₁, hε₁₁⟩ : ∃ ε : ℝ, T ε < γ ∧ 0 < ε ∧ ε ≤ 1 := by
    obtain ⟨ε, hε, hε'⟩ := (((tendsto_gradientModulus hd (harmonicDerivConst d 1) (4 / κ * M')
      (2 / κ * M')).eventually
      (gt_mem_nhds hγ)).and (Ioc_mem_nhdsGT zero_lt_one)).exists
    exact ⟨ε, hε, hε'.1, hε'.2⟩
  -- density at the radius `5 r / 16`
  set q : ℝ≥0∞ := ENNReal.ofReal ((1 / 5 : ℝ) ^ d) with hqdef
  have hq : q ≠ 0 := by
    rw [hqdef, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hlim : Tendsto (fun r : ℝ => 5 * r / 16) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := ((continuous_const_mul (5 : ℝ)).div_const 16).tendsto 0
      simpa using h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mem_Ioi.2 (by have := mem_Ioi.1 hr; positivity)
  have hdens' : ∀ᶠ r in 𝓝[>] 0, 1 - q < volume (Z ∩ closedBall X₀ (5 * r / 16)) /
      volume (closedBall X₀ (5 * r / 16)) :=
    (hdens.comp hlim).eventually (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top
      one_ne_zero hq))
  -- the choice of the radius `r`
  obtain ⟨r₃, hr₃, hr₃O⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  obtain ⟨r, ⟨Q, hQ, hQb⟩, hmass, hdr, hr0, hrr₃⟩ :=
    ((exists_harmonic_quadratic_approx hd hκ hO hW hc hgm hg hX₀ hleb ε₁ hε₁).and
      ((eventually_setIntegral_abs_sub_le hleb (by positivity : 0 < ε₁ * M')).and
      (hdens'.and (Ioo_mem_nhdsGT hr₃)))).exists
  have hrO : ball X₀ r ⊆ O := (ball_subset_ball hrr₃.le).trans hr₃O
  have hσMr : ∀ᵐ X, X ∈ ball X₀ r → |σ X| ≤ M' := by
    filter_upwards [hσM] with X hX hXb
    exact hX (hrO hXb)
  have hmass' : ∫ X in ball X₀ r, |σ X| ≤ ε₁ * M' * volume.real (ball X₀ r) := by
    simpa only [σ, abs_neg] using hmass
  have hK : ∀ X ∈ ball X₀ r, |F X - Q X| ≤ ε₁ * r ^ 2 := fun X hX => by
    have h := hQb X hX
    have e : F X - Q X = W X - Q X + g X₀ * ‖X - X₀‖ ^ 2 / (2 * d * κ) := by
      simp only [F]
      ring
    rwa [e]
  -- the gradient bound on `B_{r/2}(X₀)`
  have hgrad : ∀ X ∈ ball X₀ (r / 2), ‖fderiv ℝ (fun Y => F Y - Q Y) X‖ ≤ r * T ε₁ := by
    intro X hX
    refine (hF.norm_fderiv_sub_le hd hκ hFc hσm hr0 hrO hM'.le hσMr hε₁ hε₁₁ hmass'
      (hQ.1.mono (subset_univ _)) hK hX).trans_eq ?_
    rw [hTdef]
    field_simp
  -- the structure of `Q`
  obtain ⟨hQh, c, ℓ, b, hb, hQf⟩ := hQ
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hbtr : ∑ i, b (e i) (e i) = 0 := sum_eq_zero_of_harmonicOnNhd_quadratic hQh hb hQf e
  set J : Space d →L[ℝ] Space d →L[ℝ] ℝ := innerSL ℝ
  have hJ : ∀ u w, J u w = inner ℝ u w := fun _ _ => rfl
  set L : Space d →L[ℝ] Space d →L[ℝ] ℝ := (g X₀ / (d * κ)) • J - b with hLdef
  set v : Space d →L[ℝ] ℝ := -ℓ - b X₀ with hvdef
  -- on the critical set, `∇(F - Q)` is the affine map `v + L (X - X₀)`
  have hQ' : Q = fun Y => c + ℓ Y + b Y Y / 2 := funext hQf
  have hcrit : ∀ X ∈ Z, fderiv ℝ (fun Y => F Y - Q Y) X = v + L (X - X₀) := by
    rintro X ⟨hXO, hXZ⟩
    have hWd : HasFDerivAt W (fderiv ℝ W X) X :=
      ((hC1.differentiableOn one_ne_zero X hXO).differentiableAt (hO.mem_nhds hXO)).hasFDerivAt
    rw [hXZ] at hWd
    have hFd := hWd.add (hasFDerivAt_sq_norm_sub_div (κ := κ) (g X₀) X₀ X)
    have hQd : HasFDerivAt Q (ℓ + b X) X := by
      rw [hQ']
      exact hasFDerivAt_quadratic c ℓ hb X
    have hFQ : HasFDerivAt (fun Y => F Y - Q Y) _ X := hFd.sub hQd
    rw [hFQ.fderiv]
    ext u
    simp only [sub_apply, add_apply, zero_apply, smul_apply, neg_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq, innerSL_apply_apply, smul_eq_mul, map_sub, hLdef,
      hvdef, nsmul_eq_mul, hJ]
    field_simp
    ring
  -- the linear part `L` is small
  have hS : ∀ c' ∈ closedBall X₀ (r / 4), ∃ y ∈ Z ∩ ball X₀ (r / 2), y ∈ ball c' (r / 16) := by
    intro c' hc'
    have hc'd : dist c' X₀ ≤ r / 4 := hc'
    have hsub : ball c' (r / 16) ⊆ closedBall X₀ (5 * r / 16) := fun z hz => by
      have h1 : dist z c' < r / 16 := hz
      have h2 := dist_triangle z c' X₀
      rw [mem_closedBall]
      linarith
    have hratio : (r / 16) / (5 * r / 16) = 1 / 5 := by
      field_simp
    have hdr' : 1 - ENNReal.ofReal ((r / 16 / (5 * r / 16)) ^ finrank ℝ (Space d)) <
        volume (Z ∩ closedBall X₀ (5 * r / 16)) / volume (closedBall X₀ (5 * r / 16)) := by
      rw [hratio, finrank_euclideanSpace_fin]
      exact hdr
    obtain ⟨y, hyZ, hyb⟩ :=
      nonempty_inter_ball_of_lt_measure_inter_div (by positivity) (by positivity) hsub hdr'
    refine ⟨y, ⟨hyZ, ?_⟩, hyb⟩
    have h1 : dist y c' < r / 16 := hyb
    have h2 := dist_triangle y c' X₀
    rw [mem_ball]
    linarith
  have hτ : ∀ y ∈ Z ∩ ball X₀ (r / 2), ‖v + L (y - X₀)‖ ≤ r * T ε₁ := by
    rintro y ⟨hyZ, hyb⟩
    rw [← hcrit y hyZ]
    exact hgrad y hyb
  have hL := mul_opNorm_le_of_forall_mem_ball hr0 hS hτ
  have hL' : ‖L‖ ≤ 16 * T ε₁ := by
    have h : r * ‖L‖ ≤ r * (16 * T ε₁) := by linarith
    exact le_of_mul_le_mul_left h hr0
  -- the trace of `L`
  have he : ∀ i, inner ℝ (e i) (e i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have htr : ∑ i, L (e i) (e i) = g X₀ / κ := by
    simp only [hLdef, sub_apply, smul_apply, hJ, smul_eq_mul, he, Finset.sum_sub_distrib, hbtr,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_zero]
    field_simp
  have htrb : |∑ i, L (e i) (e i)| ≤ d * ‖L‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |L (e i) (e i)| ≤ ∑ _i : Fin d, ‖L‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Real.norm_eq_abs]
          refine (L.le_opNorm₂ (e i) (e i)).trans_eq ?_
          rw [e.orthonormal.1 i]
          ring
      _ = d * ‖L‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- conclusion
  rw [htr, abs_div, abs_of_pos hκ] at htrb
  have h1 : (d : ℝ) * ‖L‖ ≤ d * (16 * T ε₁) := mul_le_mul_of_nonneg_left hL' hdpos.le
  have h2 : (d : ℝ) * (16 * T ε₁) < d * (16 * γ) := by
    have := mul_lt_mul_of_pos_left hε₁T (by positivity : (0 : ℝ) < d * 16)
    linarith
  have h3 : (d : ℝ) * (16 * γ) = |g X₀| / κ := by
    rw [hγdef]
    field_simp
  linarith

/-- **The forcing density vanishes on the critical set.** Let `κ > 0`, let `O` be open and let `W`
be continuous on `O` with `-κ Δ W = g` weakly on `O`, where `g` is measurable with `|g| ≤ M`
almost everywhere on `O`. Then `g = 0` almost everywhere on `{X ∈ O | ∇W(X) = 0}`. -/
theorem ae_eq_zero_of_fderiv_eq_zero (hd : 2 ≤ d) (hκ : 0 < κ) (hO : IsOpen O)
    (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M) :
    ∀ᵐ X, X ∈ O → fderiv ℝ W X = 0 → g X = 0 := by
  have := nontrivial_space_of_two_le hd
  set Z := {X | X ∈ O ∧ fderiv ℝ W X = 0}
  have hZm : MeasurableSet Z :=
    hO.measurableSet.inter ((measurable_fderiv ℝ W) (measurableSet_singleton 0))
  have hdens := (ae_restrict_iff' hZm).1 (Besicovitch.ae_tendsto_measure_inter_div volume Z)
  filter_upwards [hdens, ae_tendsto_average_abs_sub_ball hO hgm hg] with X₀ hX₀d hX₀leb hX₀O
    hX₀Z
  exact eq_zero_of_tendsto_density hd hκ hO hW hc hgm hg hX₀O (hX₀leb hX₀O) (hX₀d ⟨hX₀O, hX₀Z⟩)

/-- **The critical set is null where the forcing does not vanish.** Under the hypotheses of
`ae_eq_zero_of_fderiv_eq_zero`, if `g ≠ 0` almost everywhere on `O`, then
`{X ∈ O | ∇W(X) = 0}` is a null set. -/
theorem volume_fderiv_eq_zero_of_ne_zero (hd : 2 ≤ d) (hκ : 0 < κ) (hO : IsOpen O)
    (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M)
    (hg₀ : ∀ᵐ X, X ∈ O → g X ≠ 0) :
    volume {X | X ∈ O ∧ fderiv ℝ W X = 0} = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_eq_zero_of_fderiv_eq_zero hd hκ hO hW hc hgm hg, hg₀] with X h1 h2 hX
  exact h2 hX.1 (h1 hX.1 hX.2)

/-- **The critical set is null when the forcing is bounded below.** Under the hypotheses of
`ae_eq_zero_of_fderiv_eq_zero`, if `g ≥ 1 / 2` almost everywhere on `O`, then
`{X ∈ O | ∇W(X) = 0}` is a null set. -/
theorem volume_fderiv_eq_zero_of_ge (hd : 2 ≤ d) (hκ : 0 < κ) (hO : IsOpen O)
    (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O) (hc : ContinuousOn W O)
    (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M)
    (hg₂ : ∀ᵐ X, X ∈ O → 1 / 2 ≤ g X) :
    volume {X | X ∈ O ∧ fderiv ℝ W X = 0} = 0 := by
  refine volume_fderiv_eq_zero_of_ne_zero hd hκ hO hW hc hgm hg ?_
  filter_upwards [hg₂] with X hX hXO
  have := hX hXO
  exact (lt_of_lt_of_le (by norm_num) this).ne'

end SandpileBall
