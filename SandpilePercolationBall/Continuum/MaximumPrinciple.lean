import SandpilePercolationBall.Continuum.WeakHarmonic
import SandpilePercolationBall.Lattice.Basic

/-!
# The weak maximum principle for weakly subharmonic functions

Let `E` be a nontrivial finite-dimensional real inner product space with an additive Haar measure
`μ`, and let `O ⊆ E` be bounded and open. If `W` is continuous on `closure O` and weakly
subharmonic on `O`, then `W ≤ M` on `frontier O` implies `W ≤ M` on `O`
(`IsWeakSubharmonicOn.le_of_forall_frontier_le`).

Nontriviality of `E` is necessary: in a zero-dimensional space, `O = univ` is bounded, open and
has empty frontier, every function is weakly subharmonic, and the conclusion fails.

## Proof

Suppose `W > M` somewhere in `O`. The maximum `m` of `W` over the compact set `closure O` is then
attained only in `O`. Fix `u ≠ 0` and choose a maximum point `p` of `W` maximizing `⟪·, u⟫` among
all maximum points. By the weak sub-mean value property, `m = W(p) ≤ ∫ W(p - t) ρ_R(t) dt` for a
small radius `R`, while `W(p - t) ≤ m` wherever `ρ_R(t) > 0`. Hence `W(p - t) = m` wherever
`ρ_R(t) > 0`: otherwise the continuous nonnegative function `ρ_R(t) (m - W(p - t))` would be
positive near some point and have positive integral. In particular `W = m` at the point
`p + (R/2) u/‖u‖`, a maximum point with a larger value of `⟪·, u⟫`: a contradiction.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function
open scoped RealInnerProductSpace

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Weak maximum principle.** Let `O` be a bounded open subset of a nontrivial
finite-dimensional real inner product space, and let `W` be continuous on `closure O` and weakly
subharmonic on `O`. If `W ≤ M` on `frontier O`, then `W ≤ M` on `O`. -/
theorem IsWeakSubharmonicOn.le_of_forall_frontier_le [Nontrivial E] {W : E → ℝ} {O : Set E}
    (hOb : Bornology.IsBounded O) (hO : IsOpen O) (hW : ContinuousOn W (closure O))
    (h : IsWeakSubharmonicOn W O μ) {M : ℝ} (hM : ∀ Y ∈ frontier O, W Y ≤ M) :
    ∀ X ∈ O, W X ≤ M := by
  intro X hX
  by_contra hXM
  push Not at hXM
  set K := closure O
  have hK : IsCompact K := hOb.isCompact_closure
  have hOK : O ⊆ K := subset_closure
  -- the maximum `m` of `W` on `closure O`
  obtain ⟨p₀, hp₀K, hp₀⟩ := hK.exists_isMaxOn ⟨X, hOK hX⟩ hW
  set m := W p₀
  have hmax : ∀ y ∈ K, W y ≤ m := fun y hy => hp₀ hy
  -- a maximum point `p` maximizing `⟪·, u⟫` among all maximum points
  have hS : IsCompact (K ∩ W ⁻¹' {m}) := hK.of_isClosed_subset
    (hW.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  obtain ⟨p, ⟨hpK, hpm⟩, hp⟩ := hS.exists_isMaxOn ⟨p₀, hp₀K, rfl⟩
    (continuous_id.inner continuous_const : Continuous fun y : E => ⟪y, u⟫).continuousOn
  have hpm' : W p = m := hpm
  have hpO : p ∈ O := by
    have hpf : p ∉ frontier O := fun hpf => by linarith [hM p hpf, hmax X (hOK hX)]
    have hpK' : p ∈ interior O ∪ frontier O := closure_eq_interior_union_frontier O ▸ hpK
    rw [hO.interior_eq] at hpK'
    exact hpK'.resolve_right hpf
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO p hpO
  set R := ε / 4 with hRdef
  have hR : 0 < R := by positivity
  have hBO : closedBall p (3 * R) ⊆ O := (closedBall_subset_ball (by linarith)).trans hεO
  -- the weak sub-mean value property at `p`, for `W` restricted to `closure O`
  set V := K.indicator W
  have hVloc : LocallyIntegrable V μ :=
    ((hW.integrableOn_compact hK).integrable_indicator
      isClosed_closure.measurableSet).locallyIntegrable
  have hVeq : EqOn V W K := fun y hy => indicator_of_mem hy W
  have hsub : V p ≤ mollify μ R V p :=
    (h.indicator (hBO.trans hOK) hBO).le_mollify hR hVloc
      ((hW.mono (hBO.trans hOK)).congr (hVeq.mono (hBO.trans hOK)))
  rw [hVeq hpK, hpm', mollify_eq_integral_sub] at hsub
  -- the competitor `p - t₀ = p + (R / 2) u / ‖u‖`
  have hnu : 0 < ‖u‖ := norm_pos_iff.2 hu
  set t₀ : E := (-(R / 2 * ‖u‖⁻¹)) • u
  have ht₀ : ‖t₀‖ = R / 2 := by
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  have hball : ∀ t : E, ‖t‖ < 4 * R → p - t ∈ O := fun t ht =>
    hεO (by rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith)
  have hqO : p - t₀ ∈ O := hball t₀ (by rw [ht₀]; linarith)
  have hWq : W (p - t₀) = m := by
    by_contra hne
    have hlt : W (p - t₀) < m := lt_of_le_of_ne (hmax _ (hOK hqO)) hne
    set g : E → ℝ := fun t => mollifier μ R t * (m - V (p - t))
    have hg0 : ∀ t, 0 ≤ g t := by
      intro t
      rcases lt_or_ge ‖t‖ R with ht | ht
      · have hpt : p - t ∈ K := hOK (hball t (by linarith))
        exact mul_nonneg (mollifier_nonneg R t)
          (sub_nonneg.2 (by rw [hVeq hpt]; exact hmax _ hpt))
      · simp [g, mollifier_eq_zero hR ht]
    have hgeq : ∀ t, g t = m * mollifier μ R t - V (p - t) * mollifier μ R t := fun t => by
      simp only [g]
      ring
    have hgint : Integrable g μ :=
      (((integrable_mollifier hR).const_mul m).sub
        (integrable_mollify_integrand hR hVloc p)).congr
        (Eventually.of_forall fun t => (hgeq t).symm)
    have hcont : ContinuousAt g t₀ := by
      have hWc : ContinuousAt W (p - t₀) :=
        hW.continuousAt (mem_of_superset (hO.mem_nhds hqO) hOK)
      have hVc : ContinuousAt V (p - t₀) :=
        hWc.congr (eventuallyEq_of_mem (hO.mem_nhds hqO) (hVeq.mono hOK).symm)
      exact (continuous_mollifier R).continuousAt.mul
        (continuousAt_const.sub (hVc.comp (continuousAt_const.sub continuousAt_id)))
    have hgt₀ : 0 < g t₀ := mul_pos (mollifier_pos hR (by rw [ht₀]; linarith))
      (sub_pos.2 (by rw [hVeq (hOK hqO)]; exact hlt))
    have hpos : 0 < ∫ t, g t ∂μ := by
      rw [integral_pos_iff_support_of_nonneg hg0 hgint]
      obtain ⟨r', hr', hr'g⟩ := Metric.mem_nhds_iff.1 (hcont.eventually (lt_mem_nhds hgt₀))
      exact (measure_ball_pos μ t₀ hr').trans_le (measure_mono fun t ht => (hr'g ht).ne')
    have hint : ∫ t, g t ∂μ = m - ∫ t, V (p - t) * mollifier μ R t ∂μ := by
      rw [integral_congr_ae (Eventually.of_forall hgeq),
        integral_sub ((integrable_mollifier hR).const_mul m)
          (integrable_mollify_integrand hR hVloc p),
        integral_const_mul, integral_mollifier hR, mul_one]
    linarith
  -- `p - t₀` is a maximum point with a larger value of `⟪·, u⟫`
  have h1 : ⟪p - t₀, u⟫ ≤ ⟪p, u⟫ := hp ⟨hOK hqO, hWq⟩
  have h2 : ⟪t₀, u⟫ = -(R / 2 * ‖u‖⁻¹ * ‖u‖ ^ 2) := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have h3 : 0 < R / 2 * ‖u‖⁻¹ * ‖u‖ ^ 2 := by positivity
  rw [inner_sub_left, h2] at h1
  linarith

/-- **Weak maximum principle in `ℝ^d`, `d ≥ 1`.** Let `O ⊆ ℝ^d` be bounded and open, and let `W`
be continuous on `closure O` and weakly subharmonic on `O`. If `W ≤ M` on `frontier O`, then
`W ≤ M` on `O`. -/
theorem IsWeakSubharmonicOn.le_of_forall_frontier_le_space {d : ℕ} (hd : d ≠ 0)
    {W : Space d → ℝ} {O : Set (Space d)} (hOb : Bornology.IsBounded O) (hO : IsOpen O)
    (hW : ContinuousOn W (closure O)) (h : IsWeakSubharmonicOn W O) {M : ℝ}
    (hM : ∀ Y ∈ frontier O, W Y ≤ M) : ∀ X ∈ O, W X ≤ M := by
  have : NeZero d := ⟨hd⟩
  exact h.le_of_forall_frontier_le hOb hO hW hM

end SandpileBall
