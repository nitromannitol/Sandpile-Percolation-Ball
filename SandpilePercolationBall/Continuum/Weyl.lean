import SandpilePercolationBall.Continuum.WeakHarmonic

/-!
# Weyl's lemma for continuous functions

Let `E` be a finite-dimensional real inner product space with an additive Haar measure `μ`.

**Weyl's lemma** (`IsWeakHarmonicOn.harmonicOnNhd`): if `O ⊆ E` is open and `W` is continuous on
`O` and weakly harmonic on `O`, then `W` is harmonic on `O`: it is `C²` (indeed `C^∞`) near every
point of `O` and `Δ W = 0` there.

## Proof

Fix `X₀ ∈ O` and `R > 0` with `closedBall X₀ (4 R) ⊆ O`, and replace `W` by its restriction `V` to
`closedBall X₀ (4 R)` (extended by zero), which is integrable and still weakly harmonic on that
ball. By the weak mean value property `V = V ⋆ ρ_R` on `ball X₀ R`; the right-hand side is smooth,
and its Laplacian `∫ V Δ[ρ_R(w - ·)]` vanishes by weak harmonicity. Hence `W` agrees near `X₀` with
a harmonic function.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology Metric Function

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- Near a point of `O`, a continuous weakly harmonic function agrees with its mollification,
which is smooth and harmonic. -/
theorem IsWeakHarmonicOn.exists_eventuallyEq_mollify {W : E → ℝ} {O : Set E} (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakHarmonicOn W O μ) {X₀ : E} (hX₀ : X₀ ∈ O) :
    ∃ (R : ℝ) (V : E → ℝ), 0 < R ∧ LocallyIntegrable V μ ∧
      W =ᶠ[𝓝 X₀] mollify μ R V ∧ ∀ w ∈ ball X₀ R, Δ (mollify μ R V) w = 0 := by
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO X₀ hX₀
  set R := ε / 5 with hRdef
  have hR : 0 < R := by positivity
  set K := closedBall X₀ (4 * R)
  have hKO : K ⊆ O := (closedBall_subset_ball (by linarith)).trans hεO
  set V := K.indicator W
  have hVloc : LocallyIntegrable V μ :=
    (((hW.mono hKO).integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall).locallyIntegrable
  have hVeq : EqOn V W K := fun x hx => indicator_of_mem hx W
  have hVc : ContinuousOn V K := (hW.mono hKO).congr hVeq
  have hVh : IsWeakHarmonicOn V K μ := h.indicator subset_rfl hKO
  refine ⟨R, V, hR, hVloc, ?_, fun w hw => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with z hz
    rw [mem_ball] at hz
    have hsub : closedBall z (3 * R) ⊆ K := closedBall_subset_closedBall' (by linarith)
    rw [← (hVh.mono hsub).eq_mollify hR hVloc (hVc.mono hsub),
      hVeq (mem_closedBall.2 (by linarith))]
  · rw [mem_ball] at hw
    exact laplacian_mollify_eq_zero hR hVloc (hVh.mono (closedBall_subset_closedBall'
      (by linarith)))

/-- **Weyl's lemma.** A function that is continuous on an open set `O` and weakly harmonic on `O`
is harmonic on `O`. -/
theorem IsWeakHarmonicOn.harmonicOnNhd {W : E → ℝ} {O : Set E} (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakHarmonicOn W O μ) : HarmonicOnNhd W O := by
  intro X₀ hX₀
  obtain ⟨R, V, hR, hVloc, hWV, hΔ⟩ := h.exists_eventuallyEq_mollify hO hW hX₀
  refine (harmonicAt_congr_nhds hWV).2 ⟨(contDiff_mollify hR hVloc).contDiffAt, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hR)] with w hw
  exact hΔ w hw

/-- A function that is continuous on an open set `O` and weakly harmonic on `O` is smooth on `O`. -/
theorem IsWeakHarmonicOn.contDiffOn {W : E → ℝ} {O : Set E} (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakHarmonicOn W O μ) {n : ℕ∞} : ContDiffOn ℝ n W O := by
  intro X₀ hX₀
  obtain ⟨R, V, hR, hVloc, hWV, -⟩ := h.exists_eventuallyEq_mollify hO hW hX₀
  exact ((contDiff_mollify hR hVloc).contDiffAt.congr_of_eventuallyEq hWV).contDiffWithinAt

end SandpileBall
