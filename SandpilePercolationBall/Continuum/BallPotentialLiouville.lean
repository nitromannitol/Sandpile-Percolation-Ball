import SandpilePercolationBall.Continuum.MaximumPrinciple

/-!
# A Liouville theorem for weakly harmonic functions vanishing at infinity

Let `E` be a nontrivial finite-dimensional real inner product space with an additive Haar measure
`μ`. A continuous function `W : E → ℝ` which is weakly harmonic on the whole space and tends to
`0` at infinity vanishes identically (`IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact`).

## Proof

Fix `X` and `ε > 0`. Outside some ball `B_R`, `|W| ≤ ε`. The weak maximum principle on the ball
`B_{R'}`, with `R' > max R |X|`, applied to `W` and `-W`, gives `|W(X)| ≤ ε`.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A continuous weakly subharmonic function on the whole space which is eventually `≤ ε` at
infinity is everywhere `≤ ε`. -/
theorem IsWeakSubharmonicOn.le_of_eventually_le_cocompact [Nontrivial E] {W : E → ℝ}
    (hW : Continuous W) (h : IsWeakSubharmonicOn W univ μ) {ε : ℝ}
    (hε : ∀ᶠ Y in cocompact E, W Y ≤ ε) (X : E) : W X ≤ ε := by
  obtain ⟨K, hK, hKε⟩ := mem_cocompact.1 hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set R' := max R ‖X‖ + 1
  have hR' : 0 < R' := by positivity
  refine (h.mono (subset_univ _)).le_of_forall_frontier_le isBounded_ball isOpen_ball
    hW.continuousOn (fun Y hY => ?_) X
    (mem_ball_zero_iff.2 (show ‖X‖ < max R ‖X‖ + 1 by linarith [le_max_right R ‖X‖]))
  rw [frontier_ball _ hR'.ne', mem_sphere_zero_iff_norm] at hY
  refine hKε fun hYK => ?_
  have := mem_closedBall_zero_iff.1 (hR hYK)
  have : R < max R ‖X‖ + 1 := by linarith [le_max_left R ‖X‖]
  linarith

/-- **Liouville theorem.** A continuous function on a nontrivial finite-dimensional real inner
product space which is weakly harmonic on the whole space and tends to `0` at infinity vanishes
identically. -/
theorem IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact [Nontrivial E] {W : E → ℝ}
    (hW : Continuous W) (h : IsWeakHarmonicOn W univ μ)
    (hlim : Tendsto W (cocompact E) (𝓝 0)) (X : E) : W X = 0 := by
  have hneg : Tendsto (fun Y => -W Y) (cocompact E) (𝓝 0) := by simpa using hlim.neg
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · rw [zero_add]
    exact h.isWeakSubharmonicOn.le_of_eventually_le_cocompact hW
      (hlim.eventually (ge_mem_nhds hε)) X
  · have := h.neg.isWeakSubharmonicOn.le_of_eventually_le_cocompact hW.neg
      (hneg.eventually (ge_mem_nhds hε)) X
    rw [Pi.neg_apply] at this
    linarith

/-- **Liouville theorem in `ℝ^d`, `d ≥ 1`.** A continuous function on `ℝ^d` which is weakly
harmonic on the whole space and tends to `0` at infinity vanishes identically. -/
theorem IsWeakHarmonicOn.eq_zero_of_tendsto_cocompact_space {d : ℕ} (hd : d ≠ 0)
    {W : Space d → ℝ} (hW : Continuous W) (h : IsWeakHarmonicOn W univ)
    (hlim : Tendsto W (cocompact (Space d)) (𝓝 0)) : W = 0 := by
  have : NeZero d := ⟨hd⟩
  exact funext fun X => h.eq_zero_of_tendsto_cocompact hW hlim X

end SandpileBall
