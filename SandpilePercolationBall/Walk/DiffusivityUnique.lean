import SandpilePercolationBall.Walk.Diffusivity

/-!
# Uniqueness of the homogenized diffusivity

If `θ(p) > 0`, the homogenized diffusivity is unique. The event `{0 ∈ C∞}` has positive
probability, so it meets the intersection of the two almost sure events of
`IsHomogenizedDiffusivity d p κ₁` and `IsHomogenizedDiffusivity d p κ₂`; this only uses the
subadditivity of the outer measure, and no measurability. For such a configuration and a
nonzero `ξ`, the two limits of `exp(-tL) e_{ξ/√t} (0)` agree:
`exp(-κ₁ |ξ|²) = exp(-κ₂ |ξ|²)`, hence `κ₁ = κ₂`. A nonzero `ξ` exists because the cluster of
the origin is infinite, so it contains a site `x ≠ 0`; take `ξ = x`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- **Uniqueness of the homogenized diffusivity.** If `θ(p) > 0`, there is at most one `κ`
with `IsHomogenizedDiffusivity d p κ`. -/
theorem IsHomogenizedDiffusivity.unique {p : unitInterval} {κ₁ κ₂ : ℝ}
    (h₁ : IsHomogenizedDiffusivity d p κ₁) (h₂ : IsHomogenizedDiffusivity d p κ₂)
    (hθ : 0 < percolationProbability d p) : κ₁ = κ₂ := by
  have hpos : percolation d p {ω | (0 : Site d) ∈ infiniteCluster ω} ≠ 0 := by
    intro h0
    rw [percolationProbability, measureReal_def, h0, ENNReal.toReal_zero] at hθ
    exact lt_irrefl _ hθ
  obtain ⟨ω, hω0, hω⟩ : ∃ ω, (0 : Site d) ∈ infiniteCluster ω ∧
      (((0 : Site d) ∈ infiniteCluster ω → ∀ ξ : Space d,
        Tendsto (fun t : ℝ => heatSemigroup ω t (scaledPlaneWave ξ t) 0) atTop
          (𝓝 (Complex.exp (-(κ₁ * ‖ξ‖ ^ 2 : ℝ))))) ∧
      ((0 : Site d) ∈ infiniteCluster ω → ∀ ξ : Space d,
        Tendsto (fun t : ℝ => heatSemigroup ω t (scaledPlaneWave ξ t) 0) atTop
          (𝓝 (Complex.exp (-(κ₂ * ‖ξ‖ ^ 2 : ℝ)))))) := by
    by_contra hcon
    exact hpos (measure_mono_null (fun ω hω0 hgood => hcon ⟨ω, hω0, hgood⟩)
      (ae_iff.1 (h₁.2.and h₂.2)))
  have hinf : (cluster ω 0).Infinite := hω0
  obtain ⟨x, -, hx⟩ := hinf.nontrivial.exists_ne 0
  have hξ : ‖toEuclidean x‖ ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => hx (toEuclidean_injective ?_))
    rw [h, toEuclidean_zero]
  have he := tendsto_nhds_unique (hω.1 hω0 (toEuclidean x)) (hω.2 hω0 (toEuclidean x))
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.ofReal_inj, Real.exp_eq_exp, neg_inj] at he
  exact mul_right_cancel₀ hξ he

end SandpileBall
