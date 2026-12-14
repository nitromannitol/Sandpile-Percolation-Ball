import Rigidity.Proofs.Green.GreenQuantitativeThree

/-!
# Theorem 1 of Dario and Gu with a fixed variance

The vendored statement of Theorem 1 of Dario and Gu (the quantitative local limit theorem for the
heat kernel of the walk on the infinite cluster), `Rigidity.Green.DarioGuHeatKernelD`, asserts that
*some* variance `σ > 0` works. Identifying the homogenized diffusivity needs the estimate for a
named `σ`, so `HeatKernelBodyD d p σ` is the body of that statement for a fixed `σ`, and
`DarioGuHeatKernelD` is equivalent to the existence of such a `σ` for every supercritical `p`
(`darioGuHeatKernelD_iff`).

The objects are those of the vendored formalizations: `openHeatD ω t x y` is the heat kernel of the
walk that jumps at rate one along each open bond, `gaussianHeatD d σ t z` is the Gaussian kernel
`(2πσt)^{-d/2} exp(-|z|²/(2σt))`, and `theta d p` is the probability that the origin lies in an
infinite cluster.
-/

namespace SandpileBall

open MeasureTheory

/-- The estimate of Theorem 1 of Dario and Gu for the variance `σ`: for every `δ > 0` there are
`C, s > 0` such that every pole `y` has a random scale `T` with tail `C exp(-R^s / C)`, beyond which
`|p_t(x, y) - θ⁻¹ p̄_σ(t, x - y)| ≤ C t^{-d/2 - (1/2 - δ)} exp(-|x - y|² / (C t))` for `x, y` in
the infinite cluster, `t ≥ 1` and `|x - y| ≤ t`. -/
def HeatKernelBodyD (d : ℕ) (p : unitInterval) (σ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y : LatticeProb.Percolation.Vertex d,
    ∃ T : LatticeProb.Percolation.Configuration d → ℝ, Measurable T ∧ (∀ ω, 0 ≤ T ω) ∧
      (∀ R : ℝ, 0 ≤ R →
        LatticeProb.Percolation.latticeBondLaw d p {ω | R ≤ T ω} ≤
          ENNReal.ofReal (C * Real.exp (-Real.rpow R s / C))) ∧
      ∀ᵐ ω ∂LatticeProb.Percolation.latticeBondLaw d p,
        ∀ h : LatticeProb.Percolation.HasUniqueInfiniteOpenComponent ω,
          y ∈ (LatticeProb.Percolation.uniqueInfiniteComponent h).supp →
          ∀ x ∈ (LatticeProb.Percolation.uniqueInfiniteComponent h).supp,
          ∀ t : ℝ, 1 ≤ t → T ω ≤ t → ‖Rigidity.Green.edzD x y‖ ≤ t →
            |Rigidity.Green.openHeatD ω t x y -
                (LatticeProb.Percolation.theta d p)⁻¹ *
                  Rigidity.Green.gaussianHeatD d σ t (Rigidity.Green.edzD x y)| ≤
              C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) *
                Real.exp (-(‖Rigidity.Green.edzD x y‖ ^ 2 / (C * t)))

/-- `DarioGuHeatKernelD` says exactly that every supercritical `p` has a variance `σ > 0` for which
`HeatKernelBodyD d p σ` holds. -/
theorem darioGuHeatKernelD_iff {d : ℕ} [NeZero d] :
    Rigidity.Green.DarioGuHeatKernelD d ↔
      ∀ p : unitInterval, LatticeProb.Percolation.criticalProbability d < (p : ℝ) →
        (p : ℝ) < 1 → ∃ σ : ℝ, 0 < σ ∧ HeatKernelBodyD d p σ :=
  Iff.rfl

end SandpileBall
