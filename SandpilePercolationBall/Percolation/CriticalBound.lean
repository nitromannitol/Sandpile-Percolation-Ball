import SandpilePercolationBall.Percolation.GoodCubeBridge
import PercolationClusterHomogenization.Proofs.Percolation.ClusterComparison
import PercolationClusterHomogenization.Proofs.Percolation.PlanarCriticalBound
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.PercolationProofs

/-!
# The critical probability is below one

The critical probability of bond percolation on `ℤ^d` is strictly below one for `d ≥ 2`, so the
supercritical regime `p_c(d) < p < 1` is nonempty. This is deduced from the corresponding
statement for the vendored encodings of the model. The percolation probability is nondecreasing in
the parameter, so our critical probability, the supremum of the parameters with `θ = 0`, is the
infimum of the parameters with `θ > 0`, which is the critical probability of Lattice-Probability.

## Main statements

* `monotone_percolationProbability`: `θ` is nondecreasing.
* `criticalProbability_eq_lp`: our critical probability is that of Lattice-Probability.
* `criticalProbability_lt_one`: `p_c(d) < 1` for `d ≥ 2`.
-/

namespace SandpileBall

/-- The percolation probability `θ(p)` is a nondecreasing function of `p`. -/
theorem monotone_percolationProbability (d : ℕ) : Monotone (percolationProbability d) := by
  intro p q hpq
  rw [percolationProbability_eq_theta, percolationProbability_eq_theta,
    Rigidity.Percolation.theta_eq, Rigidity.Percolation.theta_eq]
  exact Percolation.Literature.theta_mono_holds
    (Percolation.Literature.LatticeModels.zdGraph d) 0 hpq

/-- Our critical probability, a supremum of the parameters with `θ = 0`, is the critical
probability of Lattice-Probability, an infimum of the parameters with `θ > 0`. -/
theorem criticalProbability_eq_lp (d : ℕ) [NeZero d] :
    criticalProbability d = LatticeProb.Percolation.criticalProbability d := by
  refine le_antisymm ?_ lpCriticalProbability_le
  refine Real.sSup_le ?_ (LatticeProb.Percolation.criticalProbability_nonneg d)
  rintro q ⟨hq, hzero⟩
  refine (LatticeProb.Percolation.le_criticalProbability_iff q).mpr fun p hp => ?_
  by_contra h
  have hmono : percolationProbability d p ≤ percolationProbability d ⟨q, hq⟩ :=
    monotone_percolationProbability d (le_of_not_ge h : (p : ℝ) ≤ q)
  rw [hzero, percolationProbability_eq_theta] at hmono
  exact hp.not_ge hmono

/-- The critical probability of bond percolation on `ℤ^d` is strictly below one when `d ≥ 2`. -/
theorem criticalProbability_lt_one {d : ℕ} (hd : 2 ≤ d) : criticalProbability d < 1 := by
  have : NeZero d := ⟨by omega⟩
  rw [criticalProbability_eq_lp]
  exact Rigidity.Percolation.criticalProbability_lt_one d hd

end SandpileBall
