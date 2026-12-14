/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Vendor/FormalMathPercolation/Literature/BernoulliPercolationProofs.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
/-
Vendored from `anthropics/formal-math` (https://github.com/anthropics/formal-math), commit
795efb86f191735c5481675763537cfb4ff37e55, file `percolation/Percolation/Literature/BernoulliPercolationProofs.lean`.
Copyright 2026 Anthropic, PBC; licensed under the Apache License, Version 2.0 (see `LICENSE` and
`NOTICE` in this directory).  The only change to the original source is the module path of the
`import` lines.
-/
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.BernoulliPercolation
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.ConnectivityProofs
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.KestenTheorem
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.PercolationProofs
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.RSWProofs
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.SharpnessDCTProofs
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Literature.UniquenessInfiniteCluster
import PercolationClusterHomogenization.Vendor.FormalMathPercolation.Util.Linter

/-!
# Proofs of the critical-probability facts for Bernoulli bond percolation

Discharges of named facts stated in
`BernoulliPercolation.lean`.

* `theta_pos_of_criticalProb_lt_holds : theta_pos_of_criticalProb_lt` — `θ_x(p) > 0` for
  `p > p_c` (Grimmett (1999), §1.4, p. 13), again from `theta_mono_holds`.

Locator note: the docstrings of the two facts in `BernoulliPercolation.lean` cite "§1.4 (1.11)";
in the 2nd edition (1999) the formula `p_c = sup{p : θ(p) = 0}` is equation (1.8) on p. 13 and
`θ(p) = P_p(|C| = ∞)` is (1.6). The statements themselves are as printed (no misstatement).
-/

namespace Percolation.Literature

open MeasureTheory ProbabilityTheory LatticeModels
open scoped ProbabilityTheory ENNReal

variable {V : Type*}

/-- The named fact `theta_pos_of_criticalProb_lt`, `θ_x(p) > 0`
for `p > p_c`. From `p_c = inf ({θ_x > 0} ∪ {1}) < p ≤ 1` there is `q < p` with `θ_x(q) > 0`,
and `θ_x(q) ≤ θ_x(p)` by monotonicity (`Percolation.Literature.theta_mono_holds`). (Grimmett,
*Percolation* (2nd ed., 1999), §1.4, p. 13: "`θ(p) > 0` if `p > p_c`"; monotone coupling
Thm. (2.1), p. 32.) [cite: GrimmettPercolation1999, §1.4 p. 13; Thm. (2.1) p. 32] -/
theorem theta_pos_of_criticalProb_lt_holds : theta_pos_of_criticalProb_lt (V := V) := by
  intro _ G x p h
  obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt
    (⟨1, Or.inr rfl⟩ : ({q : ℝ | ∃ h : q ∈ unitInterval, 0 < theta G x ⟨q, h⟩} ∪ {1}).Nonempty) h
  rcases hq with ⟨hq01, hθ⟩ | hq1
  · exact hθ.trans_le (theta_mono_holds G x (show (⟨q, hq01⟩ : unitInterval) ≤ p from hqp.le))
  · rw [Set.mem_singleton_iff] at hq1
    exact absurd (hq1 ▸ hqp) (not_lt.2 p.2.2)

/-!
Aizenman–Kesten–Newman, *Comm. Math. Phys.* 111 (1987) 505–531, Prop. 1.1 (p. 507); Grimmett,
*Percolation* (2nd ed., 1999), Thm. (8.1), p. 198 (proof of Burton–Keane 1989); Kesten, *Comm. Math.
Phys.* 74 (1980), Thm. 2 (1.5).
-/

end Percolation.Literature
