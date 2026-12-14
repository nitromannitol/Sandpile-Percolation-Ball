import SandpilePercolationBall.Percolation.DarioGu

/-!
# The density tail

The proof uses the concentration of the density of the infinite cluster in triadic cubes only
through the following tail bound: the density of `C∞` in a triadic cube of size `3^m` is within
`3^{-(m+1)/4}` of `θ(p)`, outside an event of probability at most `A exp(-3^{cm} / A)`, for some
constants `A, c > 0` (`DensityTail`).

Dario and Gu prove the stronger concentration at the scale `3^{-dm/2}` of the central limit
theorem (Proposition A.1 of arXiv:1909.10439). The tail bound here is proved from the good cube
estimate in `Percolation/DensityTailProof.lean` (`densityTail_of_goodCube`).
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- **Density tail.** There are `A, c > 0` such that for every triadic cube `□_m(z)`, the density
of the infinite cluster in `□_m(z)` is further than `3^{-(m+1)/4}` from `θ(p)` with probability
at most `A exp(-3^{cm} / A)`. The probability is the outer measure, so no measurability of the
event is assumed. -/
def DensityTail (d : ℕ) (p : unitInterval) : Prop :=
  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
    percolation d p
        {ω | ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ)) <
          |clusterDensity ω m z - percolationProbability d p|} ≤
      ENNReal.ofReal (A * Real.exp (-((3 : ℝ) ^ (c * m)) / A))

end SandpileBall
