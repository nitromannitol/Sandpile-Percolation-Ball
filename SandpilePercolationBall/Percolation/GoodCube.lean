import SandpilePercolationBall.Percolation.GoodCubeBridge
import SandpilePercolationBall.Percolation.GoodCubeSlab
import SandpilePercolationBall.Percolation.GoodCubePlanar
import SandpilePercolationBall.Percolation.GoodCubeTail

/-!
# The good cube estimate

For `d ≥ 2` and `p_c(d) < p`, every cube of size `N` is good in the sense of Dario and Gu
(Definitions 2.1–2.2 of arXiv:1909.10439) with probability at least `1 - C exp(-N / C)`
(`goodCubeEstimate`). This is Proposition 2.4 of Dario and Gu, which they attribute to Penrose and
Pisztora.

The proof combines results of the vendored formalizations, in their encoding of bond percolation:

* for `d ≥ 3`, the crossing estimate of Pisztora from the slab percolation theorem of Grimmett and
  Marstrand (`exists_rootedCubeLP_bound_of_three_le`);
* for `d = 2`, crossings of strips of width proportional to `N`, from the rectangle crossing
  estimate of Kesten (`exists_rootedCubeLP_bound_two`).

Both give a root of the cube joined to its faces and to every long open path inside it, outside
an event of probability exponentially small in `N`. The identification of the encodings
(`measure_not_isPreGoodCube_le_rootedCubeLP`, `lpCriticalProbability_lt`) turns this into the
same bound for pre-good cubes, and a union bound over subcubes gives good cubes
(`goodCubeEstimate_of_le_pow_mul_exp`).
-/

namespace SandpileBall

variable {d : ℕ}

/-- **Dario–Gu, Proposition 2.4** (Penrose–Pisztora): for `d ≥ 2` and `p_c(d) < p`, every cube of
size `N` is good with probability at least `1 - C exp(-N / C)`. -/
theorem goodCubeEstimate (hd : 2 ≤ d) {p : unitInterval} (hpc : criticalProbability d < p) :
    GoodCubeEstimate d p := by
  have : NeZero d := ⟨by omega⟩
  have hlp := lpCriticalProbability_lt hpc
  obtain ⟨A, κ, k, N₀, hA, hκ, h⟩ : ∃ (A κ : ℝ) (k N₀ : ℕ), 0 ≤ A ∧ 0 < κ ∧
      ∀ (z : LatticeProb.Percolation.Vertex d) (N : ℕ), N₀ ≤ N →
        ∃ a : ℤ, 0 ≤ a ∧ 10 * (d : ℤ) * a < N ∧
          LatticeProb.Percolation.latticeBondLaw d p {ω | ¬ IsRootedCubeLP ω z N a} ≤
            ENNReal.ofReal (A * ((N : ℝ) + 1) ^ k * Real.exp (-(κ * N))) := by
    rcases eq_or_lt_of_le hd with h2 | h3
    · subst h2
      exact exists_rootedCubeLP_bound_two hlp
    · exact exists_rootedCubeLP_bound_of_three_le h3 hlp
  refine goodCubeEstimate_of_le_pow_mul_exp hA hκ (k := k) (N₀ := N₀) fun z N hN => ?_
  obtain ⟨a, ha, haN, hb⟩ := h z N hN
  exact (measure_not_isPreGoodCube_le_rootedCubeLP z N ha haN).trans hb

end SandpileBall
