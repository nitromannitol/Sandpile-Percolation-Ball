import SandpilePercolationBall.Sandpile.HarmonicMeasure
import SandpilePercolationBall.Sandpile.Growth

/-!
# Harmonic measure of a ball of the infinite cluster

For the ball `D = clusterBall ω y r` of the infinite cluster, the exit set lies in the shell of
Euclidean radii `r ≤ |z - y| < r + 1` about `y`: an exit site belongs to the infinite cluster but
not to the ball, and it is at distance one from a site of the ball. So the harmonic measure of
the ball seen from any of its sites is carried by this shell.

## Main results

* `le_dist_of_mem_exitSet_clusterBall`, `dist_lt_of_mem_exitSet_clusterBall`: the exit set of
  `clusterBall ω y r` lies in the shell `r ≤ |z - y| < r + 1`.
* `harmonicMeasure_clusterBall_eq_zero_of_dist_lt`,
  `harmonicMeasure_clusterBall_eq_zero_of_le_dist`: the harmonic measure of the ball vanishes
  off this shell.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- The exit set of `clusterBall ω y r` lies at Euclidean distance at least `r` from `y`. -/
theorem le_dist_of_mem_exitSet_clusterBall {y z : Site d} {r : ℝ}
    (hz : z ∈ exitSet ω (clusterBall ω y r)) : r ≤ dist (toEuclidean z) (toEuclidean y) := by
  have hzV := coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset y r) hz
  by_contra h
  exact notMem_of_mem_exitSet hz (mem_clusterBall.2 ⟨hzV, not_le.1 h⟩)

/-- The exit set of `clusterBall ω y r` lies at Euclidean distance less than `r + 1` from `y`. -/
theorem dist_lt_of_mem_exitSet_clusterBall {y z : Site d} {r : ℝ}
    (hz : z ∈ exitSet ω (clusterBall ω y r)) : dist (toEuclidean z) (toEuclidean y) < r + 1 := by
  obtain ⟨-, w, hw, hwz⟩ := mem_exitSet.1 hz
  calc dist (toEuclidean z) (toEuclidean y)
      ≤ dist (toEuclidean z) (toEuclidean w) + dist (toEuclidean w) (toEuclidean y) :=
        dist_triangle _ _ _
    _ < 1 + r := by
        rw [hwz.symm.dist_toEuclidean]
        exact add_lt_add_right (mem_clusterBall.1 hw).2 1
    _ = r + 1 := add_comm 1 r

/-- The harmonic measure of `clusterBall ω y r` vanishes at sites at distance less than `r` from
`y`. -/
theorem harmonicMeasure_clusterBall_eq_zero_of_dist_lt {x y z : Site d} {r : ℝ}
    (hz : dist (toEuclidean z) (toEuclidean y) < r) :
    harmonicMeasure ω (clusterBall ω y r) x z = 0 :=
  harmonicMeasure_of_notMem_exitSet fun h =>
    (not_le.2 hz) (le_dist_of_mem_exitSet_clusterBall h)

/-- The harmonic measure of `clusterBall ω y r` vanishes at sites at distance at least `r + 1`
from `y`. -/
theorem harmonicMeasure_clusterBall_eq_zero_of_le_dist {x y z : Site d} {r : ℝ}
    (hz : r + 1 ≤ dist (toEuclidean z) (toEuclidean y)) :
    harmonicMeasure ω (clusterBall ω y r) x z = 0 :=
  harmonicMeasure_of_notMem_exitSet fun h =>
    (not_lt.2 hz) (dist_lt_of_mem_exitSet_clusterBall h)

end SandpileBall
