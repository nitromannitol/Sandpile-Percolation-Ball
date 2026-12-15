import SandpilePercolationBall.Zd.WholeStatement
import SandpilePercolationBall.Zd.Theorem
import SandpilePercolationBall.Zd.Periodic

/-!
# The sandpile on `ℤ^d`: Theorem 1.2

The paper takes the convergence of the whole sequence of rescaled odometers from Pegden and Smart.
Here it comes from the formalization of their theorem in Random-Abelian-Sandpile, stated there for
periodic digraphs and applied to `PeriodicGraph.lattice d` (`lattice_periodicSandpileStatement`,
which on `ℤ^d` is Theorem 4.2 of Pegden and Smart with their Remark 4.3). By
`isOdometer_lattice`, the odometers of `allOpen d` are odometers of `lattice d`, whose rescaled
odometers converge uniformly on `{|X| ≥ ε}` to a limit `U = Φ - Φ * f`, continuous off the origin.
Theorem 1.2 along subsequences (`sandpileZdStatement`), applied to the whole sequence, gives the
rest.

## Main results

* `sandpileZdWholeStatement`: Theorem 1.2.
-/

open Filter Topology RandomSandpile RandomSandpile.PeriodicGraph

namespace SandpileBall

variable {d : ℕ}

/-- **Theorem 1.2.** -/
theorem sandpileZdWholeStatement (hd : 2 ≤ d) : SandpileZdWholeStatement d hd := by
  obtain ⟨hex, hsub⟩ := sandpileZdStatement hd
  refine ⟨hex, fun u hu => ?_⟩
  have hu' : ∀ n, (lattice d).IsOdometer (0, ()) n (fun x => u n x.1) :=
    fun n => isOdometer_lattice (by omega) (hu n)
  obtain ⟨-, -, hT⟩ := lattice_periodicSandpileStatement hd
  obtain ⟨hB, hT'⟩ := hT 0 (lattice_isHarmonicOffset_zero d)
  obtain ⟨-, f, U, -, hunif, -, -, hlim, -, -⟩ := hT' hB (fun n x => u n x.1) hu'
  -- `U = Φ - Φ * f` off the origin is continuous there
  have hN : Continuous (ellipticNewtonPotential hB f) :=
    (contDiff_one_ellipticNewtonPotential hd hB hlim.1 ⟨_, hlim.abs_density_le⟩
      hlim.hasCompactSupport_density).continuous
  have hUc : ContinuousOn U {0}ᶜ :=
    ((continuousOn_ellipticFundamentalSolution hB).sub hN.continuousOn).congr
      fun X hX => hlim.2.2.2.2.1 X hX
  -- the whole sequence converges uniformly on `{|X| ≥ ε}`
  have hconv : ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x : Site d,
      ε ≤ ‖scaledPosition d 0 n x‖ →
        |(u n x : ℝ) / scale d n ^ 2 - U (scaledPosition d 0 n x)| < δ := by
    intro ε hε δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hunif ε hε ()) δ hδ,
      eventually_ge_atTop 1] with n hn hn1 x hx
    have h := hn _ hx
    rw [rescaledOdometer_scaledPosition hn1, Real.dist_eq, abs_sub_comm] at h
    exact h
  -- in particular along the whole sequence on compact sets avoiding the origin
  have hlimZd : IsOdometerLimitZd d u id U := by
    intro K hK h0 δ hδ
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hK.isClosed.isOpen_compl.mem_nhds h0)
    filter_upwards [hconv ε hε δ hδ] with n hn x hx
    refine hn x (not_lt.1 fun hlt => hball ?_ hx)
    rwa [Metric.mem_ball, dist_zero_right]
  obtain ⟨-, hN', -⟩ := hsub u hu
  obtain ⟨r, hr, hgr, h1, h2, hflat, hball⟩ := hN' id strictMono_id U hUc hlimZd
  exact ⟨U, hUc, hconv, r, hr, hgr, h1, h2, hflat, hball⟩

end SandpileBall
