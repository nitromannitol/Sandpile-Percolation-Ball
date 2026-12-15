import SandpilePercolationBall.Main.Statement
import SandpilePercolationBall.Sandpile.Basic
import SandpilePercolationBall.Walk.FullLattice

/-!
# The sandpile on `ℤ^d`: statement of Theorem 1.2 along subsequences

`ℤ^d` is the configuration `allOpen d` in which every bond is open. Start with `n` grains at the
origin, let `u_n` be the odometer function and `η_n` the stabilization, and rescale by
`R = n^{1/d}`. Every subsequence of the rescaled odometer functions has a further subsequence
that converges locally uniformly off the origin to a function `U` continuous off the origin. For
every such limit `U`, with
`K = closure {U > 0}` and `r = max_{X ∈ K} X_1`, the rescaled sets `{u_n > 0}` and `{η_n > 0}`
converge to `K` in the Hausdorff distance along the subsequence, and `U` has the form
`(2d-1) t_+² / 2` near each of the `2d` points `± r e_i`, where `t` is the depth below the
supporting hyperplane. So `K` is not a Euclidean ball, and no subsequence of the rescaled sets
`{u_n > 0}` converges to a closed Euclidean ball.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- At the rescaled lattice points, `R⁻² u_{N k}` converges to `U` uniformly on every compact set
that avoids the origin. For `U` continuous off the origin, this is locally uniform convergence off
the origin; without continuity it says nothing about `U` away from those points. -/
def IsOdometerLimitZd (d : ℕ) (u : ℕ → Site d → ℕ) (N : ℕ → ℕ) (U : Space d → ℝ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ x : Site d, scaledPosition d 0 (N k) x ∈ K →
      |(u (N k) x : ℝ) / scale d (N k) ^ 2 - U (scaledPosition d 0 (N k) x)| < ε

/-- Near the point `r s e_i`, `U` is `(2d-1) t_+² / 2` in the depth `t = r - s X_i`. -/
def HasFlatPole (d : ℕ) (U : Space d → ℝ) (r ε : ℝ) (i : Fin d) (s : ℝ) : Prop :=
  ∀ X : Space d, |r - s * X i| < ε → (∀ j, j ≠ i → |X j| < ε) →
    U X = (2 * d - 1) * max (r - s * X i) 0 ^ 2 / 2

/-- **Theorem 1.2, along subsequences.** -/
def SandpileZdStatement (d : ℕ) (hd : 2 ≤ d) : Prop :=
  -- the sandpile started from `n` grains at the origin stabilizes
  (∀ n : ℕ, ∃ u : Site d → ℕ, IsOdometer (allOpen d) 0 n u) ∧
  ∀ u : ℕ → Site d → ℕ, (∀ n, IsOdometer (allOpen d) 0 n (u n)) →
    -- every subsequence has a further subsequence along which the odometers converge
    (∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ U : Space d → ℝ, ContinuousOn U {0}ᶜ ∧
        IsOdometerLimitZd d u (ψ ∘ ψ') U) ∧
    -- along every such subsequence
    (∀ N : ℕ → ℕ, StrictMono N → ∀ U : Space d → ℝ, ContinuousOn U {0}ᶜ →
      IsOdometerLimitZd d u N U →
      ∃ r : ℝ, 0 < r ∧ IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) ''
          closure {X | 0 < U X}) r ∧
        -- the rescaled toppled vertices and vertices with grains converge to `K`
        Tendsto (fun k => Metric.hausdorffEDist
            (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (closure {X | 0 < U X}))
          atTop (𝓝 0) ∧
        Tendsto (fun k => Metric.hausdorffEDist
            (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x})
            (closure {X | 0 < U X}))
          atTop (𝓝 0) ∧
        -- flat boundary at the `2d` poles
        (∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d, HasFlatPole d U r ε i 1 ∧ HasFlatPole d U r ε i (-1)) ∧
        -- so the limit shape is not a Euclidean ball
        ∀ (c : Space d) (b : ℝ), closure {X | 0 < U X} ≠ Metric.closedBall c b) ∧
    -- no subsequence of the rescaled toppled sets converges to a closed Euclidean ball
    ∀ N : ℕ → ℕ, StrictMono N → ∀ (c : Space d) (b : ℝ),
      ¬ Tendsto (fun k => Metric.hausdorffEDist
          (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (Metric.closedBall c b))
        atTop (𝓝 0)

end SandpileBall
