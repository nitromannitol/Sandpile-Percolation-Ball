import SandpilePercolationBall.Zd.Statement

/-!
# The sandpile on `ℤ^d`: statement of Theorem 1.2

`ℤ^d` is the configuration `allOpen d` in which every bond is open. Start with `n` grains at the
origin, let `u_n` be the odometer function and `η_n` the stabilization, and rescale by
`R = n^{1/d}`. The rescaled odometer functions converge, uniformly on `{|X| ≥ ε}` for every
`ε > 0`, to a function `U` continuous off the origin. With `K = closure {U > 0}` and
`r = max_{X ∈ K} X_1`, the rescaled sets `{u_n > 0}` and `{η_n > 0}` converge to `K` in the
Hausdorff distance, and `U` has the form `(2d-1) t_+² / 2` near each of the `2d` points `± r e_i`,
where `t` is the depth below the supporting hyperplane. So `K` is not a Euclidean ball.
-/

open Filter Topology

namespace SandpileBall

/-- **Theorem 1.2.** -/
def SandpileZdWholeStatement (d : ℕ) (hd : 2 ≤ d) : Prop :=
  -- the sandpile started from `n` grains at the origin stabilizes
  (∀ n : ℕ, ∃ u : Site d → ℕ, IsOdometer (allOpen d) 0 n u) ∧
  ∀ u : ℕ → Site d → ℕ, (∀ n, IsOdometer (allOpen d) 0 n (u n)) →
    ∃ U : Space d → ℝ, ContinuousOn U {0}ᶜ ∧
      -- the rescaled odometers converge to `U`, uniformly on `{|X| ≥ ε}`
      (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x : Site d,
        ε ≤ ‖scaledPosition d 0 n x‖ →
          |(u n x : ℝ) / scale d n ^ 2 - U (scaledPosition d 0 n x)| < δ) ∧
      ∃ r : ℝ, 0 < r ∧ IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) ''
          closure {X | 0 < U X}) r ∧
        -- the rescaled toppled vertices and vertices with grains converge to `K`
        Tendsto (fun n => Metric.hausdorffEDist
            (scaledPosition d 0 n '' {x | 0 < u n x}) (closure {X | 0 < U X}))
          atTop (𝓝 0) ∧
        Tendsto (fun n => Metric.hausdorffEDist
            (scaledPosition d 0 n '' {x | 0 < heights (allOpen d) 0 n (u n) x})
            (closure {X | 0 < U X}))
          atTop (𝓝 0) ∧
        -- flat boundary at the `2d` poles
        (∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d, HasFlatPole d U r ε i 1 ∧ HasFlatPole d U r ε i (-1)) ∧
        -- so the limit shape is not a Euclidean ball
        ∀ (c : Space d) (b : ℝ), closure {X | 0 < U X} ≠ Metric.closedBall c b

end SandpileBall
