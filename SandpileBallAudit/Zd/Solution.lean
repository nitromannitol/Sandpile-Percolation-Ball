import Mathlib
import SandpilePercolationBall.Zd.Theorem
import SandpilePercolationBall.Zd.WholeSequence
import SandpileBallAudit.Zd.SolutionBasic

/-!
# The sandpile on `ℤ^d`: comparator solution

Proves `SandpileBallAudit.Zd.sandpile_zd` and `SandpileBallAudit.Zd.sandpile_zd_whole`, with the
statements of `Challenge.lean`, from `SandpileBall.sandpileZdStatement`
(`SandpilePercolationBall/Zd/Theorem.lean`) and `SandpileBall.sandpileZdWholeStatement`
(`SandpilePercolationBall/Zd/WholeSequence.lean`). The vocabulary
is that of `SolutionBasic.lean`, whose definitions have the bodies of the library's. The two
definitions that involve sequences of topplings, `IsLegalSequence` and `IsOdometer`, are matched
with the library's by induction on the list of topplings; the others are definitionally equal.
-/

open Filter Topology

namespace SandpileBallAudit
namespace Zd

/-- The restated sequences of legal topplings are those of the library. -/
theorem isLegalSequence_eq {d : ℕ} (ω : Config d) :
    IsLegalSequence ω = SandpileBall.IsLegalSequence ω := by
  funext η xs
  induction xs generalizing η with
  | nil => rfl
  | cons x xs ih =>
    simp only [IsLegalSequence, SandpileBall.IsLegalSequence, ih]
    rfl

/-- The restated odometer functions are those of the library. -/
theorem isOdometer_eq (d : ℕ) : @IsOdometer d = @SandpileBall.IsOdometer d := by
  funext ω o n u
  simp only [IsOdometer, SandpileBall.IsOdometer, isLegalSequence_eq]
  rfl

/-- **Theorem 1.2, along subsequences.** Every subsequence of the rescaled odometer functions of the
sandpile on `ℤ^d` has a further subsequence converging locally uniformly off the origin, and every
such limit has flat boundary at the `2d` poles and is therefore not a Euclidean ball. -/
theorem sandpile_zd (d : ℕ) (hd : 2 ≤ d) :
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
          atTop (𝓝 0) := by
  have h := SandpileBall.sandpileZdStatement hd
  rw [SandpileBall.SandpileZdStatement, ← isOdometer_eq] at h
  exact h

/-- **Theorem 1.2.** The rescaled odometer functions of the sandpile on `ℤ^d` converge, uniformly on
`{|X| ≥ ε}` for every `ε > 0`, to a function continuous off the origin, whose limit shape has flat
boundary at the `2d` poles and is therefore not a Euclidean ball. -/
theorem sandpile_zd_whole (d : ℕ) (hd : 2 ≤ d) :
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
          ∀ (c : Space d) (b : ℝ), closure {X | 0 < U X} ≠ Metric.closedBall c b := by
  have h := SandpileBall.sandpileZdWholeStatement hd
  rw [SandpileBall.SandpileZdWholeStatement, ← isOdometer_eq] at h
  exact h

end Zd
end SandpileBallAudit
