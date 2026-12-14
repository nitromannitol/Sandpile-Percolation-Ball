import Mathlib
import SandpilePercolationBall.Main.Theorem
import SandpileBallAudit.Ball.SolutionBasic

/-!
# The sandpile on the supercritical percolation cluster: comparator solution

Proves `SandpileBallAudit.Ball.sandpile_limit_ball`, with the statement of `Challenge.lean`, from
`SandpileBall.sandpile_limit_ball` (`SandpilePercolationBall/Main/Theorem.lean`). The vocabulary
is that of `SolutionBasic.lean`, whose definitions have the bodies of the library's. The two
definitions that involve sequences of topplings, `IsLegalSequence` and `IsOdometer`, are matched
with the library's by induction on the list of topplings; the others are definitionally equal.
-/

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

namespace SandpileBallAudit
namespace Ball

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

/-- **Theorem 1.1.** The sandpile started from `n` grains at one vertex of the supercritical
percolation cluster has a Euclidean ball as its limit shape. -/
theorem sandpile_limit_ball (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    -- the homogenized diffusivity `κ` exists and is unique
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ (∀ κ' : ℝ, IsHomogenizedDiffusivity d p κ' → κ' = κ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          -- the rescaled stabilization converges weakly to `ρ 1_{B_b} dX`
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          -- the rescaled toppled vertices converge to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- the rescaled vertices with grains converge to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n ''
                {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- every vertex of `V` at rescaled distance less than `b - ε` eventually topples
          (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
            ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
          -- `R⁻² u_n → U` locally uniformly off the origin
          (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
              |(u n x : ℝ) / scale d n ^ 2 -
                odometerProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) ∧
          -- `R⁻² u_n` diverges along every sequence with `X_x → 0`
          (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
            Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
            Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
          -- `R⁻² u_n - R^{d-2} g_R(·, o) → U - Γ` uniformly on `V`, at the source too
          (∀ g : Site d → Site d → ℝ,
            IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
              |(u n x : ℝ) / scale d n ^ 2 -
                  scale d n ^ ((d : ℝ) - 2) *
                    shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
                poleProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) := by
  have h := SandpileBall.sandpile_limit_ball d hd p hpc hp
  rw [← isOdometer_eq] at h
  exact h

end Ball
end SandpileBallAudit
