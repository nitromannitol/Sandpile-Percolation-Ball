import SandpilePercolationBall.Main.Statement
import SandpilePercolationBall.Continuum.ProfileLemmas

/-!
# The homogenized Green function as a fundamental solution

The homogenized Green function `ḡ` of Dario and Gu is `Γ(|x|)` for the conductivity `a = θ κ`.
-/

open MeasureTheory Real

namespace SandpileBall

/-- The homogenized Green function `ḡ` of Dario–Gu, with diffusivity `2κ` on a cluster of
density `θ`, is the fundamental solution `Γ(|x|)` for the conductivity `a = θ κ`. -/
theorem homogenizedGreen_eq_fundamentalSolution (d : ℕ) (p : unitInterval) (κ : ℝ)
    (x : Space d) :
    homogenizedGreen d p κ x = fundamentalSolution d (homogenizedConductivity d p κ) ‖x‖ := by
  unfold homogenizedGreen fundamentalSolution homogenizedConductivity
  split_ifs with h₂
  · ring
  · rcases eq_or_ne d 0 with rfl | h₀
    · have hG : Gamma (-1) = 0 := by simpa using Gamma_neg_nat_eq_zero 1
      simp [hG]
    · rw [natCast_mul_sub_two_mul_unitBallVolume h₀ h₂]
      simp only [div_eq_mul_inv, mul_inv, inv_inv]
      ring

end SandpileBall
