import SandpilePercolationBall.Continuum.NewtonPotential
import SandpilePercolationBall.LocalDensity.Statement

/-!
# The Newtonian potential of a uniform ball

For a density `σ` which is constant equal to `lam` on a set `O`, the Newtonian potential
`N = newtonPotential d a σ` solves `-a Δ N = lam` weakly on `O`, and `Γ - N` solves
`-a Δ (Γ - N) = -lam` weakly on `O` as soon as `0 ∉ O`. For the uniform density `ρ 1_{B̄_b}` of
the ball of radius `b = ballRadius d ρ`, of total mass `ρ ω_d b^d = 1`:

* `isWeakPoissonSolution_newtonPotential_ball`: `-a Δ N = ρ` weakly on the open ball;
* `isWeakPoissonSolution_newtonPotential_compl_closedBall`: `N` is weakly harmonic outside the
  closed ball;
* `isWeakPoissonSolution_fundamentalSolution_sub_newtonPotential_ball`: `-a Δ (Γ - N) = -ρ`
  weakly on the punctured open ball, which is the equation satisfied by the profile
  `U = odometerProfile d a ρ`;
* `tendsto_fundamentalSolution_sub_newtonPotential_ball`: `Γ - N → 0` at infinity.

These are the properties which characterize `Γ - N` as the profile `U` away from the origin.
-/

open MeasureTheory Set Filter Topology Metric Module Laplacian

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Densities which are constant on an open set -/

/-- On a set where the density is constant, the Newtonian potential solves the Poisson
equation. -/
theorem isWeakPoissonSolution_newtonPotential (hd : 2 ≤ d) (ha : 0 < a) {σ : Space d → ℝ}
    (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ)
    {O : Set (Space d)} {lam : ℝ} (hO : ∀ X ∈ O, σ X = lam) :
    IsWeakPoissonSolution a lam (newtonPotential d a σ) O := by
  intro φ hφ hφc hφO
  rw [integral_newtonPotential_mul_laplacian hd ha hσ hσb hσc hφ hφc, neg_mul,
    ← integral_const_mul]
  congr 2
  funext X
  by_cases hX : X ∈ tsupport φ
  · rw [hO X (hφO hX)]
  · rw [image_eq_zero_of_notMem_tsupport hX, mul_zero, mul_zero]

/-- Away from the origin, on a set where the density is constant equal to `lam`, the difference
`Γ - N` solves `-a Δ (Γ - N) = -lam`. -/
theorem isWeakPoissonSolution_fundamentalSolution_sub_newtonPotential (hd : 2 ≤ d) (ha : 0 < a)
    {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ C, ∀ Y, |σ Y| ≤ C)
    (hσc : HasCompactSupport σ) {O : Set (Space d)} {lam : ℝ} (hO : ∀ X ∈ O, σ X = lam)
    (h₀ : (0 : Space d) ∉ O) :
    IsWeakPoissonSolution a (-lam)
      (fun X => fundamentalSolution d a ‖X‖ - newtonPotential d a σ X) O := by
  intro φ hφ hφc hφO
  have hψ : Continuous fun X => a * Δ φ X := by
    have h := hφ.continuous_iteratedFDeriv (m := 2) (WithTop.coe_le_coe.mpr le_top)
    rw [show (fun X => a * Δ φ X) = fun X => a * ∑ i, iteratedFDeriv ℝ 2 φ X
      ![stdOrthonormalBasis ℝ (Space d) i, stdOrthonormalBasis ℝ (Space d) i] by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]]
    fun_prop
  have hψc : HasCompactSupport fun X => a * Δ φ X := by
    refine (hφc.iteratedFDeriv (𝕜 := ℝ) 2).mono fun X hX => ?_
    contrapose hX
    simp [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      Function.notMem_support.mp hX]
  have hΓ : Integrable (fun X => fundamentalSolution d a ‖X‖ * (a * Δ φ X)) :=
    LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (locallyIntegrable_fundamentalSolution hd) hψ hψc
  have hN : Integrable (fun X => newtonPotential d a σ X * (a * Δ φ X)) :=
    ((continuous_newtonPotential hd ha hσ hσb hσc).mul hψ).integrable_of_hasCompactSupport
      hψc.mul_left
  have hφ₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => h₀ (hφO h)
  simp_rw [sub_mul]
  rw [integral_sub hΓ hN, integral_fundamentalSolution_mul_laplacian hd ha hφ hφc,
    isWeakPoissonSolution_newtonPotential hd ha hσ hσb hσc hO φ hφ hφc hφO, hφ₀]
  ring

/-! ### The uniform density of a ball -/

/-- The uniform density `ρ 1_{B̄_b}` is measurable. -/
theorem measurable_indicator_closedBall (b ρ : ℝ) :
    Measurable ((closedBall (0 : Space d) b).indicator fun _ => ρ) :=
  measurable_const.indicator measurableSet_closedBall

/-- The uniform density `ρ 1_{B̄_b}` is bounded. -/
theorem abs_indicator_closedBall_le (b ρ : ℝ) (Y : Space d) :
    |(closedBall (0 : Space d) b).indicator (fun _ => ρ) Y| ≤ |ρ| := by
  by_cases hY : Y ∈ closedBall (0 : Space d) b
  · rw [indicator_of_mem hY]
  · rw [indicator_of_notMem hY, abs_zero]
    exact abs_nonneg ρ

/-- The uniform density `ρ 1_{B̄_b}` has compact support. -/
theorem hasCompactSupport_indicator_closedBall (b ρ : ℝ) :
    HasCompactSupport ((closedBall (0 : Space d) b).indicator fun _ => ρ) :=
  HasCompactSupport.intro (isCompact_closedBall 0 b) fun _ hY => indicator_of_notMem hY _

/-- The total mass of the uniform density `ρ 1_{B̄_b}` is `ρ ω_d b^d`. -/
theorem integral_indicator_closedBall {b : ℝ} (hb : 0 ≤ b) (ρ : ℝ) :
    ∫ Y, (closedBall (0 : Space d) b).indicator (fun _ => ρ) Y = ρ * unitBallVolume d * b ^ d := by
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
    Measure.addHaar_closedBall _ _ hb, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), unitBallVolume]
  ring

/-- Inside the ball, `-a Δ N = ρ` for the potential `N` of the uniform density `ρ 1_{B̄_b}`. -/
theorem isWeakPoissonSolution_newtonPotential_ball (hd : 2 ≤ d) (ha : 0 < a) (b ρ : ℝ) :
    IsWeakPoissonSolution a ρ
      (newtonPotential d a ((closedBall (0 : Space d) b).indicator fun _ => ρ)) (ball 0 b) :=
  isWeakPoissonSolution_newtonPotential hd ha (measurable_indicator_closedBall b ρ)
    ⟨|ρ|, abs_indicator_closedBall_le b ρ⟩ (hasCompactSupport_indicator_closedBall b ρ)
    fun _ hX => indicator_of_mem (ball_subset_closedBall hX) _

/-- Outside the closed ball, the potential `N` of the uniform density `ρ 1_{B̄_b}` is weakly
harmonic. -/
theorem isWeakPoissonSolution_newtonPotential_compl_closedBall (hd : 2 ≤ d) (ha : 0 < a)
    (b ρ : ℝ) :
    IsWeakPoissonSolution a 0
      (newtonPotential d a ((closedBall (0 : Space d) b).indicator fun _ => ρ))
      (closedBall 0 b)ᶜ :=
  isWeakPoissonSolution_newtonPotential hd ha (measurable_indicator_closedBall b ρ)
    ⟨|ρ|, abs_indicator_closedBall_le b ρ⟩ (hasCompactSupport_indicator_closedBall b ρ)
    fun _ hX => indicator_of_notMem hX _

/-- On the punctured ball, `-a Δ (Γ - N) = -ρ` for the potential `N` of the uniform density
`ρ 1_{B̄_b}`. -/
theorem isWeakPoissonSolution_fundamentalSolution_sub_newtonPotential_ball (hd : 2 ≤ d)
    (ha : 0 < a) (b ρ : ℝ) :
    IsWeakPoissonSolution a (-ρ) (fun X => fundamentalSolution d a ‖X‖ -
      newtonPotential d a ((closedBall (0 : Space d) b).indicator fun _ => ρ) X)
      (ball 0 b \ {0}) :=
  isWeakPoissonSolution_fundamentalSolution_sub_newtonPotential hd ha
    (measurable_indicator_closedBall b ρ) ⟨|ρ|, abs_indicator_closedBall_le b ρ⟩
    (hasCompactSupport_indicator_closedBall b ρ)
    (fun _ hX => indicator_of_mem (ball_subset_closedBall hX.1) _) fun h => h.2 rfl

/-- For the ball of radius `b = ballRadius d ρ`, of volume `1 / ρ`, the potential `N` of the
uniform density `ρ 1_{B̄_b}` satisfies `Γ - N → 0` at infinity. -/
theorem tendsto_fundamentalSolution_sub_newtonPotential_ball (hd : 2 ≤ d) (ha : 0 < a) {ρ : ℝ}
    (hρ : 0 < ρ) :
    Tendsto (fun X => fundamentalSolution d a ‖X‖ -
      newtonPotential d a ((closedBall (0 : Space d) (ballRadius d ρ)).indicator fun _ => ρ) X)
      (cocompact (Space d)) (𝓝 0) := by
  have h := tendsto_newtonPotential_sub hd ha (measurable_indicator_closedBall (ballRadius d ρ) ρ)
    ⟨|ρ|, abs_indicator_closedBall_le _ ρ⟩ (hasCompactSupport_indicator_closedBall _ ρ)
  have hmass : ∫ Y, (closedBall (0 : Space d) (ballRadius d ρ)).indicator (fun _ => ρ) Y = 1 := by
    rw [integral_indicator_closedBall (ballRadius_pos hρ).le, mul_comm ρ,
      unitBallVolume_mul_mul_ballRadius_pow (by omega) hρ]
  rw [hmass] at h
  simpa using h.neg

end SandpileBall
