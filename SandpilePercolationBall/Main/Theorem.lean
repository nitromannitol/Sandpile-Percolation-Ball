import SandpilePercolationBall.Shape.Theorem
import SandpilePercolationBall.LocalDensity.Theorem

/-!
# The single-source sandpile on the supercritical percolation cluster

Fix `d ≥ 2` and `p_c(d) < p < 1`, and let `V` be the infinite cluster of bond percolation with
parameter `p` on `ℤ^d`. Place `n` grains at `o ∈ V` and stabilize; let `u_n` be the number of
firings and `s_n = n δ_o - L u_n` the final heights. With `R = n^{1/d}` and `X_x = (x - o) / R`,
almost surely, as `n → ∞`:

1. the measures `n⁻¹ ∑_{x ∈ V} s_n(x) δ_{X_x}` converge weakly to `ρ 1_{B_b} dX`;
2. the fired set `{X_x : u_n(x) > 0}` and the occupied set `{X_x : s_n(x) > 0}` converge in
   Hausdorff distance to the closed ball `B̄_b`, where `b = (ω_d ρ)^{-1/d}`;
3. for every `0 < ε < b`, eventually every `x ∈ V` with `|X_x| < b - ε` has fired;
4. `R^{-2} u_n(x) → U(X_x)` locally uniformly off the origin on cluster sites;
5. `R^{-2} u_n(x_n) → ∞` along every sequence of cluster sites with `X_{x_n} → 0`;
6. uniformly on `V`, `R^{-2} u_n(x) - R^{d-2} g_R(x, o) = (U - Γ)(X_x) + o(1)`.

These hold simultaneously for all sources `o = o_n ∈ V` with `|o_n| ≤ C R`, for each `C`.
Here `κ` is the homogenized diffusivity, `κΔ` being the generator of the limit of the walk on `V`
(`IsHomogenizedDiffusivity`); the theorem asserts that it exists and is unique. Further,
`ρ = ρ(d, p) > 0` is deterministic, and `U`, `Γ`, `a = θ κ` are as in
`SandpileBall.odometerProfile`, `SandpileBall.fundamentalSolution` and
`SandpileBall.homogenizedConductivity`.

The results of Dario and Gu that the proof uses are proved: the good cube estimate
(Proposition 2.4) from `p_c < p` (`goodCubeEstimate`); the concentration of the density of the
infinite cluster in triadic cubes (Proposition A.1), which is used only through a stretched
exponential tail, from it (`densityTail_of_goodCube`); and the quantitative estimate of the Green
function (Theorem 2, `greenFunctionEstimate`), from their Theorem 1 as proved in the vendored
formalizations. Theorem 1 also gives the existence of `κ` (`exists_isHomogenizedDiffusivity`).

The proof combines the local density theorem (`local_density`, which provides `lam` with
`ρ = θ lam`), the almost sure good environment (`ae_isGoodEnvironment`) and the deterministic
shape theorem (`shape_of_isGoodEnvironment`).
-/

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace SandpileBall

/-- **The single-source sandpile on the supercritical percolation cluster converges to a
Euclidean ball.** -/
theorem sandpile_limit_ball (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    -- the homogenized diffusivity `κ` exists and is unique
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ (∀ κ' : ℝ, IsHomogenizedDiffusivity d p κ' → κ' = κ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          -- the rescaled heights converge weakly to `ρ 1_{B_b} dX`
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          -- the fired set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- the occupied set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n ''
                {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- every cluster site at scaled distance less than `b - ε` eventually fires
          (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
            ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
          -- `R⁻² u_n → U` locally uniformly off the origin on cluster sites
          (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
              |(u n x : ℝ) / scale d n ^ 2 -
                odometerProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) ∧
          -- the scaled counts diverge along every sequence with `X_x → 0`
          (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
            Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
            Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
          -- `R⁻² u_n - R^{d-2} g_R(·, o) → U - Γ` uniformly on the cluster, pole included
          (∀ g : Site d → Site d → ℝ,
            IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
              |(u n x : ℝ) / scale d n ^ 2 -
                  scale d n ^ ((d : ℝ) - 2) *
                    shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
                poleProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) := by
  obtain ⟨κ, hκ⟩ := exists_isHomogenizedDiffusivity hd hpc hp
  have hgood := goodCubeEstimate hd hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  refine ⟨κ, hκ, fun κ' hκ' => hκ'.unique hκ hθ, ?_⟩
  obtain ⟨lam, hlam, hloc⟩ := local_density d hd p hpc hp κ hκ
  refine ⟨percolationProbability d p * lam, mul_pos hθ hlam, ?_⟩
  filter_upwards [ae_isGoodEnvironment hd hgood (densityTail_of_goodCube hd hgood)
    (greenFunctionEstimate hd hpc hp hκ) hloc] with ω hω
  exact shape_of_isGoodEnvironment hd hκ.1 hlam hθ rfl hω

end SandpileBall
