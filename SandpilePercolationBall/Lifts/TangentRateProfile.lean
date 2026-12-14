import SandpilePercolationBall.Lifts.LiftPolynomial

/-!
# The tangent profile of `L H = t` on a scaled ball

Display `(tangent)` of the linear estimates concerns a solution of `L H = t` on the scaled ball
`B_{R ρ}(R X₀)` whose exterior values are close to `R² P(x / R)`, for a harmonic polynomial `P`
of degree at most two. The continuum profile is
`P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)` (`tangentProfile`), the solution of
`-θ κ Δ W = θ t` on `B_ρ(X₀)` with exterior values `P`.

To compare `H` with the lifts of harmonic polynomials centered at a site `z₀`, the polynomial
`R² P(·/R)` is recentered at `z₀`: `Y ↦ R² P((Y + z₀) / R)` is again a harmonic polynomial of
degree at most two (`mul_comp_add_smul_mem_harmonicPolys`).

## Main definitions

* `tangentProfile d κ t ρ X₀ P`: the profile `P_t`.

## Main results

* `mul_comp_add_smul_mem_harmonicPolys`: `Y ↦ b P(A + c Y)` is a harmonic polynomial of degree
  at most `j` when `P` is.
* `contDiff_tangentProfile`: `P_t` is as smooth as `P`.
* `sq_mul_tangentProfile_inv_smul`: the scaling
  `R² P_t(w / R) = R² P(w / R) + t ((Rρ)² - |w - R X₀|²) / (2 d κ)`.
-/

open InnerProductSpace Metric Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The profile `P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)` of `(tangent)`. -/
noncomputable def tangentProfile (d : ℕ) (κ t ρ : ℝ) (X₀ : Space d) (P : Space d → ℝ)
    (X : Space d) : ℝ :=
  P X + t * (ρ ^ 2 - ‖X - X₀‖ ^ 2) / (2 * d * κ)

/-- **Affine changes of variables.** If `P` is a harmonic polynomial of degree at most `j`, so is
`Y ↦ b P(A + c Y)`. -/
theorem mul_comp_add_smul_mem_harmonicPolys {j : ℕ} {P : Space d → ℝ}
    (hP : P ∈ harmonicPolys d j) (b : ℝ) (A : Space d) (c : ℝ) :
    (fun Y => b * P (A + c • Y)) ∈ harmonicPolys d j := by
  have hPc : ContDiff ℝ 2 P := contDiff_of_mem_harmonicPolys hP
  have hΔ : ∀ X, Δ P X = 0 := fun X => (hP.1 X (Set.mem_univ _)).2.self_of_nhds
  have hcomp : ContDiff ℝ 2 fun Y : Space d => P (A + c • Y) :=
    hPc.comp (contDiff_const.add (contDiff_const_smul c))
  have hharm : HarmonicOnNhd (fun Y : Space d => P (A + c • Y)) Set.univ := fun Y _ =>
    ⟨hcomp.contDiffAt, Filter.Eventually.of_forall fun Y' => by
      rw [laplacian_comp_add_smul hPc A c Y', hΔ, mul_zero]
      rfl⟩
  obtain ⟨B, hB⟩ := hP.2
  have hB0 : 0 ≤ B := by
    have h := hB 0
    rw [norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨hharm.const_smul (c := b), |b| * B * (1 + ‖A‖ + |c|) ^ j, fun Y => ?_⟩
  have h₁ : 1 + ‖A + c • Y‖ ≤ (1 + ‖A‖ + |c|) * (1 + ‖Y‖) := by
    have h₂ := norm_add_le A (c • Y)
    rw [norm_smul, Real.norm_eq_abs] at h₂
    have h₃ : 0 ≤ ‖A‖ * ‖Y‖ := by positivity
    have h₄ : 0 ≤ |c| := abs_nonneg c
    linarith [norm_nonneg Y]
  rw [abs_mul]
  calc |b| * |P (A + c • Y)| ≤ |b| * (B * (1 + ‖A + c • Y‖) ^ j) :=
        mul_le_mul_of_nonneg_left (hB _) (abs_nonneg b)
    _ ≤ |b| * (B * ((1 + ‖A‖ + |c|) * (1 + ‖Y‖)) ^ j) := by
        gcongr
    _ = |b| * B * (1 + ‖A‖ + |c|) ^ j * (1 + ‖Y‖) ^ j := by rw [mul_pow]; ring

/-- The profile `P_t` is as smooth as `P`. -/
theorem contDiff_tangentProfile {n : WithTop ℕ∞} {P : Space d → ℝ} (hP : ContDiff ℝ n P)
    (κ t ρ : ℝ) (X₀ : Space d) : ContDiff ℝ n (tangentProfile d κ t ρ X₀ P) := by
  unfold tangentProfile
  exact hP.add ((contDiff_const.mul (contDiff_const.sub
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).div_const _)

/-- **Scaling of the profile.** For `R > 0`,
`R² P_t(w / R) = R² P(w / R) + t ((R ρ)² - |w - R X₀|²) / (2 d κ)`. -/
theorem sq_mul_tangentProfile_inv_smul {R : ℝ} (hR : 0 < R) (κ t ρ : ℝ) (X₀ : Space d)
    (P : Space d → ℝ) (w : Space d) :
    R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • w) =
      R ^ 2 * P (R⁻¹ • w) + t * ((R * ρ) ^ 2 - ‖w - R • X₀‖ ^ 2) / (2 * d * κ) := by
  have h : R⁻¹ • w - X₀ = R⁻¹ • (w - R • X₀) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hn : ‖R⁻¹ • w - X₀‖ = R⁻¹ * ‖w - R • X₀‖ := by
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  rw [tangentProfile, hn]
  field_simp

end SandpileBall
