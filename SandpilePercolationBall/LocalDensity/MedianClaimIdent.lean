import SandpilePercolationBall.LocalDensity.CompactFamilyPairs
import SandpilePercolationBall.LocalDensity.ForcingLower
import SandpilePercolationBall.Continuum.MaximumPrinciple

/-!
# Limit functions with constant right side

Let `θ κ ≠ 0` and `d_* ∈ ℝ`, and let `W` be continuous on `B̄₁`, zero on the unit sphere, with
`θ κ ΔW = -f` weakly in `B₁` and `f = 2 d θ κ d_*` almost everywhere. Then
`W(X) = d_* (1 - |X|²)`, since the difference of the two sides is harmonic and vanishes on the
sphere. This is used at the end of Step 7 in the proof of Proposition 7.4.

## Main results

* `eq_mul_one_sub_norm_sq_of_mem_limitProfiles`: the identity `W(X) = d_* (1 - |X|²)`.
-/

open MeasureTheory Filter Metric Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- The difference of two continuous weak solutions of `-a ΔU = lam` on `O`, `a ≠ 0`, is weakly
harmonic on `O`. -/
theorem isWeakHarmonicOn_sub_of_isWeakPoissonSolution {a lam : ℝ} (ha : a ≠ 0)
    {U U' : Space d → ℝ} {O : Set (Space d)} (hU : Continuous U) (hU' : Continuous U')
    (h : IsWeakPoissonSolution a lam U O) (h' : IsWeakPoissonSolution a lam U' O) :
    IsWeakHarmonicOn (fun X => U X - U' X) O := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hi : Integrable fun X => U X * Δ φ X :=
    (hU.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have hi' : Integrable fun X => U' X * Δ φ X :=
    (hU'.mul hΔc).integrable_of_hasCompactSupport hΔcs.mul_left
  have e₁ := h φ hφ hφc hφO
  have e₂ := h' φ hφ hφc hφO
  have hc : ∀ V : Space d → ℝ, ∫ X, V X * (a * Δ φ X) = a * ∫ X, V X * Δ φ X := fun V => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun X => by ring)
  rw [hc] at e₁ e₂
  have e₃ : ∫ X, U X * Δ φ X = ∫ X, U' X * Δ φ X :=
    mul_left_cancel₀ ha (e₁.trans e₂.symm)
  simp_rw [sub_mul]
  rw [integral_sub hi hi', e₃, sub_self]

/-- **Limit functions with constant right side are paraboloids.** Let `d ≠ 0`, `θ κ ≠ 0` and let
`W ∈ limitProfiles` be such that every right side `f` of `W` equals `2 d θ κ d_*` almost everywhere
in `B₁`. Then `W(X) = d_* (1 - |X|²)` on `B̄₁`. -/
theorem eq_mul_one_sub_norm_sq_of_mem_limitProfiles (hd : d ≠ 0) {θ κ : ℝ} (hθκ : θ * κ ≠ 0)
    {W : C(closedBall (0 : Space d) 1, ℝ)} (hW : W ∈ limitProfiles d θ κ) {dstar : ℝ}
    (hf : ∀ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
      (W, f) ∈ profilePairs d θ κ →
        (f : Space d → ℝ) =ᵐ[volume.restrict (ball (0 : Space d) 1)]
          fun _ => 2 * d * (θ * κ) * dstar) :
    ∀ X : closedBall (0 : Space d) 1, W X = dstar * (1 - ‖(X : Space d)‖ ^ 2) := by
  obtain ⟨f, hpair⟩ := exists_mem_profilePairs_of_mem_limitProfiles hW
  have hfc := (ae_restrict_iff' measurableSet_ball).1 (hf f hpair)
  obtain ⟨hsph, -, hweak⟩ := hpair
  have h₁ : IsWeakPoissonSolution (θ * κ) (2 * d * (θ * κ) * dstar) (extendBall W)
      (ball 0 1) := by
    intro φ hφ hφc hφO
    rw [hweak φ hφ hφc hφO, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hfc] with X hX
    by_cases hφX : φ X = 0
    · simp only [hφX, mul_zero]
    · simp only [hX (hφO (subset_tsupport _ hφX))]
  have h₂ := isWeakPoissonSolution_mul_one_sub_norm_sq (θ * κ) dstar (ball (0 : Space d) 1)
  have hPc : Continuous fun X : Space d => dstar * (1 - ‖X‖ ^ 2) := by fun_prop
  have hH := isWeakHarmonicOn_sub_of_isWeakPoissonSolution hθκ (continuous_extendBall W) hPc
    h₁ h₂
  set U : Space d → ℝ := fun X => extendBall W X - dstar * (1 - ‖X‖ ^ 2) with hU
  have hUc : Continuous U := (continuous_extendBall W).sub hPc
  have hsphU : ∀ Y ∈ frontier (ball (0 : Space d) 1), U Y = 0 := fun Y hY => by
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hY
    have hYc : Y ∈ closedBall (0 : Space d) 1 := mem_closedBall_zero_iff.2 hY.le
    rw [hU]
    simp only
    rw [extendBall_of_mem W hYc, hsph ⟨Y, hYc⟩ hY, hY]
    ring
  have hle : ∀ X ∈ ball (0 : Space d) 1, U X ≤ 0 :=
    hH.isWeakSubharmonicOn.le_of_forall_frontier_le_space hd isBounded_ball isOpen_ball
      hUc.continuousOn fun Y hY => (hsphU Y hY).le
  have hge : ∀ X ∈ ball (0 : Space d) 1, -U X ≤ 0 :=
    hH.neg.isWeakSubharmonicOn.le_of_forall_frontier_le_space hd isBounded_ball isOpen_ball
      hUc.neg.continuousOn fun Y hY => by
        rw [Pi.neg_apply, hsphU Y hY, neg_zero]
  intro X
  have hX : (X : Space d) ∈ closedBall (0 : Space d) 1 := X.2
  have hUX : U X = 0 := by
    rcases (mem_closedBall_zero_iff.1 hX).lt_or_eq with h | h
    · have hb : (X : Space d) ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.2 h
      exact le_antisymm (hle _ hb) (by linarith [hge _ hb])
    · refine hsphU _ ?_
      rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm]
      exact h
  have e : extendBall W X = W X := by rw [extendBall_of_mem W hX]
  rw [hU] at hUX
  simp only at hUX
  linarith

end SandpileBall
