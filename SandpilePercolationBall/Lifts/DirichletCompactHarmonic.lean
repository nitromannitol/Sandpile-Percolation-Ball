import SandpilePercolationBall.Lifts.ApproximationCharge
import SandpilePercolationBall.Continuum.HarmonicEstimates

/-!
# Oscillation of discrete harmonic functions at interior points

Let `h` be harmonic on `V ∩ B_s(z)` with `|h| ≤ M` there, where `s ≥ 40` and `GreenScaleAt ω T z s`
holds. Then for `x, y ∈ V ∩ B_{s/8}(z)`,
`|h(x) - h(y)| ≤ C M (|x - y| / s + s^{-1/2})`, with `C` depending only on `d`, `a` and the constant
of (2.4) (`exists_abs_sub_le_of_harmonic`).

The proof compares `h` with the continuum harmonic function of `exists_cutoffCharge_approximation`
and applies the interior gradient estimate to the latter.
-/

open Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-- **Interior oscillation of discrete harmonic functions.** Let `s ≥ 40`, let
`GreenScaleAt ω T z s` hold, and let `h` be harmonic on `V ∩ B_s(z)` with `|h| ≤ M` there. Then for
all `x, y ∈ V ∩ B_{s/8}(z)`, `|h(x) - h(y)| ≤ C M (|x - y| / s + s^{-1/2})`, where `C` depends only
on `d`, `a` and the constant `Cg` of (2.4). -/
theorem exists_abs_sub_le_of_harmonic (hd : 2 ≤ d) (ha : 0 < a) (Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (s M : ℝ) (h : Site d → ℝ), 40 ≤ s → 0 ≤ M → GreenScaleAt ω T z s →
      (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      (∀ x ∈ clusterBall ω z s, |h x| ≤ M) →
      ∀ x ∈ clusterBall ω z (s / 8), ∀ y ∈ clusterBall ω z (s / 8),
        |h x - h y| ≤
          C * M * (dist (toEuclidean x) (toEuclidean y) / s + s ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C₀, hC₀, happrox⟩ := exists_cutoffCharge_approximation hd ha Cg
  set c₁ : ℝ := harmonicDerivConst (Module.finrank ℝ (Space d)) 1 with hc₁_def
  have hc₁ : 0 ≤ c₁ := harmonicDerivConst_nonneg _ _
  refine ⟨(8 * c₁ + 2) * C₀, by positivity,
    fun ω g T hg hasym z s M h hs hM hT hL hhM x hx y hy => ?_⟩
  obtain ⟨-, -, -, -, hHarm, hHb, hHclose⟩ := happrox ω g T hg hasym z s M h hs hM hT hL hhM
  set H := cutoffPotential d a ω z s h with hH_def
  have hs0 : 0 < s := by linarith
  have hHarm' : HarmonicOnNhd H (ball (toEuclidean z) (s / 4)) :=
    hHarm.mono (ball_subset_ball (by linarith))
  have hx' : toEuclidean x ∈ ball (toEuclidean z) (s / 4 / 2) := by
    rw [mem_ball]
    have := (mem_clusterBall.1 hx).2
    linarith
  have hy' : toEuclidean y ∈ ball (toEuclidean z) (s / 4 / 2) := by
    rw [mem_ball]
    have := (mem_clusterBall.1 hy).2
    linarith
  have hlip := HarmonicOnNhd.abs_sub_le (by positivity : 0 < s / 4) hHarm' hHb hx' hy'
  have hx₄ : x ∈ clusterBall ω z (s / 4) :=
    mem_clusterBall.2 ⟨(mem_clusterBall.1 hx).1, by linarith [(mem_clusterBall.1 hx).2]⟩
  have hy₄ : y ∈ clusterBall ω z (s / 4) :=
    mem_clusterBall.2 ⟨(mem_clusterBall.1 hy).1, by linarith [(mem_clusterBall.1 hy).2]⟩
  have e₁ := hHclose x hx₄
  have e₂ := hHclose y hy₄
  rw [← hc₁_def, ← dist_eq_norm] at hlip
  have hlip' : 2 * c₁ * (C₀ * M) * dist (toEuclidean x) (toEuclidean y) / (s / 4) =
      8 * c₁ * C₀ * M * (dist (toEuclidean x) (toEuclidean y) / s) := by
    field_simp
    ring
  rw [hlip'] at hlip
  have t := abs_sub_le (h x) (H (toEuclidean x)) (h y)
  have t' := abs_sub_le (H (toEuclidean x)) (H (toEuclidean y)) (h y)
  rw [abs_sub_comm (H (toEuclidean y)) (h y)] at t'
  have hρ : 0 ≤ s ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hs0.le _
  have hD : 0 ≤ dist (toEuclidean x) (toEuclidean y) / s := by positivity
  have hC₀M : 0 ≤ C₀ * M := mul_nonneg hC₀ hM
  calc |h x - h y| ≤ C₀ * M * s ^ (-(1 / 2 : ℝ)) +
        8 * c₁ * C₀ * M * (dist (toEuclidean x) (toEuclidean y) / s) +
        C₀ * M * s ^ (-(1 / 2 : ℝ)) := by linarith
    _ ≤ (8 * c₁ + 2) * C₀ * M *
        (dist (toEuclidean x) (toEuclidean y) / s + s ^ (-(1 / 2 : ℝ))) := by
      have h₁ : 0 ≤ 8 * c₁ * C₀ * M * s ^ (-(1 / 2 : ℝ)) := by positivity
      have h₂ : 0 ≤ 2 * C₀ * M * (dist (toEuclidean x) (toEuclidean y) / s) := by positivity
      have e : (8 * c₁ + 2) * C₀ * M *
          (dist (toEuclidean x) (toEuclidean y) / s + s ^ (-(1 / 2 : ℝ))) =
          8 * c₁ * C₀ * M * (dist (toEuclidean x) (toEuclidean y) / s) +
            8 * c₁ * C₀ * M * s ^ (-(1 / 2 : ℝ)) +
            2 * C₀ * M * (dist (toEuclidean x) (toEuclidean y) / s) +
            2 * (C₀ * M * s ^ (-(1 / 2 : ℝ))) := by ring
      linarith

end SandpileBall
