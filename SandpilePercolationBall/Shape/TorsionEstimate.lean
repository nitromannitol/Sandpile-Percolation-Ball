import SandpilePercolationBall.Shape.TorsionEstimateSequence
import SandpilePercolationBall.Shape.Environment

/-!
# The torsion estimate

A form of Lemma 2.7 and (2.10). For a good configuration, the torsion function `τ_D` of
`D = clusterBall ω y r`, the set `V ∩ B_r(y)`, satisfies
`|τ_D(x) - max(0, r² - |x - y|²) / (2 d κ)| ≤ ε r²` for all `x ∈ V`, uniformly over the centers `y`
in boxes of radius `l^{C₀}` and the radii `r` between `(log l)^{C₂}` and `l^{C₀}`, for all large
`l`.

The exponent `C₂ = d C₁ + C₁' + 1` depends on the exponents `C₁` and `C₁'` of the polylogarithmic
bounds for the minimal scales of Lemmas 2.3 and 2.1. The vertices of `D` lie in a box of radius
`l^{C₀ + 1}`, so their minimal scales for Lemma 2.3 are at most `t = (log l)^{C₁}`, and
`t^d / r ≤ (log l)^{-(C₁' + 1)} → 0`. The minimal scale of Lemma 2.1 at the center is at most
`(log l)^{C₁'} ≤ r`.

The proof is by contradiction along a sequence `l_k → ∞` of counterexamples, to which
`eventually_abs_torsion_clusterBall_sub_le` applies.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- A coordinate difference is at most the Euclidean distance. -/
private lemma abs_sub_le_dist_toEuclidean (z y : Site d) (i : Fin d) :
    |(z i : ℝ) - y i| ≤ dist (toEuclidean z) (toEuclidean y) := by
  have h := PiLp.dist_apply_le (toEuclidean z) (toEuclidean y) i
  rwa [Real.dist_eq, toEuclidean_apply, toEuclidean_apply] at h

/-- `2 L^{C₀} ≤ L^{C₀ + 1}` for `L ≥ 2`. -/
private lemma two_mul_rpow_le_rpow_add_one {L C₀ : ℝ} (hL : 2 ≤ L) :
    2 * L ^ C₀ ≤ L ^ (C₀ + 1) := by
  rw [Real.rpow_add_one (by positivity : L ≠ 0), mul_comm]
  exact mul_le_mul_of_nonneg_left hL (Real.rpow_nonneg (by positivity) _)

/-- For `t ≥ 1` and `r ≥ t^{d C₁ + C₁' + 1}`, we have `(t^{C₁})^d / r ≤ t^{-(C₁' + 1)}`. -/
private lemma rpow_pow_div_le {t r C₁ C₁' : ℝ} (ht : 1 ≤ t)
    (hr : t ^ (d * C₁ + C₁' + 1) ≤ r) : (t ^ C₁) ^ d / r ≤ t ^ (-(C₁' + 1)) := by
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hpow : (t ^ C₁) ^ d = t ^ (d * C₁) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht₀.le, mul_comm]
  have hpos : 0 < t ^ (d * C₁ + C₁' + 1) := Real.rpow_pos_of_pos ht₀ _
  rw [hpow]
  calc t ^ (d * C₁) / r ≤ t ^ (d * C₁) / t ^ (d * C₁ + C₁' + 1) :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg ht₀.le _) hpos hr
    _ = t ^ (-(C₁' + 1)) := by
        rw [← Real.rpow_sub ht₀]
        congr 1
        ring

/-- **The torsion estimate.** Suppose that `ω` satisfies the Green function input for `θ κ` and the
density input for `θ`. There is `C₂ > 0` such that for every `C₀` and `ε > 0`, all large `l`,
every `y` with `|y|_∞ ≤ l^{C₀}`, every `r` with `(log l)^{C₂} ≤ r ≤ l^{C₀}` and every `x ∈ V`,
`|τ_D(x) - max(0, r² - |x - y|²) / (2 d κ)| ≤ ε r²`, where `τ_D` is the torsion function of
`D = clusterBall ω y r`. -/
theorem torsion_estimate_of_hasGreenInput (hd : 2 ≤ d) {θ κ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdensity : HasDensityInput d θ ω) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → ∀ r : ℝ, Real.log l ^ C₂ ≤ r → r ≤ (l : ℝ) ^ C₀ →
      ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω y r) x -
          max 0 (r ^ 2 - dist (toEuclidean x) (toEuclidean y) ^ 2) / (2 * d * κ)| ≤
          ε * r ^ 2 := by
  obtain ⟨CG, C₁, -, hC₁, TG, -, hTG, ⟨g, hg'⟩, hasym⟩ := hgreen
  obtain ⟨C₁', hC₁', hdens⟩ := hdensity
  obtain ⟨TD, -, hTD, hTDdens⟩ := hdens 2
  have hasym' : HasGreenAsymptotics d (θ * κ) CG ω g TG := hasym g hg'
  set C₂ := d * C₁ + C₁' + 1 with hC₂_def
  refine ⟨C₂, by positivity, fun C₀ ε hε => ?_⟩
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hcon
  push Not at hφP
  choose y hy r hr₁ hr₂ x hx hxε using hφP
  -- the scales `L k = φ k` and their logarithms
  set L : ℕ → ℝ := fun k => (φ k : ℝ) with hL_def
  have hL : Tendsto L atTop atTop := tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  have hlogL : Tendsto (fun k => Real.log (L k)) atTop atTop := Real.tendsto_log_atTop.comp hL
  have hr : Tendsto r atTop atTop :=
    tendsto_atTop_mono hr₁ ((tendsto_rpow_atTop (by positivity : 0 < C₂)).comp hlogL)
  -- the minimal scales of the Green function on the balls
  set τ : ℕ → ℝ := fun k => Real.log (L k) ^ C₁ with hτ_def
  have hτ : Tendsto (fun k => τ k ^ d / r k) atTop (𝓝 0) := by
    have hlim := (tendsto_rpow_neg_atTop (by positivity : 0 < C₁' + 1)).comp hlogL
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [hlogL.eventually_ge_atTop 1] with k hk
      have hr₀ : 0 < r k := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hk) _).trans_le (hr₁ k)
      exact div_nonneg (pow_nonneg (Real.rpow_nonneg (zero_le_one.trans hk) _) _) hr₀.le
    · filter_upwards [hlogL.eventually_ge_atTop 1] with k hk
      exact rpow_pow_div_le hk (hr₁ k)
  have hT : ∀ᶠ k in atTop, ∀ z ∈ clusterBall ω (y k) (r k), TG z ≤ τ k := by
    filter_upwards [hφ.tendsto_atTop.eventually (hTG (C₀ + 1)), hL.eventually_ge_atTop 2]
      with k hk hk₂ z hz
    refine hk z fun i => ?_
    have h₁ := abs_sub_le_dist_toEuclidean z (y k) i
    have h₂ := abs_sub_abs_le_abs_sub (z i : ℝ) (y k i)
    have h₃ := (mem_clusterBall.1 hz).2
    have h₄ := two_mul_rpow_le_rpow_add_one (C₀ := C₀) hk₂
    have h₅ := hy k i
    have h₆ := hr₂ k
    simp only [hL_def] at h₄
    linarith
  -- the minimal scales of the density at the centers
  have hdensk : ∀ᶠ k in atTop, HasDensityAt ω θ 2 (densityConstant d 2) (y k) (r k) := by
    filter_upwards [hφ.tendsto_atTop.eventually (hTD C₀), hlogL.eventually_ge_atTop 1]
      with k hk hk₁
    have h₁ : TD (y k) ≤ Real.log (L k) ^ C₁' := hk (y k) (hy k)
    have hdC₁ : 0 ≤ (d : ℝ) * C₁ := by positivity
    have h₂ : Real.log (L k) ^ C₁' ≤ Real.log (L k) ^ C₂ :=
      Real.rpow_le_rpow_of_exponent_le hk₁ (by rw [hC₂_def]; linarith)
    have h := hTDdens (y k) (r k) (h₁.trans (h₂.trans (hr₁ k)))
    rwa [Nat.cast_ofNat] at h
  have hmain := eventually_abs_torsion_clusterBall_sub_le hd hθ hκ hg' hasym' hr hτ hT hdensk hε
  obtain ⟨k, hk⟩ := hmain.exists
  exact absurd (hk (x k) (hx k)) (not_le.2 (hxε k))

/-- **The torsion estimate for a good configuration.** There is `C₂ > 0` such that for every `C₀`
and `ε > 0`, all large `l`, every `y` with `|y|_∞ ≤ l^{C₀}`, every `r` with
`(log l)^{C₂} ≤ r ≤ l^{C₀}` and every `x ∈ V`,
`|τ_D(x) - max(0, r² - |x - y|²) / (2 d κ)| ≤ ε r²`, where `τ_D` is the torsion function of
`D = clusterBall ω y r`. -/
theorem IsGoodEnvironment.torsion_estimate (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → ∀ r : ℝ, Real.log l ^ C₂ ≤ r → r ≤ (l : ℝ) ^ C₀ →
      ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω y r) x -
          max 0 (r ^ 2 - dist (toEuclidean x) (toEuclidean y) ^ 2) / (2 * d * κ)| ≤
          ε * r ^ 2 :=
  torsion_estimate_of_hasGreenInput hd hκ hθ hω.green hω.density

end SandpileBall
