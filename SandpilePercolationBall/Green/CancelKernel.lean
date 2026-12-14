import SandpilePercolationBall.Green.MixedKernel
import SandpilePercolationBall.Green.MultiFlip
import SandpilePercolationBall.Green.MultiFlipPacking

/-!
# Decay of the mixed kernel

Let `g` be a symmetric Green function of the infinite cluster `V` normalized at infinity, with the
bound `(dg)` beyond the thresholds `T`, and let `K_ij = D_i G b_j` be its mixed kernel
(`mixedKernel`) at bonds `i = (x_i, k)` and `j = (x_j, l)` with all four endpoints in `V`. If all
scales `s ≥ T₀` are good at `x_i` and at `x_j`, and `r = |x_i - x_j| ≥ T₀²`, then

  `|K_ij| ≤ C T₀² r^{-d}`

(`exists_abs_mixedKernel_le`). Consequently, `|K_ij| ≤ C T₀² (d₀ ∨ r)^{-d}` whenever the sites are
at distance at least `d₀` (`abs_mixedKernel_le_meshKernel`), which is the mesh kernel bound used
for the drop system.

## Proof

By the mixed asymptotics `(mixed)` (`exists_abs_bondDiff_bondDiff_green_sub_le`), `K_ij` is within
`C₁ T₀² r^{-d-1/128} ≤ C₁ T₀² r^{-d}` of `ξ_iᵀ (I - d n nᵀ) ξ_j / (d ω_d a r^d)`, where
`ξ_i = Φ x_i - Φ (x_i + e_k)` for a coordinate lift `Φ` and `n = (x_i - x_j) / r` is a unit
vector. Since `x_i + e_k` is at distance `1` from `x_i`, the lift bound gives `|ξ_i| ≤ C_l T₀`, and
likewise `|ξ_j| ≤ C_l T₀`. As `|⟪ξ, ξ'⟫ - d ⟪ξ, n⟫ ⟪ξ', n⟫| ≤ (1 + d) |ξ| |ξ'|` for `|n| ≤ 1`,
the leading term is at most `(1 + d) C_l² T₀² / (d ω_d a r^d)`.

## Main results

* `exists_abs_mixedKernel_le`: the bound `|K_ij| ≤ C T₀² r^{-d}`.
* `abs_mixedKernel_le_meshKernel`: the same bound in terms of the mesh kernel.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- `|⟪ξ, ξ'⟫ - d ⟪ξ, n⟫ ⟪ξ', n⟫| ≤ (1 + d) |ξ| |ξ'|` for `|n| ≤ 1`. -/
theorem abs_inner_sub_mul_inner_mul_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ξ ξ' n : E} (hn : ‖n‖ ≤ 1) (m : ℕ) :
    |⟪ξ, ξ'⟫_ℝ - m * ⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ| ≤ (1 + m) * (‖ξ‖ * ‖ξ'‖) := by
  have h₁ := abs_real_inner_le_norm ξ ξ'
  have h₂ : |⟪ξ, n⟫_ℝ| ≤ ‖ξ‖ :=
    (abs_real_inner_le_norm ξ n).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  have h₃ : |⟪ξ', n⟫_ℝ| ≤ ‖ξ'‖ :=
    (abs_real_inner_le_norm ξ' n).trans (mul_le_of_le_one_right (norm_nonneg _) hn)
  have h₄ : |⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ| ≤ ‖ξ‖ * ‖ξ'‖ := by
    rw [abs_mul]
    exact mul_le_mul h₂ h₃ (abs_nonneg _) (norm_nonneg _)
  calc |⟪ξ, ξ'⟫_ℝ - m * ⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ|
      ≤ |⟪ξ, ξ'⟫_ℝ| + |(m : ℝ) * ⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ| := abs_sub _ _
    _ = |⟪ξ, ξ'⟫_ℝ| + m * |⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ| := by rw [mul_assoc, abs_mul, Nat.abs_cast]
    _ ≤ ‖ξ‖ * ‖ξ'‖ + m * (‖ξ‖ * ‖ξ'‖) := by gcongr
    _ = (1 + m) * (‖ξ‖ * ‖ξ'‖) := by ring

/-- If `|K - M / (D R)| ≤ C₁ t / R` and `|M| ≤ B t` with `D, R > 0`, then
`|K| ≤ (C₁ + B / D) t / R`. -/
theorem abs_le_of_abs_sub_div_mul_le {K M D R C₁ B t : ℝ} (hD : 0 < D) (hR : 0 < R)
    (h : |K - M / (D * R)| ≤ C₁ * t * R⁻¹) (hM : |M| ≤ B * t) :
    |K| ≤ (C₁ + B / D) * t * R⁻¹ := by
  have hDR : 0 < D * R := mul_pos hD hR
  have h₁ : |M / (D * R)| ≤ B / D * t * R⁻¹ := by
    rw [abs_div, abs_of_pos hDR, div_le_iff₀ hDR]
    calc |M| ≤ B * t := hM
      _ = B / D * t * R⁻¹ * (D * R) := by field_simp
  have h₂ := abs_sub_abs_le_abs_sub K (M / (D * R))
  calc |K| ≤ C₁ * t * R⁻¹ + B / D * t * R⁻¹ := by linarith
    _ = (C₁ + B / D) * t * R⁻¹ := by ring

/-- The mixed kernel is the double bond difference `D_j D_i g`. -/
theorem mixedKernel_eq_bondDiff_bondDiff (g : Site d → Site d → ℝ) (i j : Bond d) :
    mixedKernel g i j = bondDiff (fun y => bondDiff (fun x => g x y) i) j := by
  simp only [mixedKernel, bondDiff]
  ring

/-- **Decay of the mixed kernel.** Let `g` be a symmetric normalized Green function of the
infinite cluster with the bound `(dg)`, and let `i`, `j` be bonds with all four endpoints in the
infinite cluster. If all scales `s ≥ T₀` are good at `x_i` and at `x_j`, with `T₀` large enough,
and `r = |x_i - x_j| ≥ T₀²`, then the mixed kernel satisfies `|K_ij| ≤ C T₀² r^{-d}`. -/
theorem exists_abs_mixedKernel_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      T₀ ^ 2 ≤ dist (toEuclidean i.1) (toEuclidean j.1) →
      |mixedKernel g i j| ≤ C * T₀ ^ 2 * (dist (toEuclidean i.1) (toEuclidean j.1) ^ d)⁻¹ := by
  obtain ⟨C₁, T₁', hC₁, -, hmix⟩ := exists_abs_bondDiff_bondDiff_green_sub_le hd ha hθ C₀ Cg
  obtain ⟨Cl, T₁'', hCl, -, hlift⟩ := exists_lift_bounds hd ha hθ C₀ Cg
  have hD : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  refine ⟨C₁ + (1 + d) * Cl ^ 2 / (d * unitBallVolume d * a), max (max T₁' T₁'') 2,
    by positivity, le_max_right _ _, ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hx hx' hy hy' z Φ hΦ hr
  have hT₀' : T₁' ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀'' : T₁'' ≤ T₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀2 : (2 : ℝ) ≤ T₀ := (le_max_right _ _).trans hT₀
  have hK := hmix ω g T hg hG hsymm i j T₀ hT₀' hgi hgj hx hx' hy hy' z Φ hΦ hr
  obtain ⟨hξi, -, -⟩ := hlift ω g T hg hG i.1 T₀ hT₀'' hgi hx z Φ hΦ
  obtain ⟨hξj, -, -⟩ := hlift ω g T hg hG j.1 T₀ hT₀'' hgj hy z Φ hΦ
  have hi := hξi _ hx' (dist_toEuclidean_add_unitVec i.1 i.2).le
  have hj := hξj _ hy' (dist_toEuclidean_add_unitVec j.1 j.2).le
  set r := dist (toEuclidean i.1) (toEuclidean j.1) with hr_def
  have hr1 : 1 ≤ r := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ T₀)).trans hr
  have hr0 : 0 < r := by linarith
  have hn : ‖r⁻¹ • (toEuclidean i.1 - toEuclidean j.1)‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr0, ← dist_eq_norm, ← hr_def,
      inv_mul_cancel₀ hr0.ne']
  have hξ : ‖Φ i.1 - Φ (i.1 + unitVec i.2)‖ * ‖Φ j.1 - Φ (j.1 + unitVec j.2)‖ ≤
      Cl ^ 2 * T₀ ^ 2 := by
    calc _ ≤ (Cl * T₀) * (Cl * T₀) :=
          mul_le_mul hi hj (norm_nonneg _) (mul_nonneg hCl (by linarith))
      _ = Cl ^ 2 * T₀ ^ 2 := by ring
  have hM := (abs_inner_sub_mul_inner_mul_inner_le (ξ := Φ i.1 - Φ (i.1 + unitVec i.2))
    (ξ' := Φ j.1 - Φ (j.1 + unitVec j.2)) hn d).trans
      (mul_le_mul_of_nonneg_left hξ (by positivity))
  have herr : r ^ (-(d : ℝ) - 1 / 128) ≤ (r ^ d)⁻¹ := by
    calc r ^ (-(d : ℝ) - 1 / 128) ≤ r ^ (-(d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      _ = (r ^ d)⁻¹ := by rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
  rw [mixedKernel_eq_bondDiff_bondDiff]
  refine abs_le_of_abs_sub_div_mul_le hD (pow_pos hr0 d)
    (hK.trans (mul_le_mul_of_nonneg_left herr (by positivity))) ?_
  rw [← mul_assoc] at hM
  exact hM

/-- **The mixed kernel against the mesh kernel.** If `|K_pq| ≤ C T₀² r^{-d}` for the distance
`r = |x_p - x_q|` of the sites of the bonds `e p` and `e q`, and `d₀ ≤ r` with `d₀ > 0`, then
`|K_pq| ≤ C T₀² (d₀ ∨ r)^{-d}`. -/
theorem abs_mixedKernel_le_meshKernel {ι : Type*} {e : ι → Bond d} {g : Site d → Site d → ℝ}
    {C T₀ d₀ : ℝ} {p q : ι}
    (h : |mixedKernel g (e p) (e q)| ≤
      C * T₀ ^ 2 * (dist (toEuclidean (e p).1) (toEuclidean (e q).1) ^ d)⁻¹)
    (hd₀ : d₀ ≤ dist (toEuclidean (e p).1) (toEuclidean (e q).1)) (_hd₀0 : 0 < d₀) :
    |mixedKernel g (e p) (e q)| ≤
      C * T₀ ^ 2 * meshKernel (fun q => toEuclidean (e q).1) d₀ d p q := by
  simp only [meshKernel, max_eq_right hd₀]
  exact h

end SandpileBall
