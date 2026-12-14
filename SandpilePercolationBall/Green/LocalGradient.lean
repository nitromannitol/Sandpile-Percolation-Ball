import SandpilePercolationBall.Green.MixedKernelGradient
import SandpilePercolationBall.Green.LocalGradientChain

/-!
# Drops near a site are those of an affine function of the coordinate lift

Section 5 of the proof, estimate `(localgrad)`. Let `u` be harmonic on the infinite cluster `V`
in a ball `B_t(x₀)`, and let all scales `τ ≥ T₀` be good at the sites of `V ∩ B_s(x₀)`, with
`2 T₀ ≤ s ≤ t`. For a bond `i = (x_i, k)` with both endpoints in `V`, write
`D_i u = u x_i - u (x_i + e_k)` and `ξ_i = Φ x_i - Φ (x_i + e_k)` for a coordinate lift `Φ`. With
`N = N_t(u - u x₀)`, there is a vector `g₁` with `|g₁| ≤ C N / t` such that for all bonds `i` with
`x_i ∈ V ∩ B_{s/2}(x₀)`,

  `|D_i u - ⟪g₁, ξ_i⟫| ≤ C T₀ (s / t)^{1 - ν} N / t`,  `ν = 1/16`,

and `|ξ_i| ≤ C T₀` (`exists_abs_bondDiff_sub_inner_le`). The exponent `ν = 1/16` is that of the
approximation property `(ad)` of order one (`IsLift.exists_ballSup_sub_le`).

## Proof

Apply `(ad)` of order one at the scale `t` to `u - u x₀`: there is a lift `Q = c + ⟪g₁, Φ⟫` of a
harmonic polynomial of degree at most one with `N_s(u - u x₀ - Q) ≤ C (s / t)^{2 - ν} N`, and norm
equivalence on `B_t` gives `t |g₁| ≤ C N`. The difference estimate `(dif)` at the scale `s / 2`
about `x_i`, whose ball lies in `B_s(x₀)`, bounds `D_i (u - Q)` by `C (T₀ / s)` times this
(`abs_sub_sub_inner_le_of_abs_le`).

Combined with the oscillation bound of `Green/LocalGradientChain.lean`: if on `B_r(x₀)` the open
bonds carry drops at most `P W` and the connectivity thresholds are at most `P`, with
`64 d P ≤ r`, `T₀ ≤ P`, `2 T₀ ≤ s` and `2 s ≤ r`, then `osc u ≤ C P^d r W` on `V ∩ B_{r/2}(x₀)`, and
the above with `t = r / 2` gives `|g₁| ≤ C P^d W` and
`|D_i u - ⟪g₁, ξ_i⟫| ≤ C T₀ P^d (s / r)^{1 - ν} W` (`exists_abs_bondDiff_sub_inner_le_of_drops`).

## Main results

* `exists_abs_bondDiff_sub_inner_le`: the estimate in terms of `N_t(u - u x₀)`.
* `exists_abs_bondDiff_sub_inner_le_of_drops`: the estimate under bounded drops and local
  connectivity.
-/

open Filter InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- `(T₀ / (s / 2)) (s / t)^{2 - 1/16} N = 2 T₀ (s / t)^{1 - 1/16} N / t`. -/
private theorem div_half_mul_rpow_eq {T₀ s t N : ℝ} (hs : 0 < s) (ht : 0 < t) :
    T₀ / (s / 2) * ((s / t) ^ ((2 : ℝ) - 1 / 16) * N) =
      2 * (T₀ * (s / t) ^ ((1 : ℝ) - 1 / 16) * (N / t)) := by
  rw [show (2 : ℝ) - 1 / 16 = 1 + (1 - 1 / 16) by norm_num, Real.rpow_add (div_pos hs ht),
    Real.rpow_one]
  field_simp

/-- **`(localgrad)` at given scales.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`,
`C₀` and `Cg`, with the following property. Let `g` be the normalized Green function with `(dg)`
beyond the thresholds `T`, let `x₀` be a site of the infinite cluster `V`, let `T₀ ≥ T₁` and
`2 T₀ ≤ s ≤ t`, and suppose that all scales `τ ≥ T₀` are good at every site of `V ∩ B_s(x₀)`. Let
`u` be harmonic on `V ∩ B_t(x₀)` and `N = N_t(u - u x₀)`. Then there is `g₁` with `|g₁| ≤ C N / t`
such that for every bond `i = (x_i, k)` with `x_i ∈ V ∩ B_{s/2}(x₀)` and `x_i + e_k ∈ V`:
* `|D_i u| ≤ C T₀ |g₁| + C T₀ (s / t)^{1 - 1/16} N / t`;
* for every coordinate lift `Φ`, with `ξ_i = Φ x_i - Φ (x_i + e_k)`, `|ξ_i| ≤ C T₀` and
  `|D_i u - ⟪g₁, ξ_i⟫| ≤ C T₀ (s / t)^{1 - 1/16} N / t`. -/
theorem exists_abs_bondDiff_sub_inner_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x₀ : Site d) (T₀ s t : ℝ) (u : Site d → ℝ), T₁ ≤ T₀ → 2 * T₀ ≤ s → s ≤ t →
      x₀ ∈ infiniteCluster ω →
      (∀ z ∈ clusterBall ω x₀ s, ∀ τ ≥ T₀, IsGoodScale ω θ C₀ T z τ) →
      (∀ z ∈ clusterBall ω x₀ t, laplacian ω u z = 0) →
      ∃ g₁ : Space d, ‖g₁‖ ≤ C * (ballSup ω x₀ t (fun z => u z - u x₀) / t) ∧
        (∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (s / 2) → i.1 + unitVec i.2 ∈ infiniteCluster ω →
          |bondDiff u i| ≤ C * T₀ * ‖g₁‖ +
            C * T₀ * (s / t) ^ ((1 : ℝ) - 1 / 16) * (ballSup ω x₀ t (fun z => u z - u x₀) / t)) ∧
        ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
          ∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (s / 2) → i.1 + unitVec i.2 ∈ infiniteCluster ω →
            ‖Φ i.1 - Φ (i.1 + unitVec i.2)‖ ≤ C * T₀ ∧
            |bondDiff u i - ⟪g₁, Φ i.1 - Φ (i.1 + unitVec i.2)⟫_ℝ| ≤
              C * T₀ * (s / t) ^ ((1 : ℝ) - 1 / 16) *
                (ballSup ω x₀ t (fun z => u z - u x₀) / t) := by
  obtain ⟨CL, TL, hCL, hTL, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  obtain ⟨Cp, Tp, hCp, -, hP⟩ := exists_lift_bounds hd ha hθ C₀ Cg
  have hC₁ : CL ^ 2 ≤ CL ^ 2 + 2 * Cp * CL + Cp := by nlinarith
  have hC₂ : 2 * Cp * CL ≤ CL ^ 2 + 2 * Cp * CL + Cp := by nlinarith
  have hC₃ : Cp ≤ CL ^ 2 + 2 * Cp * CL + Cp := by nlinarith
  refine ⟨CL ^ 2 + 2 * Cp * CL + Cp, max TL Tp, by positivity, le_max_of_le_left hTL, ?_⟩
  set C := CL ^ 2 + 2 * Cp * CL + Cp
  intro ω g T hg hG x₀ T₀ s t u hT₀ hsT₀ hst hx₀ hgood hu
  have hT₀2 : 2 ≤ T₀ := hTL.trans ((le_max_left _ _).trans hT₀)
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have hx₀s : x₀ ∈ clusterBall ω x₀ s := mem_clusterBall.2 ⟨hx₀, by rwa [dist_self]⟩
  obtain ⟨L, hL⟩ := hL ω g T hg hG x₀ T₀ ((le_max_left _ _).trans hT₀) (hgood x₀ hx₀s)
  set h : Site d → ℝ := fun z => u z - u x₀ with hh
  set N := ballSup ω x₀ t h with hN
  have hN0 : 0 ≤ N := ballSup_nonneg
  have hharm : ∀ z ∈ clusterBall ω x₀ t, laplacian ω h z = 0 := fun z hz => by
    rw [hh, laplacian_sub_apply ω u (fun _ => u x₀), laplacian_const, hu z hz, sub_zero]
  -- `(ad)` of order one at the scale `t`
  obtain ⟨P, hP₁, hP₂⟩ := hL.exists_ballSup_sub_le t (by linarith) h hharm
  obtain ⟨A, hA⟩ := exists_eq_innerPoly (homComponentLinearMap d 1 1 P)
  -- the size of the slope, by norm equivalence at the scale `t`
  have hA₁ : ‖A‖ ≤ CL ^ 2 * (N / t) := by
    have h₁ := hL.sum_pow_mul_polyNorm_le t (by linarith) P
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_one] at h₁
    have h₂ : polyNorm (homComponent 1 (P : Space d → ℝ)) =
        polyNorm (innerPoly A : Space d → ℝ) := by
      rw [← hA, coe_homComponentLinearMap]
    have h₃ : 0 ≤ t ^ 0 * polyNorm (homComponent 0 (P : Space d → ℝ)) :=
      mul_nonneg (pow_nonneg ht0.le 0) (polyNorm_nonneg _)
    have h₄ : ‖A‖ * t ≤ CL ^ 2 * N := by
      calc ‖A‖ * t ≤ t * polyNorm (homComponent 1 (P : Space d → ℝ)) := by
            rw [h₂, mul_comm]
            exact mul_le_mul_of_nonneg_left (norm_le_polyNorm_innerPoly A) ht0.le
        _ ≤ CL * ballSup ω x₀ t (liftOf L 1 P) := by linarith
        _ ≤ CL * (CL * N) := mul_le_mul_of_nonneg_left hP₂ hCL
        _ = CL ^ 2 * N := by ring
    rw [mul_div_assoc', le_div_iff₀ ht0]
    exact h₄
  -- the approximation at the scale `s`
  set E₀ := ballSup ω x₀ s (h - liftOf L 1 P) with hE₀
  have hE₀' : E₀ ≤ CL * (s / t) ^ ((2 : ℝ) - 1 / 16) * N := by
    have h₁ := hP₁ s (by linarith) hst
    rwa [show ((1 : ℕ) : ℝ) + 1 - 1 / 16 = (2 : ℝ) - 1 / 16 by norm_num] at h₁
  set X := T₀ * (s / t) ^ ((1 : ℝ) - 1 / 16) * (N / t) with hX
  have hX0 : 0 ≤ X := by positivity
  have herr : Cp * (T₀ / (s / 2)) * E₀ ≤ C * X := by
    calc Cp * (T₀ / (s / 2)) * E₀ ≤ Cp * (T₀ / (s / 2)) * (CL * (s / t) ^ ((2 : ℝ) - 1 / 16) * N) :=
          mul_le_mul_of_nonneg_left hE₀' (by positivity)
      _ = Cp * CL * (T₀ / (s / 2) * ((s / t) ^ ((2 : ℝ) - 1 / 16) * N)) := by ring
      _ = 2 * Cp * CL * X := by rw [div_half_mul_rpow_eq hs0 ht0, hX]; ring
      _ ≤ C * X := mul_le_mul_of_nonneg_right hC₂ hX0
  -- the estimate at a bond
  have hkey : ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (s / 2) → i.1 + unitVec i.2 ∈ infiniteCluster ω →
        ‖Φ i.1 - Φ (i.1 + unitVec i.2)‖ ≤ Cp * T₀ ∧
        |bondDiff u i - ⟪A, Φ i.1 - Φ (i.1 + unitVec i.2)⟫_ℝ| ≤ C * X := by
    intro z Φ hΦ i hi hi'
    obtain ⟨hiV, hix⟩ := mem_clusterBall.1 hi
    have his : i.1 ∈ clusterBall ω x₀ s := mem_clusterBall.2 ⟨hiV, by linarith⟩
    obtain ⟨hξ, -, hdif⟩ :=
      hP ω g T hg hG i.1 T₀ ((le_max_right _ _).trans hT₀) (hgood i.1 his) hiV z Φ hΦ
    have hdist := (dist_toEuclidean_add_unitVec i.1 i.2).le
    refine ⟨hξ _ hi' hdist, le_trans ?_ herr⟩
    have hsub : ∀ w ∈ clusterBall ω i.1 (s / 2), w ∈ clusterBall ω x₀ s := fun w hw => by
      obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
      refine mem_clusterBall.2 ⟨hwV, ?_⟩
      linarith [dist_triangle (toEuclidean w) (toEuclidean i.1) (toEuclidean x₀)]
    have hlin : ∀ w ∈ infiniteCluster ω,
        liftOf L 1 P w - liftOf L 1 P i.1 = ⟪A, Φ w - Φ i.1⟫_ℝ := by
      intro w hw
      rw [hL.liftOf_one_apply P hA, hL.liftOf_one_apply P hA,
        hL.sub_eq_of_isCoordinateLift (by linarith) hΦ.of_center hw hiV, inner_sub_right]
      ring
    have hut : ∀ w ∈ clusterBall ω i.1 (s / 2), laplacian ω u w = 0 := fun w hw => by
      obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 (hsub w hw)
      exact hu w (mem_clusterBall.2 ⟨hwV, hwx.trans_le hst⟩)
    have h₁ := abs_sub_sub_inner_le_of_abs_le (x' := i.1 + unitVec i.2) (N := E₀)
      (c := u x₀ + liftOf L 1 P i.1) hΦ.laplacian_eq_zero
      (fun f hf => hdif (s / 2) (by linarith) f hf _ hi' hdist) (by positivity) ballSup_nonneg
      hut A (fun w hw => ?_)
    · unfold bondDiff
      exact h₁
    · have h₂ := abs_le_ballSup (h := h - liftOf L 1 P) (hsub w hw)
      rw [← hlin w (mem_clusterBall.1 hw).1]
      simp only [Pi.sub_apply, hh] at h₂
      convert h₂ using 2
      ring
  refine ⟨A, hA₁.trans (mul_le_mul_of_nonneg_right hC₁ (by positivity)), fun i hi hi' => ?_,
    fun z Φ hΦ i hi hi' => ?_⟩
  · obtain ⟨hξ, hD⟩ := hkey x₀ _ (hL.isCoordinateLift (by linarith)) i hi hi'
    set ξ := coordinateLift (L 1) i.1 - coordinateLift (L 1) (i.1 + unitVec i.2)
    have h₁ : |⟪A, ξ⟫_ℝ| ≤ ‖A‖ * (Cp * T₀) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hξ (norm_nonneg _))
    have h₂ : ‖A‖ * (Cp * T₀) ≤ C * T₀ * ‖A‖ := by
      rw [show C * T₀ * ‖A‖ = ‖A‖ * (C * T₀) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC₃ (by linarith))
        (norm_nonneg _)
    have h₃ := abs_add_le (bondDiff u i - ⟪A, ξ⟫_ℝ) ⟪A, ξ⟫_ℝ
    rw [sub_add_cancel] at h₃
    rw [show C * T₀ * (s / t) ^ ((1 : ℝ) - 1 / 16) * (N / t) = C * X by rw [hX]; ring]
    linarith
  · obtain ⟨hξ, hD⟩ := hkey z Φ hΦ i hi hi'
    refine ⟨hξ.trans (mul_le_mul_of_nonneg_right hC₃ (by linarith)), hD.trans (le_of_eq ?_)⟩
    rw [hX]
    ring

/-! ### Under bounded drops and local connectivity -/

/-- Drops across open bonds of a ball bound the differences between adjacent sites. -/
private theorem abs_sub_le_of_openAdj {ω : Config d} {u : Site d → ℝ} {x₀ : Site d} {r M : ℝ}
    (h : ∀ i : Bond d, ω i = true → dist (toEuclidean i.1) (toEuclidean x₀) < r →
      dist (toEuclidean (i.1 + unitVec i.2)) (toEuclidean x₀) < r → |bondDiff u i| ≤ M)
    {x y : Site d} (hxy : OpenAdj ω x y) (hx : dist (toEuclidean x) (toEuclidean x₀) < r)
    (hy : dist (toEuclidean y) (toEuclidean x₀) < r) : |u x - u y| ≤ M := by
  obtain ⟨i, ⟨rfl, hi⟩ | ⟨rfl, hi⟩⟩ := hxy
  · exact h (x, i) hi hx hy
  · rw [abs_sub_comm]
    exact h (y, i) hi hy hx

/-- `(s / (r / 2))^{1 - 1/16} ≤ 2 (s / r)^{1 - 1/16}`. -/
private theorem rpow_div_half_le {s r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) :
    (s / (r / 2)) ^ ((1 : ℝ) - 1 / 16) ≤ 2 * (s / r) ^ ((1 : ℝ) - 1 / 16) := by
  rw [div_div_eq_mul_div, show s * 2 / r = 2 * (s / r) by ring,
    Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (2 : ℝ) ^ ((1 : ℝ) - 1 / 16) ≤ 2 ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

/-- **`(localgrad)` under bounded drops.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`,
`θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized Green function with
`(dg)` beyond the thresholds `T`, let `x₀` be a site of the infinite cluster `V`, and let
`T₁ ≤ T₀ ≤ P`, `W ≥ 0`, `2 T₀ ≤ s`, `2 s ≤ r` and `64 d P ≤ r`. Suppose that
* all scales `τ ≥ T₀` are good at every site of `V ∩ B_s(x₀)`;
* `u` is harmonic on `V ∩ B_r(x₀)`, and `|D_i u| ≤ P W` for every open bond `i` with both
  endpoints in `B_r(x₀)`;
* on `B_r(x₀)`, only finitely many cubes of each center fail to be pre-good, and the connectivity
  thresholds are at most `P`.
Then `|u x - u y| ≤ C P^d r W` for `x, y ∈ V ∩ B_{r/2}(x₀)`, and there is `g₁` with
`|g₁| ≤ C P^d W` such that for every bond `i = (x_i, k)` with `x_i ∈ V ∩ B_{s/2}(x₀)` and
`x_i + e_k ∈ V`:
* `|D_i u| ≤ C T₀ |g₁| + C T₀ P^d (s / r)^{1 - 1/16} W`;
* for every coordinate lift `Φ`, with `ξ_i = Φ x_i - Φ (x_i + e_k)`, `|ξ_i| ≤ C T₀` and
  `|D_i u - ⟪g₁, ξ_i⟫| ≤ C T₀ P^d (s / r)^{1 - 1/16} W`. -/
theorem exists_abs_bondDiff_sub_inner_le_of_drops {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x₀ : Site d) (T₀ P W r s : ℝ) (u : Site d → ℝ), T₁ ≤ T₀ → T₀ ≤ P → 0 ≤ W →
      2 * T₀ ≤ s → 2 * s ≤ r → 64 * d * P ≤ r → x₀ ∈ infiniteCluster ω →
      (∀ z ∈ clusterBall ω x₀ s, ∀ τ ≥ T₀, IsGoodScale ω θ C₀ T z τ) →
      (∀ z ∈ clusterBall ω x₀ r, laplacian ω u z = 0) →
      (∀ i : Bond d, ω i = true → dist (toEuclidean i.1) (toEuclidean x₀) < r →
        dist (toEuclidean (i.1 + unitVec i.2)) (toEuclidean x₀) < r → |bondDiff u i| ≤ P * W) →
      (∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < r →
        ∀ᶠ N in atTop, IsPreGoodCube ω z N) →
      (∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < r → (connThreshold ω z : ℝ) ≤ P) →
      (∀ x ∈ clusterBall ω x₀ (r / 2), ∀ y ∈ clusterBall ω x₀ (r / 2),
        |u x - u y| ≤ C * P ^ d * r * W) ∧
      ∃ g₁ : Space d, ‖g₁‖ ≤ C * P ^ d * W ∧
        (∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (s / 2) → i.1 + unitVec i.2 ∈ infiniteCluster ω →
          |bondDiff u i| ≤
            C * T₀ * ‖g₁‖ + C * T₀ * P ^ d * (s / r) ^ ((1 : ℝ) - 1 / 16) * W) ∧
        ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
          ∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (s / 2) → i.1 + unitVec i.2 ∈ infiniteCluster ω →
            ‖Φ i.1 - Φ (i.1 + unitVec i.2)‖ ≤ C * T₀ ∧
            |bondDiff u i - ⟪g₁, Φ i.1 - Φ (i.1 + unitVec i.2)⟫_ℝ| ≤
              C * T₀ * P ^ d * (s / r) ^ ((1 : ℝ) - 1 / 16) * W := by
  obtain ⟨C₁, T₁, hC₁, hT₁, hmain⟩ := exists_abs_bondDiff_sub_inner_le hd ha hθ C₀ Cg
  set K : ℝ := (45 * d) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hCa : 2 * K ≤ 8 * C₁ * K + C₁ + 2 * K := by nlinarith
  have hCb : 8 * C₁ * K ≤ 8 * C₁ * K + C₁ + 2 * K := by nlinarith
  have hCc : C₁ ≤ 8 * C₁ * K + C₁ + 2 * K := by nlinarith
  refine ⟨8 * C₁ * K + C₁ + 2 * K, T₁, by positivity, hT₁, ?_⟩
  set C := 8 * C₁ * K + C₁ + 2 * K
  intro ω g T hg hG x₀ T₀ P W r s u hT₀ hT₀P hW hsT₀ hsr hrP hx₀ hgood hu hdrop hfin hconn
  have hP1 : 1 ≤ P := by linarith
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hr0 : 0 < r := by nlinarith
  -- the oscillation
  have hosc : ∀ x ∈ clusterBall ω x₀ (r / 2), ∀ y ∈ clusterBall ω x₀ (r / 2),
      |u x - u y| ≤ 2 * K * P ^ d * r * W := by
    intro x hx y hy
    have h := abs_sub_le_of_forall_connThreshold_le hd1 (ρ := r / 2) (R := r) (M := P * W) hP1
      (by nlinarith) (by positivity) (by nlinarith) hfin hconn
      (fun a b hab ha hb => abs_sub_le_of_openAdj hdrop hab ha hb) (mem_clusterBall.1 hx).1
      (mem_clusterBall.1 hy).1 (mem_clusterBall.1 hx).2.le (mem_clusterBall.1 hy).2.le
    refine h.trans (le_of_eq ?_)
    rw [mul_pow, hK]
    field_simp
    ring
  refine ⟨fun x hx y hy => (hosc x hx y hy).trans ?_, ?_⟩
  · gcongr
  -- the estimate at the scale `t = r / 2`
  have hx₀r : x₀ ∈ clusterBall ω x₀ (r / 2) := mem_clusterBall.2 ⟨hx₀, by rw [dist_self]; linarith⟩
  obtain ⟨g₁, hg₁, hlow, hgrad⟩ := hmain ω g T hg hG x₀ T₀ s (r / 2) u hT₀ hsT₀ (by linarith)
    hx₀ hgood fun z hz => hu z (mem_clusterBall.2 ⟨(mem_clusterBall.1 hz).1,
      (mem_clusterBall.1 hz).2.trans (by linarith)⟩)
  set N := ballSup ω x₀ (r / 2) (fun z => u z - u x₀)
  have hNt : N / (r / 2) ≤ 4 * K * P ^ d * W := by
    have hN : N ≤ 2 * K * P ^ d * r * W := ballSup_le (by positivity) fun z hz => hosc z hz x₀ hx₀r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hs0 : 0 < s := by linarith
  have hN0 : 0 ≤ N := ballSup_nonneg
  set Y := T₀ * P ^ d * (s / r) ^ ((1 : ℝ) - 1 / 16) * W with hY
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have herr : C₁ * T₀ * (s / (r / 2)) ^ ((1 : ℝ) - 1 / 16) * (N / (r / 2)) ≤ C * Y := by
    have h₁ := rpow_div_half_le (s := s) (by linarith) hr0
    calc C₁ * T₀ * (s / (r / 2)) ^ ((1 : ℝ) - 1 / 16) * (N / (r / 2))
        ≤ C₁ * T₀ * (2 * (s / r) ^ ((1 : ℝ) - 1 / 16)) * (4 * K * P ^ d * W) := by gcongr
      _ = 8 * C₁ * K * Y := by rw [hY]; ring
      _ ≤ C * Y := mul_le_mul_of_nonneg_right hCb hY0
  refine ⟨g₁, hg₁.trans ?_, fun i hi hi' => ?_, fun z Φ hΦ i hi hi' => ?_⟩
  · calc C₁ * (N / (r / 2)) ≤ C₁ * (4 * K * P ^ d * W) := by gcongr
      _ = (4 * C₁ * K) * (P ^ d * W) := by ring
      _ ≤ C * (P ^ d * W) := by gcongr; linarith
      _ = C * P ^ d * W := by ring
  · refine (hlow i hi hi').trans ?_
    rw [show C * T₀ * P ^ d * (s / r) ^ ((1 : ℝ) - 1 / 16) * W = C * Y by rw [hY]; ring]
    have h₁ : C₁ * T₀ * ‖g₁‖ ≤ C * T₀ * ‖g₁‖ := by gcongr
    linarith
  · obtain ⟨hξ, hD⟩ := hgrad z Φ hΦ i hi hi'
    refine ⟨hξ.trans (by gcongr), hD.trans (herr.trans (le_of_eq ?_))⟩
    rw [hY]
    ring

end SandpileBall
