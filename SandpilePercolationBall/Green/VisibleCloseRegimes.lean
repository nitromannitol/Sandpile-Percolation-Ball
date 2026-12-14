import SandpilePercolationBall.Green.VisibleCloseRate

/-!
# The field approximation of `(visible)` in both regimes

Section 4.3 of the proof ("Seeing one or two changes"): two dipoles at the bonds
`b_i = (x_i, k_i)` with drops `ξ_i`, at separation `s = |x₂ - x₁| ≥ l^α / 2`, seen from a site `x`
with `|x - x_i| ≥ κ₁ l / 2`. With `X = (x - o) / l`, `z_i = (x_i - o) / l` and `N` the size of the
jets of the moments `a_i ξ_i`, for `l ≥ 1`, `0 < κ₁ ≤ 1`, `T₀² ≤ κ₁ l`, `T₀ ≤ s`,
`T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}`, `0 ≤ η ≤ 1/17` and `0 ≤ μ ≤ α/4`:

`|l^{d-2} G f(x) - N K(X)| ≤ ε(l) N`, `ε(l) = C (1 + K₁²) κ₁^{-(d+2)}
  (l^{-η} + l^{-α/8} + l^{μ + η + α/4 - 1/32})`,

with `K` the normalized pair kernel. The rate `ε(l)` tends to zero when `η > 0`, `α > 0` and
`μ + η + α/4 < 1/32`. The two cases are:

* the close regime `64 s ≤ κ₁ l^{1-η}`: `exists_abs_rpow_mul_dipolePotential_sub_le_close`;
* the separated regime `64 s > κ₁ l^{1-η}`: `exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm`,
  whose error `C κ₁^{1-d-1/32} T₀ (l / s) l^{-1/32} N / l^{-α/4}` is at most
  `64 C (1 + K₁²) κ₁^{-(d+2)} l^{μ + η + α/4 - 1/32} N` since `l / s < 64 l^η / κ₁`.

## Main results

* `exists_abs_rpow_mul_dipolePotential_sub_le_of_le`: the estimate with the two-pole field.
* `exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_of_le`: the estimate with `N K(X)`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- The separated-regime error when `κ₁ l^{1-η} < 64 s`: for `T₀ ≤ K₁ l^μ` and `0 < κ₁ ≤ 1`,
`κ₁^{1-d-1/32} T₀ (l / s) l^{-1/32} / l^{-α/4}` is at most
`64 (1 + K₁²) κ₁^{-(d+2)} l^{μ + η + α/4 - 1/32}`. -/
private theorem separatedError_le {l κ₁ K₁ T₀ s μ η α : ℝ} (hl : 0 < l) (hκ₁ : 0 < κ₁)
    (hκ₁1 : κ₁ ≤ 1) (hTK : T₀ ≤ K₁ * l ^ μ) (hs : 0 < s) (hsl : κ₁ * l ^ (1 - η) < 64 * s) :
    κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) ≤
      64 * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2) * l ^ (μ + η + α / 4 - 1 / 32)) := by
  have hlη : 0 < l ^ η := Real.rpow_pos_of_pos hl η
  have hls : l / s ≤ 64 * l ^ η / κ₁ := by
    rw [div_le_div_iff₀ hs hκ₁]
    have e : l = l ^ (1 - η) * l ^ η := by
      rw [← Real.rpow_add hl, sub_add_cancel, Real.rpow_one]
    have h := mul_lt_mul_of_pos_right hsl hlη
    calc l * κ₁ = κ₁ * l ^ (1 - η) * l ^ η := by rw [mul_assoc, ← e, mul_comm]
      _ ≤ 64 * s * l ^ η := h.le
      _ = 64 * l ^ η * s := by ring
  have hK : T₀ ≤ (1 + K₁ ^ 2) * l ^ μ := by
    have h₁ : K₁ ≤ 1 + K₁ ^ 2 := by
      have h := sq_nonneg (K₁ - 1 / 2)
      linarith [show (K₁ - 1 / 2) ^ 2 = K₁ ^ 2 - K₁ + 1 / 4 by ring]
    exact hTK.trans (mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hl.le _))
  have hκ : κ₁ ^ (1 - (d : ℝ) - 1 / 32) / κ₁ ≤ 1 / κ₁ ^ (d + 2) := by
    rw [← Real.rpow_sub_one hκ₁.ne']
    have h := Real.rpow_le_rpow_of_exponent_ge hκ₁ hκ₁1
      (show -((d : ℝ) + 2) ≤ 1 - (d : ℝ) - 1 / 32 - 1 by linarith)
    rwa [Real.rpow_neg hκ₁.le, show ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div] at h
  have hpow : l ^ μ * l ^ η * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) =
      l ^ (μ + η + α / 4 - 1 / 32) := by
    rw [← Real.rpow_add hl, ← Real.rpow_add hl, ← Real.rpow_sub hl]
    congr 1
    ring
  have hA : 0 ≤ κ₁ ^ (1 - (d : ℝ) - 1 / 32) := Real.rpow_nonneg hκ₁.le _
  have hB : 0 ≤ l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) := by positivity
  have hP : 0 ≤ l ^ μ * l ^ η * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4)) := by positivity
  calc κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * (l / s) * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))
      = κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ * (l / s) *
          (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by ring
    _ ≤ κ₁ ^ (1 - (d : ℝ) - 1 / 32) * ((1 + K₁ ^ 2) * l ^ μ) * (64 * l ^ η / κ₁) *
          (l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by gcongr
    _ = 64 * (1 + K₁ ^ 2) * (κ₁ ^ (1 - (d : ℝ) - 1 / 32) / κ₁) *
          (l ^ μ * l ^ η * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by ring
    _ ≤ 64 * (1 + K₁ ^ 2) * (1 / κ₁ ^ (d + 2)) *
          (l ^ μ * l ^ η * l ^ (-(1 / 32 : ℝ)) / l ^ (-(α / 4))) := by gcongr
    _ = 64 * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2) * l ^ (μ + η + α / 4 - 1 / 32)) := by
        rw [hpow]
        ring

/-- **Two dipoles at separation `s ≥ l^α / 2`.** There are `C` and `T₁ ≥ 2`, depending only on
`d`, `a`, `θ`, `C₀` and `Cg`, with the following property, under the hypotheses of
`exists_abs_dipolePotential_sub_le_close`. Let `l ≥ 1`, `0 < κ₁ ≤ 1`, `T₀² ≤ κ₁ l`,
`0 ≤ η ≤ 1/17`, `0 ≤ μ ≤ α/4`, `T₀ ≤ K₁ l^μ` and `|ξ_i| ≥ l^{-α/4}`, and let `s = |x₂ - x₁|`
satisfy `T₀ ≤ s` and `l^α ≤ 2 s`. For every site `x` of the infinite cluster with
`|x - x_i| ≥ κ₁ l / 2`, with `X = (x - o) / l`, `z_i = (x_i - o) / l` and `N` the size of the
jets of the moments `a_i ξ_i`,
`|l^{d-2} G f(x) - ∑_i (a_i ξ_i / l) · ∇Γ(X - z_i)| ≤ ε(l) N` with
`ε(l) = C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8} + l^{μ + η + α/4 - 1/32})`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le_of_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ η α : ℝ), 1 ≤ l → 0 < κ₁ → κ₁ ≤ 1 → T₀ ^ 2 ≤ κ₁ * l →
      0 ≤ η → η ≤ 1 / 17 → 0 ≤ μ → μ ≤ α / 4 → T₀ ≤ K₁ * l ^ μ →
      (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      l ^ α ≤ 2 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) *
            (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
  obtain ⟨Cc, Tc, hCc, hTc, hClose⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_le_close hd ha hθ C₀ Cg
  obtain ⟨Cs, Ts, hCs, -, hSep⟩ :=
    exists_abs_rpow_mul_dipolePotential_sub_le_jetsNorm hd ha hθ C₀ Cg
  refine ⟨Cc + 64 * Cs, max Tc Ts, by positivity, le_max_of_le_left hTc, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hr hη hη'
    hμ hμα hTK hξ hTs hsα x hxV hrx
  have hl0 : 0 < l := by linarith
  have hT₀2 : 2 ≤ T₀ := hTc.trans ((le_max_left _ _).trans hT₀)
  have hs0 : 0 < dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) := by linarith
  have hN : 0 ≤ jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
      (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := jetsNorm_nonneg hl0.le hs0.le _ _
  have hD : 0 ≤ (1 + K₁ ^ 2) / κ₁ ^ (d + 2) := by positivity
  have hP₁ : 0 ≤ l ^ (-η) := Real.rpow_nonneg hl0.le _
  have hP₂ : 0 ≤ l ^ (-(α / 8)) := Real.rpow_nonneg hl0.le _
  have hP₃ : 0 ≤ l ^ (μ + η + α / 4 - 1 / 32) := Real.rpow_nonneg hl0.le _
  rcases le_or_gt (64 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
    (κ₁ * l ^ (1 - η)) with hsl | hsl
  · refine (hClose ω g T hg hG hsymm b c T₀ ((le_max_left _ _).trans hT₀) hgood hx hy z Φ hΦ o
      l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hη hη' hμ hμα hTK hξ hTs hsα hsl x hxV (hrx 0)).trans ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hD)
      (by linarith) (add_nonneg hP₁ hP₂) (by positivity)) hN
  · refine (hSep ω g T hg hG hsymm b c T₀ ((le_max_right _ _).trans hT₀) hgood hx hy z Φ hΦ o
      l κ₁ (l ^ (-(α / 4))) hl0 hκ₁ hr (Real.rpow_pos_of_pos hl0 _) hξ hs0 x hxV hrx).trans ?_
    have he := separatedError_le (d := d) (α := α) hl0 hκ₁ hκ₁1 hTK hs0 hsl
    rw [mul_div_assoc (Cc + 64 * Cs)]
    calc Cs * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ *
          (l / dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)) * l ^ (-(1 / 32 : ℝ)) *
          jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
            (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) / l ^ (-(α / 4))
        = Cs * (κ₁ ^ (1 - (d : ℝ) - 1 / 32) * T₀ *
            (l / dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)) * l ^ (-(1 / 32 : ℝ)) /
              l ^ (-(α / 4))) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by ring
      _ ≤ Cs * (64 * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2) * l ^ (μ + η + α / 4 - 1 / 32))) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by gcongr
      _ ≤ (Cc + 64 * Cs) * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) *
            (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
        have h₁ : 0 ≤ Cc * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) *
            (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) := by positivity
        have h₂ : 0 ≤ 64 * Cs * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) * (l ^ (-η) + l ^ (-(α / 8))) := by
          positivity
        have e : (Cc + 64 * Cs) * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) *
            (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) =
            Cs * (64 * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2) * l ^ (μ + η + α / 4 - 1 / 32))) +
              (Cc * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) *
                (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) +
              64 * Cs * ((1 + K₁ ^ 2) / κ₁ ^ (d + 2)) * (l ^ (-η) + l ^ (-(α / 8)))) := by
          ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg h₁ h₂)) hN

/-- **Two dipoles at separation `s ≥ l^α / 2`, in pair-kernel form.** Under the hypotheses of
`exists_abs_rpow_mul_dipolePotential_sub_le_of_le`, with `X = (x - o) / l` and the pair kernel
`K` with parameters `z = (x₁ - o) / l`, `n = (x₂ - x₁) / s`, `σ = s / l`,
`B₁ = (a₁ ξ₁ + a₂ ξ₂) / (l N)`, `w = σ a₂ ξ₂ / (l N)`, where `N = jetsNorm l s (a₁ ξ₁) (a₂ ξ₂)`:
`|l^{d-2} G f(x) - N K(X)| ≤ ε(l) N` with
`ε(l) = C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8} + l^{μ + η + α/4 - 1/32})`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_of_le {a θ : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ η α : ℝ), 1 ≤ l → 0 < κ₁ → κ₁ ≤ 1 → T₀ ^ 2 ≤ κ₁ * l →
      0 ≤ η → η ≤ 1 / 17 → 0 ≤ μ → μ ≤ α / 4 → T₀ ≤ K₁ * l ^ μ →
      (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      l ^ α ≤ 2 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
        let N := jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1))
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            N * dipolePairKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o))
              (s⁻¹ • (toEuclidean (b 1).1 - toEuclidean (b 0).1)) (s / l)
              ((l * N)⁻¹ • (c 0 • liftDiff Φ (b 0) + c 1 • liftDiff Φ (b 1)))
              ((s / l) • (l * N)⁻¹ • (c 1 • liftDiff Φ (b 1)))
              (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) *
            (l ^ (-η) + l ^ (-(α / 8)) + l ^ (μ + η + α / 4 - 1 / 32)) * N := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_rpow_mul_dipolePotential_sub_le_of_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hr hη hη'
    hμ hμα hTK hξ hTs hsα x hxV hrx
  have hs0 : 0 < dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) := by linarith
  have e := sum_dipoleHessianKernel_eq_jetsNorm_mul_dipolePairKernel (a := a)
    (by linarith : (0 : ℝ) < l) (o := toEuclidean o) (fun i => toEuclidean (b i).1)
    (fun i => c i • liftDiff Φ (b i)) hs0 (l⁻¹ • (toEuclidean x - toEuclidean o))
  have h := hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hr
    hη hη' hμ hμα hTK hξ hTs hsα x hxV hrx
  intro s N
  rwa [← e]

end SandpileBall
