import SandpilePercolationBall.Green.VisibleClose
import SandpilePercolationBall.Green.VisibleCloseScalar
import SandpilePercolationBall.Green.VisibleDiscreteKernel

/-!
# The close regime of the field approximation, with explicit rate

Section 4.3 of the proof ("Seeing one or two changes"), the close regime of `(visible)`: two
dipoles at separation `s = |x₂ - x₁|` with `l^α / 2 ≤ s` and `64 s ≤ κ₁ l^{1-η}`, seen from a site
`x` with `|x - x₁| ≥ κ₁ l / 2`. With `X = (x - o) / l`, `z_i = (x_i - o) / l`, the moments
`A_i = a_i ξ_i` and `N = jetsNorm l s A₁ A₂` the size of their jets, if `T₀ ≤ s`,
`T₀ ≤ K₁ l^μ`, `|ξ_i| ≥ l^{-α/4}`, `l ≥ 1`, `0 < κ₁ ≤ 1`, `0 ≤ η ≤ 1/17` and `0 ≤ μ ≤ α/4`:

* `exists_abs_rpow_mul_dipolePotential_sub_le_close`:
  `|l^{d-2} G f(x) - ∑_i (A_i / l) · ∇Γ(X - z_i)| ≤ ε(l) N` with
  `ε(l) = C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8})`, which tends to zero when `η, α > 0`;
* `exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_close`: the same with the
  normalized pair kernel, `|l^{d-2} G f(x) - N K(X)| ≤ ε(l) N`.

This is `exists_abs_dipolePotential_sub_le_close` at the scales `r = κ₁ l / 2` and
`ρ = κ₁ l^{1-η} / 8`, with the scalar estimate `closeError_le`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- **Two close dipoles with explicit rate.** There are `C` and `T₁ ≥ 2`, depending only on `d`,
`a`, `θ`, `C₀` and `Cg`, with the following property, under the hypotheses of
`exists_abs_dipolePotential_sub_le_close`. Let `l ≥ 1`, `0 < κ₁ ≤ 1`, `0 ≤ η ≤ 1/17`,
`0 ≤ μ ≤ α/4`, `T₀ ≤ K₁ l^μ` and `|ξ_i| ≥ l^{-α/4}`, and let the separation `s = |x₂ - x₁|`
satisfy `T₀ ≤ s`, `l^α ≤ 2 s` and `64 s ≤ κ₁ l^{1-η}`. For every site `x` of the infinite
cluster with `|x - x₁| ≥ κ₁ l / 2`, with `X = (x - o) / l`, `z_i = (x_i - o) / l` and `N` the size
of the jets of the moments `a_i ξ_i`,
`|l^{d-2} G f(x) - ∑_i (a_i ξ_i / l) · ∇Γ(X - z_i)| ≤
  C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8}) N`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_le_close {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ η α : ℝ), 1 ≤ l → 0 < κ₁ → κ₁ ≤ 1 → 0 ≤ η → η ≤ 1 / 17 →
      0 ≤ μ → μ ≤ α / 4 → T₀ ≤ K₁ * l ^ μ → (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      l ^ α ≤ 2 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      64 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ≤ κ₁ * l ^ (1 - η) →
      ∀ x ∈ infiniteCluster ω, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b 0).1) →
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            ∑ i, dipoleHessianKernel d a (l⁻¹ • (toEuclidean (b i).1 - toEuclidean o))
              (l⁻¹ • (c i • liftDiff Φ (b i))) 0 (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) * (l ^ (-η) + l ^ (-(α / 8))) *
            jetsNorm l (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
              (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_dipolePotential_sub_le_close hd ha hθ C₀ Cg
  refine ⟨C * 2 ^ (d + 9), T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hη hη'
    hμ hμα hTK hξ hTs hsα hsl x hxV hrx
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) with hsdef
  have hl0 : 0 < l := by linarith
  have hs0 : 0 < s := by linarith
  have hlη : l ^ (1 - η) ≤ l := by
    simpa using Real.rpow_le_rpow_of_exponent_le hl (show 1 - η ≤ 1 by linarith)
  have hρr : 4 * (κ₁ * l ^ (1 - η) / 8) ≤ κ₁ * l / 2 := by
    have := mul_le_mul_of_nonneg_left hlη hκ₁.le
    linarith
  have hraw := hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ (κ₁ * l / 2)
    (κ₁ * l ^ (1 - η) / 8) hTs (by linarith) hρr x hxV (by linarith)
  -- the size of the jets controls the moments
  have hm : 0 < l ^ (-(α / 4)) := Real.rpow_pos_of_pos hl0 _
  have hBN : ‖∑ i, c i • liftDiff Φ (b i)‖ ≤
      l * jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
    have h := norm_div_le_jetsNorm (l := l) hs0.le (c 0 • liftDiff Φ (b 0))
      (c 1 • liftDiff Φ (b 1))
    rw [div_le_iff₀ hl0] at h
    rw [Fin.sum_univ_two]
    linarith
  have hSN : s * ∑ i, ‖c i • liftDiff Φ (b i)‖ ≤
      l ^ 2 * jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
    have h := mul_sum_norm_le_jetsNorm (s := s) hl0.le (c 0 • liftDiff Φ (b 0))
      (c 1 • liftDiff Φ (b 1))
    rw [div_le_iff₀ (by positivity)] at h
    rw [Fin.sum_univ_two]
    linarith
  have hS₀N : ∑ i, |c i| ≤ l ^ 2 * jetsNorm l s (c 0 • liftDiff Φ (b 0))
      (c 1 • liftDiff Φ (b 1)) / (s * l ^ (-(α / 4))) := by
    rw [Fin.sum_univ_two]
    exact sum_abs_le_jetsNorm hl0 hs0 hm (hξ 0) (hξ 1)
  have hclose := closeError_le (B := ‖∑ i, c i • liftDiff Φ (b i)‖)
    (S₁ := ∑ i, ‖c i • liftDiff Φ (b i)‖) (S₀ := ∑ i, |c i|) hd hl hκ₁ hκ₁1 hη hη' hμ hμα
    (by linarith) hTs hsα hsl hTK (norm_nonneg _)
    (Finset.sum_nonneg fun i _ => norm_nonneg _) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    hBN hSN hS₀N
  -- rescaling
  have hlp : 0 < l ^ ((d : ℝ) - 2) := Real.rpow_pos_of_pos hl0 _
  simp only [← rpow_mul_dipoleHessianKernel_eq a hl0, ← Finset.mul_sum, ← mul_sub, abs_mul,
    abs_of_pos hlp]
  simp only [dipoleHessianKernel_zero_right]
  refine (mul_le_mul_of_nonneg_left hraw hlp.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hclose hC).trans (le_of_eq ?_)
  ring

/-- **Two close dipoles in pair-kernel form.** Under the hypotheses of
`exists_abs_rpow_mul_dipolePotential_sub_le_close`, with `X = (x - o) / l` and the pair kernel
`K` with parameters `z = (x₁ - o) / l`, `n = (x₂ - x₁) / s`, `σ = s / l`,
`B₁ = (a₁ ξ₁ + a₂ ξ₂) / (l N)`, `w = σ a₂ ξ₂ / (l N)`, where `N = jetsNorm l s (a₁ ξ₁) (a₂ ξ₂)`:
`|l^{d-2} G f(x) - N K(X)| ≤ C (1 + K₁²) κ₁^{-(d+2)} (l^{-η} + l^{-α/8}) N`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le_close {a θ : ℝ}
    (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ η α : ℝ), 1 ≤ l → 0 < κ₁ → κ₁ ≤ 1 → 0 ≤ η → η ≤ 1 / 17 →
      0 ≤ μ → μ ≤ α / 4 → T₀ ≤ K₁ * l ^ μ → (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      l ^ α ≤ 2 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      64 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ≤ κ₁ * l ^ (1 - η) →
      ∀ x ∈ infiniteCluster ω, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b 0).1) →
        let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
        let N := jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1))
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            N * dipolePairKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o))
              (s⁻¹ • (toEuclidean (b 1).1 - toEuclidean (b 0).1)) (s / l)
              ((l * N)⁻¹ • (c 0 • liftDiff Φ (b 0) + c 1 • liftDiff Φ (b 1)))
              ((s / l) • (l * N)⁻¹ • (c 1 • liftDiff Φ (b 1)))
              (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * (1 + K₁ ^ 2) / κ₁ ^ (d + 2) * (l ^ (-η) + l ^ (-(α / 8))) * N := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_rpow_mul_dipolePotential_sub_le_close hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hη hη'
    hμ hμα hTK hξ hTs hsα hsl x hxV hrx
  have hs0 : 0 < dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) := by linarith
  have e := sum_dipoleHessianKernel_eq_jetsNorm_mul_dipolePairKernel (a := a)
    (by linarith : (0 : ℝ) < l) (o := toEuclidean o) (fun i => toEuclidean (b i).1)
    (fun i => c i • liftDiff Φ (b i)) hs0 (l⁻¹ • (toEuclidean x - toEuclidean o))
  have h := hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ η α hl hκ₁ hκ₁1 hη
    hη' hμ hμα hTK hξ hTs hsα hsl x hxV hrx
  intro s N
  rwa [← e]

end SandpileBall
