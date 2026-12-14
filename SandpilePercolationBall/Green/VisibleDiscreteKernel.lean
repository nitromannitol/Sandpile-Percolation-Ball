import SandpilePercolationBall.Continuum.VisibleBound
import SandpilePercolationBall.Green.VisibleDiscreteField

/-!
# The field of two dipoles as a normalized pair kernel

The field of two dipoles with moments `A_i / l` at the rescaled sites `z_i = (x_i - o) / l` is
`∑_i (A_i / l) · ∇_z Γ(|X - z_i|)`. With `s = |x₂ - x₁| > 0`, the direction
`n = (x₂ - x₁) / s`, the rescaled separation `σ = s / l`, the size `N = jetsNorm l s A₁ A₂` of the
jets and the normalized parameters `B₁ = (A₁ + A₂) / (l N)`, `w = σ A₂ / (l N)`, it equals
`N K(X)` for the pair kernel `K` with parameters `(z₁, n, σ, B₁, w)` (`dipolePairKernel`), and
these parameters satisfy `|n| = 1` and `|B₁| + |σ B₁ - w| + |w| = 1`
(`norm_add_norm_add_norm_eq_one`), the normalization of
`exists_ball_le_abs_dipolePairKernel_sub_harmonicPolys`.

The kernel `A · ∇Γ(X - z)` used in `VisibleDiscreteField` is
`dipoleHessianKernel d a z A 0 X = dipoleKernel d a z A X` (`dipoleHessianKernel_zero_right`):
both are `κ ⟪A, X - z⟫ / |X - z|^d`, the gradient in the pole, with `κ = 1 / (d ω_d a)`.

## Main results

* `jetsNorm_mul_dipolePairKernel`: `N K = (A₁ / l) · ∇Γ(X - z) + (A₂ / l) · ∇Γ(X - z - σ n)`.
* `sum_dipoleHessianKernel_eq_jetsNorm_mul_dipolePairKernel`: the same at rescaled sites.
* `exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le`: the separated-regime field
  approximation `|l^{d-2} G f(x) - N K(X)| ≤ ε(l) N`.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

theorem dipoleKernel_smul (z : Space d) (t : ℝ) (A X : Space d) :
    dipoleKernel d a z (t • A) X = t * dipoleKernel d a z A X := by
  simp only [dipoleKernel, real_inner_smul_left]
  ring

/-- If the size of the jets vanishes at a positive separation, both moments vanish. -/
theorem eq_zero_of_jetsNorm_eq_zero {l s : ℝ} (hl : 0 < l) (hs : 0 < s) {A₁ A₂ : Space d}
    (hN : jetsNorm l s A₁ A₂ = 0) : A₁ = 0 ∧ A₂ = 0 := by
  have h₁ := mul_sum_norm_le_jetsNorm (s := s) hl.le A₁ A₂
  rw [hN, div_le_iff₀ (by positivity), zero_mul] at h₁
  have h₂ : ‖A₁‖ + ‖A₂‖ ≤ 0 := by
    by_contra h
    push Not at h
    linarith [mul_pos hs h]
  exact ⟨norm_le_zero_iff.1 (by linarith [norm_nonneg A₂]),
    norm_le_zero_iff.1 (by linarith [norm_nonneg A₁])⟩

/-- **The two-pole field as a pair kernel.** With `σ = s / l > 0`, `N = jetsNorm l s A₁ A₂`,
`B₁ = (A₁ + A₂) / (l N)` and `w = σ A₂ / (l N)`:
`N K(X) = (A₁ / l) · ∇Γ(X - z) + (A₂ / l) · ∇Γ(X - z - σ n)` for the pair kernel `K` with
parameters `(z, n, σ, B₁, w)`. -/
theorem jetsNorm_mul_dipolePairKernel {l s : ℝ} (hl : 0 < l) (hs : 0 < s) (A₁ A₂ z n X : Space d) :
    jetsNorm l s A₁ A₂ * dipolePairKernel d a z n (s / l)
        ((l * jetsNorm l s A₁ A₂)⁻¹ • (A₁ + A₂)) ((s / l) • (l * jetsNorm l s A₁ A₂)⁻¹ • A₂) X =
      dipoleKernel d a z (l⁻¹ • A₁) X + dipoleKernel d a (z + (s / l) • n) (l⁻¹ • A₂) X := by
  rcases eq_or_lt_of_le (jetsNorm_nonneg hl.le hs.le A₁ A₂) with hN | hN
  · obtain ⟨rfl, rfl⟩ := eq_zero_of_jetsNorm_eq_zero hl hs hN.symm
    rw [← hN, zero_mul]
    simp [dipoleKernel]
  · have hσ : s / l ≠ 0 := (div_pos hs hl).ne'
    have e := mul_twoPole_eq a hl hs hN z n X
    simp only [dipoleHessianKernel_zero_right] at e
    rw [← e, dipolePairKernel]
    simp only [hσ, ↓reduceIte]
    ring

/-- `l⁻¹ (p₁ - o) + (s / l) s⁻¹ (p₂ - p₁) = l⁻¹ (p₂ - o)` for `s ≠ 0`. -/
theorem inv_smul_sub_add_smul_smul_sub {l s : ℝ} (hs : s ≠ 0) (o p₁ p₂ : Space d) :
    l⁻¹ • (p₁ - o) + (s / l) • s⁻¹ • (p₂ - p₁) = l⁻¹ • (p₂ - o) := by
  rw [smul_smul, show s / l * s⁻¹ = l⁻¹ by field_simp, ← smul_add, sub_add_sub_cancel']

/-- The unit direction `n = (p₂ - p₁) / |p₂ - p₁|` has norm one when `p₁ ≠ p₂`. -/
theorem norm_inv_dist_smul_sub {p₁ p₂ : Space d} (h : 0 < dist p₂ p₁) :
    ‖(dist p₂ p₁)⁻¹ • (p₂ - p₁)‖ = 1 := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h, ← dist_eq_norm]
  exact inv_mul_cancel₀ h.ne'

/-- **Two dipoles at rescaled sites.** For sites `p_i`, `s = |p₂ - p₁| > 0`, `l > 0`, moments
`A_i`, with `z = (p₁ - o) / l`, `n = (p₂ - p₁) / s`, `σ = s / l`, `N = jetsNorm l s A₁ A₂`,
`B₁ = (A₁ + A₂) / (l N)`, `w = σ A₂ / (l N)`:
`∑_i (A_i / l) · ∇Γ(X - (p_i - o) / l) = N K(X)`. -/
theorem sum_dipoleHessianKernel_eq_jetsNorm_mul_dipolePairKernel {l : ℝ} (hl : 0 < l)
    {o : Space d} (p A : Fin 2 → Space d) (hs : 0 < dist (p 1) (p 0)) (X : Space d) :
    ∑ i, dipoleHessianKernel d a (l⁻¹ • (p i - o)) (l⁻¹ • A i) 0 X =
      jetsNorm l (dist (p 1) (p 0)) (A 0) (A 1) *
        dipolePairKernel d a (l⁻¹ • (p 0 - o)) ((dist (p 1) (p 0))⁻¹ • (p 1 - p 0))
          (dist (p 1) (p 0) / l)
          ((l * jetsNorm l (dist (p 1) (p 0)) (A 0) (A 1))⁻¹ • (A 0 + A 1))
          ((dist (p 1) (p 0) / l) • (l * jetsNorm l (dist (p 1) (p 0)) (A 0) (A 1))⁻¹ • A 1)
          X := by
  rw [jetsNorm_mul_dipolePairKernel hl hs, inv_smul_sub_add_smul_smul_sub hs.ne',
    Fin.sum_univ_two, dipoleHessianKernel_zero_right, dipoleHessianKernel_zero_right]

/-- **The separated regime in pair-kernel form.** There is `C` with the following property, in
the setting of `exists_abs_rpow_mul_dipolePotential_sub_le_rpow`. With `X = (x - o) / l` and the
pair kernel `K` with parameters `z = (x₁ - o) / l`, `n = (x₂ - x₁) / s`, `σ = s / l`,
`B₁ = (a₁ ξ₁ + a₂ ξ₂) / (l N)`, `w = σ a₂ ξ₂ / (l N)`, where `N = jetsNorm l s (a₁ ξ₁) (a₂ ξ₂)`:
`|l^{d-2} G f(x) - N K(X)| ≤ C κ₁^{1 - d - 1/32} K₁ l^{μ + ε' + α/4 - 1/32} N`. -/
theorem exists_abs_rpow_mul_dipolePotential_sub_dipolePairKernel_le {θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (l κ₁ K₁ μ ε' α : ℝ), 0 < l → 0 < κ₁ → T₀ ^ 2 ≤ κ₁ * l →
      T₀ ≤ K₁ * l ^ μ → (∀ i, l ^ (-(α / 4)) ≤ ‖liftDiff Φ (b i)‖) →
      l ^ (1 - ε') ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      ∀ x ∈ infiniteCluster ω, (∀ i, κ₁ * l ≤ 2 * dist (toEuclidean x) (toEuclidean (b i).1)) →
        let s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
        let N := jetsNorm l s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1))
        |l ^ ((d : ℝ) - 2) * dipolePotential g b c x -
            N * dipolePairKernel d a (l⁻¹ • (toEuclidean (b 0).1 - toEuclidean o))
              (s⁻¹ • (toEuclidean (b 1).1 - toEuclidean (b 0).1)) (s / l)
              ((l * N)⁻¹ • (c 0 • liftDiff Φ (b 0) + c 1 • liftDiff Φ (b 1)))
              ((s / l) • (l * N)⁻¹ • (c 1 • liftDiff Φ (b 1)))
              (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
          C * κ₁ ^ (1 - (d : ℝ) - 1 / 32) * K₁ * l ^ (μ + ε' + α / 4 - 1 / 32) * N := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_rpow_mul_dipolePotential_sub_le_rpow hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ ε' α hl hκ₁ hr hTμ hξ hs
    x hxV hrx
  have hs0 : 0 < dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) :=
    (Real.rpow_pos_of_pos hl _).trans_le hs
  have e := sum_dipoleHessianKernel_eq_jetsNorm_mul_dipolePairKernel (a := a) hl
    (o := toEuclidean o) (fun i => toEuclidean (b i).1) (fun i => c i • liftDiff Φ (b i)) hs0
    (l⁻¹ • (toEuclidean x - toEuclidean o))
  have h := hK ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ o l κ₁ K₁ μ ε' α hl hκ₁ hr hTμ
    hξ hs x hxV hrx
  intro s N
  rwa [← e]

end SandpileBall
