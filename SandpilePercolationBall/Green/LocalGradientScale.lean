import SandpilePercolationBall.Green.LocalGradient

/-!
# The estimate `(localgrad)` at the scales `r = D^{0.82}`, `s = D^{0.74}`

Section 5 of the proof, paragraph "Choice of positions and conditioning", estimate `(localgrad)`.
Near a signal witness at `x₀`, with `r = D^{41/50}` and `s = D^{37/50}`: if the open bonds of
`B_r(x₀)` carry drops at most `P W`, the connectivity thresholds there are at most `P`, the scales
`τ ≥ T₀` are good on `V ∩ B_s(x₀)` with `T₀ ≤ P`, and `C P^{d+2} ≤ D^{3/40}`, then
* `osc u ≤ C P^d D^{41/50} W` on `V ∩ B_{r/2}(x₀)`;
* there is `g₁` with `|g₁| ≤ C P^d W` and, for every bond `i` with initial site in
  `V ∩ B_{s/2}(x₀)` and both endpoints in `V`, `|D_i u - ⟪g₁, ξ_i⟫| ≤ C P^{d+1} D^{-3/40} W`,
  where `D^{-3/40} = (s / r)^{1 - ν}` with the exponent `ν = 1/16` of `(ad)`;
* if moreover such a bond has `|D_i u| ≥ W / P` (the witness), then `|g₁| ≥ W / (C P²)`.

The lower bound uses `|ξ_i| ≤ C T₀ ≤ C P` and the smallness of the error against `W / (2P)`,
which is where `C P^{d+2} ≤ D^{3/40}` enters; without it the lower bound fails (for `s` comparable
to `r` the error term is not small).

## Main results

* `exists_abs_bondDiff_sub_inner_le_rpow`: the estimate `(localgrad)` with the bounds on `g₁`.
-/

open Filter InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The exponents of `r = D^{41/50}`, `s = D^{37/50}` and `(s / r)^{1 - 1/16} = D^{-3/40}`. -/
private theorem rpow_scales {D : ℝ} (hD : 1 ≤ D) :
    D ^ (3 / 40 : ℝ) ≤ D ^ (37 / 50 : ℝ) ∧ D ^ (3 / 40 : ℝ) ≤ D ^ (41 / 50 : ℝ) ∧
      D ^ (3 / 40 : ℝ) ≤ D ^ (2 / 25 : ℝ) ∧
      D ^ (41 / 50 : ℝ) = D ^ (37 / 50 : ℝ) * D ^ (2 / 25 : ℝ) ∧
      (D ^ (37 / 50 : ℝ) / D ^ (41 / 50 : ℝ)) ^ ((1 : ℝ) - 1 / 16) = D ^ (-(3 / 40 : ℝ)) := by
  have hD0 : 0 < D := by linarith
  refine ⟨Real.rpow_le_rpow_of_exponent_le hD (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hD (by norm_num), ?_, ?_⟩
  · rw [← Real.rpow_add hD0]
    norm_num
  · rw [← Real.rpow_sub hD0, ← Real.rpow_mul hD0.le]
    norm_num

/-- The witness bound: if `W / P ≤ C₂ T₀ G + C₂ T₀ m q⁻¹ W` with `T₀ ≤ P`, `2 C₂ ≤ C` and
`C m P² ≤ q`, then `W / (C P²) ≤ G`. -/
private theorem div_le_of_le_add_mul_inv {W P T₀ C₂ C G m q : ℝ} (hW : 0 ≤ W) (hP : 0 < P)
    (hT₀ : T₀ ≤ P) (hC₂ : 0 ≤ C₂) (hC : 2 * C₂ ≤ C) (hC0 : 0 < C) (hG : 0 ≤ G)
    (hm : 0 ≤ m) (hq : C * (m * P ^ 2) ≤ q) (hq0 : 0 < q)
    (h : W / P ≤ C₂ * T₀ * G + C₂ * T₀ * m * q⁻¹ * W) : W / (C * P ^ 2) ≤ G := by
  have h₁ : C₂ * T₀ ≤ C₂ * P := mul_le_mul_of_nonneg_left hT₀ hC₂
  have h₂ : 2 * P * (C₂ * T₀) * m ≤ q := by
    calc 2 * P * (C₂ * T₀) * m ≤ 2 * P * (C₂ * P) * m := by gcongr
      _ = (2 * C₂) * (m * P ^ 2) := by ring
      _ ≤ C * (m * P ^ 2) := by gcongr
      _ ≤ q := hq
  have hE : C₂ * T₀ * m * q⁻¹ * W ≤ W / (2 * P) := by
    rw [show C₂ * T₀ * m * q⁻¹ * W = C₂ * T₀ * m * W / q by rw [div_eq_mul_inv]; ring,
      div_le_div_iff₀ hq0 (by positivity)]
    calc C₂ * T₀ * m * W * (2 * P) = (2 * P * (C₂ * T₀) * m) * W := by ring
      _ ≤ q * W := mul_le_mul_of_nonneg_right h₂ hW
      _ = W * q := by ring
  have hhalf : W / P = W / (2 * P) + W / (2 * P) := by
    field_simp
    ring
  have h₃ : W / (2 * P) ≤ C₂ * T₀ * G := by linarith
  have h₄ : W ≤ C₂ * T₀ * G * (2 * P) := (div_le_iff₀ (by positivity)).1 h₃
  rw [div_le_iff₀ (by positivity)]
  calc W ≤ C₂ * T₀ * G * (2 * P) := h₄
    _ ≤ C₂ * P * G * (2 * P) := by gcongr
    _ = (2 * C₂) * (G * P ^ 2) := by ring
    _ ≤ C * (G * P ^ 2) := by gcongr
    _ = G * (C * P ^ 2) := by ring

/-- **`(localgrad)`.** There are `C > 0` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`, `C₀` and
`Cg`, with the following property. Let `g` be the normalized Green function with `(dg)` beyond
the thresholds `T`, let `x₀` be a site of the infinite cluster `V`, let `T₁ ≤ T₀ ≤ P`, `W ≥ 0`,
`D ≥ 1` with `C P^{d+2} ≤ D^{3/40}`, and put `r = D^{41/50}`, `s = D^{37/50}`. Suppose that
* all scales `τ ≥ T₀` are good at every site of `V ∩ B_s(x₀)`;
* `u` is harmonic on `V ∩ B_r(x₀)`, and `|D_i u| ≤ P W` for every open bond `i` with both
  endpoints in `B_r(x₀)`;
* on `B_r(x₀)`, only finitely many cubes of each center fail to be pre-good, and the connectivity
  thresholds are at most `P`.
Then `|u x - u y| ≤ C P^d r W` for `x, y ∈ V ∩ B_{r/2}(x₀)`, and there is `g₁` with
`|g₁| ≤ C P^d W` such that for every bond `i = (x_i, k)` with `x_i ∈ V ∩ B_{s/2}(x₀)` and
`x_i + e_k ∈ V`:
* if `|D_i u| ≥ W / P`, then `|g₁| ≥ W / (C P²)`;
* for every coordinate lift `Φ`, with `ξ_i = Φ x_i - Φ (x_i + e_k)`, `|ξ_i| ≤ C P` and
  `|D_i u - ⟪g₁, ξ_i⟫| ≤ C P^{d+1} D^{-3/40} W`; here `D^{-3/40} = (s / r)^{1 - ν}` with
  `ν = 1/16`. -/
theorem exists_abs_bondDiff_sub_inner_le_rpow {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 < C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x₀ : Site d) (T₀ P W D : ℝ) (u : Site d → ℝ), T₁ ≤ T₀ → T₀ ≤ P → 0 ≤ W → 1 ≤ D →
      C * P ^ (d + 2) ≤ D ^ (3 / 40 : ℝ) → x₀ ∈ infiniteCluster ω →
      (∀ z ∈ clusterBall ω x₀ (D ^ (37 / 50 : ℝ)), ∀ τ ≥ T₀, IsGoodScale ω θ C₀ T z τ) →
      (∀ z ∈ clusterBall ω x₀ (D ^ (41 / 50 : ℝ)), laplacian ω u z = 0) →
      (∀ i : Bond d, ω i = true → dist (toEuclidean i.1) (toEuclidean x₀) < D ^ (41 / 50 : ℝ) →
        dist (toEuclidean (i.1 + unitVec i.2)) (toEuclidean x₀) < D ^ (41 / 50 : ℝ) →
          |bondDiff u i| ≤ P * W) →
      (∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < D ^ (41 / 50 : ℝ) →
        ∀ᶠ N in atTop, IsPreGoodCube ω z N) →
      (∀ z : Site d, dist (toEuclidean z) (toEuclidean x₀) < D ^ (41 / 50 : ℝ) →
        (connThreshold ω z : ℝ) ≤ P) →
      (∀ x ∈ clusterBall ω x₀ (D ^ (41 / 50 : ℝ) / 2),
        ∀ y ∈ clusterBall ω x₀ (D ^ (41 / 50 : ℝ) / 2),
          |u x - u y| ≤ C * P ^ d * D ^ (41 / 50 : ℝ) * W) ∧
      ∃ g₁ : Space d, ‖g₁‖ ≤ C * P ^ d * W ∧
        (∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (D ^ (37 / 50 : ℝ) / 2) →
          i.1 + unitVec i.2 ∈ infiniteCluster ω → W / P ≤ |bondDiff u i| →
            W / (C * P ^ 2) ≤ ‖g₁‖) ∧
        ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
          ∀ i : Bond d, i.1 ∈ clusterBall ω x₀ (D ^ (37 / 50 : ℝ) / 2) →
            i.1 + unitVec i.2 ∈ infiniteCluster ω →
            ‖Φ i.1 - Φ (i.1 + unitVec i.2)‖ ≤ C * P ∧
            |bondDiff u i - ⟪g₁, Φ i.1 - Φ (i.1 + unitVec i.2)⟫_ℝ| ≤
              C * P ^ (d + 1) * D ^ (-(3 / 40 : ℝ)) * W := by
  obtain ⟨C₂, T₁, hC₂, hT₁, hdrops⟩ := exists_abs_bondDiff_sub_inner_le_of_drops hd ha hθ C₀ Cg
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨2 * C₂ + 64 * d + 4, T₁, by positivity, hT₁, ?_⟩
  set C := 2 * C₂ + 64 * d + 4 with hCdef
  intro ω g T hg hG x₀ T₀ P W D u hT₀ hT₀P hW hD hCP hx₀ hgood hu hdrop hfin hconn
  obtain ⟨hqs, hqr, hq2, hrs, hsr⟩ := rpow_scales hD
  have hD0 : 0 < D := by linarith
  set r := D ^ (41 / 50 : ℝ)
  set s := D ^ (37 / 50 : ℝ)
  set q := D ^ (3 / 40 : ℝ)
  have hP2 : 2 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hT₀0 : 0 ≤ T₀ := by linarith
  have hPpow : P ≤ P ^ (d + 2) := le_self_pow₀ (by linarith) (by omega)
  have hC0 : 0 < C := by positivity
  have hCPq : C * P ≤ q := (mul_le_mul_of_nonneg_left hPpow hC0.le).trans hCP
  have hs0 : 0 ≤ s := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hq0 : 0 < q := by positivity
  have h4P : 4 * P ≤ C * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  have h64 : 64 * d * P ≤ C * P := mul_le_mul_of_nonneg_right (by linarith) hP0.le
  -- the scales
  have h₁ : 2 * T₀ ≤ s := by linarith
  have h₂ : 2 * s ≤ r := by
    have h₅ : 2 ≤ D ^ (2 / 25 : ℝ) := by linarith
    rw [hrs]
    calc 2 * s = s * 2 := by ring
      _ ≤ s * D ^ (2 / 25 : ℝ) := mul_le_mul_of_nonneg_left h₅ hs0
  have h₃ : 64 * d * P ≤ r := by linarith
  obtain ⟨hosc, g₁, hg₁, hlow, hgrad⟩ :=
    hdrops ω g T hg hG x₀ T₀ P W r s u hT₀ hT₀P hW h₁ h₂ h₃ hx₀ hgood hu hdrop hfin hconn
  rw [hsr] at hlow hgrad
  have hC₂C : C₂ ≤ C := by linarith
  have hqinv : D ^ (-(3 / 40 : ℝ)) = q⁻¹ := Real.rpow_neg hD0.le _
  refine ⟨fun x hx y hy => (hosc x hx y hy).trans (by gcongr), g₁, hg₁.trans (by gcongr),
    fun i hi hi' hWi => ?_, fun z Φ hΦ i hi hi' => ?_⟩
  · rw [hqinv] at hlow
    refine div_le_of_le_add_mul_inv hW hP0 hT₀P hC₂ (by linarith) hC0 (norm_nonneg g₁)
      (m := P ^ d) (by positivity) ?_ hq0 (hWi.trans (hlow i hi hi'))
    rw [← pow_add]
    exact hCP
  · obtain ⟨hξ, hDi⟩ := hgrad z Φ hΦ i hi hi'
    refine ⟨hξ.trans (by gcongr), hDi.trans ?_⟩
    calc C₂ * T₀ * P ^ d * D ^ (-(3 / 40 : ℝ)) * W ≤ C * P * P ^ d * D ^ (-(3 / 40 : ℝ)) * W := by
          gcongr
      _ = C * P ^ (d + 1) * D ^ (-(3 / 40 : ℝ)) * W := by ring

end SandpileBall
