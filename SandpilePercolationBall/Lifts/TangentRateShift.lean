import SandpilePercolationBall.Lifts.TangentRateProfile
import SandpilePercolationBall.Continuum.SecondOrderQuadratic

/-!
# Moving the scale of the tangent profile

For a harmonic quadratic `P(X) = c + ℓ(X) + b(X, X) / 2` and the profile
`P_t(X) = P(X) + k (ρ² - |X - X₀|²)` with `k = t / (2 d κ)`, the rescaled profile is exactly
quadratic in the scale:
`r² P_t(w / r) = α r² + β(w) r + γ(w)`,
with `α = c + k (ρ² - |X₀|²)`, `β(w) = ℓ(w) + 2 k ⟨w, X₀⟩` and `γ(w) = b(w, w) / 2 - k |w|²`.
Hence changing the scale from `R` to `R + h` changes `R² P_t(w / R)` by
`α h (2 R + h) + h β(w)`, which is bounded by a constant times `R` on `|w| ≤ A R`, `R ≥ 1`.

## Main results

* `exists_abs_sq_mul_tangentProfile_shift_le`: the bound
  `|(R + h)² P_t(w / (R + h)) - R² P_t(w / R)| ≤ C R`.
-/

namespace SandpileBall

variable {d : ℕ}

private theorem sq_mul_tangentProfile_quadratic {P : Space d → ℝ} {c : ℝ} {ℓ : Space d →L[ℝ] ℝ}
    {b : Space d →L[ℝ] Space d →L[ℝ] ℝ} (hQ : ∀ X, P X = c + ℓ X + b X X / 2)
    (κ t ρ : ℝ) (X₀ w : Space d) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * tangentProfile d κ t ρ X₀ P (r⁻¹ • w) =
      (c + t / (2 * d * κ) * (ρ ^ 2 - ‖X₀‖ ^ 2)) * r ^ 2 +
        (ℓ w + 2 * (t / (2 * d * κ)) * inner ℝ w X₀) * r +
          (b w w / 2 - t / (2 * d * κ) * ‖w‖ ^ 2) := by
  rw [sq_mul_tangentProfile_inv_smul hr, hQ, mul_div_right_comm, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp
  ring

/-- **Moving the scale of the profile.** Let `P` be a harmonic quadratic and `h ≥ 0`. There is
`C ≥ 0` such that for `R ≥ 1` and `|w| ≤ A R`,
`|(R + h)² P_t(w / (R + h)) - R² P_t(w / R)| ≤ C R`, where `P_t = tangentProfile d κ t ρ X₀ P`. -/
theorem exists_abs_sq_mul_tangentProfile_shift_le {P : Space d → ℝ}
    (hP : IsHarmonicQuadratic P) (κ t ρ : ℝ) (X₀ : Space d) {h : ℝ} (hh : 0 ≤ h) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ w : Space d, ‖w‖ ≤ A * R →
      |(R + h) ^ 2 * tangentProfile d κ t ρ X₀ P ((R + h)⁻¹ • w) -
          R ^ 2 * tangentProfile d κ t ρ X₀ P (R⁻¹ • w)| ≤ C * R := by
  obtain ⟨-, c, ℓ, b, -, hQ⟩ := hP
  set k : ℝ := t / (2 * d * κ) with hk
  set α : ℝ := c + k * (ρ ^ 2 - ‖X₀‖ ^ 2) with hα
  set B : ℝ := ‖ℓ‖ + 2 * |k| * ‖X₀‖ with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨|α| * h * (2 + h) + h * B * |A|, by positivity, fun R hR w hw => ?_⟩
  have hR0 : 0 < R := by linarith
  have hRh : 0 < R + h := by linarith
  rw [sq_mul_tangentProfile_quadratic hQ κ t ρ X₀ w hRh,
    sq_mul_tangentProfile_quadratic hQ κ t ρ X₀ w hR0]
  have hβ : |ℓ w + 2 * k * inner ℝ w X₀| ≤ B * (|A| * R) := by
    have h1 : |ℓ w| ≤ ‖ℓ‖ * ‖w‖ := by
      simpa [Real.norm_eq_abs] using ℓ.le_opNorm w
    have h2 : |inner ℝ w X₀| ≤ ‖w‖ * ‖X₀‖ := abs_real_inner_le_norm w X₀
    have h3 : |ℓ w + 2 * k * inner ℝ w X₀| ≤ |ℓ w| + 2 * |k| * |inner ℝ w X₀| := by
      calc |ℓ w + 2 * k * inner ℝ w X₀| ≤ |ℓ w| + |2 * k * inner ℝ w X₀| := abs_add_le _ _
        _ = |ℓ w| + 2 * |k| * |inner ℝ w X₀| := by
          rw [abs_mul, abs_mul, abs_two]
    have h4 : 2 * |k| * |inner ℝ w X₀| ≤ 2 * |k| * (‖w‖ * ‖X₀‖) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : ‖w‖ ≤ |A| * R := hw.trans (mul_le_mul_of_nonneg_right (le_abs_self A) hR0.le)
    have h6 : (‖ℓ‖ + 2 * |k| * ‖X₀‖) * ‖w‖ ≤ B * (|A| * R) := by
      rw [← hB]; exact mul_le_mul_of_nonneg_left h5 hB0
    calc |ℓ w + 2 * k * inner ℝ w X₀| ≤ ‖ℓ‖ * ‖w‖ + 2 * |k| * (‖w‖ * ‖X₀‖) := by linarith
      _ = (‖ℓ‖ + 2 * |k| * ‖X₀‖) * ‖w‖ := by ring
      _ ≤ B * (|A| * R) := h6
  have hid : α * (R + h) ^ 2 + (ℓ w + 2 * k * inner ℝ w X₀) * (R + h) +
        (b w w / 2 - k * ‖w‖ ^ 2) -
      (α * R ^ 2 + (ℓ w + 2 * k * inner ℝ w X₀) * R + (b w w / 2 - k * ‖w‖ ^ 2)) =
      α * h * (2 * R + h) + h * (ℓ w + 2 * k * inner ℝ w X₀) := by ring
  rw [hid]
  have hRR : 2 * R + h ≤ (2 + h) * R := by
    have := mul_le_mul_of_nonneg_left hR hh
    linarith
  have hA : |α * h * (2 * R + h)| ≤ |α| * h * (2 + h) * R := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg (by linarith : 0 ≤ 2 * R + h)]
    calc |α| * h * (2 * R + h) ≤ |α| * h * ((2 + h) * R) :=
          mul_le_mul_of_nonneg_left hRR (by positivity)
      _ = |α| * h * (2 + h) * R := by ring
  have hBb : |h * (ℓ w + 2 * k * inner ℝ w X₀)| ≤ h * B * |A| * R := by
    rw [abs_mul, abs_of_nonneg hh]
    calc h * |ℓ w + 2 * k * inner ℝ w X₀| ≤ h * (B * (|A| * R)) :=
          mul_le_mul_of_nonneg_left hβ hh
      _ = h * B * |A| * R := by ring
  calc _ ≤ |α * h * (2 * R + h)| + |h * (ℓ w + 2 * k * inner ℝ w X₀)| := abs_add_le _ _
    _ ≤ |α| * h * (2 + h) * R + h * B * |A| * R := add_le_add hA hBb
    _ = (|α| * h * (2 + h) + h * B * |A|) * R := by ring

end SandpileBall
