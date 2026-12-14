import SandpilePercolationBall.LocalDensity.StationaryThresholdTail

/-!
# Stretched exponential bounds

A function `f` has a *stretched exponential bound* when `f(s) ≤ C exp(-s^c / C)` for all `s ≥ 1`,
for some constants `C, c > 0`. Such bounds are stable under the operations used to assemble the
failure probabilities of the tile tests:

* sums: the exponent becomes the smaller one and the constants add up;
* multiplication by a nonnegative constant;
* multiplication by a power `s^m`: `s^m exp(-s^c / C) ≤ B exp(-s^c / (2C))`, since a stretched
  exponential beats every power;
* substitution `s ↦ s^μ` with `μ > 0`: the exponent becomes `μ c`.

## Main definitions

* `StretchedExpBound f`: `f(s) ≤ C exp(-s^c / C)` for `s ≥ 1`, for some `C, c > 0`.
-/

namespace SandpileBall

/-- A function `f` has a *stretched exponential bound* when there are `C, c > 0` with
`f(s) ≤ C exp(-s^c / C)` for every `s ≥ 1`. -/
def StretchedExpBound (f : ℝ → ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ s : ℝ, 1 ≤ s → f s ≤ C * Real.exp (-(s ^ c) / C)

/-- Enlarging the constant and decreasing the exponent weakens a stretched exponential bound. -/
lemma exp_neg_rpow_div_le {C C' c c' s : ℝ} (hC : 0 < C) (hCC : C ≤ C') (hcc : c' ≤ c)
    (hs : 1 ≤ s) : Real.exp (-(s ^ c) / C) ≤ Real.exp (-(s ^ c') / C') := by
  rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
  have h₁ : s ^ c' ≤ s ^ c := Real.rpow_le_rpow_of_exponent_le hs hcc
  have h₂ : 0 ≤ s ^ c' := Real.rpow_nonneg (by linarith) _
  calc s ^ c' / C' ≤ s ^ c' / C := div_le_div_of_nonneg_left h₂ hC hCC
    _ ≤ s ^ c / C := div_le_div_of_nonneg_right h₁ hC.le

namespace StretchedExpBound

variable {f g : ℝ → ℝ}

/-- The model bound `A exp(-s^c / A)`. -/
theorem exp_neg_rpow {A c : ℝ} (hA : 0 < A) (hc : 0 < c) :
    StretchedExpBound fun s => A * Real.exp (-(s ^ c) / A) :=
  ⟨A, c, hA, hc, fun _ _ => le_rfl⟩

/-- The model bound `A exp(-s / A)`. -/
theorem exp_neg {A : ℝ} (hA : 0 < A) : StretchedExpBound fun s => A * Real.exp (-s / A) :=
  ⟨A, 1, hA, one_pos, fun s _ => by rw [Real.rpow_one]⟩

/-- A function below a function with a stretched exponential bound has one. -/
theorem mono (hf : StretchedExpBound f) (h : ∀ s, 1 ≤ s → g s ≤ f s) : StretchedExpBound g := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  exact ⟨C, c, hC, hc, fun s hs => (h s hs).trans (hf s hs)⟩

/-- Stretched exponential bounds are stable under sums. -/
theorem add (hf : StretchedExpBound f) (hg : StretchedExpBound g) :
    StretchedExpBound fun s => f s + g s := by
  obtain ⟨C₁, c₁, hC₁, hc₁, hf⟩ := hf
  obtain ⟨C₂, c₂, hC₂, hc₂, hg⟩ := hg
  refine ⟨C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, fun s hs => ?_⟩
  have e₁ := exp_neg_rpow_div_le hC₁ (by linarith : C₁ ≤ C₁ + C₂) (min_le_left c₁ c₂) hs
  have e₂ := exp_neg_rpow_div_le hC₂ (by linarith : C₂ ≤ C₁ + C₂) (min_le_right c₁ c₂) hs
  calc f s + g s ≤ C₁ * Real.exp (-(s ^ c₁) / C₁) + C₂ * Real.exp (-(s ^ c₂) / C₂) :=
        add_le_add (hf s hs) (hg s hs)
    _ ≤ C₁ * Real.exp (-(s ^ min c₁ c₂) / (C₁ + C₂)) +
          C₂ * Real.exp (-(s ^ min c₁ c₂) / (C₁ + C₂)) :=
        add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁.le) (mul_le_mul_of_nonneg_left e₂ hC₂.le)
    _ = (C₁ + C₂) * Real.exp (-(s ^ min c₁ c₂) / (C₁ + C₂)) := by ring

/-- Stretched exponential bounds are stable under multiplication by a nonnegative constant. -/
theorem const_mul (hf : StretchedExpBound f) {K : ℝ} (hK : 0 ≤ K) :
    StretchedExpBound fun s => K * f s := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  refine ⟨(K + 1) * C, c, by positivity, hc, fun s hs => ?_⟩
  have hCK : C ≤ (K + 1) * C := le_mul_of_one_le_left hC.le (by linarith)
  have e := exp_neg_rpow_div_le (c := c) hC hCK le_rfl hs
  have hE : 0 < Real.exp (-(s ^ c) / C) := Real.exp_pos _
  calc K * f s ≤ K * (C * Real.exp (-(s ^ c) / C)) := mul_le_mul_of_nonneg_left (hf s hs) hK
    _ ≤ K * (C * Real.exp (-(s ^ c) / C)) + C * Real.exp (-(s ^ c) / C) :=
        le_add_of_nonneg_right (by positivity)
    _ = (K + 1) * C * Real.exp (-(s ^ c) / C) := by ring
    _ ≤ (K + 1) * C * Real.exp (-(s ^ c) / ((K + 1) * C)) :=
        mul_le_mul_of_nonneg_left e (by positivity)

/-- Stretched exponential bounds are stable under multiplication by a power `s^m`. -/
theorem pow_mul (hf : StretchedExpBound f) (m : ℕ) : StretchedExpBound fun s => s ^ m * f s := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  obtain ⟨B, hB, hle⟩ := exists_pow_mul_exp_neg_rpow_le hc (by positivity : 0 < 2 * C) m
  have hC' : 0 < max (C * B) (2 * C) := lt_max_of_lt_right (by positivity)
  refine ⟨max (C * B) (2 * C), c, hC', hc, fun s hs => ?_⟩
  set E := Real.exp (-(s ^ c) / (2 * C)) with hE
  have hEE : Real.exp (-(s ^ c) / C) = E * E := by
    rw [hE, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hsm : 0 ≤ s ^ m := pow_nonneg (by linarith) m
  have e := exp_neg_rpow_div_le (c := c) (by positivity : 0 < 2 * C)
    (le_max_right (C * B) (2 * C)) le_rfl hs
  calc s ^ m * f s ≤ s ^ m * (C * (E * E)) := by
        rw [← hEE]
        exact mul_le_mul_of_nonneg_left (hf s hs) hsm
    _ = C * (s ^ m * E) * E := by ring
    _ ≤ C * B * E := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle s hs) hC.le) hE₀
    _ ≤ max (C * B) (2 * C) * Real.exp (-(s ^ c) / max (C * B) (2 * C)) :=
        mul_le_mul (le_max_left _ _) e hE₀ hC'.le

/-- Stretched exponential bounds are stable under the substitution `s ↦ s^μ`, `μ > 0`. -/
theorem comp_rpow (hf : StretchedExpBound f) {μ : ℝ} (hμ : 0 < μ) :
    StretchedExpBound fun s => f (s ^ μ) := by
  obtain ⟨C, c, hC, hc, hf⟩ := hf
  refine ⟨C, μ * c, hC, mul_pos hμ hc, fun s hs => ?_⟩
  rw [Real.rpow_mul (by linarith)]
  exact hf _ (Real.one_le_rpow hs hμ.le)

end StretchedExpBound

end SandpileBall
