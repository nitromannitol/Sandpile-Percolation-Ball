import SandpilePercolationBall.LocalDensity.ListCatchDefs

/-!
# Counting the admissible list labels

The admissible labels at scale `n` have at most `N` centres, and, for all large `n`, there are at
most `(2 (|X₀| + ρ + 1) + 3)^d (2 C / ζ + 1)^d R^{2d} e^{C₃ N} D^{0.02}` of them, where
`R = n^{1/d}` and `C₃ = entropyConst d ((C / ζ) K)`: this is the entropy bound for the labelled
lists, times the number `⌊D^{0.02}⌋` of annulus indices.
-/

open Filter Finset

namespace SandpileBall

variable {d : ℕ}

/-- An admissible label is admissible. -/
theorem isAdmissibleLabel_of_mem_listLabels {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ}
    {n : ℕ} {ℓ : ListLabel d} (hℓ : ℓ ∈ listLabels Γ Θ cstar c₁ n) :
    IsAdmissibleLabel Γ Θ cstar c₁ n ℓ := by
  classical
  exact (Finset.mem_filter.1 hℓ).2

/-- An admissible label has at most `N` centres. -/
theorem card_Z_le_of_mem_listLabels {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ} {n : ℕ}
    {ℓ : ListLabel d} (hℓ : ℓ ∈ listLabels Γ Θ cstar c₁ n) : ℓ.Z.card ≤ listN Θ n := by
  have h := (isAdmissibleLabel_of_mem_listLabels hℓ).subset_centres
  refine (Finset.card_le_card h).trans ?_
  refine Finset.card_image_le.trans ?_
  simp

/-- The number of admissible labels is at most the number of labelled lists times the number of
annulus indices. -/
theorem card_listLabels_le_mul (Γ : ListEnv d) (Θ : ListData d) (cstar c₁ : ℝ) (n : ℕ) :
    (listLabels Γ Θ cstar c₁ n).card ≤
      (labelledLists d (listTranslations Θ n) (listN Θ n) (listLabelBound Θ n) (listPosAt Γ Θ n)
        (Θ.C / Θ.ζ) Θ.m).card * annulusCount (listD Θ n) := by
  classical
  unfold listLabels
  refine (Finset.card_filter_le _ _).trans ?_
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range]

/-- The number of annulus indices is at most `D^{0.02}`. -/
theorem annulusCount_le_rpow (D : ℕ) : (annulusCount D : ℝ) ≤ (D : ℝ) ^ (0.02 : ℝ) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg D) _)

/-- For `n ≥ 1` and `d ≥ 1` the scale `n^{1/d}` is at least `1`. -/
theorem one_le_scale (hd : 1 ≤ d) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ scale d n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by positivity)

/-- The number of translations of the lists is at most `((2 (|X₀| + ρ + 1) + 3) R)^d`. -/
theorem card_listTranslations_le {Θ : ListData d} {n : ℕ} (hρ : 0 < Θ.ρ) {R : ℝ}
    (hR : scale d n = R) (h1 : 1 ≤ R) :
    ((listTranslations Θ n).card : ℝ) ≤ (2 * (‖Θ.X₀‖ + Θ.ρ + 1) + 3) ^ d * R ^ d := by
  rw [← mul_pow]
  unfold listTranslations
  rw [card_siteCubeAt, Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have hx : 0 ≤ ‖Θ.X₀‖ + Θ.ρ + 1 := by have := norm_nonneg Θ.X₀; linarith
  have hc : (⌈(‖Θ.X₀‖ + Θ.ρ + 1) * scale d n⌉₊ : ℝ) <
      (‖Θ.X₀‖ + Θ.ρ + 1) * scale d n + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hx (scale_nonneg d n))
  rw [hR] at hc ⊢
  push_cast
  nlinarith

/-- **Entropy of the labels** (S2(d)): for all large `n`, with `R = n^{1/d}`, there are at most
`(2 (|X₀| + ρ + 1) + 3)^d (2 C / ζ + 1)^d R^{2d} e^{C₃ N} D^{0.02}` admissible labels, where
`C₃ = entropyConst d ((C / ζ) K)`. -/
theorem eventually_card_listLabels_le {Γ : ListEnv d} {Θ : ListData d} (hd : 1 ≤ d)
    (hΘ : Θ.IsValid Γ) (hK : 1 ≤ Γ.K) (cstar c₁ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((listLabels Γ Θ cstar c₁ n).card : ℝ) ≤
      (2 * (‖Θ.X₀‖ + Θ.ρ + 1) + 3) ^ d * (2 * (Θ.C / Θ.ζ) + 1) ^ d * scale d n ^ (2 * d) *
        Real.exp (entropyConst d (Θ.C / Θ.ζ * Γ.K) * listN Θ n) *
          (listD Θ n : ℝ) ^ (0.02 : ℝ) := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hR : 1 ≤ scale d n := one_le_scale hd hn
  have hΛ : 0 ≤ Θ.C / Θ.ζ := (div_pos hΘ.C_pos hΘ.ζ_pos).le
  have hT := card_listTranslations_le (n := n) hΘ.ρ_pos rfl hR
  have hM : (listLabelBound Θ n : ℝ) ≤ Θ.C / Θ.ζ * scale d n := by
    have h0 : 0 ≤ Θ.C * scale d n / Θ.ζ :=
      div_nonneg (mul_nonneg hΘ.C_pos.le (scale_nonneg d n)) hΘ.ζ_pos.le
    exact (Nat.floor_le h0).trans (le_of_eq (by ring))
  have hL := card_labelledLists_le_rpow (K := Γ.K) (m := Θ.m) hK hΘ.one_le_m hΘ.largeBase hR hΛ
    (listTranslations Θ n) (listLabelBound Θ n) hT hM
  have h1 : ((listLabels Γ Θ cstar c₁ n).card : ℝ) ≤
      ((labelledLists d (listTranslations Θ n) (listN Θ n) (listLabelBound Θ n) (listPosAt Γ Θ n)
        (Θ.C / Θ.ζ) Θ.m).card : ℝ) * (annulusCount (listD Θ n) : ℝ) := by
    exact_mod_cast card_listLabels_le_mul Γ Θ cstar c₁ n
  exact h1.trans (mul_le_mul hL (annulusCount_le_rpow _) (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hL))

end SandpileBall
