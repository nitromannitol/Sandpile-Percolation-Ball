import SandpilePercolationBall.LocalDensity.TaylorPointQuadratic
import SandpilePercolationBall.LocalDensity.TaylorPointForcing
import SandpilePercolationBall.Continuum.CriticalSet

/-!
# The Taylor point: a strict interior gap with rational data

Let `d ≥ 2`, `κ > 0`, let `O ⊆ ℝ^d` be open, and let `W` be `C¹` on `O` with `-κ ΔW = g` weakly on
`O`, where `g` is measurable and bounded on `O` and the critical set `{X ∈ O : ∇W(X) = 0}` is
null. Fix `lam`.

**Theorem** (`exists_gap_point`). If `g ≠ lam` on a subset of `O` of positive measure, there are
rational data `D : GapData d` — a sign `ε ∈ {1, -1}`, `β > 0`, a centre `X₀ ∈ ℚ^d`, a radius
`ρ > 0`, a harmonic quadratic `P` with rational coefficients and `c_* > 0` — such that
`B̄_ρ(X₀) ⊆ O`, `|∇W| ≥ 2 c_*` on `B̄_ρ(X₀)`, and, with `t = lam + ε β` and
`P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`,
```
  ε (W(Y) - P_t(Y)) + β ρ² / (8 d κ) ≤ ε (W(X₀) - P_t(X₀))   for all |Y - X₀| = ρ.
```
The data range over the countable type `GapData d`, so that almost sure statements about them
can be made simultaneously for all data.

**Corollary** (`exists_gap_point_of_not_isWeakPoissonSolution`). Under the hypotheses of the local
density theorem (with the Green function and density inputs), if `W` does not solve
`-κ ΔW = lam` weakly on `O`, then such data exist, for the density `g` of
`exists_forcing_density`: indeed `g = lam` almost everywhere on `O` would make `W` a weak
solution (`IsWeakLaplacianEqOn.isWeakPoissonSolution_of_ae_eq`).

## Proof

Almost every point of `O` is a Lebesgue point of `g` (`ae_tendsto_average_abs_sub_ball`) and,
the critical set being null, has `∇W ≠ 0`. Hence some such point `X̂ ∈ O` has `g(X̂) ≠ lam`. Let
`ε` be the sign of `g(X̂) - lam`, `β` rational with `0 < 2β < |g(X̂) - lam|`, and `c_*` rational
with `0 < 4 c_* < |∇W(X̂)|`; by continuity of `∇W`, `|∇W| > 2 c_*` on a ball `B_{r₀}(X̂)`.

The second-order expansion at Lebesgue points (`exists_harmonic_quadratic_approx`) gives, for
some `r < r₀`, a harmonic quadratic `Q` with `|W - Q + g(X̂) |X - X̂|² / (2dκ)| ≤ δ r²` on
`B_r(X̂)`, `δ = β / (64 d κ)`. Choose a rational radius `ρ ∈ (r/2, 3r/4)`, a rational centre
`X₀` with `η = |X₀ - X̂|` small, and a rational harmonic quadratic `P` uniformly close to `Q` on
`B_r(X̂)` (`IsHarmonicQuadratic.exists_ratQuadratic_abs_sub_le`). For `|Y - X₀| = ρ`, writing
`|Y - X̂|² = ρ² + 2⟨Y - X₀, X₀ - X̂⟩ + η²`, the difference `ε (W - P_t)(X₀) - ε (W - P_t)(Y)` is
`ε (g(X̂) - t) ρ² / (2dκ) ≥ β ρ² / (2dκ)` up to the expansion error, the approximation error of `P`
and a term `O(|g(X̂)| ρ η)`, each at most `β ρ² / (8dκ)` (`gap_arith`).
-/

open MeasureTheory Set Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- Rational data of a gap point: a sign `ε`, a rational `β`, the rational coordinates of a centre,
a rational radius, a harmonic quadratic with rational coefficients and a rational gradient
bound `c_*`. -/
structure GapData (d : ℕ) where
  /-- The sign `ε ∈ {1, -1}`. -/
  ε : ℤ
  /-- The gap parameter `β > 0`. -/
  β : ℚ
  /-- The rational coordinates of the centre `X₀`. -/
  center : Fin d → ℚ
  /-- The radius `ρ`. -/
  radius : ℚ
  /-- The harmonic quadratic `P`. -/
  poly : RatQuadratic d
  /-- The lower bound `c_*` for the gradient. -/
  cstar : ℚ

instance : Countable (GapData d) := by
  refine Function.Injective.countable
    (f := fun D : GapData d => (D.ε, D.β, D.center, D.radius, D.poly, D.cstar)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

namespace GapData

variable (D : GapData d)

/-- The centre `X₀ ∈ ℚ^d ⊆ ℝ^d`. -/
noncomputable def X₀ : Space d := ratPoint D.center

/-- The radius `ρ`. -/
noncomputable def ρ : ℝ := D.radius

/-- The slope `t = lam + ε β` of the paraboloid. -/
noncomputable def t (lam : ℝ) : ℝ := lam + D.ε * D.β

/-- The comparison function `P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`. -/
noncomputable def Pt (lam κ : ℝ) (X : Space d) : ℝ :=
  D.poly.toFun X + D.t lam * (D.ρ ^ 2 - ‖X - D.X₀‖ ^ 2) / (2 * d * κ)

end GapData

/-- The arithmetic of the gap. With `A = 2 d κ`, errors `a₁, a₂` (expansion) and `b₁, b₂`
(approximation) at most `β r² / (32 A)`, a cross term `|I| ≤ ρ η` with `η (|g₀| + 1) ≤ β r / 16`,
`r < 2ρ` and `2β < ε (g₀ - lam)`, the gap `β ρ² / (4A)` survives. -/
private lemma gap_arith {ε g₀ lam β A ρ r η I a₁ a₂ b₁ b₂ : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hA : 0 < A) (hβ : 0 < β) (hρ : 0 < ρ) (hr0 : 0 < r)
    (hr : r < 2 * ρ) (hgap : 2 * β < ε * (g₀ - lam))
    (ha₁ : |a₁| ≤ β * r ^ 2 / A / 32) (ha₂ : |a₂| ≤ β * r ^ 2 / A / 32)
    (hb₁ : |b₁| ≤ β * r ^ 2 / A / 32) (hb₂ : |b₂| ≤ β * r ^ 2 / A / 32)
    (hI : |I| ≤ ρ * η) (hη0 : 0 ≤ η) (hη : η * (|g₀| + 1) ≤ β * r / 16) :
    ε * (a₁ + b₁ - g₀ * (ρ ^ 2 + 2 * I + η ^ 2) / A) + β * ρ ^ 2 / A / 4 ≤
      ε * (a₂ + b₂ - g₀ * η ^ 2 / A - (lam + ε * β) * ρ ^ 2 / A) := by
  have hgη : |g₀| * η ≤ β * r / 16 := by nlinarith [abs_nonneg g₀]
  have hgI : |g₀ * I| ≤ β * ρ ^ 2 / 8 := by
    rw [abs_mul]
    calc |g₀| * |I| ≤ |g₀| * (ρ * η) := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
      _ = ρ * (|g₀| * η) := by ring
      _ ≤ ρ * (β * r / 16) := mul_le_mul_of_nonneg_left hgη hρ.le
      _ ≤ β * ρ ^ 2 / 8 := by nlinarith [mul_pos (mul_pos hβ hρ) (sub_pos.2 hr)]
  have hr2 : β * r ^ 2 / 8 ≤ β * ρ ^ 2 / 2 := by
    nlinarith [mul_pos hβ (mul_pos (sub_pos.2 hr) (by linarith : 0 < 2 * ρ + r))]
  have e₂ : β * r ^ 2 / 8 / A = 4 * (β * r ^ 2 / A / 32) := by ring
  rw [abs_le] at ha₁ ha₂ hb₁ hb₂ hgI
  rcases hε with rfl | rfl
  · have hX : β * r ^ 2 / 8 ≤ (g₀ - lam - β) * ρ ^ 2 + 2 * (g₀ * I) - β * ρ ^ 2 / 4 := by
      have : β * ρ ^ 2 ≤ (g₀ - lam - β) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
      linarith
    have hXA := div_le_div_of_nonneg_right hX hA.le
    have e : (1 : ℝ) * (a₂ + b₂ - g₀ * η ^ 2 / A - (lam + 1 * β) * ρ ^ 2 / A) -
        ((1 : ℝ) * (a₁ + b₁ - g₀ * (ρ ^ 2 + 2 * I + η ^ 2) / A) + β * ρ ^ 2 / A / 4) =
        (a₂ - a₁) + (b₂ - b₁) +
          ((g₀ - lam - β) * ρ ^ 2 + 2 * (g₀ * I) - β * ρ ^ 2 / 4) / A := by
      field_simp
      ring
    linarith
  · have hX : β * r ^ 2 / 8 ≤ (lam - β - g₀) * ρ ^ 2 - 2 * (g₀ * I) - β * ρ ^ 2 / 4 := by
      have : β * ρ ^ 2 ≤ (lam - β - g₀) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ρ)
      linarith
    have hXA := div_le_div_of_nonneg_right hX hA.le
    have e : (-1 : ℝ) * (a₂ + b₂ - g₀ * η ^ 2 / A - (lam + -1 * β) * ρ ^ 2 / A) -
        ((-1 : ℝ) * (a₁ + b₁ - g₀ * (ρ ^ 2 + 2 * I + η ^ 2) / A) + β * ρ ^ 2 / A / 4) =
        (a₁ - a₂) + (b₁ - b₂) +
          ((lam - β - g₀) * ρ ^ 2 - 2 * (g₀ * I) - β * ρ ^ 2 / 4) / A := by
      field_simp
      ring
    linarith

/-- **The Taylor point.** Let `d ≥ 2`, `κ > 0`, `O` open, `W` of class `C¹` on `O` with
`-κ ΔW = g` weakly on `O`, `g` measurable and bounded on `O`, and `{X ∈ O : ∇W(X) = 0}` null. If
`g ≠ lam` on a subset of `O` of positive measure, then there are rational data `D` with
`ε ∈ {1, -1}`, `β, ρ, c_* > 0`, `B̄_ρ(X₀) ⊆ O`, the strict gap
`ε (W - P_t)(Y) + β ρ² / (8 d κ) ≤ ε (W - P_t)(X₀)` on the sphere `|Y - X₀| = ρ`, where
`t = lam + ε β` and `P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`, and `|∇W| ≥ 2 c_*` on
`B̄_ρ(X₀)`. -/
theorem exists_gap_point (hd : 2 ≤ d) {κ lam M : ℝ} (hκ : 0 < κ) {O : Set (Space d)}
    (hO : IsOpen O) {W g : Space d → ℝ} (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O)
    (hC1 : ContDiffOn ℝ 1 W O) (hgm : AEStronglyMeasurable g) (hg : ∀ᵐ X, X ∈ O → |g X| ≤ M)
    (hcrit : volume {X | X ∈ O ∧ fderiv ℝ W X = 0} = 0)
    (hne : volume {X | X ∈ O ∧ g X ≠ lam} ≠ 0) :
    ∃ D : GapData d, (D.ε = 1 ∨ D.ε = -1) ∧ 0 < D.β ∧ 0 < D.radius ∧ 0 < D.cstar ∧
      closedBall D.X₀ D.ρ ⊆ O ∧
      (∀ Y ∈ sphere D.X₀ D.ρ, D.ε * (W Y - D.Pt lam κ Y) + D.β / (8 * d * κ) * D.ρ ^ 2 ≤
        D.ε * (W D.X₀ - D.Pt lam κ D.X₀)) ∧
      ∀ Y ∈ closedBall D.X₀ D.ρ, 2 * D.cstar ≤ ‖fderiv ℝ W Y‖ := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hc : ContinuousOn W O := hC1.continuousOn
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hA : (0 : ℝ) < 2 * d * κ := by positivity
  -- a Lebesgue point of `g` with `g ≠ lam` and `∇W ≠ 0`
  have hnc : ∀ᵐ X, X ∈ O → fderiv ℝ W X ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (fun X hX => ?_) hcrit
    simp only [mem_ofPred_eq, not_imp, not_not] at hX
    exact hX
  have hgood : ∀ᵐ X, X ∈ O →
      Tendsto (fun r => ⨍ Y in ball X r, |g Y - g X|) (𝓝[>] 0) (𝓝 0) ∧ fderiv ℝ W X ≠ 0 := by
    filter_upwards [ae_tendsto_average_abs_sub_ball hO hgm hg, hnc] with X h₁ h₂ hX
    exact ⟨h₁ hX, h₂ hX⟩
  obtain ⟨Z, ⟨hZO, hZg⟩, hZ⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hne (ae_restrict_of_ae hgood)
  obtain ⟨hleb, hZcrit⟩ := hZ hZO
  -- the sign `ε` and the rational `β`
  set g₀ := g Z with hg₀_def
  have he : g₀ - lam ≠ 0 := sub_ne_zero.2 hZg
  set ε : ℤ := if 0 < g₀ - lam then 1 else -1 with hε_def
  have hε : ε = 1 ∨ ε = -1 := by
    by_cases h : 0 < g₀ - lam
    · exact Or.inl (by simp only [hε_def, h, ↓reduceIte])
    · exact Or.inr (by simp only [hε_def, h, ↓reduceIte])
  have hεR : (ε : ℝ) = 1 ∨ (ε : ℝ) = -1 := by
    rcases hε with h | h <;> simp [h]
  have hεe : (ε : ℝ) * (g₀ - lam) = |g₀ - lam| := by
    by_cases h : 0 < g₀ - lam
    · simp only [hε_def, h, ↓reduceIte, Int.cast_one, one_mul, abs_of_pos h]
    · have h' : g₀ - lam < 0 := lt_of_le_of_ne (not_lt.1 h) he
      simp only [hε_def, h, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg h']
  obtain ⟨β, hβ0, hβ⟩ := exists_rat_btwn (half_pos (abs_pos.2 he))
  have hgap : 2 * (β : ℝ) < ε * (g₀ - lam) := by rw [hεe]; linarith
  -- the gradient bound near `Z`
  set G := ‖fderiv ℝ W Z‖
  have hG : 0 < G := norm_pos_iff.2 hZcrit
  obtain ⟨cs, hcs0, hcs⟩ := exists_rat_btwn (by positivity : (0 : ℝ) < G / 4)
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ :=
    Metric.continuousOn_iff.1 (hC1.continuousOn_fderiv_of_isOpen hO le_rfl) Z hZO (G / 2)
      (half_pos hG)
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.1 hO Z hZO
  set r₀ := min δ₁ r₁
  have hr₀ : 0 < r₀ := lt_min hδ₁ hr₁
  have hgrad : ∀ Y ∈ ball Z r₀, 2 * (cs : ℝ) ≤ ‖fderiv ℝ W Y‖ := by
    intro Y hY
    have hYO : Y ∈ O := hr₁O (ball_subset_ball (min_le_right _ _) hY)
    have h := hδ₁' Y hYO (lt_of_lt_of_le (mem_ball.1 hY) (min_le_left _ _))
    rw [dist_eq_norm] at h
    have h' := norm_sub_norm_le (fderiv ℝ W Z) (fderiv ℝ W Y)
    rw [norm_sub_rev] at h'
    linarith
  -- the second-order expansion at `Z`
  set δ : ℝ := β / (2 * d * κ) / 32 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨r, ⟨Q, hQ, hQE⟩, hr⟩ :=
    ((exists_harmonic_quadratic_approx hd hκ hO hW hc hgm hg hZO hleb δ hδ).and
      (Ioo_mem_nhdsGT hr₀)).exists
  obtain ⟨hr0, hrr₀⟩ := hr
  -- rational radius, centre and polynomial
  obtain ⟨ρq, hρ₁, hρ₂⟩ := exists_rat_btwn (show r / 2 < 3 * r / 4 by linarith)
  set η₀ := min (r / 8) (β * r / (16 * (|g₀| + 1)))
  have hη₀ : 0 < η₀ := lt_min (by linarith) (by positivity)
  obtain ⟨q, hq⟩ := exists_dist_ratPoint_lt Z hη₀
  obtain ⟨P, hP⟩ := hQ.exists_ratQuadratic_abs_sub_le (‖Z‖ + r)
    (τ := β * r ^ 2 / (2 * d * κ) / 32) (by positivity)
  set X₁ := ratPoint q with hX₁_def
  set ρ : ℝ := (ρq : ℝ) with hρ_def
  set η := dist X₁ Z with hη_def
  have hρ : 0 < ρ := by linarith
  have hη_r : η < r / 8 := lt_of_lt_of_le hq (min_le_left _ _)
  have hη_g : η * (|g₀| + 1) ≤ β * r / 16 := by
    have h := (lt_of_lt_of_le hq (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hsub : closedBall X₁ ρ ⊆ ball Z r := fun Y hY => by
    rw [mem_ball]
    calc dist Y Z ≤ dist Y X₁ + dist X₁ Z := dist_triangle _ _ _
      _ < r := by linarith [mem_closedBall.1 hY]
  have hsub₀ : ball Z r ⊆ ball Z r₀ := ball_subset_ball hrr₀.le
  have hnorm : ∀ Y ∈ ball Z r, ‖Y‖ ≤ ‖Z‖ + r := fun Y hY => by
    have h₁ := norm_le_norm_add_norm_sub' Y Z
    rw [← dist_eq_norm] at h₁
    linarith [mem_ball.1 hY]
  have hρq : (0 : ℚ) < ρq := by
    have h : (0 : ℝ) < ρq := hρ
    exact_mod_cast h
  refine ⟨⟨ε, β, q, ρq, P, cs⟩, hε, by exact_mod_cast hβ0, hρq, by exact_mod_cast hcs0, ?_, ?_,
    ?_⟩
  · exact hsub.trans (hsub₀.trans ((ball_subset_ball (min_le_right _ _)).trans hr₁O))
  · intro Y hY
    change Y ∈ sphere X₁ ρ at hY
    change (ε : ℝ) * (W Y - (P.toFun Y + (lam + ε * β) * (ρ ^ 2 - ‖Y - X₁‖ ^ 2) /
        (2 * d * κ))) + (β : ℝ) / (8 * d * κ) * ρ ^ 2 ≤
      ε * (W X₁ - (P.toFun X₁ + (lam + ε * β) * (ρ ^ 2 - ‖X₁ - X₁‖ ^ 2) / (2 * d * κ)))
    have hYρ : ‖Y - X₁‖ = ρ := mem_sphere_iff_norm.1 hY
    have hYb : Y ∈ ball Z r := hsub (sphere_subset_closedBall hY)
    have hX₁b : X₁ ∈ ball Z r := hsub (mem_closedBall_self hρ.le)
    have hsq : ‖Y - Z‖ ^ 2 = ρ ^ 2 + 2 * inner ℝ (Y - X₁) (X₁ - Z) + η ^ 2 := by
      rw [← hYρ, hη_def, dist_eq_norm, ← norm_add_sq_real, sub_add_sub_cancel]
    have hI : |inner ℝ (Y - X₁) (X₁ - Z)| ≤ ρ * η := by
      have h := abs_real_inner_le_norm (Y - X₁) (X₁ - Z)
      rwa [hYρ, ← dist_eq_norm] at h
    have hX₁sq : ‖X₁ - Z‖ ^ 2 = η ^ 2 := by rw [hη_def, dist_eq_norm]
    have hE₁ := hQE Y hYb
    have hE₂ := hQE X₁ hX₁b
    have hP₁ := hP Y (hnorm Y hYb)
    have hP₂ := hP X₁ (hnorm X₁ hX₁b)
    have hδr : δ * r ^ 2 = β * r ^ 2 / (2 * d * κ) / 32 := by rw [hδ_def]; ring
    rw [hδr] at hE₁ hE₂
    rw [hsq] at hE₁
    rw [hX₁sq] at hE₂
    have key := gap_arith (g₀ := g₀) (lam := lam) (A := 2 * d * κ) (I := inner ℝ (Y - X₁) (X₁ - Z))
      hεR hA (by exact_mod_cast hβ0) hρ hr0 (by linarith) hgap hE₁ hE₂ hP₁ hP₂ hI dist_nonneg hη_g
    have e₁ : W Y - (P.toFun Y + (lam + ε * β) * (ρ ^ 2 - ‖Y - X₁‖ ^ 2) / (2 * d * κ)) =
        (W Y - Q Y + g₀ * (ρ ^ 2 + 2 * inner ℝ (Y - X₁) (X₁ - Z) + η ^ 2) / (2 * d * κ)) +
          (Q Y - P.toFun Y) -
          g₀ * (ρ ^ 2 + 2 * inner ℝ (Y - X₁) (X₁ - Z) + η ^ 2) / (2 * d * κ) := by
      rw [hYρ]
      ring
    have e₂ : W X₁ - (P.toFun X₁ + (lam + ε * β) * (ρ ^ 2 - ‖X₁ - X₁‖ ^ 2) / (2 * d * κ)) =
        (W X₁ - Q X₁ + g₀ * η ^ 2 / (2 * d * κ)) + (Q X₁ - P.toFun X₁) -
          g₀ * η ^ 2 / (2 * d * κ) - (lam + ε * β) * ρ ^ 2 / (2 * d * κ) := by
      rw [sub_self, norm_zero]
      ring
    have e₃ : (β : ℝ) / (8 * d * κ) * ρ ^ 2 = β * ρ ^ 2 / (2 * d * κ) / 4 := by
      field_simp
      ring
    rw [e₁, e₂, e₃]
    exact key
  · intro Y hY
    exact hgrad Y (hsub₀ (hsub hY))

/-- If `-κ ΔW = g` weakly on `O` and `g = lam` almost everywhere on `O`, then `W` solves
`-κ ΔW = lam` weakly on `O`. -/
theorem IsWeakLaplacianEqOn.isWeakPoissonSolution_of_ae_eq {κ lam : ℝ} {O : Set (Space d)}
    {W g : Space d → ℝ} (hW : IsWeakLaplacianEqOn κ W (fun X => -g X) O)
    (hg : ∀ᵐ X, X ∈ O → g X = lam) : IsWeakPoissonSolution κ lam W O := by
  intro φ hφ hφc hφO
  rw [hW φ hφ hφc hφO, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hg] with X hX
  by_cases hφX : φ X = 0
  · simp only [hφX, mul_zero]
  · rw [hX (hφO (subset_tsupport _ hφX))]

/-- **The Taylor point under the hypotheses of the local density theorem.** Let the Green function
input hold with the conductivity `θ κ` and the density input with the density `θ`, `θ, κ > 0`,
and let `v_k`, `W` satisfy the hypotheses of the local density theorem on the open set `O`. If
`W` does not solve `-κ ΔW = lam` weakly on `O`, then there are rational data `D` with the strict
gap and the gradient bound of `exists_gap_point`. -/
theorem exists_gap_point_of_not_isWeakPoissonSolution (hd : 2 ≤ d) {θ κ lam : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω)
    (hdens : HasDensityInput d θ ω) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {v : ℕ → Site d → ℤ} {W : Space d → ℝ}
    (hW : ContinuousOn W O)
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r} ∧
        IsBurnable ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r})
    (hconv : ∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε)
    (hnot : ¬ IsWeakPoissonSolution κ lam W O) :
    ∃ D : GapData d, (D.ε = 1 ∨ D.ε = -1) ∧ 0 < D.β ∧ 0 < D.radius ∧ 0 < D.cstar ∧
      closedBall D.X₀ D.ρ ⊆ O ∧
      (∀ Y ∈ sphere D.X₀ D.ρ, D.ε * (W Y - D.Pt lam κ Y) + D.β / (8 * d * κ) * D.ρ ^ 2 ≤
        D.ε * (W D.X₀ - D.Pt lam κ D.X₀)) ∧
      ∀ Y ∈ closedBall D.X₀ D.ρ, 2 * D.cstar ≤ ‖fderiv ℝ W Y‖ := by
  obtain ⟨g, hgm, hgeq, hgb, hC1, hcrit⟩ :=
    exists_forcing_density hd hθ hκ hgreen hdens hN hO hW hstab hconv
  have hne : volume {X | X ∈ O ∧ g X ≠ lam} ≠ 0 := by
    intro h0
    refine hnot (hgeq.isWeakPoissonSolution_of_ae_eq ?_)
    rw [ae_iff]
    refine measure_mono_null (fun X hX => ?_) h0
    simp only [mem_ofPred_eq, not_imp] at hX
    exact hX
  have hgabs : ∀ᵐ X, X ∈ O → |g X| ≤ 2 * d - 1 := hgb.mono fun X h hX =>
    abs_le.2 ⟨by linarith [(h hX).1, (h hX).2], (h hX).2⟩
  exact exists_gap_point hd hκ hO hgeq hC1 hgm.aestronglyMeasurable hgabs hcrit hne

end SandpileBall
