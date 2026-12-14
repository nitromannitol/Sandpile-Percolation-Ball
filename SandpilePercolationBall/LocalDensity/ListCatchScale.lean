import SandpilePercolationBall.LocalDensity.ListCatchDefs
import SandpilePercolationBall.LocalDensity.SimulNormsScale

/-!
# The numeric conditions at a large scale

At the scale `n`, with `R = n^{1/d}`, `N = listLength R s₀` and `D = listScale R s₀`, the catching
of violations by list events uses: `R ≥ 1`, `R` large for the lists, `N ≥ 1`,
`4 d D² ≤ min(δ, 1) R`, and the condition `r log₂ ((R^{-2} + r) / R^{-2}) < ⌊D^{0.02}⌋` of
`(simul)` with `r = N (2m + 3)^d`. All hold for large `n`, since
`log D ≤ 1.5 (log R)^{0.612} + 1` and `N ≤ 2 log R`.

## Main definitions

* `ListScaleGood`: the numeric conditions at the scale `n`.

## Main statements

* `eventually_listScaleGood`: the conditions hold for all large `n`.
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- The numeric conditions at the scale `n`: `R ≥ 1`, `R` large for the lists, `N ≥ 1`,
`4 d D² ≤ min(δ, 1) R`, and the condition of `(simul)` with `r = N (2m + 3)^d`. -/
structure ListScaleGood (Θ : ListData d) (n : ℕ) : Prop where
  one_le : 1 ≤ scale d n
  large : IsLargeRadius (scale d n) Θ.s₀
  one_le_N : 1 ≤ listN Θ n
  sq_le : 4 * d * (listD Θ n : ℝ) ^ 2 ≤ min Θ.δ 1 * scale d n
  simul : (listRank Θ n : ℝ) *
      Real.logb 2 (((scale d n ^ 2)⁻¹ + listRank Θ n) / (scale d n ^ 2)⁻¹) <
    annulusCount (listD Θ n)

/-- For every `c`, `3 x^{0.612} + 2 + c ≤ x` for `x` large. -/
private theorem eventually_three_rpow_add_le (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, 3 * x ^ (0.612 : ℝ) + 2 + c ≤ x := by
  have h : Tendsto (fun x : ℝ => x ^ (0.388 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [h.eventually_ge_atTop (3 + |c| + 2), eventually_ge_atTop 1] with x hx hx1
  have h1 : 1 ≤ x ^ (0.612 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hx' : x = x ^ (0.612 : ℝ) * x ^ (0.388 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have hc := le_abs_self c
  have hc0 := abs_nonneg c
  have h2 : x ^ (0.612 : ℝ) * (3 + |c| + 2) ≤ x := by
    calc x ^ (0.612 : ℝ) * (3 + |c| + 2) ≤ x ^ (0.612 : ℝ) * x ^ (0.388 : ℝ) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
      _ = x := hx'.symm
  have h3 : 3 + |c| + 2 ≤ x ^ (0.612 : ℝ) * (3 + |c| + 2) := by
    calc 3 + |c| + 2 = 1 * (3 + |c| + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h4 : x ^ (0.612 : ℝ) * (3 + |c| + 2) =
      3 * x ^ (0.612 : ℝ) + x ^ (0.612 : ℝ) * (|c| + 2) := by
    ring
  have h5 : |c| + 2 ≤ x ^ (0.612 : ℝ) * (|c| + 2) := by
    calc |c| + 2 = 1 * (|c| + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith

/-- The inequality `4 d D² ≤ min(δ, 1) R` for large `R`. -/
private theorem eventually_listScale_sq_le {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (d : ℕ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, 0 < (listScale R s₀ : ℝ) ∧
      4 * d * (listScale R s₀ : ℝ) ^ 2 ≤ min δ 1 * R := by
  set m := min δ 1 with hm
  have hm0 : 0 < m := lt_min hδ one_pos
  set c : ℝ := 4 * d / m with hc
  have hc0 : 0 ≤ c := by positivity
  have hlog : ∀ᶠ R : ℝ in atTop, 3 * Real.log R ^ (0.612 : ℝ) + 2 + c ≤ Real.log R :=
    Real.tendsto_log_atTop.eventually (eventually_three_rpow_add_le c)
  filter_upwards [eventually_isLargeRadius s₀, hlog, eventually_ge_atTop 1] with R hR hl hR1
  obtain ⟨-, -, -, h1, h2, -⟩ := listParams_bounds hs₀ hR
  have hRpos : 0 < R := by linarith
  have hx : 0 ≤ Real.log R ^ (0.612 : ℝ) := Real.rpow_nonneg (by linarith [hR.1]) _
  have hD : (0 : ℝ) < listScale R s₀ := by
    by_contra h
    have h0 : (listScale R s₀ : ℝ) = 0 := le_antisymm (not_lt.1 h) (by positivity)
    rw [h0, Real.log_zero] at h1
    linarith [hR.2.2, show (1 : ℝ) ≤ Real.log R ^ (0.612 : ℝ) by linarith [hR.2.2]]
  refine ⟨hD, ?_⟩
  have hDexp : (listScale R s₀ : ℝ) ^ 2 ≤ Real.exp (3 * Real.log R ^ (0.612 : ℝ) + 2) := by
    have : (listScale R s₀ : ℝ) ^ 2 = Real.exp (2 * Real.log (listScale R s₀)) := by
      rw [two_mul, Real.exp_add, Real.exp_log hD]
      ring
    rw [this]
    exact Real.exp_le_exp.2 (by linarith)
  have hcexp : c ≤ Real.exp c := by linarith [Real.add_one_le_exp c]
  have hRe : R = Real.exp (Real.log R) := (Real.exp_log hRpos).symm
  calc 4 * d * (listScale R s₀ : ℝ) ^ 2
      ≤ 4 * d * Real.exp (3 * Real.log R ^ (0.612 : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hDexp (by positivity)
    _ = m * c * Real.exp (3 * Real.log R ^ (0.612 : ℝ) + 2) := by
        rw [hc]; field_simp
    _ ≤ m * Real.exp c * Real.exp (3 * Real.log R ^ (0.612 : ℝ) + 2) := by
        gcongr
    _ = m * Real.exp (3 * Real.log R ^ (0.612 : ℝ) + 2 + c) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ m * R := by
        conv_rhs => rw [hRe]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hl) hm0.le

/-- The numeric conditions hold at all large scales. -/
theorem eventually_listScaleGood (hd : 1 ≤ d) {Θ : ListData d} (hs₀ : 1 ≤ Θ.s₀)
    (hδ : 0 < Θ.δ) : ∀ᶠ n : ℕ in atTop, ListScaleGood Θ n := by
  have hR : Tendsto (fun n : ℕ => scale d n) atTop atTop := tendsto_scale_atTop (by omega)
  have hC : (0 : ℝ) ≤ ((2 * Θ.m + 3 : ℕ) ^ d : ℕ) := Nat.cast_nonneg _
  have hsim := eventually_simul_condition (α := 0.612) (β := 0.02) (c₁ := 0.75)
    (C := ((2 * Θ.m + 3 : ℕ) ^ d : ℕ)) (by norm_num) (by norm_num) (by norm_num) hC
    (D := fun R => (listScale R Θ.s₀ : ℝ)) (N := fun R => (listLength R Θ.s₀ : ℝ))
    (r := fun R => (listLength R Θ.s₀ : ℝ) * ((2 * Θ.m + 3 : ℕ) ^ d : ℕ))
    (s := fun R => (listLength R Θ.s₀ : ℝ) * ((2 * Θ.m + 3 : ℕ) ^ d : ℕ))
    (by filter_upwards [eventually_listScale_sq_le hs₀ d hδ] with R hR using hR.1)
    (by
      filter_upwards [eventually_isLargeRadius Θ.s₀] with R hR
      exact (listParams_bounds hs₀ hR).2.2.2.1)
    (by
      filter_upwards [eventually_isLargeRadius Θ.s₀] with R hR
      exact (listParams_bounds hs₀ hR).2.1)
    (Eventually.of_forall fun R => ⟨by positivity, le_of_eq (mul_comm _ _)⟩)
    (Eventually.of_forall fun R => ⟨by positivity, le_of_eq (mul_comm _ _)⟩)
  filter_upwards [hR.eventually (eventually_isLargeRadius Θ.s₀),
    hR.eventually (eventually_listScale_sq_le hs₀ d hδ), hR.eventually hsim,
    hR.eventually_ge_atTop 1] with n hn hsq hs h1
  refine ⟨h1, hn, ?_, hsq.2, ?_⟩
  · have := (listParams_bounds hs₀ hn).1
    have h2 : (1 : ℝ) ≤ listN Θ n := by linarith [hn.1]
    exact_mod_cast h2
  · simpa [listRank, annulusCount] using hs

end SandpileBall
