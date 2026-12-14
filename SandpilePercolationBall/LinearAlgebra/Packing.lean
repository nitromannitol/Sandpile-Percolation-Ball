import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Packing bounds for separated points

Let `E` be a finite-dimensional real normed space and let `x₁, …, x_J ∈ E` be points at mutual
distance at least one. For every exponent `σ > dim E` the sums `∑ᵢ (1 + |z - xᵢ|)^(-σ)` are bounded
by a constant depending only on `E` and `σ`, uniformly in `J`, in the points and in `z`.

The balls of radius `1/2` about the points are disjoint, and on the ball about `xᵢ` the weight
`(1 + |z - ·|)^(-σ)` is at least `(3/2)^(-σ) (1 + |z - xᵢ|)^(-σ)`. The sum is therefore bounded
by a multiple of `∫ (1 + |y|)^(-σ) dy`, which is finite for `σ > dim E`.

## Main statements

* `SandpileBall.exists_sum_one_add_dist_rpow_neg_le`: the uniform bound on the sums.
* `SandpileBall.exists_card_le_of_one_add_dist_le`: the number of points within distance `r` of
  a given point is at most a multiple of `(1 + r)^σ`.
-/

open MeasureTheory Metric Module Filter Function

namespace SandpileBall

/-- Moving the base point by at most `1/2` changes `(1 + D)^(-σ)` by at most the factor
`(3/2)^σ`. -/
private lemma one_add_rpow_neg_le {σ D D' : ℝ} (hσ : 0 ≤ σ) (hD : 0 ≤ D) (hD' : 0 ≤ D')
    (h : D' ≤ D + 1 / 2) : (1 + D) ^ (-σ) ≤ (3 / 2) ^ σ * (1 + D') ^ (-σ) := by
  have h1 : 1 + D' ≤ 3 / 2 * (1 + D) := by linarith
  have h2 : (3 / 2 * (1 + D)) ^ (-σ) ≤ (1 + D') ^ (-σ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
  have h3 : (3 / 2 : ℝ) ^ σ * (3 / 2) ^ (-σ) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc (1 + D) ^ (-σ) = (3 / 2) ^ σ * ((3 / 2) ^ (-σ) * (1 + D) ^ (-σ)) := by
        rw [← mul_assoc, h3, one_mul]
    _ ≤ (3 / 2) ^ σ * (1 + D') ^ (-σ) := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Packing bound.** For `σ > dim E` there is a constant `C` such that for all points
`x₁, …, x_J` of `E` at mutual distance at least one and every `z ∈ E`,
`∑ᵢ (1 + |z - xᵢ|)^(-σ) ≤ C`. -/
theorem exists_sum_one_add_dist_rpow_neg_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {σ : ℝ} (hσ : (finrank ℝ E : ℝ) < σ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : ℕ) (x : Fin J → E), (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ∀ z : E, ∑ i, (1 + dist z (x i)) ^ (-σ) ≤ C := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have hσ0 : 0 ≤ σ := le_trans (Nat.cast_nonneg _) hσ.le
  let μ : Measure E := Measure.addHaar
  let g : E → ℝ := fun y => (1 + ‖y‖) ^ (-σ)
  have hgi : Integrable g μ := integrable_one_add_norm hσ
  let V : ℝ := μ.real (ball (0 : E) (1 / 2))
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos μ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have hI : 0 ≤ ∫ y, g y ∂μ := integral_nonneg fun y => by positivity
  refine ⟨(3 / 2) ^ σ * (∫ y, g y ∂μ) / V, by positivity, fun J x hx z => ?_⟩
  let h : E → ℝ := fun y => g (y - z)
  have hhi : Integrable h μ := hgi.comp_sub_right z
  have hint : ∫ y, h y ∂μ = ∫ y, g y ∂μ := integral_sub_right_eq_self g z
  have key : ∀ i, V * (1 + dist z (x i)) ^ (-σ) ≤
      (3 / 2) ^ σ * ∫ y in ball (x i) (1 / 2), h y ∂μ := by
    intro i
    have hball : μ.real (ball (x i) (1 / 2)) = V := by
      simp only [V, measureReal_def, Measure.addHaar_ball_center]
    have hfin : μ (ball (x i) (1 / 2)) ≠ ⊤ := measure_ball_lt_top.ne
    calc V * (1 + dist z (x i)) ^ (-σ)
        = ∫ _ in ball (x i) (1 / 2), (1 + dist z (x i)) ^ (-σ) ∂μ := by
          rw [setIntegral_const, hball, smul_eq_mul]
      _ ≤ ∫ y in ball (x i) (1 / 2), (3 / 2) ^ σ * h y ∂μ := by
          refine setIntegral_mono_on (integrableOn_const hfin)
            (hhi.integrableOn.const_mul _) measurableSet_ball fun y hy => ?_
          refine one_add_rpow_neg_le hσ0 dist_nonneg (norm_nonneg _) ?_
          rw [← dist_eq_norm, dist_comm z]
          have := dist_triangle y (x i) z
          rw [mem_ball] at hy
          linarith
      _ = (3 / 2) ^ σ * ∫ y in ball (x i) (1 / 2), h y ∂μ := integral_const_mul _ _
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin J)))
      (Disjoint on fun i => ball (x i) (1 / 2)) := fun i _ j _ hij =>
    ball_disjoint_ball (by linarith [hx i j hij])
  have hsum : ∑ i, ∫ y in ball (x i) (1 / 2), h y ∂μ ≤ ∫ y, g y ∂μ := by
    rw [← integral_biUnion_finset _ (fun i _ => measurableSet_ball) hdisj
      (fun i _ => hhi.integrableOn), ← hint]
    exact setIntegral_le_integral hhi (Eventually.of_forall fun y => by positivity)
  rw [le_div_iff₀ hV, Finset.sum_mul]
  calc ∑ i, (1 + dist z (x i)) ^ (-σ) * V
      ≤ ∑ i, (3 / 2) ^ σ * ∫ y in ball (x i) (1 / 2), h y ∂μ :=
        Finset.sum_le_sum fun i _ => by rw [mul_comm]; exact key i
    _ = (3 / 2) ^ σ * ∑ i, ∫ y in ball (x i) (1 / 2), h y ∂μ := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 / 2) ^ σ * ∫ y, g y ∂μ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Counting separated points.** For `σ > dim E` there is a constant `C` such that at most
`C ρ^σ` points of a one-separated family lie at distance at most `ρ - 1` from a given point. -/
theorem exists_card_le_of_one_add_dist_le (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {σ : ℝ} (hσ : (finrank ℝ E : ℝ) < σ) :
    ∃ C, 0 ≤ C ∧ ∀ (J : ℕ) (x : Fin J → E), (∀ i j, i ≠ j → 1 ≤ dist (x i) (x j)) →
      ∀ (z : E) {ρ : ℝ}, 0 ≤ ρ →
        ((Finset.univ.filter fun i => 1 + dist z (x i) ≤ ρ).card : ℝ) ≤ C * ρ ^ σ := by
  obtain ⟨C, hC, hsum⟩ := exists_sum_one_add_dist_rpow_neg_le E hσ
  have hσ0 : 0 ≤ σ := le_trans (Nat.cast_nonneg _) hσ.le
  refine ⟨C, hC, fun J x hx z ρ hρ => ?_⟩
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
  have hterm : ∀ i, (if 1 + dist z (x i) ≤ ρ then (1 : ℝ) else 0) ≤
      ρ ^ σ * (1 + dist z (x i)) ^ (-σ) := by
    intro i
    have hpos : 0 < 1 + dist z (x i) := by positivity
    split_ifs with hi
    · rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
      exact Real.rpow_le_rpow hpos.le hi hσ0
    · positivity
  calc ∑ i, (if 1 + dist z (x i) ≤ ρ then (1 : ℝ) else 0)
      ≤ ∑ i, ρ ^ σ * (1 + dist z (x i)) ^ (-σ) := Finset.sum_le_sum fun i _ => hterm i
    _ = ρ ^ σ * ∑ i, (1 + dist z (x i)) ^ (-σ) := (Finset.mul_sum _ _ _).symm
    _ ≤ ρ ^ σ * C := mul_le_mul_of_nonneg_left (hsum J x hx z) (by positivity)
    _ = C * ρ ^ σ := mul_comm _ _

end SandpileBall
