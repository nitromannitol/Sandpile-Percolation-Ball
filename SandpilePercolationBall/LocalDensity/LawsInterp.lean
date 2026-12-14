import SandpilePercolationBall.LocalDensity.LawsAnnealed
import SandpilePercolationBall.Lifts.Energy
import SandpilePercolationBall.Continuum.CellLemmaCompact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Continuous interpolation of scaled potentials and scaled heights

Let `D = D_m = V ∩ B_m(0)` and let `v` be a function on the sites. The scaled values
`v(x) / m²` sit at the scaled positions `x / m` of the closed unit ball `B̄₁`. They are
interpolated by Gaussian averages at the scale `m^{-1/2}`:
```
  Ṽ_m(X) = ∑_{x ∈ D} w_x(X) v(x) / m² / ∑_{x ∈ D} w_x(X),   w_x(X) = exp(-m |x / m - X|²),
```
a continuous function on `B̄₁` (`scaledInterp`); it is `0` when `D` is empty. For fixed `D` it
depends continuously on the values on `D` (`interpMap`).

**Interpolation of uniform limits** (`eventually_abs_gaussAverage_sub_le`). Suppose that the
values `a_k(x)` on `D_k` are uniformly close to `W(x / m_k)` for a bounded uniformly continuous
`W`, and that the scaled sets `D_k / m_k` are eventually `δ`-dense in `B̄₁` for every `δ > 0`.
Then the averages converge to `W` uniformly on `B̄₁`. Indeed at a point `X` there is a site
within `δ` of `X`, of weight at least `exp(-m δ²)`, while the at most `(2m + 3)^d` sites farther
than `2δ` have weights at most `exp(-4 m δ²)`; their relative contribution is at most a multiple
of `(2m + 3)^d exp(-3 m δ²) → 0`, and the sites within `2δ` carry values close to `W(X)`.

The scaled heights of a potential are the finite measures
`μ_m = m^{-d} ∑_{x ∈ D_m} (L v(x))⁺ δ_{x / m}` on `B̄₁` (`scaledHeights`); their masses are at
most `5^d M` when `L v ≤ M` on `D_m` (`scaledHeights_mass_le`).

## Main definitions

* `gaussWeight`, `gaussAverage`, `interpMap`, `scaledInterp`, `scaledHeights`.

## Main statements

* `continuous_gaussAverage`, `scaledInterp_apply`.
* `eventually_abs_gaussAverage_sub_le`: interpolation of uniform limits.
* `scaledHeights_mass_le`, `isCompact_setOfPred_scaledHeights`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Gaussian averages -/

section Average

/-- The Gaussian weight `exp(-m |x / m - X|²)` of the site `x` at the point `X`, at scale `m`. -/
noncomputable def gaussWeight (m : ℕ) (x : Site d) (X : Space d) : ℝ :=
  Real.exp (-((m : ℝ) * ‖(m : ℝ)⁻¹ • toEuclidean x - X‖ ^ 2))

theorem gaussWeight_pos (m : ℕ) (x : Site d) (X : Space d) : 0 < gaussWeight m x X :=
  Real.exp_pos _

theorem continuous_gaussWeight (m : ℕ) (x : Site d) : Continuous (gaussWeight m x) := by
  unfold gaussWeight
  fun_prop

/-- Weights of sites within `δ` of `X` are at least `exp(-m δ²)`. -/
theorem exp_le_gaussWeight {m : ℕ} {x : Site d} {X : Space d} {δ : ℝ}
    (h : dist ((m : ℝ)⁻¹ • toEuclidean x) X ≤ δ) :
    Real.exp (-((m : ℝ) * δ ^ 2)) ≤ gaussWeight m x X := by
  unfold gaussWeight
  rw [Real.exp_le_exp, neg_le_neg_iff, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg h 2) (Nat.cast_nonneg m)

/-- Weights of sites at distance at least `δ ≥ 0` from `X` are at most `exp(-m δ²)`. -/
theorem gaussWeight_le_exp {m : ℕ} {x : Site d} {X : Space d} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : δ ≤ dist ((m : ℝ)⁻¹ • toEuclidean x) X) :
    gaussWeight m x X ≤ Real.exp (-((m : ℝ) * δ ^ 2)) := by
  unfold gaussWeight
  rw [Real.exp_le_exp, neg_le_neg_iff, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ h 2) (Nat.cast_nonneg m)

/-- The Gaussian average at scale `m` of the values `a` on a finite set `D`:
`∑_{x ∈ D} w_x(X) a(x) / ∑_{x ∈ D} w_x(X)`. It is `0` when `D` is empty. -/
noncomputable def gaussAverage (D : Finset (Site d)) (m : ℕ) (a : D → ℝ) (X : Space d) : ℝ :=
  (∑ x : D, gaussWeight m x X * a x) / ∑ x : D, gaussWeight m x X

/-- On a nonempty set, the total weight is positive. -/
theorem sum_gaussWeight_pos {D : Finset (Site d)} (hD : D.Nonempty) (m : ℕ) (X : Space d) :
    0 < ∑ x : D, gaussWeight m x X := by
  obtain ⟨x₀, hx₀⟩ := hD
  have hne : (Finset.univ : Finset D).Nonempty := ⟨⟨x₀, hx₀⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun (x : D) _ => gaussWeight_pos m (x : Site d) X) hne

/-- The Gaussian average is jointly continuous in the values and the point. -/
theorem continuous_gaussAverage (D : Finset (Site d)) (m : ℕ) :
    Continuous fun q : (D → ℝ) × Space d => gaussAverage D m q.1 q.2 := by
  rcases D.eq_empty_or_nonempty with rfl | hD
  · simp only [gaussAverage, Finset.univ_eq_empty, Finset.sum_empty, div_zero]
    exact continuous_const
  · refine Continuous.div ?_ ?_ fun q => (sum_gaussWeight_pos hD m q.2).ne'
    · exact continuous_finsetSum _ fun (x : D) _ =>
        ((continuous_gaussWeight m (x : Site d)).comp continuous_snd).mul
          ((continuous_apply x).comp continuous_fst)
    · exact continuous_finsetSum _ fun (x : D) _ =>
        (continuous_gaussWeight m (x : Site d)).comp continuous_snd

/-- **Averages are close to a reference value.** If every value is within its own error of `c`,
the average is within the weighted average of the errors. -/
theorem abs_gaussAverage_sub_le {D : Finset (Site d)} {m : ℕ} {a : D → ℝ} (X : Space d)
    (hD : D.Nonempty) (c : ℝ) :
    |gaussAverage D m a X - c| ≤
      (∑ x : D, gaussWeight m x X * |a x - c|) / ∑ x : D, gaussWeight m x X := by
  have hS : 0 < ∑ x : D, gaussWeight m x X := sum_gaussWeight_pos hD m X
  have e : gaussAverage D m a X - c =
      (∑ x : D, gaussWeight m x X * (a x - c)) / ∑ x : D, gaussWeight m x X := by
    rw [gaussAverage, eq_div_iff hS.ne', sub_mul, div_mul_cancel₀ _ hS.ne', Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, abs_div, abs_of_pos hS]
  refine div_le_div_of_nonneg_right ?_ hS.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_))
  rw [abs_mul, abs_of_pos (gaussWeight_pos m x X)]

/-- `(2m + 3)^d exp(-c m) → 0` for `c > 0`. -/
theorem tendsto_pow_mul_exp_neg_mul (d : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => (2 * (m : ℝ) + 3) ^ d * Real.exp (-(c * m))) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun m : ℕ => (5 / c) ^ d * ((c * m) ^ d * Real.exp (-(c * m)))) atTop
      (𝓝 ((5 / c) ^ d * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
      ((tendsto_natCast_atTop_atTop).const_mul_atTop hc)).const_mul _
  rw [mul_zero] at h₁
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h₁
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h₂ : 2 * (m : ℝ) + 3 ≤ 5 / c * (c * m) := by
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hc.ne']
    linarith
  have h₃ : (2 * (m : ℝ) + 3) ^ d ≤ (5 / c) ^ d * (c * m) ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₂ d
  calc (2 * (m : ℝ) + 3) ^ d * Real.exp (-(c * m))
      ≤ (5 / c) ^ d * (c * m) ^ d * Real.exp (-(c * m)) :=
        mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = (5 / c) ^ d * ((c * m) ^ d * Real.exp (-(c * m))) := by ring

/-- **Localization of Gaussian averages.** Suppose that some site of `D` is within `δ` of `X`
at scale `m`, that the values at sites within `2δ` of `X` are within `η` of `c`, and that all
values are within `B` of `c`. Then the Gaussian average is within
`η + |D| exp(-3 m δ²) B` of `c`. -/
theorem abs_gaussAverage_sub_le_of_near {D : Finset (Site d)} {m : ℕ} {a : D → ℝ} {X : Space d}
    {c δ η B : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hB : 0 ≤ B)
    (hnear : ∀ x : D, dist ((m : ℝ)⁻¹ • toEuclidean (x : Site d)) X < 2 * δ → |a x - c| ≤ η)
    (hfar : ∀ x : D, |a x - c| ≤ B) {x₀ : Site d} (hx₀ : x₀ ∈ D)
    (hx₀X : dist ((m : ℝ)⁻¹ • toEuclidean x₀) X ≤ δ) :
    |gaussAverage D m a X - c| ≤ η + D.card * Real.exp (-(3 * δ ^ 2 * m)) * B := by
  have hDne : D.Nonempty := ⟨x₀, hx₀⟩
  have hS := sum_gaussWeight_pos hDne m X
  have h₀ : gaussWeight m x₀ X ≤ ∑ x : D, gaussWeight m x X := by
    have := Finset.single_le_sum (s := (Finset.univ : Finset D))
      (f := fun x : D => gaussWeight m (x : Site d) X)
      (fun x _ => (gaussWeight_pos _ _ _).le) (Finset.mem_univ (⟨x₀, hx₀⟩ : D))
    exact this
  have hS₁ : Real.exp (-((m : ℝ) * δ ^ 2)) ≤ ∑ x : D, gaussWeight m x X :=
    (exp_le_gaussWeight hx₀X).trans h₀
  have he₄ : 0 ≤ Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) := (Real.exp_pos _).le
  have hterm : ∀ x : D, gaussWeight m x X * |a x - c| ≤
      η * gaussWeight m x X + Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) * B := by
    intro x
    have hw := gaussWeight_pos m (x : Site d) X
    by_cases hx : dist ((m : ℝ)⁻¹ • toEuclidean (x : Site d)) X < 2 * δ
    · have h₁ : gaussWeight m x X * |a x - c| ≤ gaussWeight m x X * η :=
        mul_le_mul_of_nonneg_left (hnear x hx) hw.le
      nlinarith [mul_nonneg he₄ hB]
    · push Not at hx
      have h₁ : gaussWeight m x X * |a x - c| ≤ Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) * B :=
        mul_le_mul (gaussWeight_le_exp (by positivity) hx) (hfar x) (abs_nonneg _) he₄
      nlinarith [mul_nonneg hη hw.le]
  have hsum : ∑ x : D, gaussWeight m x X * |a x - c| ≤
      η * ∑ x : D, gaussWeight m x X + D.card * (Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) * B) := by
    refine (Finset.sum_le_sum fun x _ => hterm x).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  have hsplit : Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) =
      Real.exp (-((m : ℝ) * δ ^ 2)) * Real.exp (-(3 * δ ^ 2 * m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hfar' : (D.card : ℝ) * (Real.exp (-((m : ℝ) * (2 * δ) ^ 2)) * B) ≤
      (∑ x : D, gaussWeight m x X) * (D.card * Real.exp (-(3 * δ ^ 2 * m)) * B) := by
    rw [hsplit]
    have h₀ : 0 ≤ (D.card : ℝ) * Real.exp (-(3 * δ ^ 2 * m)) * B := by positivity
    calc (D.card : ℝ) * (Real.exp (-((m : ℝ) * δ ^ 2)) * Real.exp (-(3 * δ ^ 2 * m)) * B)
        = Real.exp (-((m : ℝ) * δ ^ 2)) * (D.card * Real.exp (-(3 * δ ^ 2 * m)) * B) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hS₁ h₀
  refine (abs_gaussAverage_sub_le X hDne c).trans ?_
  rw [div_le_iff₀ hS]
  linarith

/-- **Interpolation of uniform limits.** Let `m_k → ∞`, let `D_k` be finite sets with at most
`(2 m_k + 3)^d` sites, and let `W` be bounded by `B` and uniformly continuous. Suppose that the
values `a_k` on `D_k` are uniformly close to `W(x / m_k)`, and that for every `δ > 0`, eventually
every point of the closed unit ball is within `δ` of a scaled site `x / m_k`, `x ∈ D_k`. Then the
Gaussian averages of `a_k` converge to `W` uniformly on the closed unit ball. -/
theorem eventually_abs_gaussAverage_sub_le {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {D : ℕ → Finset (Site d)} (hDcard : ∀ k, ((D k).card : ℝ) ≤ (2 * (m k : ℝ) + 3) ^ d)
    {a : (k : ℕ) → D k → ℝ} {W : Space d → ℝ} (hWu : UniformContinuous W) {B : ℝ}
    (hWB : ∀ X, |W X| ≤ B)
    (ha : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x : D k, |a k x - W ((m k : ℝ)⁻¹ • toEuclidean x)| ≤ ε)
    (hcov : ∀ δ > 0, ∀ᶠ k in atTop, ∀ X ∈ closedBall (0 : Space d) 1,
      ∃ x ∈ D k, dist ((m k : ℝ)⁻¹ • toEuclidean x) X < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ X ∈ closedBall (0 : Space d) 1,
      |gaussAverage (D k) (m k) (a k) X - W X| ≤ ε := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hWB 0)
  have hε₃ : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hWδ⟩ := Metric.uniformContinuous_iff.1 hWu (ε / 3) hε₃
  have hc : (0 : ℝ) < 3 * (δ / 2) ^ 2 := by positivity
  have hB' : 0 < 2 * B + ε / 3 := by linarith
  have hdecay := (tendsto_pow_mul_exp_neg_mul d hc).comp hm
  filter_upwards [ha (ε / 3) hε₃, hcov (δ / 2) (by positivity),
    hdecay.eventually (gt_mem_nhds (div_pos hε₃ hB'))] with k hak hcovk hdk X hX
  have hdk' : (2 * (m k : ℝ) + 3) ^ d * Real.exp (-(3 * (δ / 2) ^ 2 * (m k : ℝ))) <
      ε / 3 / (2 * B + ε / 3) := hdk
  obtain ⟨x₀, hx₀D, hx₀X⟩ := hcovk X hX
  have hnear : ∀ x : D k, dist ((m k : ℝ)⁻¹ • toEuclidean (x : Site d)) X < 2 * (δ / 2) →
      |a k x - W X| ≤ 2 * (ε / 3) := by
    intro x hx
    rw [mul_div_cancel₀ _ two_ne_zero] at hx
    have h₁ := hak x
    have h₂ := hWδ hx
    rw [Real.dist_eq] at h₂
    have h₃ := abs_sub_le (a k x) (W ((m k : ℝ)⁻¹ • toEuclidean (x : Site d))) (W X)
    linarith
  have hfar : ∀ x : D k, |a k x - W X| ≤ 2 * B + ε / 3 := by
    intro x
    have h₁ := hak x
    have h₂ := abs_sub_le (a k x) (W ((m k : ℝ)⁻¹ • toEuclidean (x : Site d))) (W X)
    have h₃ := abs_sub (W ((m k : ℝ)⁻¹ • toEuclidean (x : Site d))) (W X)
    have h₄ := hWB ((m k : ℝ)⁻¹ • toEuclidean (x : Site d))
    have h₅ := hWB X
    linarith
  have hmain := abs_gaussAverage_sub_le_of_near (by positivity) (by positivity) hB'.le hnear hfar
    hx₀D hx₀X.le
  have hcard : ((D k).card : ℝ) * Real.exp (-(3 * (δ / 2) ^ 2 * (m k : ℝ))) * (2 * B + ε / 3) ≤
      ε / 3 := by
    have h₁ := mul_le_mul_of_nonneg_right (hDcard k)
      (Real.exp_pos (-(3 * (δ / 2) ^ 2 * (m k : ℝ)))).le
    rw [lt_div_iff₀ hB'] at hdk'
    nlinarith
  linarith

end Average

/-! ### The interpolation of scaled potentials -/

section Interp

theorem continuous_gaussAverage_ball (D : Finset (Site d)) (m : ℕ) :
    Continuous fun q : (D → ℝ) × closedBall (0 : Space d) 1 => gaussAverage D m q.1 q.2 :=
  (continuous_gaussAverage D m).comp (f := fun q : (D → ℝ) × closedBall (0 : Space d) 1 =>
    ((q.1, (q.2 : Space d)) : (D → ℝ) × Space d)) (by fun_prop)

/-- For a finite set `D`, the Gaussian interpolation at scale `m` on the closed unit ball, as a
continuous function of the values on `D`. -/
noncomputable def interpMap (D : Finset (Site d)) (m : ℕ) :
    C(D → ℝ, C(closedBall (0 : Space d) 1, ℝ)) :=
  ContinuousMap.curry ⟨fun q => gaussAverage D m q.1 q.2, continuous_gaussAverage_ball D m⟩

theorem interpMap_apply (D : Finset (Site d)) (m : ℕ) (a : D → ℝ)
    (X : closedBall (0 : Space d) 1) : interpMap D m a X = gaussAverage D m a X :=
  rfl

/-- The interpolation `Ṽ_m ∈ C(B̄₁)` of the scaled values `v(x) / m²` on `D_m = V ∩ B_m(0)`:
their Gaussian average at scale `m^{-1/2}` around each point of the closed unit ball. -/
noncomputable def scaledInterp (ω : Config d) (m : ℕ) (v : Site d → ℝ) :
    C(closedBall (0 : Space d) 1, ℝ) :=
  interpMap (clusterBall ω 0 m) m fun x => v x / (m : ℝ) ^ 2

theorem scaledInterp_apply (ω : Config d) (m : ℕ) (v : Site d → ℝ)
    (X : closedBall (0 : Space d) 1) :
    scaledInterp ω m v X =
      gaussAverage (clusterBall ω 0 m) m (fun x => v x / (m : ℝ) ^ 2) X :=
  rfl

end Interp

/-! ### Scaled heights -/

section Heights

/-- The scaled heights `μ_m = m^{-d} ∑_{x ∈ D_m} (L v(x))⁺ δ_{x / m}` of a potential `v`, a
finite measure on the closed unit ball. -/
noncomputable def scaledHeights (ω : Config d) (m : ℕ) (v : Site d → ℝ) :
    FiniteMeasure (closedBall (0 : Space d) 1) :=
  ⟨∑ x ∈ clusterBall ω 0 m, ENNReal.ofReal ((m : ℝ)⁻¹ ^ d * laplacian ω v x) •
      Measure.dirac (ballRetraction ((m : ℝ)⁻¹ • toEuclidean x)), by
    refine ⟨?_⟩
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun x _ => by
      simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_lt_top]⟩

/-- **Mass of the scaled heights.** If `L v ≤ M` on `D_m`, with `M ≥ 0`, then the scaled heights
have mass at most `5^d M`. -/
theorem scaledHeights_mass_le {ω : Config d} {m : ℕ} {v : Site d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hL : ∀ x ∈ clusterBall ω 0 m, laplacian ω v x ≤ M) :
    (scaledHeights ω m v).mass ≤ Real.toNNReal (5 ^ d * M) := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.ofNNReal_toNNReal]
  change (∑ x ∈ clusterBall ω 0 m, ENNReal.ofReal ((m : ℝ)⁻¹ ^ d * laplacian ω v x) •
      Measure.dirac (ballRetraction ((m : ℝ)⁻¹ • toEuclidean x))) Set.univ ≤ _
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : clusterBall ω 0 (0 : ℕ) = ∅ := by
      ext x
      simp only [mem_clusterBall, Nat.cast_zero, Finset.notMem_empty, iff_false, not_and,
        not_lt]
      exact fun _ => dist_nonneg
    rw [this, Finset.sum_empty]
    exact bot_le
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  calc ∑ x ∈ clusterBall ω 0 m, ENNReal.ofReal ((m : ℝ)⁻¹ ^ d * laplacian ω v x)
      ≤ ∑ _x ∈ clusterBall ω 0 m, ENNReal.ofReal ((m : ℝ)⁻¹ ^ d * M) :=
        Finset.sum_le_sum fun x hx => ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (hL x hx) (by positivity))
    _ = ENNReal.ofReal ((clusterBall ω 0 m).card * ((m : ℝ)⁻¹ ^ d * M)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (5 ^ d * M) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ := card_clusterBall_le (ω := ω) 0 (Nat.cast_nonneg (α := ℝ) m)
        have h₂ : (2 * (m : ℝ) + 3) ^ d * (m : ℝ)⁻¹ ^ d ≤ 5 ^ d := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ d
          rw [← div_eq_mul_inv, div_le_iff₀ hm₀]
          linarith
        calc ((clusterBall ω 0 m).card : ℝ) * ((m : ℝ)⁻¹ ^ d * M)
            ≤ (2 * (m : ℝ) + 3) ^ d * ((m : ℝ)⁻¹ ^ d * M) :=
              mul_le_mul_of_nonneg_right h₁ (by positivity)
          _ = (2 * (m : ℝ) + 3) ^ d * (m : ℝ)⁻¹ ^ d * M := by ring
          _ ≤ 5 ^ d * M := mul_le_mul_of_nonneg_right h₂ hM

/-- The finite measures on the closed unit ball of mass at most `C` form a compact set. -/
theorem isCompact_setOfPred_mass_le (C : ℝ≥0) :
    IsCompact {μ : FiniteMeasure (closedBall (0 : Space d) 1) | μ.mass ≤ C} :=
  isCompact_setOfPred_finiteMeasure_le_of_compactSpace _ C

end Heights

end SandpileBall
