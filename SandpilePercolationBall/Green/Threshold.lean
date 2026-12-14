import SandpilePercolationBall.Percolation.RiemannSum
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Polylogarithmic thresholds

A *threshold* is a family of random scales `M(y)`, one for each site `y`, with a stretched
exponential tail `ℙ(M(y) ≥ R) ≤ C exp(-R^s / C)` uniform in `y`. Almost surely, in every
polynomial box `{|y|_∞ ≤ l^{C₀}}` the thresholds are eventually at most `(log l)^{2/s}`.

For `C₀ = n ∈ ℕ`, the box `{|y|_∞ ≤ l^n}` has `(2 l^n + 1)^d ≤ 3^d l^{nd}` sites, and at each of
them `ℙ(M(y) > (log l)^{2/s}) ≤ C exp(-(log l)^2 / C)`. By the union bound the probability that
one of them exceeds `(log l)^{2/s}` is at most `3^d C l^{nd} exp(-(log l)^2 / C)`, which is at
most `3^d C / l^2` once `log l ≥ C (nd + 2)`. This is summable, and the Borel–Cantelli lemma
applies. A real exponent `C₀` is reduced to an integer one `n ≥ C₀`.

No measurability of the events `{R ≤ M(y)}` is needed: the union bound and the Borel–Cantelli
lemma hold for the outer measure.

## Main statements

* `ae_eventually_le_log_rpow_of_pow`: the statement for the boxes `{|y|_∞ ≤ l^n}`, `n ∈ ℕ`.
* `ae_forall_eventually_le_log_rpow`: almost surely, for every real `C₀`, eventually every site
  of `{|y|_∞ ≤ l^{C₀}}` has threshold at most `(log l)^{2/s}`.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The scalar bound behind the union bound: if `l ≥ 1` and `log l ≥ C (nd + 2)`, then
`(2 l^n + 1)^d · C exp(-(log l)^2 / C) ≤ 3^d C / l^2`. -/
lemma card_mul_exp_neg_log_sq_le {C : ℝ} (hC : 0 < C) (n d l : ℕ) (hl : 1 ≤ l)
    (hL : C * ((n * d : ℕ) + 2) ≤ Real.log l) :
    ((2 * l ^ n + 1 : ℕ) : ℝ) ^ d * (C * Real.exp (-(Real.log l ^ 2) / C)) ≤
      3 ^ d * C * (1 / (l : ℝ) ^ 2) := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set L := Real.log l
  have hexpL : Real.exp L = l := Real.exp_log hl0
  have hCn : 0 ≤ C * ((n * d : ℕ) + 2) := by positivity
  have hL0 : 0 ≤ L := hCn.trans hL
  have h₁ : ((2 * l ^ n + 1 : ℕ) : ℝ) ≤ 3 * (l : ℝ) ^ n := by
    push_cast
    have : (1 : ℝ) ≤ (l : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hl)
    linarith
  have h₂ : ((2 * l ^ n + 1 : ℕ) : ℝ) ^ d ≤ 3 ^ d * Real.exp ((n * d : ℕ) * L) := by
    rw [Real.exp_nat_mul, hexpL, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ d
  have h₃ : 1 / (l : ℝ) ^ 2 = Real.exp (-((2 : ℕ) * L)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, hexpL, one_div]
  have h₄ : Real.exp ((n * d : ℕ) * L) * Real.exp (-(L ^ 2) / C) ≤
      Real.exp (-((2 : ℕ) * L)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul : C * ((n * d : ℕ) + 2) * L ≤ L * L := mul_le_mul_of_nonneg_right hL hL0
    have hdiv : ((n * d : ℕ) + 2) * L ≤ L ^ 2 / C := by
      rw [le_div_iff₀ hC, sq]
      linarith
    rw [neg_div]
    push_cast at hdiv ⊢
    linarith
  calc ((2 * l ^ n + 1 : ℕ) : ℝ) ^ d * (C * Real.exp (-(L ^ 2) / C))
      ≤ 3 ^ d * Real.exp ((n * d : ℕ) * L) * (C * Real.exp (-(L ^ 2) / C)) :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = 3 ^ d * C * (Real.exp ((n * d : ℕ) * L) * Real.exp (-(L ^ 2) / C)) := by ring
    _ ≤ 3 ^ d * C * Real.exp (-((2 : ℕ) * L)) :=
        mul_le_mul_of_nonneg_left h₄ (by positivity)
    _ = 3 ^ d * C * (1 / (l : ℝ) ^ 2) := by rw [h₃]

/-- **Polylogarithmic thresholds in polynomial boxes.** Let `M(y)` be random scales with
`ℙ(M(y) ≥ R) ≤ C exp(-R^s / C)` for all `y` and `R ≥ 0`. Almost surely, for all large `l`, every
site `y` with `|y|_∞ ≤ l^n` has `M(y) ≤ (log l)^{2/s}`. -/
theorem ae_eventually_le_log_rpow_of_pow {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : Site d → Ω → ℝ} {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hM : ∀ y R, 0 ≤ R → μ.real {ω | R ≤ M y ω} ≤ C * Real.exp (-(R ^ s) / C)) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d, (∀ i, |y i| ≤ (l : ℤ) ^ n) →
      M y ω ≤ Real.log l ^ (2 / s) := by
  -- The bad events and the bound on their probabilities.
  set B : ℕ → Set Ω := fun l => ⋃ y ∈ indexBox (d := d) ((l ^ n : ℕ) : ℤ),
    {ω | Real.log l ^ (2 / s) < M y ω} with hB
  set u : ℕ → ℝ := fun l =>
    ((2 * l ^ n + 1 : ℕ) : ℝ) ^ d * (C * Real.exp (-(Real.log l ^ 2) / C)) with hu
  have hu0 : ∀ l, 0 ≤ u l := fun l => by positivity
  have hBl : ∀ l : ℕ, μ (B l) ≤ ENNReal.ofReal (u l) := by
    intro l
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hlog := Real.log_natCast_nonneg l
    have hR : 0 ≤ Real.log l ^ (2 / s) := Real.rpow_nonneg hlog _
    have hpow : (Real.log l ^ (2 / s)) ^ s = Real.log l ^ 2 := by
      rw [← Real.rpow_mul hlog, div_mul_cancel₀ 2 hs.ne', Real.rpow_two]
    have hterm : ∀ y : Site d, μ {ω | Real.log l ^ (2 / s) < M y ω} ≤
        ENNReal.ofReal (C * Real.exp (-(Real.log l ^ 2) / C)) := by
      intro y
      calc μ {ω | Real.log l ^ (2 / s) < M y ω}
          ≤ μ {ω | Real.log l ^ (2 / s) ≤ M y ω} :=
            measure_mono (Set.ofPred_subset_ofPred.2 fun ω hω => hω.le)
        _ = ENNReal.ofReal (μ.real {ω | Real.log l ^ (2 / s) ≤ M y ω}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ ENNReal.ofReal (C * Real.exp (-(Real.log l ^ 2) / C)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hpow]
            exact hM y _ hR
    refine (Finset.sum_le_sum fun y _ => hterm y).trans_eq ?_
    rw [Finset.sum_const, card_indexBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [hu]
    push_cast
    ring
  -- Summability of the bounds.
  have hsum : Summable u := by
    have hlog : ∀ᶠ l : ℕ in atTop, C * ((n * d : ℕ) + 2) ≤ Real.log l :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
    refine Summable.of_norm_bounded_eventually_nat
      ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left (3 ^ d * C)) ?_
    filter_upwards [hlog, eventually_ge_atTop 1] with l hl hl1
    rw [Real.norm_eq_abs, abs_of_nonneg (hu0 l)]
    exact card_mul_exp_neg_log_sq_le hC n d l hl1 hl
  have hfin : ∑' l, μ (B l) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' l, u l)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hu0 hsum]
    exact ENNReal.tsum_le_tsum hBl
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with l hl y hy
  simp only [hB, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hl
  exact hl y (mem_indexBox.2 fun i => by push_cast; exact hy i)

/-- **Polylogarithmic thresholds in polynomial boxes.** Let `M(y)` be random scales with
`ℙ(M(y) ≥ R) ≤ C exp(-R^s / C)` for all `y` and `R ≥ 0`. Almost surely, for every real `C₀` and
all large `l`, every site `y` with `|y|_∞ ≤ l^{C₀}` has `M(y) ≤ (log l)^{2/s}`. -/
theorem ae_forall_eventually_le_log_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {M : Site d → Ω → ℝ} {C s : ℝ} (hC : 0 < C) (hs : 0 < s)
    (hM : ∀ y R, 0 ≤ R → μ.real {ω | R ≤ M y ω} ≤ C * Real.exp (-(R ^ s) / C)) :
    ∀ᵐ ω ∂μ, ∀ C₀ : ℝ, ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → M y ω ≤ Real.log l ^ (2 / s) := by
  filter_upwards [ae_all_iff.2 (ae_eventually_le_log_rpow_of_pow hC hs hM)] with ω hω C₀
  obtain ⟨n, hn⟩ := exists_nat_ge C₀
  filter_upwards [hω n, eventually_ge_atTop 1] with l hl hl1 y hy
  refine hl y fun i => ?_
  have hl1' : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have h := (hy i).trans (Real.rpow_le_rpow_of_exponent_le hl1' hn)
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

end SandpileBall
