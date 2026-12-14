import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import SandpilePercolationBall.Green.MultiFlipSystem

/-!
# The kernel of a separated family of points

Let `x i`, `i ∈ ι`, be points of a real normed space `E` of dimension `n`, at mutual distance at
least `d₀ > 0` (for instance sites of the mesh `d₀ ℤ^d`), and let

  `C i j = (d₀ ∨ |x i - x j|)^{-n}`   (`meshKernel x d₀ n`).

This file proves the two kernel bounds used for the drop system of the second reference graph.

* *Packing.* The balls of radius `d₀ / 2` about the points are disjoint, so at most
  `(1 + 2 r / d₀)^n` points lie within distance `r` of any point of `E`
  (`card_filter_dist_lt_le`). Splitting the points into dyadic shells
  `2^{m-1} d₀ ≤ |x i - x j| < 2^m d₀`, each shell contributes at most `6^n d₀^{-n}`, and if all
  the distances are less than `2^L d₀` the row sums are at most `6^n (L + 1) d₀^{-n}`
  (`sum_meshKernel_le_of_lt`). With all distances at most `Diam ≥ d₀` this is at most
  `6^n (2 + 2 log (Diam / d₀)) d₀^{-n}` (`sum_meshKernel_le`).
* *Composition.* For each `l`, one of `|x i - x l|`, `|x l - x j|` is at least half of
  `|x i - x j|`, so `C i l C l j ≤ 2^n C i j (C i l + C l j)`, and summing over `l`,
  `∑ₗ C i l C l j ≤ 2^n (2 R) C i j` when the row sums are at most `R`
  (`sum_meshKernel_mul_le`). This is splitting at half distance.

Hence `C` satisfies the kernel hypotheses of `IsDropSystemBound` with
`ρ = meshBound n d₀ Diam = 2^{n+1} 6^n (2 + 2 log (Diam / d₀)) d₀^{-n}`
(`isDropSystemBound_meshKernel`).

## Main definitions

* `SandpileBall.meshKernel x d₀ n`: the kernel `(d₀ ∨ |x i - x j|)^{-n}`.
* `SandpileBall.meshBound n d₀ Diam`: the bound `2^{n+1} 6^n (2 + 2 log (Diam / d₀)) d₀^{-n}`.

## Main statements

* `SandpileBall.card_filter_dist_lt_le`: the packing bound.
* `SandpileBall.sum_meshKernel_le_of_lt`, `SandpileBall.sum_meshKernel_le`: the row sums.
* `SandpileBall.sum_meshKernel_mul_le`: the composition bound.
* `SandpileBall.isDropSystemBound_meshKernel`: the drop system hypotheses for the mesh kernel.
-/

open Finset MeasureTheory Metric Module

namespace SandpileBall

variable {ι : Type*}

/-- The kernel `C i j = (d₀ ∨ |x i - x j|)^{-n}` of a family of points. -/
noncomputable def meshKernel {E : Type*} [PseudoMetricSpace E] (x : ι → E) (d₀ : ℝ) (n : ℕ)
    (i j : ι) : ℝ :=
  (max d₀ (dist (x i) (x j)) ^ n)⁻¹

/-- The bound `2^{n+1} 6^n (2 + 2 log (Diam / d₀)) d₀^{-n}` for the row sums and the
composition of the mesh kernel. -/
noncomputable def meshBound (n : ℕ) (d₀ Diam : ℝ) : ℝ :=
  2 ^ (n + 1) * (6 ^ n * (2 + 2 * Real.log (Diam / d₀)) / d₀ ^ n)

/-- If `s ≤ 2 t`, then `(d₀ ∨ t)^{-n} ≤ 2^n (d₀ ∨ s)^{-n}`. -/
private lemma inv_pow_max_le_two_pow_mul {d₀ s t : ℝ} (hd₀ : 0 < d₀) (h : s ≤ 2 * t) (n : ℕ) :
    (max d₀ t ^ n)⁻¹ ≤ 2 ^ n * (max d₀ s ^ n)⁻¹ := by
  have hu : 0 < max d₀ t := hd₀.trans_le (le_max_left _ _)
  have hv : 0 < max d₀ s := hd₀.trans_le (le_max_left _ _)
  have hvu : max d₀ s ≤ 2 * max d₀ t :=
    max_le (by linarith [le_max_left d₀ t]) (h.trans (by linarith [le_max_right d₀ t]))
  calc (max d₀ t ^ n)⁻¹ = 2 ^ n * ((2 * max d₀ t) ^ n)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ 2 ^ n * (max d₀ s ^ n)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hv n) (pow_le_pow_left₀ hv.le hvu n))
          (by positivity)

section Kernel

variable {E : Type*} [PseudoMetricSpace E] {x : ι → E} {d₀ : ℝ} {n : ℕ}

lemma meshKernel_nonneg (hd₀ : 0 ≤ d₀) (i j : ι) : 0 ≤ meshKernel x d₀ n i j :=
  inv_nonneg.2 (pow_nonneg (hd₀.trans (le_max_left _ _)) _)

lemma meshKernel_comm (i j : ι) : meshKernel x d₀ n i j = meshKernel x d₀ n j i := by
  rw [meshKernel, meshKernel, dist_comm]

/-- `C i j ≤ d₀^{-n}`. -/
lemma meshKernel_le (hd₀ : 0 < d₀) (i j : ι) : meshKernel x d₀ n i j ≤ (d₀ ^ n)⁻¹ :=
  inv_anti₀ (pow_pos hd₀ _) (pow_le_pow_left₀ hd₀.le (le_max_left _ _) _)

/-- `C i j ≤ r^{-n}` if `0 < r ≤ |x i - x j|`. -/
lemma meshKernel_le_of_le_dist {r : ℝ} (hr : 0 < r) {i j : ι} (h : r ≤ dist (x i) (x j)) :
    meshKernel x d₀ n i j ≤ (r ^ n)⁻¹ :=
  inv_anti₀ (pow_pos hr _) (pow_le_pow_left₀ hr.le (h.trans (le_max_right _ _)) _)

variable [Fintype ι]

/-- **Composition bound.** If the row sums of the mesh kernel are at most `R`, then
`∑ₗ C i l C l j ≤ 2^n (2 R) C i j`. -/
theorem sum_meshKernel_mul_le (hd₀ : 0 < d₀) {R : ℝ}
    (hrow : ∀ i, ∑ j, meshKernel x d₀ n i j ≤ R) (i j : ι) :
    ∑ l, meshKernel x d₀ n i l * meshKernel x d₀ n l j ≤
      2 ^ n * (2 * R) * meshKernel x d₀ n i j := by
  set C := meshKernel x d₀ n with hC
  have h0 : ∀ i j, 0 ≤ C i j := meshKernel_nonneg hd₀.le
  have hpt : ∀ l, C i l * C l j ≤ 2 ^ n * C i j * (C i l + C l j) := by
    intro l
    have htri := dist_triangle (x i) (x l) (x j)
    have hc : 0 ≤ 2 ^ n * C i j := mul_nonneg (by positivity) (h0 i j)
    rcases le_total (dist (x l) (x j)) (dist (x i) (x l)) with hle | hle
    · have h1 : C i l ≤ 2 ^ n * C i j := inv_pow_max_le_two_pow_mul hd₀ (by linarith) n
      calc C i l * C l j ≤ 2 ^ n * C i j * C l j := mul_le_mul_of_nonneg_right h1 (h0 l j)
        _ ≤ 2 ^ n * C i j * (C i l + C l j) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (h0 i l)) hc
    · have h1 : C l j ≤ 2 ^ n * C i j := inv_pow_max_le_two_pow_mul hd₀ (by linarith) n
      calc C i l * C l j ≤ C i l * (2 ^ n * C i j) := mul_le_mul_of_nonneg_left h1 (h0 i l)
        _ = 2 ^ n * C i j * C i l := mul_comm _ _
        _ ≤ 2 ^ n * C i j * (C i l + C l j) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h0 l j)) hc
  have hcol : ∑ l, C l j ≤ R := by
    simp_rw [hC, meshKernel_comm _ j]
    exact hrow j
  calc ∑ l, C i l * C l j ≤ ∑ l, 2 ^ n * C i j * (C i l + C l j) := sum_le_sum fun l _ => hpt l
    _ = 2 ^ n * C i j * (∑ l, C i l + ∑ l, C l j) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 ^ n * C i j * (R + R) :=
        mul_le_mul_of_nonneg_left (add_le_add (hrow i) hcol)
          (mul_nonneg (by positivity) (h0 i j))
    _ = 2 ^ n * (2 * R) * C i j := by ring

end Kernel

/-! ### Packing and row sums -/

section Packing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype ι] {x : ι → E} {d₀ : ℝ}

/-- **Packing bound.** If the points `x i` are at mutual distance at least `d₀ > 0`, then at most
`(1 + 2 r / d₀)^n`, `n = dim E`, of them lie at distance less than `r` from any `z ∈ E`. -/
theorem card_filter_dist_lt_le (hd₀ : 0 < d₀) (hsep : ∀ i j, i ≠ j → d₀ ≤ dist (x i) (x j))
    (z : E) {r : ℝ} (hr : 0 ≤ r) :
    (#{j | dist z (x j) < r} : ℝ) ≤ (1 + 2 * r / d₀) ^ finrank ℝ E := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  set S : Finset ι := {j | dist z (x j) < r} with hS
  set n := finrank ℝ E
  set B := μ.real (ball (0 : E) 1) with hBdef
  have hB : 0 < B :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  have hball : ∀ (y : E) (s : ℝ), 0 < s → μ.real (ball y s) = s ^ n * B := by
    intro y s hs
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ y hs, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    rfl
  have hdisj : Set.PairwiseDisjoint (↑S) fun j => ball (x j) (d₀ / 2) := fun i _ j _ hij =>
    ball_disjoint_ball (by linarith [hsep i j hij])
  have hsub : (⋃ j ∈ S, ball (x j) (d₀ / 2)) ⊆ ball z (r + d₀ / 2) := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, hj, hy⟩ := hy
    rw [mem_ball] at hy ⊢
    have hjr := (mem_filter.1 hj).2
    have := dist_triangle y (x j) z
    rw [dist_comm (x j) z] at this
    linarith
  have hle : μ.real (⋃ j ∈ S, ball (x j) (d₀ / 2)) ≤ μ.real (ball z (r + d₀ / 2)) :=
    measureReal_mono hsub measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset hdisj (fun j _ => measurableSet_ball)
      (fun j _ => measure_ball_lt_top.ne),
    sum_congr rfl fun j _ => hball (x j) (d₀ / 2) (by positivity), sum_const, nsmul_eq_mul,
    hball z _ (by positivity)] at hle
  have hcard : (#S : ℝ) * (d₀ / 2) ^ n ≤ (r + d₀ / 2) ^ n := by
    rw [← mul_assoc] at hle
    exact le_of_mul_le_mul_right hle hB
  have h2 : 1 + 2 * r / d₀ = (r + d₀ / 2) / (d₀ / 2) := by
    field_simp
    ring
  rw [h2, div_pow, le_div_iff₀ (by positivity)]
  exact hcard

/-- The dyadic decomposition of `(d₀ ∨ t)^{-n}`: if `0 ≤ t < 2^L d₀`, then
`(d₀ ∨ t)^{-n} ≤ 2^n ∑_{m ≤ L, t < 2^m d₀} (2^m d₀)^{-n}`. -/
private lemma inv_pow_max_le_sum (hd₀ : 0 < d₀) (n : ℕ) {t : ℝ} :
    ∀ L : ℕ, t < 2 ^ L * d₀ → (max d₀ t ^ n)⁻¹ ≤
      2 ^ n * ∑ m ∈ range (L + 1), if t < 2 ^ m * d₀ then ((2 ^ m * d₀) ^ n)⁻¹ else 0
  | 0, h => by
    rw [pow_zero, one_mul] at h
    simp only [zero_add, sum_range_one, pow_zero, one_mul, h, ↓reduceIte,
      max_eq_left h.le]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  | L + 1, h => by
    have hsum : 0 ≤ ∑ m ∈ range (L + 1),
        if t < 2 ^ m * d₀ then ((2 ^ m * d₀) ^ n)⁻¹ else (0 : ℝ) :=
      sum_nonneg fun m _ => by split_ifs <;> positivity
    rw [sum_range_succ]
    by_cases ht : t < 2 ^ L * d₀
    · refine (inv_pow_max_le_sum hd₀ n L ht).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact le_add_of_nonneg_right (by simp only [h, ↓reduceIte]; positivity)
    · push Not at ht
      simp only [h, ↓reduceIte]
      have hX : (0 : ℝ) < 2 ^ L * d₀ := by positivity
      calc (max d₀ t ^ n)⁻¹ ≤ ((2 ^ L * d₀) ^ n)⁻¹ :=
            inv_anti₀ (pow_pos hX n) (pow_le_pow_left₀ hX.le (ht.trans (le_max_right _ _)) n)
        _ = 2 ^ n * ((2 ^ (L + 1) * d₀) ^ n)⁻¹ := by
            rw [show (2 : ℝ) ^ (L + 1) * d₀ = 2 * (2 ^ L * d₀) by ring,
              mul_pow (2 : ℝ) (2 ^ L * d₀) n, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ 2 ^ n * (∑ m ∈ range (L + 1),
              (if t < 2 ^ m * d₀ then ((2 ^ m * d₀) ^ n)⁻¹ else 0) +
                ((2 ^ (L + 1) * d₀) ^ n)⁻¹) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsum) (by positivity)

/-- **Row sums, dyadic form.** If the points `x i` are at mutual distance at least `d₀ > 0` and
all their distances are less than `2^L d₀`, then `∑ⱼ C i j ≤ 6^n (L + 1) d₀^{-n}`. -/
theorem sum_meshKernel_le_of_lt (hd₀ : 0 < d₀) (hsep : ∀ i j, i ≠ j → d₀ ≤ dist (x i) (x j))
    {L : ℕ} (hL : ∀ i j, dist (x i) (x j) < 2 ^ L * d₀) (i : ι) :
    ∑ j, meshKernel x d₀ (finrank ℝ E) i j ≤ 6 ^ finrank ℝ E * (L + 1) / d₀ ^ finrank ℝ E := by
  set n := finrank ℝ E
  have hshell : ∀ m : ℕ, (#{j | dist (x i) (x j) < 2 ^ m * d₀} : ℝ) * ((2 ^ m * d₀) ^ n)⁻¹ ≤
      3 ^ n / d₀ ^ n := by
    intro m
    have hc := card_filter_dist_lt_le hd₀ hsep (x i) (r := 2 ^ m * d₀) (by positivity)
    have h3 : 1 + 2 * (2 ^ m * d₀) / d₀ ≤ 3 * 2 ^ m := by
      rw [mul_div_assoc, mul_div_cancel_right₀ _ hd₀.ne']
      linarith [one_le_pow₀ (M₀ := ℝ) (n := m) one_le_two]
    calc (#{j | dist (x i) (x j) < 2 ^ m * d₀} : ℝ) * ((2 ^ m * d₀) ^ n)⁻¹
        ≤ (3 * 2 ^ m) ^ n * ((2 ^ m * d₀) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right (hc.trans (pow_le_pow_left₀ (by positivity) h3 n))
            (by positivity)
      _ = 3 ^ n / d₀ ^ n := by
          have : (2 : ℝ) ^ m ≠ 0 := by positivity
          field_simp
          ring
  calc ∑ j, meshKernel x d₀ n i j
      ≤ ∑ j, 2 ^ n * ∑ m ∈ range (L + 1),
          if dist (x i) (x j) < 2 ^ m * d₀ then ((2 ^ m * d₀) ^ n)⁻¹ else 0 :=
        sum_le_sum fun j _ => inv_pow_max_le_sum hd₀ n L (hL i j)
    _ = 2 ^ n * ∑ m ∈ range (L + 1),
          (#{j | dist (x i) (x j) < 2 ^ m * d₀} : ℝ) * ((2 ^ m * d₀) ^ n)⁻¹ := by
        rw [← mul_sum, sum_comm]
        congr 1
        refine sum_congr rfl fun m _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ n * ∑ m ∈ range (L + 1), 3 ^ n / d₀ ^ n :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => hshell m) (by positivity)
    _ = 6 ^ n * (L + 1) / d₀ ^ n := by
        rw [sum_const, card_range, nsmul_eq_mul, show (6 : ℝ) ^ n = 2 ^ n * 3 ^ n by
          rw [← mul_pow]; norm_num]
        push_cast
        ring

/-- **Row sums.** If the points `x i` are at mutual distance at least `d₀ > 0` and at distance at
most `Diam ≥ d₀` from each other, then `∑ⱼ C i j ≤ 6^n (2 + 2 log (Diam / d₀)) d₀^{-n}`. -/
theorem sum_meshKernel_le (hd₀ : 0 < d₀) (hsep : ∀ i j, i ≠ j → d₀ ≤ dist (x i) (x j))
    {Diam : ℝ} (hdiam : ∀ i j, dist (x i) (x j) ≤ Diam) (hd₀D : d₀ ≤ Diam) (i : ι) :
    ∑ j, meshKernel x d₀ (finrank ℝ E) i j ≤
      6 ^ finrank ℝ E * (2 + 2 * Real.log (Diam / d₀)) / d₀ ^ finrank ℝ E := by
  set N := ⌊Diam / d₀⌋₊ with hN
  have hq : 1 ≤ Diam / d₀ := (one_le_div hd₀).2 hd₀D
  have hN1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.2 hq
  set k := Nat.log 2 N with hk
  have hL : ∀ i j, dist (x i) (x j) < 2 ^ (k + 1) * d₀ := by
    intro i j
    have h1 : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two N
    have h2 : Diam / d₀ < N + 1 := Nat.lt_floor_add_one _
    have h3 : (N : ℝ) + 1 ≤ 2 ^ (k + 1) := by exact_mod_cast h1
    have h4 : Diam < 2 ^ (k + 1) * d₀ := by
      rw [div_lt_iff₀ hd₀] at h2
      nlinarith
    exact (hdiam i j).trans_lt h4
  have hklog : (k : ℝ) ≤ 2 * Real.log (Diam / d₀) := by
    have h1 : ((2 ^ k : ℕ) : ℝ) ≤ Diam / d₀ :=
      (Nat.cast_le.2 (Nat.pow_log_le_self 2 (by omega))).trans (Nat.floor_le (by linarith))
    have h2 : (k : ℝ) * Real.log 2 ≤ Real.log (Diam / d₀) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
    have h3 : 1 / 2 ≤ Real.log 2 := by
      have := Real.one_sub_inv_le_log_of_pos (x := 2) two_pos
      norm_num at this ⊢
      linarith
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (sum_meshKernel_le_of_lt hd₀ hsep hL i).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  push_cast
  linarith

/-- **The mesh kernel in the drop system.** Let the points `x i` be at mutual distance at least
`d₀ > 0` and at distance at most `Diam ≥ d₀` from each other, and let `C` be their mesh kernel.
If `|σ i| ≤ 1`, `a ≤ 1 + K i i σ i` with `a > 0`, `|K i j| ≤ P C i j` for `i ≠ j` with `P ≥ 0`,
and `2 P ρ ≤ a` for `ρ = meshBound n d₀ Diam`, then the hypotheses `IsDropSystemBound` hold with
the kernel `C` and the bound `ρ`. -/
theorem isDropSystemBound_meshKernel {K : ι → ι → ℝ} {σ : ι → ℝ} {Diam a P : ℝ}
    (hd₀ : 0 < d₀) (hsep : ∀ i j, i ≠ j → d₀ ≤ dist (x i) (x j))
    (hdiam : ∀ i j, dist (x i) (x j) ≤ Diam) (hd₀D : d₀ ≤ Diam) (ha : 0 < a) (hP : 0 ≤ P)
    (hσ : ∀ i, |σ i| ≤ 1) (hdiag : ∀ i, a ≤ 1 + K i i * σ i)
    (hoff : ∀ i j, i ≠ j → |K i j| ≤ P * meshKernel x d₀ (finrank ℝ E) i j)
    (hsmall : 2 * P * meshBound (finrank ℝ E) d₀ Diam ≤ a) :
    IsDropSystemBound K σ (meshKernel x d₀ (finrank ℝ E)) a P
      (meshBound (finrank ℝ E) d₀ Diam) := by
  set n := finrank ℝ E
  set R := 6 ^ n * (2 + 2 * Real.log (Diam / d₀)) / d₀ ^ n with hR
  have hrow : ∀ i, ∑ j, meshKernel x d₀ n i j ≤ R := sum_meshKernel_le hd₀ hsep hdiam hd₀D
  have hR0 : 0 ≤ R := by
    have : 0 ≤ Real.log (Diam / d₀) := Real.log_nonneg ((one_le_div hd₀).2 hd₀D)
    positivity
  have hρ : meshBound n d₀ Diam = 2 ^ n * (2 * R) := by
    rw [meshBound, hR, pow_succ]
    ring
  refine ⟨ha, hP, hσ, hdiag, hoff, meshKernel_nonneg hd₀.le, fun i => ?_, fun i j => ?_, hsmall⟩
  · rw [hρ]
    refine (hrow i).trans ?_
    have : 1 ≤ (2 : ℝ) ^ n * 2 := by
      have := one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two
      linarith
    nlinarith
  · rw [hρ]
    exact sum_meshKernel_mul_le hd₀ hrow i j

end Packing

end SandpileBall
