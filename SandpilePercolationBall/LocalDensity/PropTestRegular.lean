import SandpilePercolationBall.LocalDensity.PropTestBorel
import SandpilePercolationBall.LocalDensity.PropTestInputs

/-!
# Regularity at all starts

S4(a) of the blueprint (source l.764): almost surely, for `n` large, regularity at the scale
`D = listScale R s₀` of the lists, `R = n^{1/d}`, holds about every start `o'` of the cube
`Q_{⌈c R⌉}(0)`. Regularity fails with probability at most `exp(-(log D)^8)` about each start, there
are `O(R^d) = O(n)` starts, and `(log D)^8 ≥ 0.75^8 (log R)^{4.896}`; so the expected number of
failures at scale `n` is at most `n^{-2}` for `n` large, and Borel–Cantelli concludes.

## Main statements

* `eventually_card_mul_exp_le`: the numeric bound `(2⌈c R⌉ + 1)^d e^{-(log D)^8} ≤ n^{-2}`.
* `ae_eventually_regular`: regularity at all starts, almost surely for `n` large.
-/

open MeasureTheory Filter Topology Finset

namespace SandpileBall

variable {d : ℕ}

/-- The numeric core: `K L + K ≤ M` when `M ≥ L^4 / 10` and `L ≥ 10 (K + 1)`, `L ≥ 1`. -/
theorem le_of_log_le_quartic {L M K : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K) (hLK : 10 * (K + 1) ≤ L)
    (hM : L ^ 4 / 10 ≤ M) : K * L + K ≤ M := by
  have hL0 : 0 ≤ L := by linarith
  have h₁ : L ≤ L ^ 3 := by
    calc L = L * 1 * 1 := by ring
      _ ≤ L * L * L := by gcongr
      _ = L ^ 3 := by ring
  have h₂ : 10 * (K + 1) * L ^ 3 ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right hLK (by positivity)
  have h₃ : (K + 1) * L ≤ (K + 1) * L ^ 3 := mul_le_mul_of_nonneg_left h₁ (by linarith)
  have h₄ : L * L ^ 3 = L ^ 4 := by ring
  have h₅ : K ≤ K * L := le_mul_of_one_le_right hK hL
  nlinarith

/-- **The numeric bound.** For `n` large, with `R = n^{1/d}` and `D = listScale R s₀`,
`(2⌈c R⌉ + 1)^d e^{-(log D)^8} ≤ n^{-2}`. -/
theorem eventually_card_mul_exp_le (hd : 1 ≤ d) {s₀ : ℕ} (hs₀ : 1 ≤ s₀) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ((2 * ⌈c * scale d n⌉₊ + 1 : ℕ) : ℝ) ^ d *
      Real.exp (-Real.log (listScale (scale d n) s₀) ^ 8) ≤ ((n : ℝ) ^ 2)⁻¹ := by
  have hR : Tendsto (fun n : ℕ => scale d n) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / d)).comp tendsto_natCast_atTop_atTop
  set K : ℝ := d * Real.log (2 * |c| + 3) + 3 * d
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log (2 * |c| + 3) := Real.log_nonneg (by linarith [abs_nonneg c])
    positivity
  filter_upwards [hR.eventually (eventually_isLargeRadius s₀),
    (Real.tendsto_log_atTop.comp hR).eventually_ge_atTop (10 * (K + 1)),
    eventually_gt_atTop 0] with n hn hLK hn0
  set R := scale d n
  set L := Real.log R
  set D := listScale R s₀
  have hL1 : 1 ≤ L := hn.1
  obtain ⟨-, -, -, hD, -⟩ := listParams_bounds hs₀ hn
  have hR1 : 1 ≤ R := by
    by_contra h
    have hR0 : 0 < R := by
      simp only [R, scale]
      exact Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
    have : L ≤ 0 := Real.log_nonpos hR0.le (by linarith)
    linarith
  have hR0 : 0 < R := by linarith
  -- `R^d = n`
  have hRd : R ^ d = n := by
    simp only [R, scale]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (1 : ℝ) / d * d = 1 := by
      have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      field_simp
    rw [this, Real.rpow_one]
  -- the number of starts
  have hcard : ((2 * ⌈c * R⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * |c| + 3) * R := by
    have h₁ : (⌈c * R⌉₊ : ℝ) ≤ |c| * R + 1 := by
      rcases le_or_gt (c * R) 0 with h | h
      · rw [Nat.ceil_eq_zero.2 h, Nat.cast_zero]
        positivity
      · have := Nat.ceil_lt_add_one h.le
        have : c * R ≤ |c| * R := mul_le_mul_of_nonneg_right (le_abs_self c) hR0.le
        linarith
    push_cast
    nlinarith [abs_nonneg c]
  -- `(log D)^8 ≥ L^4 / 10`
  have hlogD : L ^ 4 / 10 ≤ Real.log D ^ 8 := by
    have hL0 : 0 ≤ L := by linarith
    have h₁ : (0.75 * L ^ (0.612 : ℝ)) ^ 8 ≤ Real.log D ^ 8 :=
      pow_le_pow_left₀ (by positivity) hD 8
    have h₂ : (L ^ (0.612 : ℝ)) ^ 8 = L ^ (4.896 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    have h₃ : L ^ (4 : ℝ) ≤ L ^ (4.896 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h₄ : L ^ (4 : ℝ) = L ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [mul_pow, h₂] at h₁
    have h₅ : (1 : ℝ) / 10 ≤ 0.75 ^ 8 := by norm_num
    have h₆ : L ^ 4 / 10 ≤ 0.75 ^ 8 * L ^ (4.896 : ℝ) := by
      rw [← h₄]
      have := mul_le_mul h₅ h₃ (by positivity) (by norm_num)
      linarith
    linarith
  have hkey := le_of_log_le_quartic hL1 hK hLK hlogD
  -- conclude in logarithmic form
  have hpos : (0 : ℝ) < ((2 * ⌈c * R⌉₊ + 1 : ℕ) : ℝ) := by positivity
  have hlogcard : Real.log (((2 * ⌈c * R⌉₊ + 1 : ℕ) : ℝ)) ≤ Real.log (2 * |c| + 3) + L := by
    rw [← Real.log_mul (by positivity) hR0.ne']
    exact Real.log_le_log hpos hcard
  have hexp : ((2 * ⌈c * R⌉₊ + 1 : ℕ) : ℝ) ^ d * Real.exp (-Real.log D ^ 8) ≤
      Real.exp (-(2 * d * L)) := by
    rw [← Real.exp_log (pow_pos hpos d), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_pow]
    have h₁ := mul_le_mul_of_nonneg_left hlogcard (Nat.cast_nonneg d)
    have hlog3 : 0 ≤ Real.log (2 * |c| + 3) := Real.log_nonneg (by linarith [abs_nonneg c])
    have h₂ : 0 ≤ (d : ℝ) * Real.log (2 * |c| + 3) * L := by
      have : (0 : ℝ) ≤ L := by linarith
      positivity
    have h₃ : K * L = (d : ℝ) * Real.log (2 * |c| + 3) * L + 3 * d * L := by
      simp only [K]
      ring
    have h₄ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hdL : Real.exp (d * L) = n := by
    rw [show (d : ℝ) * L = Real.log (R ^ d) by rw [Real.log_pow], Real.exp_log (pow_pos hR0 d),
      hRd]
  have hn2 : Real.exp (-(2 * d * L)) = ((n : ℝ) ^ 2)⁻¹ := by
    rw [Real.exp_neg, show 2 * (d : ℝ) * L = d * L + d * L by ring, Real.exp_add, hdL, sq]
  rw [← hn2]
  exact hexp

/-- **Regularity at all starts** (S4(a)). Almost surely, for `n` large, every start `o'` of the
cube `Q_{⌈c R⌉}(0)`, `R = n^{1/d}`, is regular at the scale `D = listScale R s₀`. -/
theorem ae_eventually_regular (hd : 1 ≤ d) {p : unitInterval}
    {Reg : ℕ → Site d → Set (Config d)} (hreg : RegularityInput d p Reg) {s₀ : ℕ}
    (hs₀ : 1 ≤ s₀) (c : ℝ) :
    ∀ᵐ ω ∂percolation d p, ∀ᶠ n : ℕ in atTop,
      ∀ o' ∈ siteCubeAt 0 ⌈c * scale d n⌉₊, ω ∈ Reg (listScale (scale d n) s₀) o' := by
  have hD : Tendsto (fun n : ℕ => listScale (scale d n) s₀) atTop atTop :=
    tendsto_atTop.2 fun D₀ => eventually_le_listScale_scale hd hs₀ D₀
  have hbound : ∀ᶠ n : ℕ in atTop, ∑ o' ∈ siteCubeAt 0 ⌈c * scale d n⌉₊,
      (percolation d p).real (Reg (listScale (scale d n) s₀) o')ᶜ ≤ ((n : ℝ) ^ 2)⁻¹ := by
    filter_upwards [hD.eventually hreg.measureReal_compl_le,
      eventually_card_mul_exp_le hd hs₀ c] with n hn hnum
    refine (Finset.sum_le_sum fun o' _ => hn o').trans ?_
    rw [Finset.sum_const, card_siteCubeAt, nsmul_eq_mul]
    push_cast at hnum ⊢
    exact hnum
  filter_upwards [ae_eventually_forall_notMem (fun n => siteCubeAt 0 ⌈c * scale d n⌉₊)
    (fun n o' => (Reg (listScale (scale d n) s₀) o')ᶜ) hbound] with ω hω
  filter_upwards [hω] with n hn o' ho'
  simpa using hn o' ho'

end SandpileBall
