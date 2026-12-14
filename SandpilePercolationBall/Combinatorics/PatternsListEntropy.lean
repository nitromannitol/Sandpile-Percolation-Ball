import SandpilePercolationBall.Combinatorics.PatternsList
import SandpilePercolationBall.Combinatorics.PatternsEntropy

/-!
# The entropy of labelled lists

The gaps of a pattern are designed so that the sum of the logarithms of the gaps, in units of
the spacing `b₀`, is linear in the number of positions. With
`patternGapProd s₀ b₀ j = ∏_{a < s - 1} (1 + (p_{a+1} - p_a) / b₀)` over the consecutive
positions `p_a` of the pattern of size `s = 2^j s₀`:

* at the initial size the product is `2^{s₀ - 1}`;
* a merge of size `s' = 2 s` squares the product and multiplies it by the factor of the gap
  between the halves, at most `exp (2 + s' ^ 0.9)`;
* hence `patternGapProd s₀ b₀ j ≤ exp (41 s - 40 s ^ 0.9)` (`patternGapProd_le`), since
  `41 · 2 ^ 0.9 + 2 ≤ 80` replaces the summation of `∑_j (2^j s₀) ^ (-0.1)`.

A list of `n` copies at scale `D = ⌈exp (1.5 s ^ 0.9)⌉` adds one gap of length at most `20 D` per
copy, so its gap product is at most `(42 e^{43})^{s n}` (`gapProd_listPos_le`).

Combined with `card_labelledLists_le`, the number of labelled lists (a translation in `T`, a set
of selected positions, slopes `k_z ∈ [-M, M]^d` with
`|k_z - k_y| ≤ Λ (|z - y| + m) / m` coordinatewise) is at most
`#T (2M+1)^d exp (C₃ N)`, `C₃ = log (2 ((2 Λ K + 1) 42 e^{43})^d)` depending only on `Λ`, `K`,
`d`, where the spacing is `b₀ = K m` (`card_labelledLists_listPositionsOf_le`). With `#T ≤ τ R^d`
and `M ≤ μ R` this is `τ (2μ+1)^d R^{2d} exp (C₃ N)` (`card_labelledLists_le_rpow`).
-/

namespace SandpileBall

open Finset Real

variable {d s₀ b₀ : ℕ}

/-! ### The gap product of a pattern -/

/-- The product of the gap factors `1 + (p_{a+1} - p_a) / b₀` over the consecutive positions of
the pattern of size `2^j s₀`. -/
noncomputable def patternGapProd (s₀ b₀ j : ℕ) : ℝ :=
  gapProd (patternPos s₀ b₀ j) b₀ (2 ^ j * s₀ - 1)

theorem one_le_gapFactor_patternPos (hs₀ : 1 ≤ s₀) {j a : ℕ} (ha : a + 1 < 2 ^ j * s₀) :
    1 ≤ gapFactor (patternPos s₀ b₀ j) b₀ a := by
  have h := patternPos_add_le (b₀ := b₀) hs₀ j a (a + 1) (Nat.lt_succ_self a) ha
  have h' : (0 : ℝ) ≤ ((patternPos s₀ b₀ j (a + 1) - patternPos s₀ b₀ j a : ℤ) : ℝ) := by
    exact_mod_cast (by linarith [(by positivity : (0 : ℤ) ≤ b₀)] :
      (0 : ℤ) ≤ patternPos s₀ b₀ j (a + 1) - patternPos s₀ b₀ j a)
  unfold gapFactor
  linarith [div_nonneg h' (Nat.cast_nonneg (α := ℝ) b₀)]

theorem one_le_patternGapProd (hs₀ : 1 ≤ s₀) (j : ℕ) : 1 ≤ patternGapProd s₀ b₀ j := by
  unfold patternGapProd gapProd
  exact one_le_prod₀ fun a ha => one_le_gapFactor_patternPos hs₀ (by
    have := mem_range.1 ha; omega)

theorem patternGapProd_zero (hb₀ : 1 ≤ b₀) : patternGapProd s₀ b₀ 0 = 2 ^ (s₀ - 1) := by
  have hb : (b₀ : ℝ) ≠ 0 := by positivity
  have h2 : ∀ a ∈ range (s₀ - 1), gapFactor (patternPos s₀ b₀ 0) b₀ a = 2 := fun a _ => by
    simp only [gapFactor, patternPos]
    push_cast
    field_simp
    ring
  rw [patternGapProd, gapProd, pow_zero, one_mul, prod_congr rfl h2, prod_const, card_range]

/-- **Merging.** The gap product of the pattern of size `2^{j+1} s₀` is the square of that of
size `2^j s₀` times the factor `1 + (patternShift - patternSpan) / b₀` of the middle gap. -/
theorem patternGapProd_succ (hs₀ : 1 ≤ s₀) (j : ℕ) :
    patternGapProd s₀ b₀ (j + 1) = patternGapProd s₀ b₀ j *
      (1 + ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀) *
        patternGapProd s₀ b₀ j := by
  set n := 2 ^ j * s₀ with hn
  have hn1 : 1 ≤ n := one_le_two_pow_mul hs₀ j
  have hlen : 2 ^ (j + 1) * s₀ - 1 = (n - 1) + ((n - 1) + 1) := by
    rw [two_pow_succ_mul, ← hn]; omega
  have h1 : ∀ t ∈ range (n - 1), gapFactor (patternPos s₀ b₀ (j + 1)) b₀ t =
      gapFactor (patternPos s₀ b₀ j) b₀ t := by
    intro t ht
    have ht' := mem_range.1 ht
    simp only [gapFactor]
    rw [patternPos_succ_of_lt (by omega), patternPos_succ_of_lt (by omega)]
  have h2 : ∀ t ∈ range (n - 1), gapFactor (patternPos s₀ b₀ (j + 1)) b₀ (n - 1 + (t + 1)) =
      gapFactor (patternPos s₀ b₀ j) b₀ t := by
    intro t ht
    have ht' := mem_range.1 ht
    simp only [gapFactor]
    rw [patternPos_succ_of_le (by omega), patternPos_succ_of_le (by omega),
      show n - 1 + (t + 1) + 1 - 2 ^ j * s₀ = t + 1 by omega,
      show n - 1 + (t + 1) - 2 ^ j * s₀ = t by omega]
    congr 3
    ring
  have h3 : gapFactor (patternPos s₀ b₀ (j + 1)) b₀ (n - 1 + 0) =
      1 + ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀ := by
    simp only [gapFactor]
    rw [patternPos_succ_of_le (by omega), patternPos_succ_of_lt (by omega),
      show n - 1 + 0 + 1 - 2 ^ j * s₀ = 0 by omega, patternPos_zero hs₀,
      show n - 1 + 0 = 2 ^ j * s₀ - 1 by omega, patternPos_last hs₀]
    congr 3
    ring
  rw [patternGapProd, gapProd, hlen, prod_range_add, prod_range_succ', prod_congr rfl h1,
    prod_congr rfl h2, h3, patternGapProd, gapProd, ← hn]
  ring

/-- The factor of the middle gap at a merge of size `s'` is at most `exp (2 + s' ^ 0.9)`. -/
theorem middle_gap_factor_le (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (j : ℕ) :
    1 + ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀ ≤
      exp (2 + ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) := by
  have hb : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
  have hspan : (0 : ℝ) ≤ patternSpan s₀ b₀ j := by exact_mod_cast patternSpan_nonneg hs₀ j
  have hshift : ((patternShift s₀ b₀ j : ℤ) : ℝ) / b₀ = patternGap (2 ^ (j + 1) * s₀) := by
    simp only [patternShift]; push_cast; field_simp
  have hg := patternGap_lt (2 ^ (j + 1) * s₀)
  have hle : ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀ ≤
      ((patternShift s₀ b₀ j : ℤ) : ℝ) / b₀ := by
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  have he2 : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  rw [exp_add]
  set y := ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)
  have hey : 1 ≤ exp y := one_le_exp (by positivity)
  have hprod : 3 * exp y ≤ exp 2 * exp y := mul_le_mul_of_nonneg_right he2 (exp_pos _).le
  linarith

/-- **The gap product of a pattern.** For the pattern of size `s = 2^j s₀`,
`patternGapProd s₀ b₀ j ≤ exp (41 s - 40 s ^ 0.9)`. -/
theorem patternGapProd_le (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) :
    ∀ j, patternGapProd s₀ b₀ j ≤
      exp (41 * ((2 ^ j * s₀ : ℕ) : ℝ) - 40 * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ))
  | 0 => by
    rw [patternGapProd_zero hb₀]
    have hs : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
    have hx := rpow_nine_tenths_le_self hs
    have h2 : (2 : ℝ) ^ (s₀ - 1) ≤ exp ((s₀ - 1 : ℕ) : ℝ) := by
      rw [← mul_one ((s₀ - 1 : ℕ) : ℝ), exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    refine h2.trans (exp_le_exp.2 ?_)
    simp only [pow_zero, one_mul]
    push_cast [Nat.cast_sub hs₀]
    linarith
  | j + 1 => by
    have ih := patternGapProd_le hs₀ hb₀ j
    have hP := one_le_patternGapProd (b₀ := b₀) hs₀ j
    have hX := middle_gap_factor_le hs₀ hb₀ j
    have hX0 : 0 ≤ 1 + ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀ := by
      have := patternSpan_add_le_patternShift (b₀ := b₀) hs₀ j
      have h' : (0 : ℝ) ≤ ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) := by
        exact_mod_cast (by linarith [(by positivity : (0 : ℤ) ≤ b₀)] :
          (0 : ℤ) ≤ patternShift s₀ b₀ j - patternSpan s₀ b₀ j)
      linarith [div_nonneg h' (Nat.cast_nonneg (α := ℝ) b₀)]
    set s := ((2 ^ j * s₀ : ℕ) : ℝ)
    set x := s ^ (0.9 : ℝ)
    have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (one_le_two_pow_mul hs₀ j)
    have hx1 : 1 ≤ x := Real.one_le_rpow hs1 (by norm_num)
    have hs' : ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) = 2 * s := by
      simp only [s]; rw [two_pow_succ_mul]; push_cast; ring
    have hy : ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) = 2 ^ (0.9 : ℝ) * x := by
      rw [hs']; exact two_mul_rpow_nine_tenths (by positivity)
    have hy' : 2 ^ (0.9 : ℝ) * x ≤ 1.9 * x :=
      mul_le_mul_of_nonneg_right two_rpow_nine_tenths_bounds.2 (by positivity)
    rw [patternGapProd_succ hs₀, hy, hs']
    rw [hy] at hX
    calc patternGapProd s₀ b₀ j *
          (1 + ((patternShift s₀ b₀ j - patternSpan s₀ b₀ j : ℤ) : ℝ) / b₀) *
          patternGapProd s₀ b₀ j
        ≤ exp (41 * s - 40 * x) * exp (2 + 2 ^ (0.9 : ℝ) * x) * exp (41 * s - 40 * x) :=
          mul_le_mul (mul_le_mul ih hX hX0 (exp_pos _).le) ih (by linarith)
            (by positivity)
      _ = exp (82 * s - 80 * x + 2 + 2 ^ (0.9 : ℝ) * x) := by
          rw [← exp_add, ← exp_add]; ring_nf
      _ ≤ exp (41 * (2 * s) - 40 * (2 ^ (0.9 : ℝ) * x)) := exp_le_exp.2 (by linarith)

/-! ### The gap product of a list -/

/-- The gap factor of a list at index `t` is at most the factor `φ (t % s)`, where `φ a` is the
gap factor of the pattern at `a` for `a + 1 < s`, and `1 + 20 D / b₀` at the last index. -/
theorem gapFactor_listPos_le (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) {j D : ℕ} (t : ℕ) :
    gapFactor (listPos s₀ b₀ j D) b₀ t ≤
      if t % (2 ^ j * s₀) + 1 < 2 ^ j * s₀ then
        gapFactor (patternPos s₀ b₀ j) b₀ (t % (2 ^ j * s₀))
      else 1 + 20 * D / (b₀ : ℝ) := by
  set s := 2 ^ j * s₀ with hs
  have hs0 : 0 < s := one_le_two_pow_mul hs₀ j
  have hb : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
  have hdm := Nat.div_add_mod t s
  have hr := Nat.mod_lt t hs0
  split_ifs with h
  · have hq : (t + 1) / s = t / s ∧ (t + 1) % s = t % s + 1 :=
      (Nat.div_mod_unique hs0).2 ⟨by omega, h⟩
    apply le_of_eq
    simp only [gapFactor, listPos, ← hs, hq.1, hq.2]
    congr 3
    ring
  · have hq : (t + 1) / s = t / s + 1 ∧ (t + 1) % s = 0 :=
      (Nat.div_mod_unique hs0).2 ⟨by rw [Nat.mul_succ]; omega, hs0⟩
    have hlast : t % s = 2 ^ j * s₀ - 1 := by omega
    have hspan := patternSpan_nonneg (b₀ := b₀) hs₀ j
    have hlast' : patternPos s₀ b₀ j (t % s) = patternSpan s₀ b₀ j := by
      rw [hlast]; exact patternPos_last hs₀ j
    simp only [gapFactor, listPos, ← hs, hq.1, hq.2, hlast', patternPos_zero hs₀]
    have hdiff : (((0 + 20 * D * ((t / s + 1 : ℕ) : ℤ)) -
        (patternSpan s₀ b₀ j + 20 * D * ((t / s : ℕ) : ℤ)) : ℤ) : ℝ) ≤ 20 * D := by
      push_cast
      have : (0 : ℝ) ≤ patternSpan s₀ b₀ j := by exact_mod_cast hspan
      linarith
    linarith [div_le_div_of_nonneg_right hdiff hb.le]

/-- `∏_{t < s n} φ (t % s) = (∏_{a < s} φ a) ^ n`. -/
theorem prod_range_mul_mod (φ : ℕ → ℝ) (s : ℕ) :
    ∀ n, ∏ t ∈ range (s * n), φ (t % s) = (∏ a ∈ range s, φ a) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, prod_range_add, prod_range_mul_mod φ s n, pow_succ]
    congr 1
    refine prod_congr rfl fun a ha => ?_
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.1 ha)]

/-- **The gap product of a list.** For a list of `n` copies of the pattern of size
`s = 2^j s₀` with left endpoints `20 D` apart, the gap product over its `s n` indices is at most
`(patternGapProd s₀ b₀ j · (1 + 20 D / b₀)) ^ n`. -/
theorem gapProd_listPos_le_pow (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) {j D : ℕ}
    (hD : 4 * patternSpan s₀ b₀ j ≤ D) (hbD : 16 * b₀ ≤ D) (n : ℕ) :
    gapProd (listPos s₀ b₀ j D) b₀ (2 ^ j * s₀ * n) ≤
      (patternGapProd s₀ b₀ j * (1 + 20 * D / (b₀ : ℝ))) ^ n := by
  set s := 2 ^ j * s₀ with hs
  have hs0 : 1 ≤ s := one_le_two_pow_mul hs₀ j
  have hmono : Monotone (listPos s₀ b₀ j D) := (listPos_strictMono hs₀ hb₀ hD hbD).monotone
  have hb : (0 : ℝ) < b₀ := by exact_mod_cast hb₀
  set φ : ℕ → ℝ := fun a => if a + 1 < s then gapFactor (patternPos s₀ b₀ j) b₀ a
    else 1 + 20 * D / (b₀ : ℝ)
  have hφ : ∏ a ∈ range s, φ a = patternGapProd s₀ b₀ j * (1 + 20 * D / (b₀ : ℝ)) := by
    have hs' : s = (s - 1) + 1 := by omega
    rw [hs', prod_range_succ]
    congr 1
    · unfold patternGapProd gapProd
      rw [← hs]
      refine prod_congr rfl fun a ha => ?_
      have : a + 1 < s := by have := mem_range.1 ha; omega
      simp only [φ, this, ↓reduceIte]
    · have : ¬ (s - 1 + 1 < s) := by omega
      simp only [φ, this, ↓reduceIte]
  rw [gapProd, ← hφ, ← prod_range_mul_mod φ s n]
  refine prod_le_prod₀ (fun t _ => ?_) fun t _ => gapFactor_listPos_le hs₀ hb₀ t
  have := gap_div_nonneg hmono hb (Nat.le_succ t)
  simp only [gapFactor]
  linarith

/-- `42 e^{43}`, the base of the bound on the gap product of a list. -/
noncomputable def listGapBase : ℝ := 42 * exp 43

/-- **The gap product of a list at its scale.** For a list of `n` copies of the pattern of size
`s = 2^j s₀` at the scale `D = ⌈exp (1.5 s ^ 0.9)⌉`, the gap product over the `N = s n`
indices is at most `(42 e^{43}) ^ N`. -/
theorem gapProd_listPos_le (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j n : ℕ) :
    gapProd (listPos s₀ b₀ j (copyScale (2 ^ j * s₀))) b₀ (2 ^ j * s₀ * n) ≤
      listGapBase ^ (2 ^ j * s₀ * n) := by
  have hs₀ := h.one_le hb₀
  set D := copyScale (2 ^ j * s₀)
  set s : ℝ := ((2 ^ j * s₀ : ℕ) : ℝ) with hs
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 (one_le_two_pow_mul hs₀ j)
  have hb : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
  have hP := patternGapProd_le hs₀ hb₀ j
  have hP1 := one_le_patternGapProd (b₀ := b₀) hs₀ j
  have hx := rpow_nine_tenths_le_self hs1
  have hx0 : 0 ≤ s ^ (0.9 : ℝ) := by positivity
  have hDlt : (D : ℝ) < exp (1.5 * s ^ (0.9 : ℝ)) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hD1 : (1 : ℝ) ≤ D := (one_le_exp (by positivity)).trans (Nat.le_ceil _)
  have he1 : 1 ≤ exp (1.5 * s ^ (0.9 : ℝ)) := one_le_exp (by positivity)
  have hfac : 1 + 20 * D / (b₀ : ℝ) ≤ 42 * exp (2 * s) := by
    have h1 : 20 * (D : ℝ) / b₀ ≤ 20 * D := div_le_self (by positivity) hb
    have h2 : exp (1.5 * s ^ (0.9 : ℝ)) ≤ exp (2 * s) := exp_le_exp.2 (by linarith)
    linarith
  have hcopy : patternGapProd s₀ b₀ j * (1 + 20 * D / (b₀ : ℝ)) ≤ listGapBase ^ (2 ^ j * s₀) := by
    have hP' : patternGapProd s₀ b₀ j ≤ exp (41 * s) := hP.trans (exp_le_exp.2 (by linarith))
    calc patternGapProd s₀ b₀ j * (1 + 20 * D / (b₀ : ℝ)) ≤ exp (41 * s) * (42 * exp (2 * s)) :=
          mul_le_mul hP' hfac (by positivity) (exp_pos _).le
      _ = 42 * exp ((2 ^ j * s₀ : ℕ) * 43) := by
          rw [show ((2 ^ j * s₀ : ℕ) : ℝ) * 43 = 41 * s + 2 * s by rw [hs]; ring, exp_add]; ring
      _ ≤ 42 ^ (2 ^ j * s₀) * exp 43 ^ (2 ^ j * s₀) := by
          rw [exp_nat_mul]
          exact mul_le_mul_of_nonneg_right
            (le_self_pow₀ (by norm_num) (by have := one_le_two_pow_mul hs₀ j; omega))
            (by positivity)
      _ = listGapBase ^ (2 ^ j * s₀) := by rw [listGapBase, mul_pow]
  calc gapProd (listPos s₀ b₀ j D) b₀ (2 ^ j * s₀ * n)
      ≤ (patternGapProd s₀ b₀ j * (1 + 20 * D / (b₀ : ℝ))) ^ n :=
        gapProd_listPos_le_pow hs₀ hb₀ (four_mul_patternSpan_le_copyScale hb₀ h j)
          (sixteen_mul_le_copyScale hb₀ h j) n
    _ ≤ (listGapBase ^ (2 ^ j * s₀)) ^ n :=
        pow_le_pow_left₀ (by positivity) hcopy n
    _ = listGapBase ^ (2 ^ j * s₀ * n) := (pow_mul _ _ _).symm

end SandpileBall
