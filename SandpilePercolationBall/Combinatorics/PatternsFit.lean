import SandpilePercolationBall.Combinatorics.PatternsDef

/-!
# Diameters of the patterns at the scales of the moment estimates

For an initial size `s₀` large compared with the spacing `b₀` (`IsLargeBase s₀ b₀`):

* at the initial size, with `D = ⌈exp (s₀ ^ 0.78)⌉` (`baseScale s₀`), every position `p` of the
  pattern satisfies `0 ≤ p` and `4 p ≤ D`: the pattern lies in `Q_{D/4}` about its left endpoint
  (`patternPositions_base_fit`);
* at a merge of size `s = 2^{j+1} s₀`, with `D = ⌈exp (0.8 s ^ 0.9)⌉` (`mergeScale s`), each
  child lies in `Q_{D/4}` about its own left endpoint (`patternPositions_child_fit`), and the
  other child lies outside `Q_{4D}` about that endpoint: for positions `p, q` of the pattern of
  size `s / 2`, `4 D < patternShift s₀ b₀ j + q - p` (`patternPositions_sibling_far`);
* with `D = ⌈exp (1.5 s ^ 0.9)⌉` (`copyScale s`) at size `s = 2^j s₀`, the pattern lies in
  `Q_{D/4}` about its left endpoint and `16 b₀ ≤ D` (`four_mul_patternSpan_le_copyScale`,
  `sixteen_mul_le_copyScale`).

The last condition `2^{-0.9} < 0.8 < 1` of the merge step appears through `1.8 ≤ 2 ^ 0.9`.
-/

namespace SandpileBall

open Finset Real

variable {s₀ b₀ : ℕ}

/-- The scale `⌈exp (s₀ ^ 0.78)⌉` of the moment estimate at the initial size. -/
noncomputable def baseScale (s₀ : ℕ) : ℕ := ⌈exp ((s₀ : ℝ) ^ (0.78 : ℝ))⌉₊

/-- The scale `⌈exp (0.8 s ^ 0.9)⌉` of the moment estimate at a merge of size `s`. -/
noncomputable def mergeScale (s : ℕ) : ℕ := ⌈exp (0.8 * (s : ℝ) ^ (0.9 : ℝ))⌉₊

/-- The scale `⌈exp (1.5 s ^ 0.9)⌉` of the lists built from copies of size `s`. -/
noncomputable def copyScale (s : ℕ) : ℕ := ⌈exp (1.5 * (s : ℝ) ^ (0.9 : ℝ))⌉₊

theorem IsLargeBase.one_le (h : IsLargeBase s₀ b₀) (hb₀ : 1 ≤ b₀) : 1 ≤ s₀ := by
  have := h.1; omega

/-- The size condition holds at every size `2^j s₀`. -/
theorem IsLargeBase.le_rpow (h : IsLargeBase s₀ b₀) (j : ℕ) :
    16 + 3 * Real.log (16 * b₀) ≤ ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) := by
  refine h.2.trans (Real.rpow_le_rpow (by positivity) ?_ (by norm_num))
  exact_mod_cast Nat.le_mul_of_pos_left s₀ (by positivity)

theorem rpow_two_pow_succ_mul (j s₀ : ℕ) :
    ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) =
      2 ^ (0.9 : ℝ) * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) := by
  rw [two_pow_succ_mul]
  push_cast
  exact two_mul_rpow_nine_tenths (by positivity)

/-! ### The initial size -/

/-- `4 b₀ s₀ ≤ exp (s₀ ^ 0.78)` when `24 b₀ ≤ s₀`. -/
theorem four_mul_le_exp_rpow (hb : 24 * b₀ ≤ s₀) (hs₀ : 1 ≤ s₀) :
    (4 * b₀ * s₀ : ℝ) ≤ exp ((s₀ : ℝ) ^ (0.78 : ℝ)) := by
  have hs : (1 : ℝ) ≤ s₀ := by exact_mod_cast hs₀
  have hb' : (24 * b₀ : ℝ) ≤ s₀ := by exact_mod_cast hb
  have h3 := pow_div_factorial_le_exp (x := (s₀ : ℝ) ^ (0.78 : ℝ)) (by positivity) 3
  have hpow : (s₀ : ℝ) ^ 2 ≤ ((s₀ : ℝ) ^ (0.78 : ℝ)) ^ 3 := by
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hsq : (s₀ : ℝ) * (24 * b₀) ≤ (s₀ : ℝ) ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hb' (by positivity)
  simp only [Nat.factorial] at h3
  norm_num at h3
  linarith

/-- **The initial pattern at its scale.** With `D = ⌈exp (s₀ ^ 0.78)⌉`, every position `p` of the
pattern of size `s₀` satisfies `0 ≤ p` and `4 p ≤ D`. -/
theorem patternPositions_base_fit (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) :
    ∀ p ∈ patternPositions s₀ b₀ 0, 0 ≤ p ∧ 4 * p ≤ baseScale s₀ := by
  intro p hp
  have hs₀ := h.one_le hb₀
  obtain ⟨hp0, hp1⟩ := mem_Icc_of_mem_patternPositions hs₀ hp
  refine ⟨hp0, ?_⟩
  have hspan : patternSpan s₀ b₀ 0 ≤ (b₀ : ℤ) * s₀ := by
    simp only [patternSpan, patternLength]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hr : (4 * b₀ * s₀ : ℝ) ≤ baseScale s₀ :=
    (four_mul_le_exp_rpow h.1 hs₀).trans (Nat.le_ceil _)
  have hz : (4 * b₀ * s₀ : ℤ) ≤ baseScale s₀ := by exact_mod_cast hr
  linarith

/-! ### Merges -/

/-- The core inequality of the merge step: for `b ≥ 1`, `x ≥ 16` and `y ≥ 1.8 x`,
`4 e^{0.8 y} + 4 + 4 b e^x < b e^y`. -/
theorem merge_core {b x y : ℝ} (hb : 1 ≤ b) (hx : 16 ≤ x) (hy : 1.8 * x ≤ y) :
    4 * exp (0.8 * y) + 4 + 4 * b * exp x < b * exp y := by
  have e1 : exp y = exp (0.8 * y) * exp (0.2 * y) := by rw [← exp_add]; ring_nf
  have e2 : exp y = exp x * exp (y - x) := by rw [← exp_add]; ring_nf
  have h1 : 16 ≤ exp (0.2 * y) := sixteen_le_exp (by linarith)
  have h2 : 16 ≤ exp (y - x) := sixteen_le_exp (by linarith)
  have hA : 16 * exp (0.8 * y) ≤ exp y := by
    rw [e1, mul_comm]; exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  have hB : 16 * exp x ≤ exp y := by
    rw [e2, mul_comm]; exact mul_le_mul_of_nonneg_left h2 (exp_pos _).le
  have hA' : exp y ≤ b * exp y := le_mul_of_one_le_left (exp_pos _).le hb
  have hB' : b * (16 * exp x) ≤ b * exp y := mul_le_mul_of_nonneg_left hB (by linarith)
  have h3 : 1 ≤ exp (0.8 * y) := one_le_exp (by linarith)
  have h4 : 0 < b * exp x := mul_pos (by linarith) (exp_pos _)
  linarith

/-- **The child at its scale.** At the merge of size `s = 2^{j+1} s₀`, with
`D = ⌈exp (0.8 s ^ 0.9)⌉`, every position `p` of the pattern of size `s / 2` satisfies `0 ≤ p` and
`4 p ≤ D`. -/
theorem patternPositions_child_fit (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    ∀ p ∈ patternPositions s₀ b₀ j, 0 ≤ p ∧ 4 * p ≤ mergeScale (2 ^ (j + 1) * s₀) := by
  intro p hp
  have hs₀ := h.one_le hb₀
  obtain ⟨hp0, hp1⟩ := mem_Icc_of_mem_patternPositions hs₀ hp
  refine ⟨hp0, ?_⟩
  have hx := h.le_rpow j
  have hb : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
  have hspan := patternSpan_le (b₀ := b₀) hs₀ j
  have h16 := sixteen_mul_le_exp hb hx (c := 0.44) (by norm_num)
  have hy : 1.44 * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) ≤
      0.8 * ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ) := by
    rw [rpow_two_pow_succ_mul]
    have := mul_le_mul_of_nonneg_right two_rpow_nine_tenths_bounds.1
      (by positivity : (0 : ℝ) ≤ ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ))
    linarith
  set x := ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)
  have hr : (4 * patternSpan s₀ b₀ j : ℝ) ≤ mergeScale (2 ^ (j + 1) * s₀) := by
    calc (4 * patternSpan s₀ b₀ j : ℝ) ≤ exp x * (16 * b₀) := by linarith
      _ ≤ exp x * exp (0.44 * x) := mul_le_mul_of_nonneg_left h16 (exp_pos _).le
      _ = exp (1.44 * x) := by rw [← exp_add]; ring_nf
      _ ≤ exp (0.8 * ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) := exp_le_exp.2 hy
      _ ≤ _ := Nat.le_ceil _
  have hz : 4 * patternSpan s₀ b₀ j ≤ mergeScale (2 ^ (j + 1) * s₀) := by exact_mod_cast hr
  linarith

/-- At the merge of size `s = 2^{j+1} s₀`, with `D = ⌈exp (0.8 s ^ 0.9)⌉`,
`4 D + patternSpan s₀ b₀ j < patternShift s₀ b₀ j`. -/
theorem four_mul_mergeScale_add_lt (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    4 * (mergeScale (2 ^ (j + 1) * s₀) : ℤ) + patternSpan s₀ b₀ j < patternShift s₀ b₀ j := by
  have hs₀ := h.one_le hb₀
  have hx' := h.le_rpow j
  have hspan := patternSpan_le (b₀ := b₀) hs₀ j
  set x := ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)
  set y := ((2 ^ (j + 1) * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)
  have hx : 16 ≤ x := by
    have := hx'
    have : 0 ≤ Real.log (16 * b₀) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
      linarith)
    linarith
  have hy : 1.8 * x ≤ y := by
    simp only [y, rpow_two_pow_succ_mul]
    exact mul_le_mul_of_nonneg_right two_rpow_nine_tenths_bounds.1 (by positivity)
  have hb : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
  have hcore := merge_core hb hx hy
  have hD : (mergeScale (2 ^ (j + 1) * s₀) : ℝ) < exp (0.8 * y) + 1 :=
    Nat.ceil_lt_add_one (exp_pos _).le
  have hsh : b₀ * exp y ≤ (patternShift s₀ b₀ j : ℝ) := by
    simp only [patternShift]
    push_cast
    exact mul_le_mul_of_nonneg_left (exp_le_patternGap _) (by positivity)
  have hr : 4 * (mergeScale (2 ^ (j + 1) * s₀) : ℝ) + patternSpan s₀ b₀ j <
      patternShift s₀ b₀ j := by linarith
  exact_mod_cast hr

/-- **The sibling is far.** At the merge of size `s = 2^{j+1} s₀`, with
`D = ⌈exp (0.8 s ^ 0.9)⌉`, for positions `p, q` of the pattern of size `s / 2`,
`4 D < patternShift s₀ b₀ j + q - p`. Centred at the left endpoint of either child, every site of
the other child is therefore outside `Q_{4D}`. -/
theorem patternPositions_sibling_far (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    ∀ p ∈ patternPositions s₀ b₀ j, ∀ q ∈ patternPositions s₀ b₀ j,
      4 * (mergeScale (2 ^ (j + 1) * s₀) : ℤ) < patternShift s₀ b₀ j + q - p := by
  intro p hp q hq
  have hs₀ := h.one_le hb₀
  have h1 := (mem_Icc_of_mem_patternPositions hs₀ hp).2
  have h2 := (mem_Icc_of_mem_patternPositions hs₀ hq).1
  have := four_mul_mergeScale_add_lt hb₀ h j
  linarith

/-! ### Copies in a list -/

/-- With `D = ⌈exp (1.5 s ^ 0.9)⌉` at size `s = 2^j s₀`, `16 b₀ exp (s ^ 0.9) ≤ D`. -/
theorem sixteen_mul_exp_le_copyScale (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    16 * b₀ * exp (((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) ≤ copyScale (2 ^ j * s₀) := by
  have hb : (1 : ℝ) ≤ b₀ := by exact_mod_cast hb₀
  have h16 := sixteen_mul_le_exp hb (h.le_rpow j) (c := 0.5) (by norm_num)
  set x := ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)
  calc 16 * b₀ * exp x ≤ exp (0.5 * x) * exp x := mul_le_mul_of_nonneg_right h16 (exp_pos _).le
    _ = exp (1.5 * x) := by rw [← exp_add]; ring_nf
    _ ≤ _ := Nat.le_ceil _

/-- **A copy at the list scale.** With `D = ⌈exp (1.5 s ^ 0.9)⌉` at size `s = 2^j s₀`, the
right endpoint `L` of the pattern satisfies `4 L ≤ D`. -/
theorem four_mul_patternSpan_le_copyScale (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    4 * patternSpan s₀ b₀ j ≤ copyScale (2 ^ j * s₀) := by
  have hspan := patternSpan_le (b₀ := b₀) (h.one_le hb₀) j
  have hc := sixteen_mul_exp_le_copyScale hb₀ h j
  have hr : (4 * patternSpan s₀ b₀ j : ℝ) ≤ copyScale (2 ^ j * s₀) := by linarith
  exact_mod_cast hr

/-- With `D = ⌈exp (1.5 s ^ 0.9)⌉` at size `s = 2^j s₀`, `16 b₀ ≤ D`. -/
theorem sixteen_mul_le_copyScale (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (j : ℕ) :
    16 * b₀ ≤ copyScale (2 ^ j * s₀) := by
  have hc := sixteen_mul_exp_le_copyScale hb₀ h j
  have he := one_le_exp (x := ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) (by positivity)
  have hb : (0 : ℝ) ≤ 16 * b₀ := by positivity
  have hr : (16 * b₀ : ℝ) ≤ copyScale (2 ^ j * s₀) := by
    have := mul_le_mul_of_nonneg_left he hb
    linarith
  exact_mod_cast hr

end SandpileBall
