import SandpilePercolationBall.Combinatorics.PatternsGap

/-!
# Recursive patterns along an axis

Fix an initial size `s₀ ≥ 1` and a spacing `b₀`. The pattern of size `s₀` consists of the
positions `0, b₀, …, (s₀ - 1) b₀`. The pattern of size `2^{j+1} s₀` is the union of the pattern
of size `2^j s₀` and its translate by `patternShift s₀ b₀ j = b₀ ⌈exp ((2^{j+1} s₀) ^ 0.9)⌉`;
the exponent is taken at the size `2^{j+1} s₀` of the new pattern. All patterns have left
endpoint `0`.

The positions are listed in increasing order by `patternPos s₀ b₀ j : ℕ → ℤ` on the indices
`i < 2^j s₀`, and `patternPositions s₀ b₀ j` is the set of positions. The right endpoint is
`patternSpan s₀ b₀ j = b₀ (patternLength s₀ j - 1)`, where `patternLength s₀ 0 = s₀` and
`patternLength s₀ (j+1) = patternLength s₀ j + ⌈exp ((2^{j+1} s₀) ^ 0.9)⌉`.

## Main statements

* `SandpileBall.patternSpan_add_le_patternShift`: `patternSpan + b₀ ≤ patternShift`, so the
  two halves are separated by at least `b₀`.
* `SandpileBall.patternPos_add_le`, `SandpileBall.le_abs_sub_of_mem_patternPositions`:
  consecutive positions are at least `b₀` apart.
* `SandpileBall.card_patternPositions`: the pattern of size `2^j s₀` has `2^j s₀` positions.
* `SandpileBall.patternPositions_succ`, `SandpileBall.disjoint_patternPositions_shift`: the
  pattern of size `2^{j+1} s₀` is the disjoint union of two copies of size `2^j s₀`.
* `SandpileBall.patternSpan_le`: the right endpoint is at most `4 b₀ exp ((2^j s₀) ^ 0.9)`.
-/

namespace SandpileBall

open Finset Real

variable {s₀ b₀ : ℕ}

/-- The position of index `i` in the pattern of size `2^j s₀`. -/
noncomputable def patternPos (s₀ b₀ : ℕ) : ℕ → ℕ → ℤ
  | 0, i => (b₀ : ℤ) * i
  | j + 1, i => if i < 2 ^ j * s₀ then patternPos s₀ b₀ j i
      else patternPos s₀ b₀ j (i - 2 ^ j * s₀) + (b₀ : ℤ) * patternGap (2 ^ (j + 1) * s₀)

/-- The distance `b₀ ⌈exp ((2^{j+1} s₀) ^ 0.9)⌉` between the left endpoints of the two halves of
the pattern of size `2^{j+1} s₀`. -/
noncomputable def patternShift (s₀ b₀ j : ℕ) : ℤ := (b₀ : ℤ) * patternGap (2 ^ (j + 1) * s₀)

/-- The length of the pattern of size `2^j s₀` in units of `b₀`, counting the last site:
`patternLength s₀ 0 = s₀` and `patternLength s₀ (j+1) = patternLength s₀ j + ⌈e^{(2^{j+1}
s₀)^{0.9}}⌉`. -/
noncomputable def patternLength (s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | j + 1 => patternLength s₀ j + patternGap (2 ^ (j + 1) * s₀)

/-- The right endpoint `b₀ (patternLength s₀ j - 1)` of the pattern of size `2^j s₀`. -/
noncomputable def patternSpan (s₀ b₀ j : ℕ) : ℤ := (b₀ : ℤ) * ((patternLength s₀ j : ℤ) - 1)

/-- The positions of the pattern of size `2^j s₀` with left endpoint `0`. -/
noncomputable def patternPositions (s₀ b₀ j : ℕ) : Finset ℤ :=
  (range (2 ^ j * s₀)).image (patternPos s₀ b₀ j)

theorem patternPos_succ_of_lt {j i : ℕ} (hi : i < 2 ^ j * s₀) :
    patternPos s₀ b₀ (j + 1) i = patternPos s₀ b₀ j i := by
  simp only [patternPos, hi, ↓reduceIte]

theorem patternPos_succ_of_le {j i : ℕ} (hi : 2 ^ j * s₀ ≤ i) :
    patternPos s₀ b₀ (j + 1) i = patternPos s₀ b₀ j (i - 2 ^ j * s₀) + patternShift s₀ b₀ j := by
  simp only [patternPos, patternShift, not_lt.2 hi, ↓reduceIte]

theorem patternSpan_succ (j : ℕ) :
    patternSpan s₀ b₀ (j + 1) = patternSpan s₀ b₀ j + patternShift s₀ b₀ j := by
  simp only [patternSpan, patternShift, patternLength]
  push_cast
  ring

theorem two_pow_succ_mul (j s₀ : ℕ) : 2 ^ (j + 1) * s₀ = 2 * (2 ^ j * s₀) := by ring

theorem one_le_two_pow_mul (hs₀ : 1 ≤ s₀) (j : ℕ) : 1 ≤ 2 ^ j * s₀ :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by omega))

theorem patternShift_nonneg (j : ℕ) : 0 ≤ patternShift s₀ b₀ j := by
  unfold patternShift; positivity

/-! ### Lengths -/

/-- The length of a pattern is at most the next gap factor:
`patternLength s₀ j ≤ ⌈exp ((2^{j+1} s₀) ^ 0.9)⌉`. -/
theorem patternLength_le_patternGap (hs₀ : 1 ≤ s₀) :
    ∀ j, patternLength s₀ j ≤ patternGap (2 ^ (j + 1) * s₀)
  | 0 => by
    simpa [patternLength] using le_patternGap_two_mul s₀
  | j + 1 => by
    have ih := patternLength_le_patternGap hs₀ j
    have h2 : 2 ≤ 2 ^ (j + 1) * s₀ := by
      rw [two_pow_succ_mul]; have := one_le_two_pow_mul hs₀ j; omega
    have := two_mul_patternGap_le h2
    rw [← two_pow_succ_mul] at this
    simp only [patternLength]
    omega

/-- The length of the pattern of size `s` is at most `2 ⌈exp (s ^ 0.9)⌉`. -/
theorem patternLength_le_two_mul (hs₀ : 1 ≤ s₀) :
    ∀ j, patternLength s₀ j ≤ 2 * patternGap (2 ^ j * s₀)
  | 0 => by simpa [patternLength] using le_two_mul_patternGap s₀
  | j + 1 => by
    have := patternLength_le_patternGap hs₀ j
    simp only [patternLength]
    omega

theorem one_le_patternLength (hs₀ : 1 ≤ s₀) : ∀ j, 1 ≤ patternLength s₀ j
  | 0 => hs₀
  | j + 1 => by simp only [patternLength]; have := one_le_patternLength hs₀ j; omega

theorem patternSpan_nonneg (hs₀ : 1 ≤ s₀) (j : ℕ) : 0 ≤ patternSpan s₀ b₀ j := by
  have := one_le_patternLength hs₀ j
  unfold patternSpan
  exact mul_nonneg (by positivity) (by omega)

/-- The two halves of a pattern are separated by at least `b₀`:
`patternSpan s₀ b₀ j + b₀ ≤ patternShift s₀ b₀ j`. -/
theorem patternSpan_add_le_patternShift (hs₀ : 1 ≤ s₀) (j : ℕ) :
    patternSpan s₀ b₀ j + b₀ ≤ patternShift s₀ b₀ j := by
  have h := patternLength_le_patternGap hs₀ j
  have h' : (patternLength s₀ j : ℤ) ≤ patternGap (2 ^ (j + 1) * s₀) := by exact_mod_cast h
  unfold patternSpan patternShift
  have := mul_le_mul_of_nonneg_left h' (by positivity : (0 : ℤ) ≤ b₀)
  linarith

/-! ### Positions -/

theorem patternPos_zero (hs₀ : 1 ≤ s₀) : ∀ j, patternPos s₀ b₀ j 0 = 0
  | 0 => by simp [patternPos]
  | j + 1 => by
    rw [patternPos_succ_of_lt (by have := one_le_two_pow_mul hs₀ j; omega)]
    exact patternPos_zero hs₀ j

theorem patternPos_last (hs₀ : 1 ≤ s₀) :
    ∀ j, patternPos s₀ b₀ j (2 ^ j * s₀ - 1) = patternSpan s₀ b₀ j
  | 0 => by
    simp only [patternPos, patternSpan, patternLength, pow_zero, one_mul]
    push_cast [Nat.cast_sub hs₀]
    ring
  | j + 1 => by
    have h1 := one_le_two_pow_mul hs₀ j
    rw [two_pow_succ_mul, patternPos_succ_of_le (by omega), patternSpan_succ,
      show 2 * (2 ^ j * s₀) - 1 - 2 ^ j * s₀ = 2 ^ j * s₀ - 1 by omega, patternPos_last hs₀ j]

/-- The positions of a pattern lie between `0` and its right endpoint. -/
theorem patternPos_mem_Icc (hs₀ : 1 ≤ s₀) :
    ∀ j i, i < 2 ^ j * s₀ → 0 ≤ patternPos s₀ b₀ j i ∧ patternPos s₀ b₀ j i ≤ patternSpan s₀ b₀ j
  | 0, i, hi => by
    simp only [patternPos, patternSpan, patternLength, pow_zero, one_mul] at hi ⊢
    have hi' : (i : ℤ) ≤ (s₀ : ℤ) - 1 := by omega
    exact ⟨by positivity, mul_le_mul_of_nonneg_left hi' (by positivity)⟩
  | j + 1, i, hi => by
    have hsh := patternShift_nonneg (s₀ := s₀) (b₀ := b₀) j
    rw [patternSpan_succ]
    by_cases hij : i < 2 ^ j * s₀
    · rw [patternPos_succ_of_lt hij]
      have := patternPos_mem_Icc hs₀ j i hij
      exact ⟨this.1, by linarith [this.2]⟩
    · rw [patternPos_succ_of_le (not_lt.1 hij)]
      rw [two_pow_succ_mul] at hi
      have := patternPos_mem_Icc hs₀ j (i - 2 ^ j * s₀) (by omega)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Distinct positions of a pattern are at least `b₀` apart: along increasing indices the
positions increase by at least `b₀`. -/
theorem patternPos_add_le (hs₀ : 1 ≤ s₀) :
    ∀ j i i', i < i' → i' < 2 ^ j * s₀ →
      patternPos s₀ b₀ j i + b₀ ≤ patternPos s₀ b₀ j i'
  | 0, i, i', hii', _ => by
    simp only [patternPos]
    have : (i : ℤ) + 1 ≤ i' := by exact_mod_cast hii'
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℤ) ≤ b₀)
    linarith
  | j + 1, i, i', hii', hi' => by
    have hsep := patternSpan_add_le_patternShift (b₀ := b₀) hs₀ j
    rw [two_pow_succ_mul] at hi'
    by_cases h' : i' < 2 ^ j * s₀
    · rw [patternPos_succ_of_lt h', patternPos_succ_of_lt (hii'.trans h')]
      exact patternPos_add_le hs₀ j i i' hii' h'
    · rw [patternPos_succ_of_le (not_lt.1 h')]
      by_cases h : i < 2 ^ j * s₀
      · rw [patternPos_succ_of_lt h]
        have h1 := (patternPos_mem_Icc (b₀ := b₀) hs₀ j i h).2
        have h2 := (patternPos_mem_Icc (b₀ := b₀) hs₀ j (i' - 2 ^ j * s₀) (by omega)).1
        linarith
      · rw [patternPos_succ_of_le (not_lt.1 h)]
        have := patternPos_add_le hs₀ j (i - 2 ^ j * s₀) (i' - 2 ^ j * s₀) (by omega) (by omega)
        linarith

theorem patternPos_strictMonoOn (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (j : ℕ) :
    StrictMonoOn (patternPos s₀ b₀ j) (Set.Iio (2 ^ j * s₀)) := by
  intro i _ i' hi' hii'
  have := patternPos_add_le (b₀ := b₀) hs₀ j i i' hii' hi'
  have hb : (1 : ℤ) ≤ b₀ := by exact_mod_cast hb₀
  linarith

theorem mem_patternPositions {j : ℕ} {p : ℤ} :
    p ∈ patternPositions s₀ b₀ j ↔ ∃ i < 2 ^ j * s₀, patternPos s₀ b₀ j i = p := by
  simp [patternPositions]

/-- The pattern of size `2^j s₀` has `2^j s₀` positions. -/
theorem card_patternPositions (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (j : ℕ) :
    #(patternPositions s₀ b₀ j) = 2 ^ j * s₀ := by
  rw [patternPositions, card_image_of_injOn, card_range]
  intro i hi i' hi' h
  simp only [coe_range] at hi hi'
  exact (patternPos_strictMonoOn hs₀ hb₀ j).injOn hi hi' h

/-- Every position of a pattern lies between `0` and its right endpoint. -/
theorem mem_Icc_of_mem_patternPositions (hs₀ : 1 ≤ s₀) {j : ℕ} {p : ℤ}
    (hp : p ∈ patternPositions s₀ b₀ j) : 0 ≤ p ∧ p ≤ patternSpan s₀ b₀ j := by
  obtain ⟨i, hi, rfl⟩ := mem_patternPositions.1 hp
  exact patternPos_mem_Icc hs₀ j i hi

/-- **Separation.** Distinct positions of a pattern are at least `b₀` apart. -/
theorem le_abs_sub_of_mem_patternPositions (hs₀ : 1 ≤ s₀) {j : ℕ} {p q : ℤ}
    (hp : p ∈ patternPositions s₀ b₀ j) (hq : q ∈ patternPositions s₀ b₀ j) (hpq : p ≠ q) :
    (b₀ : ℤ) ≤ |p - q| := by
  obtain ⟨i, hi, rfl⟩ := mem_patternPositions.1 hp
  obtain ⟨i', hi', rfl⟩ := mem_patternPositions.1 hq
  rcases lt_trichotomy i i' with h | rfl | h
  · have := patternPos_add_le (b₀ := b₀) hs₀ j i i' h hi'
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · exact absurd rfl hpq
  · have := patternPos_add_le (b₀ := b₀) hs₀ j i' i h hi
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Merging.** The pattern of size `2^{j+1} s₀` is the pattern of size `2^j s₀` together with
its translate by `patternShift s₀ b₀ j`. -/
theorem patternPositions_succ (j : ℕ) :
    patternPositions s₀ b₀ (j + 1) = patternPositions s₀ b₀ j ∪
      (patternPositions s₀ b₀ j).image (· + patternShift s₀ b₀ j) := by
  ext p
  simp only [mem_union, mem_image, mem_patternPositions, two_pow_succ_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h : i < 2 ^ j * s₀
    · exact Or.inl ⟨i, h, (patternPos_succ_of_lt h).symm⟩
    · exact Or.inr ⟨_, ⟨i - 2 ^ j * s₀, by omega, rfl⟩, (patternPos_succ_of_le (not_lt.1 h)).symm⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
    · exact ⟨i, by omega, patternPos_succ_of_lt hi⟩
    · refine ⟨i + 2 ^ j * s₀, by omega, ?_⟩
      rw [patternPos_succ_of_le (by omega), Nat.add_sub_cancel]

/-- The two halves of the pattern of size `2^{j+1} s₀` are disjoint. -/
theorem disjoint_patternPositions_shift (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (j : ℕ) :
    Disjoint (patternPositions s₀ b₀ j)
      ((patternPositions s₀ b₀ j).image (· + patternShift s₀ b₀ j)) := by
  rw [disjoint_left]
  intro p hp hp'
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hp'
  have h1 := (mem_Icc_of_mem_patternPositions hs₀ hp).2
  have h2 := (mem_Icc_of_mem_patternPositions hs₀ hq).1
  have := patternSpan_add_le_patternShift (b₀ := b₀) hs₀ j
  have hb : (1 : ℤ) ≤ b₀ := by exact_mod_cast hb₀
  linarith

/-! ### The size of the right endpoint -/

/-- The right endpoint of the pattern of size `s = 2^j s₀` is at most
`b₀ (2 ⌈exp (s ^ 0.9)⌉ - 1)`. -/
theorem patternSpan_le_gap (hs₀ : 1 ≤ s₀) (j : ℕ) :
    patternSpan s₀ b₀ j ≤ (b₀ : ℤ) * (2 * patternGap (2 ^ j * s₀) - 1) := by
  have h := patternLength_le_two_mul hs₀ j
  have h' : (patternLength s₀ j : ℤ) ≤ 2 * patternGap (2 ^ j * s₀) := by exact_mod_cast h
  unfold patternSpan
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- The right endpoint of the pattern of size `s = 2^j s₀` is at most `4 b₀ exp (s ^ 0.9)`. -/
theorem patternSpan_le (hs₀ : 1 ≤ s₀) (j : ℕ) :
    (patternSpan s₀ b₀ j : ℝ) ≤ 4 * b₀ * exp (((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) := by
  have h := patternSpan_le_gap (b₀ := b₀) hs₀ j
  have h' : (patternSpan s₀ b₀ j : ℝ) ≤ (b₀ : ℝ) * (2 * patternGap (2 ^ j * s₀) - 1) := by
    exact_mod_cast h
  have hg := patternGap_lt (2 ^ j * s₀)
  have he := one_le_exp (x := ((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ)) (by positivity)
  have hb : (0 : ℝ) ≤ b₀ := by positivity
  calc (patternSpan s₀ b₀ j : ℝ) ≤ (b₀ : ℝ) * (2 * patternGap (2 ^ j * s₀) - 1) := h'
    _ ≤ (b₀ : ℝ) * (4 * exp (((2 ^ j * s₀ : ℕ) : ℝ) ^ (0.9 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) hb
    _ = _ := by ring

end SandpileBall
