import SandpilePercolationBall.Combinatorics.PatternsFit
import Mathlib.Data.Nat.Log

/-!
# Lists of patterns

For a radius `R` and an initial size `s₀`, the list parameters are
`s = max {2^j s₀ : 2^j s₀ ≤ (log R) ^ 0.68}`, `N = s ⌈(log R) / s⌉` and
`D = ⌈exp (1.5 s ^ 0.9)⌉` (`listParams R s₀ = (listSize, listLength, listScale)`). A list is made
of `N / s` copies of the pattern of size `s` along the first axis, with successive left
endpoints `20 D` apart; its positions are `listPositions`, enumerated in increasing order by
`listPos`.

## Main statements

* `SandpileBall.listParams_bounds`: for `R` large (`IsLargeRadius R s₀`),
  `log R ≤ N ≤ 2 log R`, `s ∣ N`, `0.75 (log R) ^ 0.612 ≤ log D ≤ 1.5 (log R) ^ 0.612 + 1` and
  `s ^ 1.3 ≤ (log R) ^ 0.884`.
* `SandpileBall.card_listPositions`, `SandpileBall.le_abs_sub_of_mem_listPositions`: the list has
  `N` positions, at mutual distances at least `b₀`.
* `SandpileBall.mem_listPositions`: the positions are `q + 20 D t` for `t < N / s` and `q` in
  the pattern of size `s`; each copy lies in `Q_{D/4}` about its left endpoint `20 D t`
  (`four_mul_patternSpan_le_copyScale`).
* `SandpileBall.listPositions_fit`: for `R` large every position `p` satisfies `0 ≤ p` and
  `4 p ≤ D ^ 2`, so the list lies in `Q_{D^2/4}` about its left endpoint.
-/

namespace SandpileBall

open Finset Real Filter

variable {s₀ b₀ : ℕ}

/-! ### Parameters -/

/-- The exponent `j` of the size `s = 2^j s₀` of the copies in a list at radius `R`. -/
noncomputable def listExp (R : ℝ) (s₀ : ℕ) : ℕ := Nat.log 2 (⌊Real.log R ^ (0.68 : ℝ)⌋₊ / s₀)

/-- The size `s = max {2^j s₀ : 2^j s₀ ≤ (log R) ^ 0.68}` of the copies in a list. -/
noncomputable def listSize (R : ℝ) (s₀ : ℕ) : ℕ := 2 ^ listExp R s₀ * s₀

/-- The number `⌈(log R) / s⌉` of copies in a list. -/
noncomputable def listCopies (R : ℝ) (s₀ : ℕ) : ℕ := ⌈Real.log R / listSize R s₀⌉₊

/-- The number `N = s ⌈(log R) / s⌉` of positions in a list. -/
noncomputable def listLength (R : ℝ) (s₀ : ℕ) : ℕ := listSize R s₀ * listCopies R s₀

/-- The scale `D = ⌈exp (1.5 s ^ 0.9)⌉` of a list. -/
noncomputable def listScale (R : ℝ) (s₀ : ℕ) : ℕ := copyScale (listSize R s₀)

/-- The list parameters `(s, N, D)`. -/
noncomputable def listParams (R : ℝ) (s₀ : ℕ) : ℕ × ℕ × ℕ :=
  (listSize R s₀, listLength R s₀, listScale R s₀)

/-- The radius `R` is large compared with the initial size `s₀`: `1 ≤ log R`,
`s₀ ≤ (log R) ^ 0.68` and `120 ≤ (log R) ^ 0.612`. -/
def IsLargeRadius (R : ℝ) (s₀ : ℕ) : Prop :=
  1 ≤ Real.log R ∧ (s₀ : ℝ) ≤ Real.log R ^ (0.68 : ℝ) ∧ 120 ≤ Real.log R ^ (0.612 : ℝ)

theorem eventually_isLargeRadius (s₀ : ℕ) : ∀ᶠ R : ℝ in atTop, IsLargeRadius R s₀ := by
  have h1 : Tendsto (fun R : ℝ => Real.log R ^ (0.68 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  have h2 : Tendsto (fun R : ℝ => Real.log R ^ (0.612 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  exact (tendsto_log_atTop.eventually_ge_atTop 1).and
    ((h1.eventually_ge_atTop _).and (h2.eventually_ge_atTop _))

theorem listSize_pos (hs₀ : 1 ≤ s₀) (R : ℝ) : 0 < listSize R s₀ :=
  one_le_two_pow_mul hs₀ _

theorem le_listSize (R : ℝ) : s₀ ≤ listSize R s₀ :=
  Nat.le_mul_of_pos_left s₀ (by positivity)

theorem listSize_dvd_listLength (R : ℝ) (s₀ : ℕ) : listSize R s₀ ∣ listLength R s₀ :=
  dvd_mul_right _ _

/-- `s ≤ (log R) ^ 0.68`. -/
theorem listSize_le (hs₀ : 1 ≤ s₀) {R : ℝ} (h : (s₀ : ℝ) ≤ Real.log R ^ (0.68 : ℝ)) :
    (listSize R s₀ : ℝ) ≤ Real.log R ^ (0.68 : ℝ) := by
  set x := Real.log R ^ (0.68 : ℝ)
  have hx : 0 ≤ x := (Nat.cast_nonneg _).trans h
  have hfl : s₀ ≤ ⌊x⌋₊ := Nat.le_floor h
  have hM : ⌊x⌋₊ / s₀ ≠ 0 := (Nat.div_pos hfl (by omega)).ne'
  have h1 : 2 ^ listExp R s₀ ≤ ⌊x⌋₊ / s₀ := Nat.pow_log_le_self 2 hM
  have h2 : listSize R s₀ ≤ ⌊x⌋₊ :=
    (Nat.mul_le_mul_right s₀ h1).trans (Nat.div_mul_le_self _ _)
  exact (Nat.cast_le.2 h2).trans (Nat.floor_le hx)

/-- `(log R) ^ 0.68 < 2 s`. -/
theorem lt_two_mul_listSize (hs₀ : 1 ≤ s₀) (R : ℝ) :
    Real.log R ^ (0.68 : ℝ) < 2 * listSize R s₀ := by
  set x := Real.log R ^ (0.68 : ℝ)
  have h1 : ⌊x⌋₊ / s₀ < 2 ^ (listExp R s₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  rw [Nat.div_lt_iff_lt_mul (by omega)] at h1
  have h2 : ⌊x⌋₊ + 1 ≤ 2 * listSize R s₀ := by
    rw [listSize, ← two_pow_succ_mul]; omega
  have h3 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * listSize R s₀ := by exact_mod_cast h2
  push_cast at h3
  linarith [Nat.lt_floor_add_one x]

/-- `log R ≤ N`. -/
theorem log_le_listLength (hs₀ : 1 ≤ s₀) (R : ℝ) : Real.log R ≤ listLength R s₀ := by
  have hs : (0 : ℝ) < listSize R s₀ := by exact_mod_cast listSize_pos hs₀ R
  have h : Real.log R / listSize R s₀ ≤ listCopies R s₀ := Nat.le_ceil _
  rw [listLength, Nat.cast_mul]
  calc Real.log R = listSize R s₀ * (Real.log R / listSize R s₀) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h hs.le

/-- `N < log R + s`. -/
theorem listLength_lt (hs₀ : 1 ≤ s₀) {R : ℝ} (hR : 0 ≤ Real.log R) :
    (listLength R s₀ : ℝ) < Real.log R + listSize R s₀ := by
  have hs : (0 : ℝ) < listSize R s₀ := by exact_mod_cast listSize_pos hs₀ R
  have h : (listCopies R s₀ : ℝ) < Real.log R / listSize R s₀ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hR hs.le)
  rw [listLength, Nat.cast_mul]
  calc (listSize R s₀ : ℝ) * listCopies R s₀ <
        listSize R s₀ * (Real.log R / listSize R s₀ + 1) := mul_lt_mul_of_pos_left h hs
    _ = _ := by field_simp

/-- `(log R) ^ 0.612 / 2 ≤ s ^ 0.9`. -/
theorem half_rpow_le_listSize_rpow (hs₀ : 1 ≤ s₀) {R : ℝ} (hR : 0 ≤ Real.log R) :
    Real.log R ^ (0.612 : ℝ) / 2 ≤ (listSize R s₀ : ℝ) ^ (0.9 : ℝ) := by
  have hx : 0 ≤ Real.log R ^ (0.68 : ℝ) := Real.rpow_nonneg hR _
  have hlt := lt_two_mul_listSize hs₀ R
  have h1 : (Real.log R ^ (0.68 : ℝ) / 2) ^ (0.9 : ℝ) ≤ (listSize R s₀ : ℝ) ^ (0.9 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  rw [Real.div_rpow hx (by norm_num), ← Real.rpow_mul hR] at h1
  have h2 := two_rpow_nine_tenths_bounds.2
  have h3 : Real.log R ^ (0.612 : ℝ) / 2 ≤ Real.log R ^ (0.68 * 0.9 : ℝ) / 2 ^ (0.9 : ℝ) := by
    rw [show (0.68 * 0.9 : ℝ) = 0.612 by norm_num]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hR _) (by positivity) (by linarith)
  linarith

/-- `s ^ 0.9 ≤ (log R) ^ 0.612`. -/
theorem listSize_rpow_le (hs₀ : 1 ≤ s₀) {R : ℝ} (hR : 0 ≤ Real.log R)
    (h : (s₀ : ℝ) ≤ Real.log R ^ (0.68 : ℝ)) :
    (listSize R s₀ : ℝ) ^ (0.9 : ℝ) ≤ Real.log R ^ (0.612 : ℝ) := by
  have h1 := Real.rpow_le_rpow (by positivity) (listSize_le hs₀ h) (by norm_num : (0 : ℝ) ≤ 0.9)
  rwa [← Real.rpow_mul hR, show (0.68 * 0.9 : ℝ) = 0.612 by norm_num] at h1

/-- `log D ≤ 1.5 s ^ 0.9 + 1`. -/
theorem log_copyScale_le (s : ℕ) :
    Real.log (copyScale s) ≤ 1.5 * (s : ℝ) ^ (0.9 : ℝ) + 1 := by
  set y := 1.5 * (s : ℝ) ^ (0.9 : ℝ)
  have hD : (copyScale s : ℝ) < exp y + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  have hD0 : (0 : ℝ) < copyScale s := (exp_pos y).trans_le (Nat.le_ceil _)
  have he : 1 ≤ exp y := one_le_exp (by positivity)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc Real.log (copyScale s) ≤ Real.log (2 * exp y) :=
        Real.log_le_log hD0 (by linarith)
    _ = Real.log 2 + y := by rw [Real.log_mul (by norm_num) (exp_pos _).ne', Real.log_exp]
    _ ≤ y + 1 := by linarith

/-- `1.5 s ^ 0.9 ≤ log D`. -/
theorem le_log_copyScale (s : ℕ) : 1.5 * (s : ℝ) ^ (0.9 : ℝ) ≤ Real.log (copyScale s) := by
  have hD0 : (0 : ℝ) < copyScale s := (exp_pos _).trans_le (Nat.le_ceil _)
  exact (Real.le_log_iff_exp_le hD0).2 (Nat.le_ceil _)

/-- **List parameters.** For `R` large compared with `s₀`, with `(s, N, D) = listParams R s₀`:
`log R ≤ N ≤ 2 log R`, `s ∣ N`, `0.75 (log R) ^ 0.612 ≤ log D ≤ 1.5 (log R) ^ 0.612 + 1` and
`s ^ 1.3 ≤ (log R) ^ 0.884`. -/
theorem listParams_bounds (hs₀ : 1 ≤ s₀) {R : ℝ} (hR : IsLargeRadius R s₀) :
    Real.log R ≤ listLength R s₀ ∧ (listLength R s₀ : ℝ) ≤ 2 * Real.log R ∧
      listSize R s₀ ∣ listLength R s₀ ∧
      0.75 * Real.log R ^ (0.612 : ℝ) ≤ Real.log (listScale R s₀) ∧
      Real.log (listScale R s₀) ≤ 1.5 * Real.log R ^ (0.612 : ℝ) + 1 ∧
      (listSize R s₀ : ℝ) ^ (1.3 : ℝ) ≤ Real.log R ^ (0.884 : ℝ) := by
  obtain ⟨hL, hs, -⟩ := hR
  have hL0 : 0 ≤ Real.log R := by linarith
  have hsize := listSize_le hs₀ hs
  refine ⟨log_le_listLength hs₀ R, ?_, listSize_dvd_listLength R s₀, ?_, ?_, ?_⟩
  · have h1 := listLength_lt hs₀ hL0
    have h2 : Real.log R ^ (0.68 : ℝ) ≤ Real.log R := by
      calc Real.log R ^ (0.68 : ℝ) ≤ Real.log R ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
        _ = Real.log R := Real.rpow_one _
    linarith
  · have := half_rpow_le_listSize_rpow hs₀ hL0
    have := le_log_copyScale (listSize R s₀)
    rw [listScale]
    linarith
  · have := listSize_rpow_le hs₀ hL0 hs
    have := log_copyScale_le (listSize R s₀)
    rw [listScale]
    linarith
  · have h1 := Real.rpow_le_rpow (by positivity) hsize (by norm_num : (0 : ℝ) ≤ 1.3)
    rwa [← Real.rpow_mul hL0, show (0.68 * 1.3 : ℝ) = 0.884 by norm_num] at h1

/-- For `L ≥ 1` with `120 ≤ L ^ 0.612`, `160 L ≤ exp (0.75 L ^ 0.612)`. -/
theorem le_exp_rpow_of_large {L : ℝ} (hL : 1 ≤ L) (hy : 120 ≤ L ^ (0.612 : ℝ)) :
    160 * L ≤ exp (0.75 * L ^ (0.612 : ℝ)) := by
  set y := L ^ (0.612 : ℝ)
  have hLy : L ≤ y ^ 2 := le_rpow_sq hL (by norm_num)
  have h4 := pow_div_factorial_le_exp (x := 0.75 * y) (by positivity) 4
  have hy2 : (14400 : ℝ) ≤ y ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hy 2
    norm_num at this
    linarith
  have hy4 : 14400 * y ^ 2 ≤ y ^ 2 * y ^ 2 :=
    mul_le_mul_of_nonneg_right hy2 (by positivity)
  have hexp : (0.75 * y) ^ 4 / (Nat.factorial 4 : ℝ) = 0.31640625 / 24 * (y ^ 2 * y ^ 2) := by
    simp only [Nat.factorial]
    push_cast
    ring
  rw [hexp] at h4
  linarith

/-- For `R` large, `80 ⌈(log R) / s⌉ ≤ D`. -/
theorem eighty_mul_listCopies_le (hs₀ : 1 ≤ s₀) {R : ℝ} (hR : IsLargeRadius R s₀) :
    80 * listCopies R s₀ ≤ listScale R s₀ := by
  obtain ⟨hL, hs, hy⟩ := hR
  have hL0 : 0 ≤ Real.log R := by linarith
  have hsz : (1 : ℝ) ≤ listSize R s₀ := by exact_mod_cast listSize_pos hs₀ R
  have hn : (listCopies R s₀ : ℝ) < Real.log R / listSize R s₀ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hL0 (by linarith))
  have hdiv : Real.log R / listSize R s₀ ≤ Real.log R := div_le_self hL0 hsz
  have hcore := le_exp_rpow_of_large hL hy
  have hhalf := half_rpow_le_listSize_rpow hs₀ hL0
  have hD : exp (1.5 * (listSize R s₀ : ℝ) ^ (0.9 : ℝ)) ≤ listScale R s₀ := Nat.le_ceil _
  have hmono : exp (0.75 * Real.log R ^ (0.612 : ℝ)) ≤
      exp (1.5 * (listSize R s₀ : ℝ) ^ (0.9 : ℝ)) := exp_le_exp.2 (by linarith)
  have hr : (80 * listCopies R s₀ : ℝ) ≤ listScale R s₀ := by linarith
  exact_mod_cast hr

/-! ### Positions of a list -/

/-- The position of index `i` in a list of copies of the pattern of size `s = 2^j s₀` with left
endpoints `20 D` apart: index `i % s` in the copy `i / s`. -/
noncomputable def listPos (s₀ b₀ j D : ℕ) (i : ℕ) : ℤ :=
  patternPos s₀ b₀ j (i % (2 ^ j * s₀)) + 20 * D * ((i / (2 ^ j * s₀) : ℕ) : ℤ)

/-- The positions of a list of `n` copies of the pattern of size `2^j s₀` with left endpoints
`20 D` apart, starting at `0`. -/
noncomputable def listPositions (s₀ b₀ j n D : ℕ) : Finset ℤ :=
  (range (2 ^ j * s₀ * n)).image (listPos s₀ b₀ j D)

/-- The positions of the list at radius `R`, built from `listParams R s₀`. -/
noncomputable def listPositionsOf (R : ℝ) (s₀ b₀ : ℕ) : Finset ℤ :=
  listPositions s₀ b₀ (listExp R s₀) (listCopies R s₀) (listScale R s₀)

variable {j D : ℕ}

/-- Along increasing indices the positions of a list increase by at least `b₀`, provided each
copy fits in `Q_{D/4}` and `16 b₀ ≤ D`. -/
theorem listPos_add_le (hs₀ : 1 ≤ s₀) (hD : 4 * patternSpan s₀ b₀ j ≤ D) (hbD : 16 * b₀ ≤ D)
    {i i' : ℕ} (hii' : i < i') : listPos s₀ b₀ j D i + b₀ ≤ listPos s₀ b₀ j D i' := by
  set s := 2 ^ j * s₀ with hs
  have hs0 : 0 < s := one_le_two_pow_mul hs₀ j
  have hdm := Nat.div_add_mod i s
  have hdm' := Nat.div_add_mod i' s
  have hr := Nat.mod_lt i hs0
  have hr' := Nat.mod_lt i' hs0
  have hq : i / s ≤ i' / s := Nat.div_le_div_right hii'.le
  unfold listPos
  rw [← hs]
  rcases hq.eq_or_lt with hq | hq
  · have hrr : i % s < i' % s := by
      by_contra hc
      have : s * (i / s) + i % s ≥ s * (i' / s) + i' % s := by rw [hq]; omega
      omega
    rw [hq]
    have := patternPos_add_le (b₀ := b₀) hs₀ j _ _ hrr hr'
    linarith
  · have h1 := (patternPos_mem_Icc (b₀ := b₀) hs₀ j _ hr).2
    have h2 := (patternPos_mem_Icc (b₀ := b₀) hs₀ j _ hr').1
    have hq' : ((i / s : ℕ) : ℤ) + 1 ≤ ((i' / s : ℕ) : ℤ) := by exact_mod_cast hq
    have h3 := mul_le_mul_of_nonneg_left hq' (by positivity : (0 : ℤ) ≤ 20 * D)
    have hbD' : (16 * b₀ : ℤ) ≤ D := by exact_mod_cast hbD
    linarith

theorem listPos_strictMono (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (hD : 4 * patternSpan s₀ b₀ j ≤ D)
    (hbD : 16 * b₀ ≤ D) : StrictMono (listPos s₀ b₀ j D) := by
  intro i i' h
  have := listPos_add_le hs₀ hD hbD h
  have hb : (1 : ℤ) ≤ b₀ := by exact_mod_cast hb₀
  linarith

/-- A list of `n` copies of the pattern of size `s` has `s n` positions. -/
theorem card_listPositions (hs₀ : 1 ≤ s₀) (hb₀ : 1 ≤ b₀) (hD : 4 * patternSpan s₀ b₀ j ≤ D)
    (hbD : 16 * b₀ ≤ D) (n : ℕ) : #(listPositions s₀ b₀ j n D) = 2 ^ j * s₀ * n := by
  rw [listPositions, card_image_of_injective _ (listPos_strictMono hs₀ hb₀ hD hbD).injective,
    card_range]

/-- **Separation.** Distinct positions of a list are at least `b₀` apart. -/
theorem le_abs_sub_of_mem_listPositions (hs₀ : 1 ≤ s₀) (hD : 4 * patternSpan s₀ b₀ j ≤ D)
    (hbD : 16 * b₀ ≤ D) {n : ℕ} {p q : ℤ} (hp : p ∈ listPositions s₀ b₀ j n D)
    (hq : q ∈ listPositions s₀ b₀ j n D) (hpq : p ≠ q) : (b₀ : ℤ) ≤ |p - q| := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hp
  obtain ⟨i', -, rfl⟩ := mem_image.1 hq
  rcases lt_trichotomy i i' with h | rfl | h
  · have := listPos_add_le hs₀ hD hbD h
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  · exact absurd rfl hpq
  · have := listPos_add_le hs₀ hD hbD h
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- **Copies.** The positions of a list are the `q + 20 D t` with `t < n` and `q` a position of
the pattern of size `2^j s₀`. -/
theorem mem_listPositions (hs₀ : 1 ≤ s₀) {n : ℕ} {p : ℤ} :
    p ∈ listPositions s₀ b₀ j n D ↔
      ∃ t < n, ∃ q ∈ patternPositions s₀ b₀ j, p = q + 20 * D * t := by
  set s := 2 ^ j * s₀ with hs
  have hs0 : 0 < s := one_le_two_pow_mul hs₀ j
  simp only [listPositions, mem_image, mem_range, mem_patternPositions]
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i / s, (Nat.div_lt_iff_lt_mul hs0).2 (by rw [mul_comm]; exact hi), _,
      ⟨i % s, Nat.mod_lt i hs0, rfl⟩, ?_⟩
    rw [listPos, ← hs]
  · rintro ⟨t, ht, _, ⟨r, hr, rfl⟩, rfl⟩
    have hdm : (r + s * t) / s = t ∧ (r + s * t) % s = r := (Nat.div_mod_unique hs0).2 ⟨rfl, hr⟩
    refine ⟨r + s * t, ?_, ?_⟩
    · have : s * t + s ≤ s * n := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left s ht
      rw [← hs]; omega
    · rw [listPos, ← hs, hdm.1, hdm.2]

/-- **The list fits.** If each copy fits in `Q_{D/4}` and `80 n ≤ D`, every position `p` of the
list of `n` copies satisfies `0 ≤ p` and `4 p ≤ D ^ 2`. -/
theorem listPositions_fit (hs₀ : 1 ≤ s₀) (hD : 4 * patternSpan s₀ b₀ j ≤ D) {n : ℕ}
    (hn : 80 * n ≤ D) : ∀ p ∈ listPositions s₀ b₀ j n D, 0 ≤ p ∧ 4 * p ≤ (D : ℤ) ^ 2 := by
  intro p hp
  obtain ⟨t, ht, q, hq, rfl⟩ := (mem_listPositions hs₀).1 hp
  obtain ⟨hq0, hq1⟩ := mem_Icc_of_mem_patternPositions hs₀ hq
  have ht' : (t : ℤ) + 1 ≤ n := by exact_mod_cast ht
  have hn' : (80 * n : ℤ) ≤ D := by exact_mod_cast hn
  have hD0 : (0 : ℤ) ≤ D := by positivity
  refine ⟨by positivity, ?_⟩
  have h1 : (80 * D * ((t : ℤ) + 1)) ≤ 80 * D * n :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  have h2 : (D : ℤ) * (80 * n) ≤ D * D := mul_le_mul_of_nonneg_left hn' hD0
  rw [sq]
  linarith


/-! ### The list at radius `R` -/

section Radius

variable {R : ℝ}

/-- The list at radius `R` consists of the positions `listPos` of its `N` indices. -/
theorem listPositionsOf_eq_image (R : ℝ) (s₀ b₀ : ℕ) : listPositionsOf R s₀ b₀ =
    (range (listLength R s₀)).image (listPos s₀ b₀ (listExp R s₀) (listScale R s₀)) := rfl

theorem four_mul_patternSpan_le_listScale (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (R : ℝ) :
    4 * patternSpan s₀ b₀ (listExp R s₀) ≤ listScale R s₀ :=
  four_mul_patternSpan_le_copyScale hb₀ h _

theorem sixteen_mul_le_listScale (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (R : ℝ) :
    16 * b₀ ≤ listScale R s₀ :=
  sixteen_mul_le_copyScale hb₀ h _

/-- The list at radius `R` has `N = listLength R s₀` positions. -/
theorem card_listPositionsOf (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (R : ℝ) :
    #(listPositionsOf R s₀ b₀) = listLength R s₀ :=
  card_listPositions (h.one_le hb₀) hb₀ (four_mul_patternSpan_le_listScale hb₀ h R)
    (sixteen_mul_le_listScale hb₀ h R) _

/-- Distinct positions of the list at radius `R` are at least `b₀` apart. -/
theorem le_abs_sub_of_mem_listPositionsOf (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) {p q : ℤ}
    (hp : p ∈ listPositionsOf R s₀ b₀) (hq : q ∈ listPositionsOf R s₀ b₀) (hpq : p ≠ q) :
    (b₀ : ℤ) ≤ |p - q| :=
  le_abs_sub_of_mem_listPositions (h.one_le hb₀) (four_mul_patternSpan_le_listScale hb₀ h R)
    (sixteen_mul_le_listScale hb₀ h R) hp hq hpq

/-- The positions of the list at radius `R` are the `q + 20 D t`, `t < N / s`, `q` in the
pattern of size `s`; each such `q` satisfies `0 ≤ q` and `4 q ≤ D`. -/
theorem mem_listPositionsOf (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) {p : ℤ} :
    p ∈ listPositionsOf R s₀ b₀ ↔ ∃ t < listCopies R s₀,
      ∃ q ∈ patternPositions s₀ b₀ (listExp R s₀), p = q + 20 * listScale R s₀ * t :=
  mem_listPositions (h.one_le hb₀)

/-- Each copy of the list at radius `R` lies in `Q_{D/4}` about its left endpoint. -/
theorem patternPositions_listExp_fit (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (R : ℝ) :
    ∀ q ∈ patternPositions s₀ b₀ (listExp R s₀), 0 ≤ q ∧ 4 * q ≤ listScale R s₀ := by
  intro q hq
  obtain ⟨h0, h1⟩ := mem_Icc_of_mem_patternPositions (h.one_le hb₀) hq
  exact ⟨h0, by linarith [four_mul_patternSpan_le_listScale hb₀ h R]⟩

/-- For `R` large, the list at radius `R` lies in `Q_{D^2/4}` about its left endpoint. -/
theorem listPositionsOf_fit (hb₀ : 1 ≤ b₀) (h : IsLargeBase s₀ b₀) (hR : IsLargeRadius R s₀) :
    ∀ p ∈ listPositionsOf R s₀ b₀, 0 ≤ p ∧ 4 * p ≤ (listScale R s₀ : ℤ) ^ 2 :=
  listPositions_fit (h.one_le hb₀) (four_mul_patternSpan_le_listScale hb₀ h R)
    (eighty_mul_listCopies_le (h.one_le hb₀) hR)

end Radius

end SandpileBall
