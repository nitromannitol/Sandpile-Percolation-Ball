import SandpilePercolationBall.Combinatorics.PatternsListEntropy

/-!
# The entropy bound for labelled lists

A labelled list consists of a translation `o ∈ T`, a set `S` of selected indices among the `N`
positions of the list at radius `R`, and integer slope labels `k_z ∈ [-M, M]^d` on `S` with the
increment bound `|k_z l - k_y l| ≤ Λ (|z - y| + m) / m` for selected `z, y` (positions along the
first axis, `Λ = C / ζ` for slopes `b_z = ζ m k_z`). The spacing of the patterns is `b₀ = K m`.

The number of labelled lists is at most `#T (2M+1)^d exp (C₃ N)` with
`C₃ = entropyConst d (Λ K) = log (2 ((2 Λ K + 1) 42 e^{43})^d)`, a constant depending only on
`Λ`, `K` and `d`, and not on `m`, `s₀` or `R` (`card_labelledLists_listPositionsOf_le`). With
`#T ≤ τ R^d` and `M ≤ μ R` this is `τ (2μ+1)^d R^{2d} exp (C₃ N)`
(`card_labelledLists_le_rpow`).

Only the increment bound in units of `b₀ = K m` is used: since
`Λ (g + m) / m ≤ Λ K (g + K m) / (K m)` for `K ≥ 1`, the labels in units of `m` are labels in
units of `b₀` with constant `Λ K` (`slopeLabels_subset_unit`).
-/

namespace SandpileBall

open Finset Real

variable {d N M : ℕ} {pos : ℕ → ℤ}

/-- Labels with increment bound `Λ (g + m) / m` satisfy the bound `Λ K (g + K m) / (K m)`. -/
theorem slopeLabels_subset_unit {Λ K m : ℝ} (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) (hm : 0 < m)
    (S : Finset (Fin N)) :
    slopeLabels d N M pos Λ m S ⊆ slopeLabels d N M pos (Λ * K) (K * m) S := by
  intro k hk
  obtain ⟨hbox, h0, hlip⟩ := mem_slopeLabels.1 hk
  refine mem_slopeLabels.2 ⟨hbox, h0, fun i hi j hj l => (hlip i hi j hj l).trans ?_⟩
  set g := |((pos i - pos j : ℤ) : ℝ)|
  have hK0 : K ≠ 0 := by positivity
  have h1 : Λ * K * (g + K * m) / (K * m) = Λ * (g + K * m) / m := by
    field_simp
  rw [h1]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hΛ) hm.le
  linarith [le_mul_of_one_le_left hm.le hK]

theorem labelledLists_subset_unit {Λ K m : ℝ} (hΛ : 0 ≤ Λ) (hK : 1 ≤ K) (hm : 0 < m)
    (T : Finset (Site d)) :
    labelledLists d T N M pos Λ m ⊆ labelledLists d T N M pos (Λ * K) (K * m) := by
  rintro ⟨o, S, k⟩ hx
  rw [mem_labelledLists] at hx ⊢
  exact ⟨hx.1, slopeLabels_subset_unit hΛ hK hm S hx.2⟩

/-- The base `2 ((2 Λ + 1) 42 e^{43})^d` of the entropy bound. -/
noncomputable def entropyBase (d : ℕ) (Λ : ℝ) : ℝ := 2 * ((2 * Λ + 1) * listGapBase) ^ d

/-- The entropy constant `C₃ = log (2 ((2 Λ + 1) 42 e^{43})^d)`. -/
noncomputable def entropyConst (d : ℕ) (Λ : ℝ) : ℝ := Real.log (entropyBase d Λ)

theorem entropyBase_pos (d : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < entropyBase d Λ := by
  unfold entropyBase listGapBase
  positivity

theorem entropyBase_pow (d : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (N : ℕ) :
    entropyBase d Λ ^ N = exp (entropyConst d Λ * N) := by
  rw [entropyConst, mul_comm, exp_nat_mul, exp_log (entropyBase_pos d hΛ)]

variable {s₀ : ℕ}

/-- **Entropy of labelled lists.** For the list of `n` copies of the pattern of size
`s = 2^j s₀` at scale `D = ⌈exp (1.5 s ^ 0.9)⌉` with spacing `b₀ = K m`, the number of labelled
lists with increment bound `Λ (|z - y| + m) / m` is at most
`#T (2M+1)^d (entropyBase d (Λ K)) ^ N`, `N = s n`. -/
theorem card_labelledLists_listPos_le {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (h : IsLargeBase s₀ (K * m)) (j n : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (T : Finset (Site d)) (M : ℕ) :
    (#(labelledLists d T (2 ^ j * s₀ * n) M
        (listPos s₀ (K * m) j (copyScale (2 ^ j * s₀))) Λ m) : ℝ) ≤
      #T * (2 * M + 1) ^ d * entropyBase d (Λ * K) ^ (2 ^ j * s₀ * n) := by
  have hb₀ : 1 ≤ K * m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hs₀ := h.one_le hb₀
  set N := 2 ^ j * s₀ * n
  set pos := listPos s₀ (K * m) j (copyScale (2 ^ j * s₀))
  have hmono : Monotone pos := (listPos_strictMono hs₀ hb₀
    (four_mul_patternSpan_le_copyScale hb₀ h j) (sixteen_mul_le_copyScale hb₀ h j)).monotone
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu : ((K * m : ℕ) : ℝ) = (K : ℝ) * m := Nat.cast_mul K m
  have hΛK : 0 ≤ Λ * K := mul_nonneg hΛ (by positivity)
  have hsub := labelledLists_subset_unit (N := N) (M := M) (pos := pos) hΛ hK' hm' T
  rw [← hu] at hsub
  have hcard := card_labelledLists_le (N := N) (M := M) hmono
    (by positivity : (0 : ℝ) < ((K * m : ℕ) : ℝ)) hΛK T
  have hG : gapProd pos ((K * m : ℕ) : ℝ) N ≤ listGapBase ^ N := gapProd_listPos_le hb₀ h j n
  have hG1 := one_le_gapProd hmono (by positivity : (0 : ℝ) < ((K * m : ℕ) : ℝ)) N
  calc (#(labelledLists d T N M pos Λ m) : ℝ)
      ≤ #(labelledLists d T N M pos (Λ * K) ((K * m : ℕ) : ℝ)) := by
        exact_mod_cast card_le_card hsub
    _ ≤ #T * 2 ^ N * ((2 * M + 1) ^ d *
          ((2 * (Λ * K) + 1) ^ N * gapProd pos ((K * m : ℕ) : ℝ) N) ^ d) := hcard
    _ ≤ #T * 2 ^ N * ((2 * M + 1) ^ d * ((2 * (Λ * K) + 1) ^ N * listGapBase ^ N) ^ d) := by
        gcongr
    _ = #T * (2 * M + 1) ^ d * entropyBase d (Λ * K) ^ N := by
        rw [entropyBase, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← mul_pow, ← pow_mul,
          mul_comm N d]
        ring

/-- **Entropy of labelled lists at radius `R`.** With spacing `b₀ = K m`, the number of labelled
lists of the list at radius `R` (`N = listLength R s₀` positions, enumerated by `listPos`) with
increment bound `Λ (|z - y| + m) / m` is at most `#T (2M+1)^d exp (C₃ N)`, where
`C₃ = entropyConst d (Λ K)` depends only on `Λ`, `K` and `d`. -/
theorem card_labelledLists_listPositionsOf_le {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (h : IsLargeBase s₀ (K * m)) (R : ℝ) {Λ : ℝ} (hΛ : 0 ≤ Λ) (T : Finset (Site d)) (M : ℕ) :
    (#(labelledLists d T (listLength R s₀) M
        (listPos s₀ (K * m) (listExp R s₀) (listScale R s₀)) Λ m) : ℝ) ≤
      #T * (2 * M + 1) ^ d * exp (entropyConst d (Λ * K) * listLength R s₀) := by
  rw [← entropyBase_pow d (mul_nonneg hΛ (by positivity))]
  exact card_labelledLists_listPos_le hK hm h (listExp R s₀) (listCopies R s₀) hΛ T M

/-- **Entropy of labelled lists, polynomial form.** If moreover `#T ≤ τ R^d`, `M ≤ μ R` and
`R ≥ 1`, the number of labelled lists is at most
`τ (2μ+1)^d R^{2d} exp (C₃ N)` with `C₃ = entropyConst d (Λ K)`. -/
theorem card_labelledLists_le_rpow {K m : ℕ} (hK : 1 ≤ K) (hm : 1 ≤ m)
    (h : IsLargeBase s₀ (K * m)) {R : ℝ} (hR : 1 ≤ R) {Λ τ μ : ℝ} (hΛ : 0 ≤ Λ)
    (T : Finset (Site d)) (M : ℕ) (hT : (#T : ℝ) ≤ τ * R ^ d) (hM : (M : ℝ) ≤ μ * R) :
    (#(labelledLists d T (listLength R s₀) M
        (listPos s₀ (K * m) (listExp R s₀) (listScale R s₀)) Λ m) : ℝ) ≤
      τ * (2 * μ + 1) ^ d * R ^ (2 * d) * exp (entropyConst d (Λ * K) * listLength R s₀) := by
  have hc := card_labelledLists_listPositionsOf_le hK hm h R hΛ T M
  set E := exp (entropyConst d (Λ * K) * listLength R s₀)
  have hRd : 0 < R ^ d := pow_pos (by linarith) d
  have hτ : 0 ≤ τ := by
    have : 0 ≤ τ * R ^ d := (Nat.cast_nonneg _).trans hT
    exact nonneg_of_mul_nonneg_left this hRd
  have hM' : (2 * M + 1 : ℝ) ≤ (2 * μ + 1) * R := by
    have : (1 : ℝ) ≤ 1 * R := by linarith
    linarith
  have hMd : (2 * M + 1 : ℝ) ^ d ≤ ((2 * μ + 1) * R) ^ d :=
    pow_le_pow_left₀ (by positivity) hM' d
  calc _ ≤ #T * (2 * M + 1 : ℝ) ^ d * E := hc
    _ ≤ (τ * R ^ d) * ((2 * μ + 1) * R) ^ d * E := by gcongr
    _ = τ * (2 * μ + 1) ^ d * R ^ (2 * d) * E := by
        rw [mul_pow, show 2 * d = d + d by ring, pow_add]; ring

end SandpileBall
