import SandpilePercolationBall.LocalDensity.CellChoice
import SandpilePercolationBall.Combinatorics.IntCount
import SandpilePercolationBall.LinearAlgebra.DeletionsExp

/-!
# Counting the choices of a row of cells

The set `cellChoices n 𝒩 j m₁ B m₂` consists of a net member in `𝒩`, one of the `n^{d-1}` rows,
a set of at most `m₁` exceptional positions among the `n` positions of the row, and labels in
`[-B, B]^d` with total variation at most `m₂` along the row. The labels are determined by the
first label, in `[-B, B]^d`, and by the increments, a vector of `ℤ^{n d}` of `ℓ¹` norm at most
`m₂`; hence (`card_cellChoices_le`)
`#choices ≤ |𝒩| n^{d-1} (∑_{i ≤ m₁} (n choose i)) (2B+1)^d 2^{m₂} (n d + m₂ choose m₂)`.

With `∑_{i ≤ m} (J choose i) ≤ exp (A m + J / A)` for `A ≥ 1`, this is at most
`|𝒩| N^{d-1} (2B+1)^d exp (c N)` for `n ≤ N`, `0 < c ≤ 1`, `m₁ ≤ c² N / 36` and
`m₂ ≤ c² N / (36 (d + 1))` (`card_cellChoices_le_exp`).

## Main statements

* `SandpileBall.card_rowLabels_le`: counting the labels along a row.
* `SandpileBall.card_cellChoices_le`: the exact product bound.
* `SandpileBall.card_cellChoices_le_exp`, `SandpileBall.card_cellChoices_floor_le_exp`,
  `SandpileBall.exists_card_cellChoices_le_exp`: the
  number of choices is `|𝒩| N^{d-1} (2B+1)^d exp (c N)` when the number of exceptional positions
  and the variation of the labels are small multiples of `N`.
-/

open Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Exact counts -/

/-- The number of subsets of `Fin n` with at most `m` elements is at most
`∑_{i ≤ m} (n choose i)`. -/
theorem card_filter_card_le_le_sum_choose (n m : ℕ) :
    #(univ.filter fun S : Finset (Fin n) => #S ≤ m) ≤ ∑ i ∈ range (m + 1), n.choose i := by
  calc #(univ.filter fun S : Finset (Fin n) => #S ≤ m)
      ≤ #((range (m + 1)).biUnion fun i => powersetCard i (univ : Finset (Fin n))) := by
        refine card_le_card fun S hS => ?_
        rw [mem_filter] at hS
        rw [mem_biUnion]
        exact ⟨#S, mem_range.2 (Nat.lt_succ_of_le hS.2), mem_powersetCard.2 ⟨subset_univ _, rfl⟩⟩
    _ ≤ ∑ i ∈ range (m + 1), #(powersetCard i (univ : Finset (Fin n))) := card_biUnion_le
    _ = ∑ i ∈ range (m + 1), n.choose i := by simp [card_powersetCard]

/-- Labels along a row agreeing at the first position and with the same increments agree. -/
theorem eq_of_rowIncr_eq {n : ℕ} {lab lab' : Fin n → Fin d → ℤ}
    (h0 : ∀ h : 0 < n, lab ⟨0, h⟩ = lab' ⟨0, h⟩) (hinc : rowIncr lab = rowIncr lab') :
    lab = lab' := by
  have key : ∀ (k : ℕ) (hk : k < n), lab ⟨k, hk⟩ = lab' ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro hk
      funext l
      have h1 := congr_fun hinc (⟨k, by omega⟩, l)
      simp only [rowIncr, nextPos_of_lt (t := (⟨k, by omega⟩ : Fin n)) hk] at h1
      have h2 := congr_fun (ih (by omega)) l
      omega
  funext t
  exact key t t.isLt

/-- **Counting labels along a row.** The label sequences along a row of length `n` with labels in
`[-B, B]^d` and total variation at most `m` number at most `(2B+1)^d 2^m (n d + m choose m)`. -/
theorem card_rowLabels_le (n d B m : ℕ) :
    #(rowLabels n d B m) ≤ (2 * B + 1) ^ d * (2 ^ m * (n * d + m).choose m) := by
  classical
  set f : (Fin n → Fin d → ℤ) → (Fin d → ℤ) × (Fin n × Fin d → ℤ) := fun lab =>
    (fun l => if h : 0 < n then lab ⟨0, h⟩ l else 0, rowIncr lab)
  set S₁ := Fintype.piFinset fun _ : Fin d => Icc (-(B : ℤ)) B
  set S₂ := (Fintype.piFinset fun _ : Fin n × Fin d => Icc (-(m : ℤ)) m).filter
    fun v => ∑ p, (v p).natAbs ≤ m
  calc #(rowLabels n d B m) ≤ #(S₁ ×ˢ S₂) := by
        refine card_le_card_of_injOn f (fun lab hlab => ?_) fun lab _ lab' _ h => ?_
        · rw [mem_coe, mem_rowLabels] at hlab
          rw [mem_coe, mem_product]
          refine ⟨Fintype.mem_piFinset.2 fun l => ?_,
            mem_filter.2 ⟨Fintype.mem_piFinset.2 fun p => ?_, hlab.2⟩⟩
          · simp only [f]
            split_ifs with h
            · exact Finset.mem_Icc.2 (abs_le.1 (hlab.1 _ l))
            · simp
          · have h1 : (rowIncr lab p).natAbs ≤ m :=
              (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)).trans hlab.2
            rw [Finset.mem_Icc, ← abs_le, ← Int.natCast_natAbs]
            exact_mod_cast h1
        · simp only [f, Prod.mk.injEq] at h
          refine eq_of_rowIncr_eq (fun hn => funext fun l => ?_) h.2
          simpa [hn] using congr_fun h.1 l
    _ = #S₁ * #S₂ := card_product _ _
    _ ≤ (2 * B + 1) ^ d * (2 ^ m * (n * d + m).choose m) := by
        gcongr
        · rw [Fintype.card_piFinset_const, Int.card_Icc]
          apply le_of_eq
          congr 1
          omega
        · simpa [Fintype.card_prod] using card_filter_sum_natAbs_le_two_pow (Fin n × Fin d) m

/-- **Counting the choices.** -/
theorem card_cellChoices_le (n : ℕ) (𝒩 : Finset (Space d → ℝ)) (j : Fin d) (m₁ B m₂ : ℕ) :
    #(cellChoices n 𝒩 j m₁ B m₂) ≤ #𝒩 * (n ^ (d - 1) * ((∑ i ∈ range (m₁ + 1), n.choose i) *
      ((2 * B + 1) ^ d * (2 ^ m₂ * (n * d + m₂).choose m₂)))) := by
  rw [card_cellChoices]
  gcongr
  · exact card_filter_card_le_le_sum_choose n m₁
  · exact card_rowLabels_le n d B m₂

/-! ### Exponential bounds -/

/-- For `A ≥ 1`, `∑_{i ≤ m} (J choose i) ≤ exp (A m + J / A)`. -/
theorem sum_range_choose_le_exp_mul_add (J m : ℕ) {A : ℝ} (hA : 1 ≤ A) :
    ∑ i ∈ range (m + 1), (J.choose i : ℝ) ≤ Real.exp (A * m + J / A) := by
  have hA0 : 0 < A := by linarith
  have h := sum_range_choose_mul_pow_le J m (q := 1) zero_le_one hA
  simp only [one_pow, mul_one] at h
  refine h.trans ?_
  rw [Real.exp_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · calc A ^ m ≤ Real.exp A ^ m := by
          gcongr
          linarith [Real.add_one_le_exp A]
      _ = Real.exp (A * m) := by rw [← Real.exp_nat_mul, mul_comm]
  · calc (1 + 1 / A) ^ J ≤ Real.exp (1 / A) ^ J := by
          gcongr
          linarith [Real.add_one_le_exp (1 / A)]
      _ = Real.exp (J / A) := by rw [← Real.exp_nat_mul, mul_one_div]

private lemma scalar_subsets {c N m : ℝ} (hc : 0 < c) (hm : m ≤ c ^ 2 / 36 * N) :
    6 / c * m + N / (6 / c) ≤ c * N / 3 := by
  have h1 : 6 / c * m ≤ c * N / 6 :=
    calc 6 / c * m ≤ 6 / c * (c ^ 2 / 36 * N) := by gcongr
      _ = c * N / 6 := by field_simp; ring
  have h2 : N / (6 / c) = c * N / 6 := by field_simp
  linarith

private lemma scalar_incr {c N m D : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hm : m ≤ c ^ 2 / (36 * D) * N) (hmN : m ≤ N) :
    6 * D / c * m + (N * (D - 1) + m) / (6 * D / c) ≤ c * N / 3 := by
  have hD0 : 0 < D := by linarith
  have h1 : 6 * D / c * m ≤ c * N / 6 :=
    calc 6 * D / c * m ≤ 6 * D / c * (c ^ 2 / (36 * D) * N) := by gcongr
      _ = c * N / 6 := by field_simp; ring
  have h2 : (N * (D - 1) + m) / (6 * D / c) ≤ c * N / 6 := by
    rw [div_le_iff₀ (by positivity)]
    calc N * (D - 1) + m ≤ N * D := by linarith
      _ = c * N / 6 * (6 * D / c) := by field_simp
  linarith

private lemma scalar_small {c D N : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hD : 1 ≤ D) (hN : 0 ≤ N) :
    c ^ 2 / (36 * D) * N ≤ N ∧ c ^ 2 / (36 * D) * N ≤ c * N / 3 := by
  have h1 : c ^ 2 / (36 * D) ≤ c / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : c ^ 2 ≤ c := by
      rw [sq]
      exact mul_le_of_le_one_left hc.le hc1
    have h3 : c * 3 ≤ c * (36 * D) := mul_le_mul_of_nonneg_left (by linarith) hc.le
    linarith
  constructor
  · calc c ^ 2 / (36 * D) * N ≤ c / 3 * N := by gcongr
      _ ≤ 1 * N := by gcongr; linarith
      _ = N := one_mul N
  · calc c ^ 2 / (36 * D) * N ≤ c / 3 * N := by gcongr
      _ = c * N / 3 := by ring

/-- **The number of choices is subexponential**, explicit form. For `0 < c ≤ 1`, `n ≤ N`, at
most `c² N / 36` exceptional positions and a variation of the labels at most
`c² N / (36 (d + 1))`, there are at most `|𝒩| N^{d-1} (2B+1)^d exp (c N)` choices. -/
theorem card_cellChoices_le_exp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n N : ℕ} (hnN : n ≤ N)
    (𝒩 : Finset (Space d → ℝ)) (j : Fin d) {m₁ B m₂ : ℕ} (hm₁ : (m₁ : ℝ) ≤ c ^ 2 / 36 * N)
    (hm₂ : (m₂ : ℝ) ≤ c ^ 2 / (36 * (d + 1)) * N) :
    (#(cellChoices n 𝒩 j m₁ B m₂) : ℝ) ≤
      #𝒩 * N ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * N) := by
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd1 : (1 : ℝ) ≤ d + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hm₂N : (m₂ : ℝ) ≤ N := hm₂.trans (scalar_small hc hc1 hd1 hN0).1
  -- the exceptional sets
  have hsub : ((∑ i ∈ range (m₁ + 1), n.choose i : ℕ) : ℝ) ≤ Real.exp (c * N / 3) := by
    have hA : (1 : ℝ) ≤ 6 / c := by rw [le_div_iff₀ hc]; linarith
    push_cast
    calc ∑ i ∈ range (m₁ + 1), (n.choose i : ℝ) ≤ ∑ i ∈ range (m₁ + 1), (N.choose i : ℝ) := by
          gcongr
      _ ≤ Real.exp (6 / c * m₁ + N / (6 / c)) := sum_range_choose_le_exp_mul_add N m₁ hA
      _ ≤ Real.exp (c * N / 3) := Real.exp_le_exp.2 (scalar_subsets hc hm₁)
  -- the signs of the increments
  have hsign : ((2 ^ m₂ : ℕ) : ℝ) ≤ Real.exp (c * N / 3) := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm : (m₂ : ℝ) ≤ c * N / 3 := hm₂.trans (scalar_small hc hc1 hd1 hN0).2
    push_cast
    calc (2 : ℝ) ^ m₂ ≤ Real.exp 1 ^ m₂ := by gcongr
      _ = Real.exp m₂ := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ Real.exp (c * N / 3) := Real.exp_le_exp.2 hm
  -- the absolute values of the increments
  have hincr : (((n * d + m₂).choose m₂ : ℕ) : ℝ) ≤ Real.exp (c * N / 3) := by
    have hA : (1 : ℝ) ≤ 6 * (d + 1) / c := by
      rw [le_div_iff₀ hc]
      linarith
    have hle : (n * d + m₂).choose m₂ ≤ (N * d + m₂).choose m₂ :=
      Nat.choose_le_choose m₂ (by gcongr)
    calc (((n * d + m₂).choose m₂ : ℕ) : ℝ) ≤ ((N * d + m₂).choose m₂ : ℝ) := by
          exact_mod_cast hle
      _ ≤ ∑ i ∈ range (m₂ + 1), ((N * d + m₂).choose i : ℝ) :=
          single_le_sum (f := fun i => ((N * d + m₂).choose i : ℝ)) (fun _ _ => by positivity)
            (mem_range.2 (Nat.lt_succ_self m₂))
      _ ≤ Real.exp (6 * (d + 1) / c * m₂ + ((N * d + m₂ : ℕ) : ℝ) / (6 * (d + 1) / c)) :=
          sum_range_choose_le_exp_mul_add _ m₂ hA
      _ ≤ Real.exp (c * N / 3) := by
          have e : ((N * d + m₂ : ℕ) : ℝ) = N * ((d + 1 : ℝ) - 1) + m₂ := by push_cast; ring
          rw [e]
          exact Real.exp_le_exp.2 (scalar_incr hc hd1 hm₂ hm₂N)
  -- the rows
  have hrow : ((n ^ (d - 1) : ℕ) : ℝ) ≤ (N : ℝ) ^ (d - 1) := by
    push_cast
    gcongr
  -- assembly
  have hcard := card_cellChoices_le n 𝒩 j m₁ B m₂
  have hcard' : (#(cellChoices n 𝒩 j m₁ B m₂) : ℝ) ≤ #𝒩 * (((n ^ (d - 1) : ℕ) : ℝ) *
      (((∑ i ∈ range (m₁ + 1), n.choose i : ℕ) : ℝ) * (((2 * B + 1) ^ d : ℕ) *
        (((2 ^ m₂ : ℕ) : ℝ) * (((n * d + m₂).choose m₂ : ℕ) : ℝ))))) := by
    exact_mod_cast hcard
  refine hcard'.trans ?_
  have hexp : Real.exp (c * N) =
      Real.exp (c * N / 3) * (Real.exp (c * N / 3) * Real.exp (c * N / 3)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [hexp]
  calc (#𝒩 : ℝ) * (((n ^ (d - 1) : ℕ) : ℝ) * (((∑ i ∈ range (m₁ + 1), n.choose i : ℕ) : ℝ) *
        (((2 * B + 1) ^ d : ℕ) * (((2 ^ m₂ : ℕ) : ℝ) * (((n * d + m₂).choose m₂ : ℕ) : ℝ)))))
      ≤ #𝒩 * ((N : ℝ) ^ (d - 1) * (Real.exp (c * N / 3) *
        (((2 * B + 1) ^ d : ℕ) * (Real.exp (c * N / 3) * Real.exp (c * N / 3))))) := by
        gcongr
    _ = #𝒩 * N ^ (d - 1) * (2 * B + 1) ^ d *
          (Real.exp (c * N / 3) * (Real.exp (c * N / 3) * Real.exp (c * N / 3))) := by
        push_cast
        ring

/-- **The number of choices is subexponential**, with the bounds `⌊c² n / 36⌋` on the number of
exceptional positions and `⌊c² n / (36 (d + 1))⌋` on the variation of the labels, for `0 < c ≤ 1`
and `n ≤ N`. -/
theorem card_cellChoices_floor_le_exp {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n N : ℕ}
    (hnN : n ≤ N) (𝒩 : Finset (Space d → ℝ)) (j : Fin d) (B : ℕ) :
    (#(cellChoices n 𝒩 j ⌊c ^ 2 / 36 * n⌋₊ B ⌊c ^ 2 / (36 * (d + 1)) * n⌋₊) : ℝ) ≤
      #𝒩 * N ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * N) := by
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  refine card_cellChoices_le_exp hc hc1 hnN 𝒩 j ?_ ?_
  · exact (Nat.floor_le (by positivity)).trans (by gcongr)
  · exact (Nat.floor_le (by positivity)).trans (by gcongr)

/-- **The number of choices is subexponential.** For every `c > 0` there are `ε₁, ε₂ > 0` (one can
take `ε₁ = c'² / 36` and `ε₂ = c'² / (36 (d + 1))`, `c' = min c 1`) such that, for `n ≤ N`, at most
`ε₁ N` exceptional positions and a variation of the labels at most `ε₂ N`, there are at most
`|𝒩| N^{d-1} (2B+1)^d exp (c N)` choices. -/
theorem exists_card_cellChoices_le_exp (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ ε₁ > (0 : ℝ), ∃ ε₂ > (0 : ℝ), ∀ (n N : ℕ) (𝒩 : Finset (Space d → ℝ)) (j : Fin d)
      (m₁ B m₂ : ℕ), n ≤ N → (m₁ : ℝ) ≤ ε₁ * N → (m₂ : ℝ) ≤ ε₂ * N →
      (#(cellChoices n 𝒩 j m₁ B m₂) : ℝ) ≤
        #𝒩 * N ^ (d - 1) * (2 * B + 1) ^ d * Real.exp (c * N) := by
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  refine ⟨c' ^ 2 / 36, by positivity, c' ^ 2 / (36 * (d + 1)), by positivity,
    fun n N 𝒩 j m₁ B m₂ hnN hm₁ hm₂ => ?_⟩
  refine (card_cellChoices_le_exp hc'0 (min_le_right _ _) hnN 𝒩 j hm₁ hm₂).trans ?_
  gcongr
  exact min_le_left _ _

end SandpileBall
