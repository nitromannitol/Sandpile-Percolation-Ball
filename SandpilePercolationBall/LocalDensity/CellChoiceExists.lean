import SandpilePercolationBall.LocalDensity.CellChoice

/-!
# Existence of a valid choice of a row of cells

Let `W, F` satisfy the conclusions `IsCellApprox b L K k d_* ν α σ ε W F s` of the cell lemma, with
`n = ⌊L k⌋` cells per side, `h = 1/(K k)` and `ε` small compared with `α`. Fix a direction `j`,
a label scale `ζ > 0` and thresholds `θ₁, θ₂ > 0`. Then there is a choice `χ` with net member `F`
(`exists_isValidChoice_of_isCellApprox`):

* at most `θ₁ n` exceptional positions and labels in `[-B, B]^d` with total variation at most
  `θ₂ n` along the row, where `B ≥ ε K k / ζ + 1`;
* on every good cell `C` of the row, `|W - p_C| ≤ (2 d ζ + 2 ε) h²` on `B̄_{2h}(X_C)`;
* at least `α k / (4 L^{d-1})` good positions.

## Proof

Round the slopes with a common offset `U` (`exists_offset_rounding`): the labels
`λ_C = ⌊s_C / (ζ h) + U⌋` have total variation over the successive pairs at most
`ε k^{d-1} / (ζ h) = ε K k^d / ζ`, and `|s_C - ζ h λ_C| ≤ ζ h` coordinatewise, so that on
`B̄_{2h}(X_C)` the rounding costs `d ζ h · 2h`. On a cell where `W - F` is near an affine function
with slope `s_C` up to `ε h²`, the Taylor accuracy (3) then gives
`|W - p_C| ≤ ε h² + ε h² + 2 d ζ h²`, with the constant of `p_C` equal to the affine constant plus
`F(X_C)`. The labels are bounded by `|s_C| / (ζ h) + 1 ≤ ε K k / ζ + 1` by (5).

Rows are selected by Markov's inequality. The rows with more than `θ₁ n` exceptional cells, or
with variation more than `θ₂ n`, number at most `ε k^d / (θ₁ n) + ε K k^d / (ζ θ₂ n)`, so they
contain at most `(ε / θ₁ + ε K / (ζ θ₂)) k^d` cells. The designated non-exceptional cells number at
least `(α / 2 - ε) k^d`, so at least `(α / 4) k^d` of them lie on the remaining rows, and one of
these `≤ n^{d-1}` rows contains at least `(α / 4) k^d / n^{d-1} ≥ α k / (4 L^{d-1})` of them.

## Main statements

* `SandpileBall.exists_row_of_sum_le`: choosing a row by Markov's inequality.
* `SandpileBall.exists_abs_sub_cellPoly_le`: accuracy of the polynomial of a cell.
* `SandpileBall.exists_isValidChoice_of_bounds`: existence of a valid choice from the five
  conclusions of the cell lemma, for a grid of `n^d` cells.
* `SandpileBall.exists_isValidChoice_of_isCellApprox`: the same from `IsCellApprox`.
-/

open Metric Laplacian Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Scalar inequalities -/

/-- Rounding `x / τ` with an offset `u ∈ [0, 1)` costs at most `τ`: `|x - τ ⌊x / τ + u⌋| ≤ τ`. -/
theorem abs_sub_mul_floor_div_add_le {x τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |x - τ * ⌊x / τ + u⌋| ≤ τ := by
  have h1 := Int.floor_le (x / τ + u)
  have h2 := Int.lt_floor_add_one (x / τ + u)
  have hle : |x / τ - ⌊x / τ + u⌋| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hu.1, hu.2]
  have e : x - τ * ⌊x / τ + u⌋ = τ * (x / τ - ⌊x / τ + u⌋) := by
    field_simp
  rw [e, abs_mul, abs_of_pos hτ]
  calc τ * |x / τ - ⌊x / τ + u⌋| ≤ τ * 1 := by gcongr
    _ = τ := mul_one τ

/-- The rounded value `⌊x / τ + u⌋`, `u ∈ [0, 1)`, is at most `|x| / τ + 1` in absolute value. -/
theorem abs_floor_div_add_le {x τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |(⌊x / τ + u⌋ : ℝ)| ≤ |x| / τ + 1 := by
  have h1 := Int.floor_le (x / τ + u)
  have h2 := Int.lt_floor_add_one (x / τ + u)
  have h3 : |x / τ| = |x| / τ := by rw [abs_div, abs_of_pos hτ]
  have h4 := neg_abs_le (x / τ)
  have h5 := le_abs_self (x / τ)
  rw [abs_le]
  constructor <;> linarith [hu.1, hu.2]

private lemma scalar_markov_row {x S n θ c : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (hx : x ≤ S / (θ * n)) (hS : 12 * S ≤ c * θ) : n * x ≤ c / 12 := by
  have h1 : n * x ≤ n * (S / (θ * n)) := mul_le_mul_of_nonneg_left hx hn.le
  have e : n * (S / (θ * n)) = S / θ := by field_simp
  have h2 : S / θ ≤ c / 12 := by
    rw [div_le_iff₀ hθ]
    linarith
  linarith

private lemma scalar_count_le {α L k x : ℝ} (hd : 1 ≤ d) (hα : 0 ≤ α) (hk : 0 < k) (hL : 0 < L)
    (hx : 0 < x) (hxL : x ≤ L * k) :
    α / (4 * L ^ (d - 1)) * k ≤ α / 4 * k ^ d / x ^ (d - 1) := by
  have hL' : L ^ (d - 1) ≠ 0 := by positivity
  have hk' : k * k ^ (d - 1) = k ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [le_div_iff₀ (by positivity)]
  calc α / (4 * L ^ (d - 1)) * k * x ^ (d - 1)
      ≤ α / (4 * L ^ (d - 1)) * k * (L * k) ^ (d - 1) := by gcongr
    _ = α / 4 * k ^ d := by
        rw [mul_pow, ← hk']
        field_simp

/-! ### Choosing a row -/

/-- **Choosing a row by Markov's inequality.** Let `bad r`, `var r`, `des r`, `good r` be
nonnegative integers attached to the rows `r` of a family of at most `M` rows, with `good r ≤ n`,
`des r ≤ good r + bad r`, `∑ bad ≤ ε P`, `∑ var ≤ V` and `∑ des ≥ α P / 2`. If `12 ε ≤ α`,
`12 ε ≤ α θ₁` and `12 V ≤ α θ₂ P`, some row has `bad r ≤ θ₁ n`, `var r ≤ θ₂ n` and
`good r · M ≥ α P / 4`. -/
theorem exists_row_of_sum_le {R : Type*} [Fintype R] {bad des good var : R → ℕ} {n : ℕ}
    {M P α ε V θ₁ θ₂ : ℝ} (hn : 0 < n) (hP : 0 < P) (hα : 0 < α) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hR : (Fintype.card R : ℝ) ≤ M) (hgood : ∀ r, good r ≤ n)
    (hdes : ∀ r, des r ≤ good r + bad r) (hbad : ∑ r, (bad r : ℝ) ≤ ε * P)
    (hvar : ∑ r, (var r : ℝ) ≤ V) (hdesP : α / 2 * P ≤ ∑ r, (des r : ℝ)) (h₀ : 12 * ε ≤ α)
    (h₁ : 12 * ε ≤ α * θ₁) (h₂ : 12 * V ≤ α * θ₂ * P) :
    ∃ r, (bad r : ℝ) ≤ θ₁ * n ∧ (var r : ℝ) ≤ θ₂ * n ∧ α / 4 * P ≤ good r * M := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the rows with many exceptional cells or a large variation
  set A₁ := univ.filter fun r => θ₁ * n < (bad r : ℝ) with hA₁
  set A₂ := univ.filter fun r => θ₂ * n < (var r : ℝ) with hA₂
  have hnA₁ : n * (#A₁ : ℝ) ≤ α * P / 12 := by
    refine scalar_markov_row hnR hθ₁
      (card_filter_lt_le_sum_div univ (fun r _ => Nat.cast_nonneg _) (by positivity)) ?_
    have := mul_le_mul_of_nonneg_right h₁ hP.le
    linarith
  have hnA₂ : n * (#A₂ : ℝ) ≤ α * P / 12 := by
    refine scalar_markov_row hnR hθ₂
      (card_filter_lt_le_sum_div univ (fun r _ => Nat.cast_nonneg _) (by positivity)) ?_
    linarith
  -- the remaining rows carry many good cells
  set G := univ.filter fun r => (bad r : ℝ) ≤ θ₁ * n ∧ (var r : ℝ) ≤ θ₂ * n with hG
  set Gc := univ.filter fun r => ¬ ((bad r : ℝ) ≤ θ₁ * n ∧ (var r : ℝ) ≤ θ₂ * n) with hGc
  have hGcsum : ∑ r ∈ Gc, (good r : ℝ) ≤ α * P / 6 := by
    have hsub : Gc ⊆ A₁ ∪ A₂ := by
      intro r hr
      rw [hGc, mem_filter, not_and_or, not_le, not_le] at hr
      rw [mem_union, hA₁, hA₂, mem_filter, mem_filter]
      rcases hr.2 with h | h
      · exact Or.inl ⟨mem_univ _, h⟩
      · exact Or.inr ⟨mem_univ _, h⟩
    have hcu : (#Gc : ℝ) ≤ #A₁ + #A₂ := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le A₁ A₂)
    calc ∑ r ∈ Gc, (good r : ℝ) ≤ ∑ _r ∈ Gc, (n : ℝ) :=
          sum_le_sum fun r _ => by exact_mod_cast hgood r
      _ = #Gc * (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (#A₁ + #A₂) * (n : ℝ) := by gcongr
      _ ≤ α * P / 6 := by linarith
  have hsumGood : ∑ r, (des r : ℝ) - ∑ r, (bad r : ℝ) ≤ ∑ r, (good r : ℝ) := by
    rw [sub_le_iff_le_add, ← sum_add_distrib]
    exact sum_le_sum fun r _ => by exact_mod_cast hdes r
  have hGsum : α / 4 * P ≤ ∑ r ∈ G, (good r : ℝ) := by
    have h := sum_filter_add_sum_filter_not univ
      (fun r => (bad r : ℝ) ≤ θ₁ * n ∧ (var r : ℝ) ≤ θ₂ * n) fun r => (good r : ℝ)
    rw [← hG, ← hGc] at h
    have hεP : 12 * (ε * P) ≤ α * P := by
      have := mul_le_mul_of_nonneg_right h₀ hP.le
      linarith
    linarith
  -- one of the remaining rows carries many good cells
  have hGne : G.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hGe
    rw [hGe, sum_empty] at hGsum
    have : 0 < α / 4 * P := by positivity
    linarith
  have hcmp : ∑ _r ∈ G, α / 4 * P ≤ ∑ r ∈ G, (good r : ℝ) * M := by
    rw [sum_const, nsmul_eq_mul, ← sum_mul]
    have hGM : (#G : ℝ) ≤ M := (Nat.cast_le.2 (card_le_univ G)).trans hR
    have hM : 0 ≤ M := (Nat.cast_nonneg _).trans hGM
    calc (#G : ℝ) * (α / 4 * P) ≤ M * (α / 4 * P) := by gcongr
      _ ≤ M * ∑ r ∈ G, (good r : ℝ) := by gcongr
      _ = (∑ r ∈ G, (good r : ℝ)) * M := mul_comm _ _
  obtain ⟨r, hrG, hr⟩ := exists_le_of_sum_le hGne hcmp
  rw [hG, mem_filter] at hrG
  exact ⟨r, hrG.2.1, hrG.2.2, hr⟩

/-! ### Accuracy on a cell -/

/-- **Accuracy of the polynomial of a cell.** If `W - F` is within `η` of an affine function with
slope `a` on `B̄_ρ(X₀)`, `F` is within `η` of its second order Taylor polynomial at `X₀` there,
and the label `λ` satisfies `|aₗ - τ λₗ| ≤ τ`, then `W` is within `2 η + d τ ρ` of
`cellPoly F X₀ τ λ c` on `B̄_ρ(X₀)` for some constant `c`. -/
theorem exists_abs_sub_cellPoly_le {W F : Space d → ℝ} {X₀ : Space d} {ρ η τ : ℝ}
    {a : Fin d → ℝ} {lab : Fin d → ℤ} (hNA : IsNearAffine (fun X => W X - F X) X₀ ρ η a)
    (hT : ∀ X ∈ closedBall X₀ ρ, |F X - taylorPoly F X₀ 2 X| ≤ η)
    (hlab : ∀ l, |a l - τ * lab l| ≤ τ) (hτ : 0 ≤ τ) :
    ∃ c : ℝ, ∀ X ∈ closedBall X₀ ρ, |W X - cellPoly F X₀ τ lab c X| ≤ 2 * η + d * τ * ρ := by
  obtain ⟨c₀, hc₀⟩ := hNA
  refine ⟨c₀ + F X₀, fun X hX => ?_⟩
  have h1 : |W X - F X - c₀ - ∑ l, a l * (X l - X₀ l)| ≤ η := hc₀ X hX
  have h2 := hT X hX
  have hcoord : ∀ l, |X l - X₀ l| ≤ ρ := fun l => by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le X X₀ l).trans (mem_closedBall.1 hX)
  have h3 : |∑ l, (a l - τ * lab l) * (X l - X₀ l)| ≤ d * τ * ρ := by
    calc |∑ l, (a l - τ * lab l) * (X l - X₀ l)|
        ≤ ∑ l, |(a l - τ * lab l) * (X l - X₀ l)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin d, τ * ρ := by
          refine sum_le_sum fun l _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hlab l) (hcoord l) (abs_nonneg _) hτ
      _ = d * τ * ρ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have e : W X - cellPoly F X₀ τ lab (c₀ + F X₀) X =
      (W X - F X - c₀ - ∑ l, a l * (X l - X₀ l)) + (F X - taylorPoly F X₀ 2 X) +
        ∑ l, (a l - τ * lab l) * (X l - X₀ l) := by
    have hs : ∑ l, (a l - τ * lab l) * (X l - X₀ l) =
        ∑ l, a l * (X l - X₀ l) - τ * ∑ l, (lab l : ℝ) * (X l - X₀ l) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [hs, cellPoly]
    ring
  rw [e]
  calc |(W X - F X - c₀ - ∑ l, a l * (X l - X₀ l)) + (F X - taylorPoly F X₀ 2 X) +
        ∑ l, (a l - τ * lab l) * (X l - X₀ l)|
      ≤ |W X - F X - c₀ - ∑ l, a l * (X l - X₀ l)| + |F X - taylorPoly F X₀ 2 X| +
        |∑ l, (a l - τ * lab l) * (X l - X₀ l)| :=
        (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ η + η + d * τ * ρ := by gcongr
    _ = 2 * η + d * τ * ρ := by ring

/-! ### Existence of a valid choice -/

open Classical in
/-- **Existence of a valid choice**, from the conclusions of the cell lemma for a grid of `n^d`
cells. Assume (1) at most `ε k^d` cells where `W - F` is not within `ε h²` of an affine function
with slope `s_C` on `B̄_{2h}(X_C)`, (2) a total variation of the slopes at most `ε k^{d-1}` in the
direction `j`, (3) `|F - T₂F(X_C)| ≤ ε h²` on every `B̄_{2h}(X_C)`, (4) at least `(α/2) k^d`
designated cells and (5) `|s_C| ≤ ε`. If `12 ε ≤ α`, `12 ε ≤ α θ₁` and `12 ε K ≤ α ζ θ₂`, there is
a choice with net member `F`, at most `θ₁ n` exceptional positions and labels in `[-B, B]^d` with
variation at most `θ₂ n` along the row (`ε K k / ζ + 1 ≤ B`), valid for `W` with tolerance
`(2 d ζ + 2 ε) h²` and at least `(α/4) k^d / n^{d-1}` good positions. -/
theorem exists_isValidChoice_of_bounds {n : ℕ} {b : Fin d → ℝ} {K : ℝ} {k : ℕ}
    {dstar ν α σ ε : ℝ} {W F : Space d → ℝ} {s : (Fin d → Fin n) → Fin d → ℝ} (j : Fin d)
    (h₁ : (#(univ.filter fun i => ¬ IsNearAffine (fun X => W X - F X) (cellCenter b k i)
      (2 / (K * k)) (ε / (K * k) ^ 2) (s i)) : ℝ) ≤ ε * k ^ d)
    (h₂ : ∑ p ∈ succPairs n j, ∑ l, |s p.1 l - s p.2 l| ≤ ε * k ^ (d - 1))
    (h₃ : ∀ i : Fin d → Fin n, ∀ Y ∈ closedBall (cellCenter b k i) (2 / (K * k)),
      |F Y - taylorPoly F (cellCenter b k i) 2 Y| ≤ ε / (K * k) ^ 2)
    (h₄ : α / 2 * k ^ d ≤ (#(univ.filter fun i : Fin d → Fin n =>
      4 * ν < σ * (-Δ F (cellCenter b k i) / (2 * d) - dstar)) : ℝ))
    (h₅ : ∀ (i : Fin d → Fin n) (l : Fin d), |s i l| ≤ ε)
    (hk : 0 < k) (hK : 0 < K) (hα : 0 < α) {ζ θ₁ θ₂ : ℝ} (hζ : 0 < ζ) (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hε : 12 * ε ≤ α) (hε₁ : 12 * ε ≤ α * θ₁) (hε₂ : 12 * ε * K ≤ α * ζ * θ₂)
    {B : ℕ} (hB : ε * K * k / ζ + 1 ≤ B) {𝒩 : Finset (Space d → ℝ)} (hF : F ∈ 𝒩) :
    ∃ χ ∈ cellChoices n 𝒩 j ⌊θ₁ * n⌋₊ B ⌊θ₂ * n⌋₊, χ.net = F ∧
      IsValidChoice b K k dstar ν σ ζ (2 * d * ζ + 2 * ε) (α / 4 * k ^ d / n ^ (d - 1)) W χ := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 1 ≤ d := j.pos
  have hP0 : (0 : ℝ) < (k : ℝ) ^ d := by positivity
  have hε0 : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h₁) hP0
  -- there are cells
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      have hc := h₄.trans (Nat.cast_le.2 (card_le_univ _))
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h, zero_pow (by omega),
        Nat.cast_zero] at hc
      have : 0 < α / 2 * (k : ℝ) ^ d := by positivity
      linarith
    · exact h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- rounding of the slopes with a common offset
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ζ / (K * k) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  obtain ⟨U, hU, hround⟩ := exists_offset_rounding (succPairs n j) s hτ0
  obtain ⟨lab, hlab⟩ : ∃ lab : (Fin d → Fin n) → Fin d → ℤ,
      ∀ i l, lab i l = ⌊s i l / τ + U l⌋ := ⟨fun i l => ⌊s i l / τ + U l⌋, fun _ _ => rfl⟩
  simp_rw [← hlab] at hround
  have hlabB : ∀ i l, |lab i l| ≤ (B : ℤ) := by
    intro i l
    have h1 := abs_floor_div_add_le (x := s i l) hτ0 (hU l)
    have h2 : |s i l| / τ ≤ ε * K * k / ζ := by
      rw [hτ, div_div_eq_mul_div]
      calc |s i l| * (K * k) / ζ ≤ ε * (K * k) / ζ := by
            gcongr
            exact h₅ i l
        _ = ε * K * k / ζ := by ring
    have h3 : ((|lab i l| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by
      rw [Int.cast_abs, hlab]
      push_cast
      linarith
    exact_mod_cast h3
  -- the choice attached to a row
  obtain ⟨badSet, hbadSet⟩ : ∃ badSet : ({l : Fin d // l ≠ j} → Fin n) → Finset (Fin n),
      ∀ r, badSet r = univ.filter fun t => ¬ IsNearAffine (fun X => W X - F X)
        (cellCenter b k (rowCell j r t)) (2 / (K * k)) (ε / (K * k) ^ 2) (s (rowCell j r t)) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨χ, hχnet, hχrow, hχbad, hχlabel⟩ : ∃ χ : ({l : Fin d // l ≠ j} → Fin n) →
      CellChoice d n j, (∀ r, (χ r).net = F) ∧ (∀ r, (χ r).row = r) ∧
        (∀ r, (χ r).bad = badSet r) ∧ (∀ r, (χ r).label = fun t => lab (rowCell j r t)) :=
    ⟨fun r => ⟨F, r, badSet r, fun t => lab (rowCell j r t)⟩, fun _ => rfl, fun _ => rfl,
      fun _ => rfl, fun _ => rfl⟩
  have hmem_good : ∀ r t, t ∈ (χ r).goodPositions b k dstar ν σ ↔
      t ∉ badSet r ∧ 4 * ν < σ * (-Δ F (cellCenter b k (rowCell j r t)) / (2 * d) - dstar) := by
    intro r t
    simp only [CellChoice.goodPositions, mem_filter, mem_univ, true_and, hχbad, hχnet, hχrow]
  -- choosing the row
  obtain ⟨r, hrbad, hrvar, hrgood⟩ := exists_row_of_sum_le (R := {l : Fin d // l ≠ j} → Fin n)
    (bad := fun r => #(badSet r))
    (des := fun r => #(univ.filter fun t =>
      4 * ν < σ * (-Δ F (cellCenter b k (rowCell j r t)) / (2 * d) - dstar)))
    (good := fun r => #((χ r).goodPositions b k dstar ν σ))
    (var := fun r => rowVariation (χ r).label) (M := (n : ℝ) ^ (d - 1)) (P := (k : ℝ) ^ d)
    (ε := ε) (V := ε * K * k ^ d / ζ) hn hP0 hα hθ₁ hθ₂
    (by rw [card_row]; push_cast; rfl)
    (fun r => (card_le_univ _).trans (Fintype.card_fin n).le)
    (fun r => by
      refine (card_le_card fun t ht => ?_).trans (card_union_le _ (badSet r))
      rw [mem_union, hmem_good]
      by_cases htb : t ∈ badSet r
      · exact Or.inr htb
      · exact Or.inl ⟨htb, (mem_filter.1 ht).2⟩)
    (by
      have hs : ∑ r, #(badSet r) = #(univ.filter fun i => ¬ IsNearAffine (fun X => W X - F X)
          (cellCenter b k i) (2 / (K * k)) (ε / (K * k) ^ 2) (s i)) := by
        simp_rw [hbadSet]
        exact sum_card_filter_rowCell j fun i => ¬ IsNearAffine (fun X => W X - F X)
          (cellCenter b k i) (2 / (K * k)) (ε / (K * k) ^ 2) (s i)
      calc ∑ r, (#(badSet r) : ℝ) = ((∑ r, #(badSet r) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ε * k ^ d := by rw [hs]; exact h₁)
    (by
      simp_rw [hχlabel]
      have h1 : ∑ r, ((rowVariation fun t => lab (rowCell j r t) : ℕ) : ℝ) ≤
          ∑ p ∈ succPairs n j, ∑ l, ((lab p.1 l - lab p.2 l).natAbs : ℝ) := by
        exact_mod_cast sum_rowVariation_le j lab
      refine h1.trans (hround.trans ?_)
      have hPk : (k : ℝ) ^ (d - 1) * k = (k : ℝ) ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd]
      calc (∑ p ∈ succPairs n j, ∑ l, |s p.1 l - s p.2 l|) / τ
          ≤ ε * (k : ℝ) ^ (d - 1) / τ := by gcongr
        _ = ε * K * k ^ d / ζ := by
            rw [hτ, div_div_eq_mul_div, ← hPk]
            ring)
    (by
      refine h₄.trans_eq ?_
      exact_mod_cast (sum_card_filter_rowCell j fun i =>
        4 * ν < σ * (-Δ F (cellCenter b k i) / (2 * d) - dstar)).symm)
    hε hε₁
    (by
      rw [mul_div_assoc', div_le_iff₀ hζ]
      have := mul_le_mul_of_nonneg_right hε₂ hP0.le
      linarith)
  -- the chosen row
  refine ⟨χ r, ?_, hχnet r, ⟨fun t ht => ?_, ?_⟩⟩
  · rw [mem_cellChoices, hχnet, hχbad, mem_rowLabels]
    refine ⟨hF, Nat.le_floor hrbad, fun t l => ?_, Nat.le_floor hrvar⟩
    rw [hχlabel]
    exact hlabB _ l
  · -- accuracy on the good cells
    rw [hmem_good] at ht
    have hNA : IsNearAffine (fun X => W X - F X) (cellCenter b k (rowCell j r t)) (2 / (K * k))
        (ε / (K * k) ^ 2) (s (rowCell j r t)) := by
      by_contra hc
      exact ht.1 (by rw [hbadSet]; exact mem_filter.2 ⟨mem_univ _, hc⟩)
    rw [hχrow, hχnet, hχlabel, ← hτ]
    obtain ⟨c, hc⟩ := exists_abs_sub_cellPoly_le (lab := lab (rowCell j r t)) hNA (h₃ _)
      (fun l => by
      rw [hlab]
      exact abs_sub_mul_floor_div_add_le hτ0 (hU l)) hτ0.le
    refine ⟨c, fun X hX => (hc X hX).trans_eq ?_⟩
    rw [hτ]
    field_simp
    ring
  · -- the number of good positions
    rw [div_le_iff₀ (by positivity)]
    exact hrgood

/-- **Existence of a valid choice.** If `W, F, s` satisfy the conclusions `IsCellApprox` of the
cell lemma, with `12 ε ≤ α`, `12 ε ≤ α θ₁` and `12 ε K ≤ α ζ θ₂`, then for every direction `j` and
every finite set `𝒩 ∋ F` there is a choice with net member `F`, at most `θ₁ n` exceptional
positions and labels in `[-B, B]^d` with variation at most `θ₂ n` along the row
(`n = ⌊L k⌋`, `ε K k / ζ + 1 ≤ B`), which is valid for `W` with tolerance `(2 d ζ + 2 ε) h²` and at
least `α k / (4 L^{d-1})` good positions. -/
theorem exists_isValidChoice_of_isCellApprox {b : Fin d → ℝ} {L K : ℝ} {k : ℕ}
    {dstar ν α σ ε : ℝ} {W F : Space d → ℝ} {s : (Fin d → Fin (cellCount L k)) → Fin d → ℝ}
    (hcell : IsCellApprox b L K k dstar ν α σ ε W F s) (hk : 0 < k) (hK : 0 < K) (hα : 0 < α)
    (j : Fin d) {ζ θ₁ θ₂ : ℝ} (hζ : 0 < ζ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hε : 12 * ε ≤ α)
    (hε₁ : 12 * ε ≤ α * θ₁) (hε₂ : 12 * ε * K ≤ α * ζ * θ₂) {B : ℕ}
    (hB : ε * K * k / ζ + 1 ≤ B) {𝒩 : Finset (Space d → ℝ)} (hF : F ∈ 𝒩) :
    ∃ χ ∈ cellChoices (cellCount L k) 𝒩 j ⌊θ₁ * cellCount L k⌋₊ B ⌊θ₂ * cellCount L k⌋₊,
      χ.net = F ∧
        IsValidChoice b K k dstar ν σ ζ (2 * d * ζ + 2 * ε) (α / (4 * L ^ (d - 1)) * k) W χ := by
  obtain ⟨χ, hχ, hnet, hval⟩ := exists_isValidChoice_of_bounds j
    hcell.card_not_isNearAffine_le (hcell.sum_succPairs_le j) hcell.abs_sub_taylorPoly_le
    hcell.card_designated_ge hcell.abs_slope_le hk hK hα hζ hθ₁ hθ₂ hε hε₁ hε₂ hB hF
  refine ⟨χ, hχ, hnet, hval.mono hK hk le_rfl ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 1 ≤ d := j.pos
  -- there are cells
  have hn : (0 : ℝ) < cellCount L k := by
    have h1 := hval.le_card_goodPositions.trans
      (Nat.cast_le.2 ((card_le_univ _).trans (Fintype.card_fin _).le))
    rcases (Nat.cast_nonneg (cellCount L k) : (0 : ℝ) ≤ _).lt_or_eq with h | h
    · exact h
    · exfalso
      have hc := hcell.card_designated_ge.trans (Nat.cast_le.2 (card_le_univ _))
      have h0 : cellCount L k = 0 := by exact_mod_cast h.symm
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, h0, zero_pow (by omega),
        Nat.cast_zero] at hc
      have : 0 < α / 2 * (k : ℝ) ^ d := by positivity
      linarith
  have hLk : (cellCount L k : ℝ) ≤ L * k := by
    have h1 : 1 ≤ L * k := Nat.floor_pos.1 (by exact_mod_cast hn)
    exact Nat.floor_le (by linarith)
  have hL : 0 < L := by
    by_contra hL
    have : L * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hL) hkR.le
    linarith
  exact scalar_count_le hd hα.le hkR hL hn hLk

end SandpileBall
