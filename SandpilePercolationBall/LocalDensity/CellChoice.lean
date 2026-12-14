import SandpilePercolationBall.Continuum.CellLemma

/-!
# Choices of a row of cells, of exceptional positions and of rounded slopes

The cells of side `1/k` of a cube are indexed by `i : Fin d → Fin n`. Fix a direction `j`. A *row*
is a line of cells parallel to `e_j`; it is given by the indices `r : {l // l ≠ j} → Fin n` in the
other directions, and the cell at position `t : Fin n` on the row `r` is `rowCell j r t`. There
are `n^{d-1}` rows (`card_row`), and every cell lies on exactly one row (`bijective_rowCell`).

A `CellChoice` consists of a net member `F`, a row, a set of exceptional positions on the row and
integer labels `λ_t ∈ ℤ^d` for the cells of the row. For a finite set `𝒩` of net members,
`cellChoices n 𝒩 j m₁ B m₂` is the finite set of choices with `F ∈ 𝒩`, at most `m₁` exceptional
positions, labels in `[-B, B]^d` and total variation `∑_t ‖λ_{t+1} - λ_t‖₁ ≤ m₂` along the row.

With `h = 1/(K k)` and `X_C` the centre of the cell `C`, the polynomial attached to a cell is
`p_C(X) = c + (T₂F(X_C)(X) - F(X_C)) + ζ h ⟨λ_C, X - X_C⟩`, where `T₂F(X_C)` is the second
order Taylor polynomial of `F` at `X_C` and `c` is a free constant (`cellPoly`). A position is
*good* if it is not exceptional and its cell is designated, `4ν < σ (-ΔF(X_C)/(2d) - d_*)`. The
choice is *valid* for a function `W` (`IsValidChoice`) if on every good cell `W` is within
`δ h²` of some `p_C` on `B̄_{2h}(X_C)`, and if there are at least `m₀` good positions.

## Main definitions

* `SandpileBall.rowCell`, `SandpileBall.rowVariation`, `SandpileBall.rowLabels`.
* `SandpileBall.CellChoice`, `SandpileBall.cellChoices`.
* `SandpileBall.cellPoly`, `SandpileBall.CellChoice.goodPositions`,
  `SandpileBall.IsValidChoice`.

## Main statements

* `SandpileBall.sum_card_filter_rowCell`: counting cells row by row.
* `SandpileBall.sum_rowVariation_le`: the variations along all rows are bounded by the
  variation over all pairs of successive cells in the direction `j`.
-/

open Metric Laplacian Finset

namespace SandpileBall

variable {d n : ℕ}

/-! ### Rows of cells -/

section Row

/-- The cell at position `t` on the row `r` of cells parallel to the direction `j`: its index in
the direction `j` is `t`, and its other indices are given by `r`. -/
def rowCell (j : Fin d) (r : {l : Fin d // l ≠ j} → Fin n) (t : Fin n) : Fin d → Fin n :=
  fun l => if h : l = j then t else r ⟨l, h⟩

/-- The row in the direction `j` through the cell `i`. -/
def cellRow (j : Fin d) (i : Fin d → Fin n) : {l : Fin d // l ≠ j} → Fin n :=
  fun l => i l

@[simp]
theorem rowCell_self (j : Fin d) (r : {l : Fin d // l ≠ j} → Fin n) (t : Fin n) :
    rowCell j r t j = t := by
  simp [rowCell]

theorem rowCell_of_ne {j l : Fin d} (r : {l : Fin d // l ≠ j} → Fin n) (t : Fin n)
    (h : l ≠ j) : rowCell j r t l = r ⟨l, h⟩ := by
  simp [rowCell, h]

theorem rowCell_cellRow (j : Fin d) (i : Fin d → Fin n) : rowCell j (cellRow j i) (i j) = i := by
  funext l
  by_cases h : l = j
  · subst h
    simp
  · rw [rowCell_of_ne _ _ h]
    rfl

theorem rowCell_inj {j : Fin d} {r r' : {l : Fin d // l ≠ j} → Fin n} {t t' : Fin n} :
    rowCell j r t = rowCell j r' t' ↔ r = r' ∧ t = t' := by
  refine ⟨fun h => ⟨funext fun l => ?_, ?_⟩, fun h => by rw [h.1, h.2]⟩
  · have := congr_fun h l.1
    rwa [rowCell_of_ne _ _ l.2, rowCell_of_ne _ _ l.2] at this
  · simpa using congr_fun h j

/-- Every cell lies on exactly one row, at exactly one position. -/
theorem bijective_rowCell (j : Fin d) :
    Function.Bijective fun p : ({l : Fin d // l ≠ j} → Fin n) × Fin n => rowCell j p.1 p.2 :=
  ⟨fun _ _ h => Prod.ext (rowCell_inj.1 h).1 (rowCell_inj.1 h).2,
    fun i => ⟨(cellRow j i, i j), rowCell_cellRow j i⟩⟩

/-- Summing over the cells row by row. -/
theorem sum_rowCell {M : Type*} [AddCommMonoid M] (j : Fin d) (f : (Fin d → Fin n) → M) :
    ∑ r, ∑ t, f (rowCell j r t) = ∑ i, f i := by
  rw [← Fintype.sum_prod_type']
  exact (bijective_rowCell j).finsetSum _ _ _ fun _ => rfl

/-- Counting cells row by row. -/
theorem sum_card_filter_rowCell (j : Fin d) (P : (Fin d → Fin n) → Prop) [DecidablePred P] :
    ∑ r, #(univ.filter fun t => P (rowCell j r t)) = #(univ.filter P) := by
  simp only [card_filter]
  exact sum_rowCell j fun i => if P i then 1 else 0

/-- There are `n^{d-1}` rows in each direction. -/
theorem card_row (j : Fin d) : Fintype.card ({l : Fin d // l ≠ j} → Fin n) = n ^ (d - 1) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_subtype_eq]

end Row

/-! ### Labels along a row -/

section Labels

/-- The position following `t` on a row of length `n`; the last position is sent to itself. -/
def nextPos (t : Fin n) : Fin n :=
  if h : (t : ℕ) + 1 < n then ⟨t + 1, h⟩ else t

theorem nextPos_of_lt {t : Fin n} (h : (t : ℕ) + 1 < n) : nextPos t = ⟨t + 1, h⟩ := by
  simp [nextPos, h]

theorem nextPos_of_not_lt {t : Fin n} (h : ¬ (t : ℕ) + 1 < n) : nextPos t = t := by
  simp [nextPos, h]

/-- The increments `λ_{t+1} - λ_t` of integer labels along a row, indexed by the position `t` and
the coordinate; the increment at the last position is `0`. -/
def rowIncr (lab : Fin n → Fin d → ℤ) (p : Fin n × Fin d) : ℤ :=
  lab (nextPos p.1) p.2 - lab p.1 p.2

/-- The total `ℓ¹` variation `∑_t ‖λ_{t+1} - λ_t‖₁` of integer labels along a row. -/
def rowVariation (lab : Fin n → Fin d → ℤ) : ℕ :=
  ∑ p, (rowIncr lab p).natAbs

/-- The label sequences along a row of length `n` with labels in `[-B, B]^d` and total variation
at most `m`. -/
def rowLabels (n d B m : ℕ) : Finset (Fin n → Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin n => Fintype.piFinset fun _ : Fin d => Icc (-(B : ℤ)) B).filter
    fun lab => rowVariation lab ≤ m

theorem mem_rowLabels {B m : ℕ} {lab : Fin n → Fin d → ℤ} :
    lab ∈ rowLabels n d B m ↔ (∀ t l, |lab t l| ≤ B) ∧ rowVariation lab ≤ m := by
  simp only [rowLabels, mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

/-- The variations along all rows in the direction `j` are bounded by the variation over all
pairs of successive cells in the direction `j`. -/
theorem sum_rowVariation_le (j : Fin d) (lab : (Fin d → Fin n) → Fin d → ℤ) :
    ∑ r, rowVariation (fun t => lab (rowCell j r t)) ≤
      ∑ p ∈ succPairs n j, ∑ l, (lab p.1 l - lab p.2 l).natAbs := by
  classical
  set g : (Fin d → Fin n) × (Fin d → Fin n) → ℕ := fun p => ∑ l, (lab p.1 l - lab p.2 l).natAbs
  set φ : ({l : Fin d // l ≠ j} → Fin n) × Fin n → (Fin d → Fin n) × (Fin d → Fin n) :=
    fun x => (rowCell j x.1 x.2, rowCell j x.1 (nextPos x.2))
  have hrow : ∀ r, rowVariation (fun t => lab (rowCell j r t)) = ∑ t, g (φ (r, t)) := by
    intro r
    rw [rowVariation, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [rowIncr, φ]
    rw [← Int.natAbs_neg, neg_sub]
  have hφ : Function.Injective φ := fun x y h =>
    (bijective_rowCell j).1 (congr_arg Prod.fst h)
  calc ∑ r, rowVariation (fun t => lab (rowCell j r t)) = ∑ x, g (φ x) := by
        simp_rw [hrow]
        exact (Fintype.sum_prod_type' fun r t => g (φ (r, t))).symm
    _ = ∑ p ∈ univ.image φ, g p := (sum_image fun x _ y _ h => hφ h).symm
    _ ≤ ∑ p ∈ succPairs n j, g p := by
        refine sum_le_sum_of_ne_zero fun p hp hgp => ?_
        obtain ⟨⟨r, t⟩, -, rfl⟩ := mem_image.1 hp
        by_cases ht : (t : ℕ) + 1 < n
        · rw [succPairs, mem_filter]
          refine ⟨mem_univ _, ?_, fun l hl => ?_⟩
          · simp [φ, nextPos_of_lt ht]
          · simp only [φ]
            rw [rowCell_of_ne _ _ hl, rowCell_of_ne _ _ hl]
        · exact absurd (by simp [g, φ, nextPos_of_not_lt ht]) hgp

end Labels

/-! ### Choices -/

section Choice

/-- A choice of a net member, of a row of cells parallel to the direction `j`, of a set of
exceptional positions on the row and of integer labels for the cells of the row. -/
structure CellChoice (d n : ℕ) (j : Fin d) where
  /-- The net member. -/
  net : Space d → ℝ
  /-- The row. -/
  row : {l : Fin d // l ≠ j} → Fin n
  /-- The exceptional positions on the row. -/
  bad : Finset (Fin n)
  /-- The integer labels of the cells of the row. -/
  label : Fin n → Fin d → ℤ

/-- A choice is the same as its four components. -/
def CellChoice.equivProd (d n : ℕ) (j : Fin d) :
    CellChoice d n j ≃
      (Space d → ℝ) × ({l : Fin d // l ≠ j} → Fin n) × Finset (Fin n) × (Fin n → Fin d → ℤ) where
  toFun χ := (χ.net, χ.row, χ.bad, χ.label)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The choices with net member in `𝒩`, at most `m₁` exceptional positions, labels in
`[-B, B]^d` and total variation of the labels along the row at most `m₂`. -/
def cellChoices (n : ℕ) (𝒩 : Finset (Space d → ℝ)) (j : Fin d) (m₁ B m₂ : ℕ) :
    Finset (CellChoice d n j) :=
  (𝒩 ×ˢ (univ ×ˢ ((univ.filter fun S : Finset (Fin n) => #S ≤ m₁) ×ˢ rowLabels n d B m₂))).map
    (CellChoice.equivProd d n j).symm.toEmbedding

theorem mem_cellChoices {𝒩 : Finset (Space d → ℝ)} {j : Fin d} {m₁ B m₂ : ℕ}
    {χ : CellChoice d n j} :
    χ ∈ cellChoices n 𝒩 j m₁ B m₂ ↔
      χ.net ∈ 𝒩 ∧ #χ.bad ≤ m₁ ∧ χ.label ∈ rowLabels n d B m₂ := by
  simp [cellChoices, Finset.mem_map_equiv, CellChoice.equivProd]

/-- The number of choices with net member in `𝒩`, at most `m₁` exceptional positions and labels
in `rowLabels n d B m₂`. -/
theorem card_cellChoices (n : ℕ) (𝒩 : Finset (Space d → ℝ)) (j : Fin d) (m₁ B m₂ : ℕ) :
    #(cellChoices n 𝒩 j m₁ B m₂) = #𝒩 * (n ^ (d - 1) *
      (#(univ.filter fun S : Finset (Fin n) => #S ≤ m₁) * #(rowLabels n d B m₂))) := by
  rw [cellChoices, card_map, card_product, card_product, card_product, card_univ, card_row]

end Choice

/-! ### Valid choices -/

section Valid

variable {j : Fin d}

/-- The polynomial `c + (T₂F(X₀)(X) - F(X₀)) + τ ∑ₗ λₗ (Xₗ - X₀ₗ)` attached to a cell with
centre `X₀`, built from the second order Taylor polynomial of `F` at `X₀`, the integer label `λ`
scaled by `τ`, and a constant `c`. -/
noncomputable def cellPoly (F : Space d → ℝ) (X₀ : Space d) (τ : ℝ) (lab : Fin d → ℤ) (c : ℝ)
    (X : Space d) : ℝ :=
  c + (taylorPoly F X₀ 2 X - F X₀) + τ * ∑ l, (lab l : ℝ) * (X l - X₀ l)

open Classical in
/-- The positions on the row of `χ` which are not exceptional and whose cell, of centre `X_C`,
is designated for the net member `F`: `4ν < σ (-ΔF(X_C)/(2d) - d_*)`. -/
noncomputable def CellChoice.goodPositions (b : Fin d → ℝ) (k : ℕ) (dstar ν σ : ℝ)
    (χ : CellChoice d n j) : Finset (Fin n) :=
  univ.filter fun t => t ∉ χ.bad ∧
    4 * ν < σ * (-Δ χ.net (cellCenter b k (rowCell j χ.row t)) / (2 * d) - dstar)

/-- The choice `χ` is valid for `W`, at scale `h = 1/(K k)`, with labels scaled by `ζ h`,
tolerance `δ h²` and at least `m₀` good positions: for every good position, with `X_C` the centre
of its cell, `W` is within `δ h²` of `cellPoly F X_C (ζ h) λ_C c` on `B̄_{2h}(X_C)` for some
constant `c`. -/
structure IsValidChoice (b : Fin d → ℝ) (K : ℝ) (k : ℕ) (dstar ν σ ζ δ m₀ : ℝ)
    (W : Space d → ℝ) (χ : CellChoice d n j) : Prop where
  /-- Accuracy of the polynomials on the good cells. -/
  exists_abs_sub_cellPoly_le : ∀ t ∈ χ.goodPositions b k dstar ν σ, ∃ c : ℝ,
    ∀ X ∈ closedBall (cellCenter b k (rowCell j χ.row t)) (2 / (K * k)),
      |W X - cellPoly χ.net (cellCenter b k (rowCell j χ.row t)) (ζ / (K * k)) (χ.label t) c X|
        ≤ δ / (K * k) ^ 2
  /-- Many good positions. -/
  le_card_goodPositions : m₀ ≤ #(χ.goodPositions b k dstar ν σ)

/-- Validity is preserved by a larger tolerance and a smaller number of good positions. -/
theorem IsValidChoice.mono {b : Fin d → ℝ} {K : ℝ} {k : ℕ} {dstar ν σ ζ δ δ' m₀ m₀' : ℝ}
    {W : Space d → ℝ} {χ : CellChoice d n j} (h : IsValidChoice b K k dstar ν σ ζ δ m₀ W χ)
    (hK : 0 < K) (hk : 0 < k) (hδ : δ ≤ δ') (hm : m₀' ≤ m₀) :
    IsValidChoice b K k dstar ν σ ζ δ' m₀' W χ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun t ht => ?_, hm.trans h.le_card_goodPositions⟩
  obtain ⟨c, hc⟩ := h.exists_abs_sub_cellPoly_le t ht
  exact ⟨c, fun X hX => (hc X hX).trans (by gcongr)⟩

end Valid

end SandpileBall
