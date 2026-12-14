import SandpilePercolationBall.LocalDensity.ChildComparison
import SandpilePercolationBall.LocalDensity.ChildComparisonPoly
import SandpilePercolationBall.LocalDensity.ChildComparisonError

/-!
# The child comparison on a row of cells

Fix a cube `J = cube b L` tiled by cells of side `1 / k`, the scale `h = 1 / (K k)` with an
integer `K ≥ 4`, a parent radius `l` and the child radius `m = ⌊l / (K k)⌋ = ⌊h l⌋`. A choice `χ`
(`CellChoice`) selects a row of cells in the direction `j`; the cell at position `t` of the row has
centre `X_t = Y + (t / k) e_j`, where `Y` is the base point of the row (`rowBase`).

**Children.** The child at position `t` is the cluster ball `V ∩ B_m(z_t)` about the rounded
centre `z_t = ⌊l Y⌋ + t ⌊l / k⌋ e_j` (`childCentre`). The rounding is common to the row, so
* distinct children of a row in the first direction are at sup distance at least
  `⌊l / k⌋ ≥ K m` (`isRow_image_childCentre`): they form a row as in Proposition `row`;
* `|z_t - l X_t| ≤ d + t ≤ d + n`, `n = cellCount L k` (`dist_childCentre_le`), a bound
  independent of `l`.

**The child comparison** (`child_comparison`). Let `v = v_{D_l(0)}(r)` with `L r = 0` on
`D_l(0)`, let `Ṽ` be within `e₁` of `v(x) / l²` at the scaled sites `x / l` of `D_l(0)` and
within `ζ h²` of `W` on `J`, and let `χ` be valid for `W` with tolerance `δ h²` (`IsValidChoice`):
on every good cell `C` (non-exceptional and designated), `W` is within `δ h²` of
`p_C = c_C + H_C - d_C |X - X_C|²` on `B̄_{2h}(X_C)` (`cellPoly_eq`). Let `J_C` be harmonic on the
child ball and within `e₄` of `x ↦ l² H_C(x / l)` on `V ∩ B_{m+1}(z_C)`, and let some site of `V`
lie within `ρ < m` of `z_C`. If `l ≥ (1 + d + n) K k` and `R₀ l + d + n + m + 1 ≤ l`, where
`|X| ≤ R₀` on `J`, then at the anchor `y_C` of the child ball (its site nearest to `z_C`)
```
  |v_{D_m(z_C)}(r - J_C)(y_C) / m² - d_C| ≤ 2 (ζ + δ) + ε_{l,k},
  ε_{l,k} = 2 (ζ + δ) ((1 + 1/m)² - 1)
              + (2 l² e₁ + 2 e₄ + |d_C| ((ρ + A)² + (1 + A)(2m + 1 + A)) + 1) / m²
```
with `A = d + n` (`childError`). With the tolerance `δ = 2 d ζ + 2 ε` of
`exists_isValidChoice_of_isCellApprox`, `2 (ζ + δ) = C_d ζ + ε_k` with `C_d = 2 (2d + 1)` and
`ε_k = 4 ε` (the `ε` of the cell lemma), and `ε_{l,k}` tends to zero as `l → ∞` at fixed `k`
when `e₁ → 0`, `e₄ = o(l²)` and `ρ = o(l)`, since `d_C`, `A` are fixed and `m ~ l / (K k)`.

## Main definitions

* `rowBase`, `childCentre`: the base point of a row and the rounded centres of the children.

## Main statements

* `closedBall_cellCenter_subset_cube`: for `K ≥ 4`, `B̄_{2h}(X_C)` lies in the cube.
* `cellCenter_rowCell`, `dist_childCentre_le`, `isRow_image_childCentre`: the children.
* `child_comparison`: the child comparison.
-/

open Metric Laplacian Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Geometry of the cells -/

private lemma norm_le_sum_abs_apply (w : Space d) : ‖w‖ ≤ ∑ i, |w i| := by
  rw [EuclideanSpace.norm_eq]
  calc √(∑ i, ‖w i‖ ^ 2) ≤ √((∑ i, ‖w i‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, ‖w i‖ := Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)
    _ = ∑ i, |w i| := by simp only [Real.norm_eq_abs]

/-- For `K ≥ 4`, the closed ball of radius `2 / (K k)` about the centre of a cell lies in the
cell, hence in the cube. -/
theorem closedBall_cellCenter_subset_cube (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (hk : 0 < k) {K : ℝ} (hK : 4 ≤ K) (i : Fin d → Fin (cellCount L k)) :
    closedBall (cellCenter b k i) (2 / (K * k)) ⊆ cube b L := by
  intro X hX
  refine cell_subset_cube b hL hk i ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : 2 / (K * k) ≤ 1 / 2 / k := by
    rw [div_le_div_iff₀ (by positivity) hk']
    nlinarith [mul_nonneg (sub_nonneg.2 hK) hk'.le]
  rw [mem_cell_iff]
  intro l
  have hc : |X l - cellCenter b k i l| ≤ 1 / 2 / k := by
    have h := PiLp.dist_apply_le X (cellCenter b k i) l
    rw [Real.dist_eq] at h
    exact h.trans ((mem_closedBall.1 hX).trans h2)
  rw [cellCenter_apply] at hc
  obtain ⟨h₁, h₂⟩ := abs_le.1 hc
  have e₁ : (((i l : ℕ) : ℝ) + 1 / 2) / k - 1 / 2 / k = ((i l : ℕ) : ℝ) / k := by ring
  have e₂ : (((i l : ℕ) : ℝ) + 1 / 2) / k + 1 / 2 / k = (((i l : ℕ) : ℝ) + 1) / k := by ring
  constructor <;> linarith

/-! ### Rounded centres of the children -/

section Centre

variable {n : ℕ}

/-- The base point `Y` of the row `row` of cells in the direction `j`: the centre of the cell at
position `t` is `Y + (t / k) e_j`. -/
noncomputable def rowBase (b : Fin d → ℝ) (k : ℕ) (j : Fin d)
    (row : {l : Fin d // l ≠ j} → Fin n) : Space d :=
  WithLp.toLp 2 fun i =>
    if h : i = j then b i + 1 / 2 / k else b i + (((row ⟨i, h⟩ : ℕ) : ℝ) + 1 / 2) / k

/-- The centre of the cell at position `t` of a row is `Y + (t / k) e_j`. -/
theorem cellCenter_rowCell (b : Fin d → ℝ) (k : ℕ) (j : Fin d)
    (row : {l : Fin d // l ≠ j} → Fin n) (t : Fin n) (i : Fin d) :
    cellCenter b k (rowCell j row t) i =
      rowBase b k j row i + if i = j then ((t : ℕ) : ℝ) / k else 0 := by
  rw [cellCenter_apply]
  by_cases h : i = j
  · subst h
    simp only [rowBase, rowCell_self, dite_true, ite_true]
    ring
  · simp only [rowBase, rowCell_of_ne _ _ h, h, dite_false, ite_false, add_zero]

/-- The rounded centre `z_t = ⌊l Y⌋ + t ⌊l / k⌋ e_j` of the child at position `t` of the row
`row` in the direction `j`, for the parent radius `l`. -/
noncomputable def childCentre (b : Fin d → ℝ) (k : ℕ) (j : Fin d)
    (row : {l : Fin d // l ≠ j} → Fin n) (l : ℕ) (t : Fin n) : Site d :=
  fun i => ⌊(l : ℝ) * rowBase b k j row i⌋ + if i = j then (((t : ℕ) * (l / k) : ℕ) : ℤ) else 0

variable {b : Fin d → ℝ} {k : ℕ} {j : Fin d} {row : {l : Fin d // l ≠ j} → Fin n} {l : ℕ}

/-- Each coordinate of `z_t - l X_t` is at most `1` in absolute value, and at most `1 + t` in the
direction of the row. -/
theorem abs_childCentre_sub_le (hk : 0 < k) (t : Fin n) (i : Fin d) :
    |(childCentre b k j row l t i : ℝ) - l * cellCenter b k (rowCell j row t) i| ≤
      1 + if i = j then ((t : ℕ) : ℝ) else 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [cellCenter_rowCell, childCentre]
  by_cases h : i = j
  · subst h
    simp only [ite_true]
    set Y := rowBase b k i row i
    have hf₁ := Int.floor_le ((l : ℝ) * Y)
    have hf₂ := Int.lt_floor_add_one ((l : ℝ) * Y)
    have hq₁ : (((l / k : ℕ) : ℕ) : ℝ) ≤ (l : ℝ) / k := Nat.cast_div_le
    have hq₂ : (l : ℝ) / k < ((l / k : ℕ) : ℝ) + 1 := by
      have h₀ : l < l / k * k + k := Nat.lt_div_mul_add hk
      have h₀' : (l : ℝ) < ((l / k : ℕ) : ℝ) * k + k := by exact_mod_cast h₀
      rw [div_lt_iff₀ hk']
      linarith
    have ht : (0 : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_nonneg _
    have e : ((⌊(l : ℝ) * Y⌋ + (((t : ℕ) * (l / k) : ℕ) : ℤ) : ℤ) : ℝ) -
        (l : ℝ) * (Y + ((t : ℕ) : ℝ) / k) =
        ((⌊(l : ℝ) * Y⌋ : ℝ) - l * Y) + ((t : ℕ) : ℝ) * (((l / k : ℕ) : ℝ) - (l : ℝ) / k) := by
      rw [Int.cast_add, Int.cast_natCast, Nat.cast_mul]
      ring
    rw [e, abs_le]
    constructor
    · nlinarith [mul_nonneg ht (sub_nonneg.2 hq₂.le)]
    · nlinarith [mul_nonneg ht (sub_nonneg.2 hq₁)]
  · simp only [h, ite_false, add_zero]
    have hf₁ := Int.floor_le ((l : ℝ) * rowBase b k j row i)
    have hf₂ := Int.lt_floor_add_one ((l : ℝ) * rowBase b k j row i)
    rw [abs_le]
    constructor <;> linarith

/-- **Displacement of the rounded centres.** `|z_t - l X_t| ≤ d + n`. -/
theorem dist_childCentre_le (hk : 0 < k) (t : Fin n) :
    dist (toEuclidean (childCentre b k j row l t)) ((l : ℝ) • cellCenter b k (rowCell j row t)) ≤
      d + n := by
  rw [dist_eq_norm]
  refine (norm_le_sum_abs_apply _).trans ?_
  have h : ∀ i, |(toEuclidean (childCentre b k j row l t) -
      (l : ℝ) • cellCenter b k (rowCell j row t)) i| ≤ 1 + if i = j then ((t : ℕ) : ℝ) else 0 :=
    fun i => by
      rw [PiLp.sub_apply, PiLp.smul_apply, toEuclidean_apply, smul_eq_mul]
      exact abs_childCentre_sub_le hk t i
  refine (Finset.sum_le_sum fun i _ => h i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have ht : ((t : ℕ) : ℝ) ≤ n := by exact_mod_cast t.isLt.le
  linarith

/-- **Spacing of the children.** For a row in the first direction, the rounded centres of the
children at any set of positions form a row at spacing `K ⌊l / (K k)⌋`: they share their other
coordinates, and distinct ones differ by a nonzero multiple of `⌊l / k⌋ ≥ K ⌊l / (K k)⌋` in the
first coordinate. -/
theorem isRow_image_childCentre (hj : (j : ℕ) = 0) (T : Finset (Fin n)) (K : ℕ) :
    IsRow (T.image (childCentre b k j row l)) (K * (l / (K * k))) := by
  constructor
  · intro z hz y hy i hi
    obtain ⟨t, -, rfl⟩ := mem_image.1 hz
    obtain ⟨t', -, rfl⟩ := mem_image.1 hy
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp only [childCentre, hij, ite_false]
  · intro z hz y hy hzy
    obtain ⟨t, -, rfl⟩ := mem_image.1 hz
    obtain ⟨t', -, rfl⟩ := mem_image.1 hy
    have htt : (t : ℕ) ≠ t' := fun h => hzy (by rw [Fin.ext h])
    refine ⟨j, ?_⟩
    simp only [childCentre, ite_true]
    have hK : K * (l / (K * k)) ≤ l / k := by
      rw [mul_comm K k, ← Nat.div_div_eq_div_mul]
      exact Nat.mul_div_le (l / k) K
    have e : ⌊(l : ℝ) * rowBase b k j row j⌋ + (((t : ℕ) * (l / k) : ℕ) : ℤ) -
        (⌊(l : ℝ) * rowBase b k j row j⌋ + (((t' : ℕ) * (l / k) : ℕ) : ℤ)) =
        (((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ)) * ((l / k : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (l / k))]
    have h1 : (1 : ℤ) ≤ |((t : ℕ) : ℤ) - ((t' : ℕ) : ℤ)| := by
      exact Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast htt))
    have h2 : ((K * (l / (K * k)) : ℕ) : ℤ) ≤ ((l / k : ℕ) : ℤ) := by exact_mod_cast hK
    nlinarith [Nat.cast_nonneg (α := ℤ) (l / k)]

end Centre

/-! ### The child comparison -/

/-- **Child comparison.** Let `χ` be a choice of a row of cells in the direction `j`, valid for
`W` with label scale `ζ h` and tolerance `δ h²`, where `h = 1 / (K k)` with `K ≥ 4`, and let
`m = ⌊l / (K k)⌋ > 0`. Assume `|X| ≤ R₀` on the cube, `l ≥ (1 + d + n) K k` and
`R₀ l + d + n + m + 1 ≤ l`, with `n = cellCount L k`. Let `v_l = v_{D_l(0)}(r)` with `L r = 0` on
`D_l(0)`, and let `Ṽ` satisfy `|Ṽ(x / l) - v_l(x) / l²| ≤ e₁` on `D_l(0)` and `|Ṽ - W| ≤ ζ h²` on
the cube. For each good position `t`, with child centre `z_t`, cell centre `X_t`, and
`d_t = -ΔF(X_t) / (2d)`, let `J_t` be harmonic on `D_m(z_t)` and within `e₄` of
`x ↦ l² H_t(x / l)` on `V ∩ B_{m+1}(z_t)` (`H_t = cellHarmonic`), and let some site of `V` lie
within `ρ < m` of `z_t`. Then the value of `v_{D_m(z_t)}(r - J_t)` at the anchor of `D_m(z_t)`
satisfies `|v / m² - d_t| ≤ 2 (ζ + δ) + ε_{l,k}`, where `ε_{l,k} = childError` is
`2 (ζ + δ) ((1 + 1/m)² - 1) + (2 l² e₁ + 2 e₄ + |d_t| ((ρ + A)² + (1 + A)(2m + 1 + A)) + 1) / m²`
with `A = d + n`. -/
theorem child_comparison {ω : Config d} {b : Fin d → ℝ} {L : ℝ} (hL : 0 ≤ L) {K k l m : ℕ}
    (hk : 0 < k) (hK : 4 ≤ K) (hm : m = l / (K * k)) (hm0 : 0 < m) {j : Fin d}
    {χ : CellChoice d (cellCount L k) j} {dstar ν σ ζ δ m₀ : ℝ} {W Vt : Space d → ℝ}
    (hχ : IsValidChoice b K k dstar ν σ ζ δ m₀ W χ) {R₀ : ℝ} (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀)
    (hl₁ : (1 + d + cellCount L k) * (K * k) ≤ (l : ℝ))
    (hl₂ : R₀ * l + (d + cellCount L k) + m + 1 ≤ (l : ℝ))
    {r : Site d → UnitAddCircle} (hr : ∀ x ∈ clusterBall ω 0 l, laplacian ω r x = 0) {e₁ : ℝ}
    (h₁ : ∀ x ∈ clusterBall ω 0 l, |Vt ((l : ℝ)⁻¹ • toEuclidean x) -
      phasePotential ω (clusterBall ω 0 l) r x / (l : ℝ) ^ 2| ≤ e₁)
    (h₂ : ∀ X ∈ cube b L, |Vt X - W X| ≤ ζ / (K * k) ^ 2)
    {J : Fin (cellCount L k) → Site d → ℝ} {e₄ : ℝ}
    (hJ : ∀ t ∈ χ.goodPositions b k dstar ν σ,
      ∀ x ∈ clusterBall ω (childCentre b k j χ.row l t) m, laplacian ω (J t) x = 0)
    (hJ₄ : ∀ t ∈ χ.goodPositions b k dstar ν σ,
      ∀ x ∈ clusterBall ω (childCentre b k j χ.row l t) ((m : ℝ) + 1),
        |J t x - (l : ℝ) ^ 2 * cellHarmonic χ.net (cellCenter b k (rowCell j χ.row t))
          (ζ / (K * k)) (χ.label t) ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄)
    {ρ : ℝ} (hρm : ρ < m)
    (hanc : ∀ t ∈ χ.goodPositions b k dstar ν σ, ∃ y ∈ infiniteCluster ω,
      dist (toEuclidean y) (toEuclidean (childCentre b k j χ.row l t)) ≤ ρ) :
    ∀ t ∈ χ.goodPositions b k dstar ν σ,
      |anchorValue ω (childCentre b k j χ.row l t) m
          (phasePotential ω (clusterBall ω (childCentre b k j χ.row l t) m)
            (fun x => r x - (J t x : UnitAddCircle))) / (m : ℝ) ^ 2 -
          cellCoeff χ.net (cellCenter b k (rowCell j χ.row t))| ≤
        2 * (ζ + δ) + childError (ζ + δ) |cellCoeff χ.net (cellCenter b k (rowCell j χ.row t))|
          (d + cellCount L k) e₁ e₄ ρ l m := by
  intro t ht
  set z := childCentre b k j χ.row l t
  set X₀ := cellCenter b k (rowCell j χ.row t)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hK' : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have hKk : (0 : ℝ) < K * k := by positivity
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hA0 : (0 : ℝ) ≤ d + cellCount L k := by positivity
  have hl : (0 : ℝ) < l := by
    have : (0 : ℝ) < (1 + d + cellCount L k) * (K * k) := by positivity
    linarith
  -- `m ≤ l / (K k) < m + 1`
  have hmle : (m : ℝ) ≤ l / (K * k) := by
    rw [hm]
    have h := Nat.cast_div_le (α := ℝ) (m := l) (n := K * k)
    rwa [Nat.cast_mul] at h
  have hmlt : (l : ℝ) / (K * k) < m + 1 := by
    have h₀ : l < l / (K * k) * (K * k) + K * k := Nat.lt_div_mul_add (by positivity)
    rw [← hm] at h₀
    have h₀' : (l : ℝ) < m * (K * k) + K * k := by exact_mod_cast h₀
    rw [div_lt_iff₀ hKk]
    linarith
  have hX₀ : X₀ ∈ cube b L := cellCenter_mem_cube b hL hk _
  have ha : dist (toEuclidean z) ((l : ℝ) • X₀) ≤ d + cellCount L k := dist_childCentre_le hk t
  -- the child ball and its stencil lie in the parent ball
  have hz : ‖toEuclidean z‖ + m + 1 ≤ l := by
    have h₃ : ‖(l : ℝ) • X₀‖ ≤ l * R₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hl]
      exact mul_le_mul_of_nonneg_left (hR X₀ hX₀) hl.le
    have h₄ : ‖toEuclidean z‖ ≤ ‖(l : ℝ) • X₀‖ + dist (toEuclidean z) ((l : ℝ) • X₀) := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    linarith
  -- the scaled sites of the child ball and of its stencil lie in `B̄_{2h}(X₀)`
  have hball : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      (l : ℝ)⁻¹ • toEuclidean x ∈ closedBall X₀ (2 / (K * k)) := by
    intro x hx
    have hxz := (mem_infiniteCluster_and_dist_lt_of_mem_or_mem_stencil hx).2
    rw [mem_closedBall, dist_eq_norm]
    have e : (l : ℝ)⁻¹ • toEuclidean x - X₀ = (l : ℝ)⁻¹ • (toEuclidean x - (l : ℝ) • X₀) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), ← dist_eq_norm]
    have h₃ : dist (toEuclidean x) ((l : ℝ) • X₀) < m + 1 + (d + cellCount L k) :=
      (dist_triangle _ (toEuclidean z) _).trans_lt (by linarith)
    have h₄ : 1 + (d + cellCount L k) ≤ (l : ℝ) / (K * k) := by
      rw [le_div_iff₀ hKk]
      linarith
    have h₅ : (l : ℝ) * (2 / (K * k)) = 2 * (l / (K * k)) := by ring
    rw [inv_mul_le_iff₀ hl, h₅]
    linarith
  -- the accuracy of the polynomial of the cell
  obtain ⟨c, hc⟩ := hχ.exists_abs_sub_cellPoly_le t ht
  have hKk2 : (0 : ℝ) < (K * k) ^ 2 := by positivity
  have hδ : 0 ≤ δ := by
    have h := (abs_nonneg _).trans (hc X₀ (mem_closedBall_self (by positivity)))
    by_contra hneg
    exact (div_neg_of_neg_of_pos (not_le.1 hneg) hKk2).not_ge h
  have hζ : 0 ≤ ζ := by
    have h := (abs_nonneg _).trans (h₂ X₀ hX₀)
    by_contra hneg
    exact (div_neg_of_neg_of_pos (not_le.1 hneg) hKk2).not_ge h
  have h₂' : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |Vt ((l : ℝ)⁻¹ • toEuclidean x) - W ((l : ℝ)⁻¹ • toEuclidean x)| ≤ ζ / (K * k) ^ 2 :=
    fun x hx => h₂ _ (closedBall_cellCenter_subset_cube b hL hk hK' _ (hball x hx))
  have h₃' : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |W ((l : ℝ)⁻¹ • toEuclidean x) - (c + cellHarmonic χ.net X₀ (ζ / (K * k)) (χ.label t)
        ((l : ℝ)⁻¹ • toEuclidean x) - cellCoeff χ.net X₀ *
          ‖(l : ℝ)⁻¹ • toEuclidean x - X₀‖ ^ 2)| ≤ δ / (K * k) ^ 2 := by
    intro x hx
    have h := hc _ (hball x hx)
    rwa [cellPoly_eq] at h
  have h₄' : ∀ x, x ∈ clusterBall ω z m ∨ x ∈ stencil ω (clusterBall ω z m) →
      |J t x - (l : ℝ) ^ 2 * cellHarmonic χ.net X₀ (ζ / (K * k)) (χ.label t)
        ((l : ℝ)⁻¹ • toEuclidean x)| ≤ e₄ := fun x hx =>
    hJ₄ t ht x (mem_clusterBall.2 (mem_infiniteCluster_and_dist_lt_of_mem_or_mem_stencil hx))
  obtain ⟨y₀, hy₀, hρ⟩ := hanc t ht
  have key := abs_anchorValue_child_div_sub_le hm0 hr hz (hJ t ht) ha hy₀ hρ hρm h₁ h₂' h₃' h₄'
  have hu : (l : ℝ) / (K * k) / m ≤ 1 + 1 / m := by
    rw [div_le_iff₀ hm0', add_mul, one_div, inv_mul_cancel₀ hm0'.ne', one_mul]
    linarith
  set E := 2 * (l : ℝ) ^ 2 * e₁ + 2 * e₄ + |cellCoeff χ.net X₀| *
    ((ρ + (d + cellCount L k)) ^ 2 + (1 + (d + cellCount L k)) * (2 * m + 1 + (d + cellCount L k)))
      + 1
  calc _ ≤ _ := key
    _ = 2 * (ζ + δ) * ((l : ℝ) / (K * k) / m) ^ 2 + E / (m : ℝ) ^ 2 := by
        field_simp
        ring
    _ ≤ 2 * (ζ + δ) * (1 + 1 / (m : ℝ)) ^ 2 + E / (m : ℝ) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
          (by linarith)) le_rfl
    _ = _ := by
        rw [childError]
        ring

end SandpileBall
