import SandpilePercolationBall.Continuum.CellAverages
import SandpilePercolationBall.Lattice.Basic

/-!
# A grid of cells in a cube

Let `b ∈ ℝ^d`, `L ≥ 0` and `k ≥ 1`. The closed cube `cube b L = ∏ₗ [b l, b l + L]` contains the
`n^d` closed cells `cell b k i = ∏ₗ [b l + iₗ / k, b l + (iₗ + 1) / k]` of side `1 / k`, indexed by
`i : Fin d → Fin n` with `n = cellCount L k = ⌊L k⌋`. This file collects the elementary geometric
and measure-theoretic facts about this grid:

* every point of a cell is within distance `d / k` of its centre `cellCenter b k i`, and the
  centres of two successive cells in a coordinate direction are at distance `1 / k`;
* a ball of radius `r / k` contains at most `(2 ⌈r⌉ + 1)^d` centres;
* each cell has volume `k^{-d}`, and the part of the cube not covered by the cells has a volume
  tending to `0` as `k → ∞`.

It also contains two counting inequalities: if every point lies in at most `N` of the sets
`B i ⊆ S`, then `∑ᵢ ∫_{B i} f ≤ N ∫_S f` for `f ≥ 0`, and the Markov-type bound
`#{i | t < q i} ≤ t⁻¹ ∑ᵢ q i` for `q ≥ 0`.

## Main statements

* `SandpileBall.dist_cellCenter_le`, `SandpileBall.dist_cellCenter_of_mem_succPairs`:
  distances to and between centres of cells.
* `SandpileBall.card_filter_dist_cellCenter_lt_le`: few centres lie in a small ball.
* `SandpileBall.volume_real_cell`, `SandpileBall.volume_real_le_card_div`,
  `SandpileBall.tendsto_volume_real_cube_diff_cells`: volumes of cells and of unions of cells.
* `SandpileBall.sum_setIntegral_le_mul_setIntegral`, `SandpileBall.card_filter_lt_le_sum_div`:
  the counting inequalities.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

section Grid

variable {d : ℕ}

/-- The closed cube `∏ₗ [b l, b l + L]`. -/
def cube (b : Fin d → ℝ) (L : ℝ) : Set (Space d) :=
  WithLp.ofLp ⁻¹' (univ.pi fun l => Icc (b l) (b l + L))

/-- The number `⌊L k⌋` of cells of side `1/k` along a side of length `L`. -/
noncomputable def cellCount (L : ℝ) (k : ℕ) : ℕ := ⌊L * k⌋₊

/-- The closed cell of index `i` and side `1/k` of the cube with corner `b`. -/
def cell (b : Fin d → ℝ) (k : ℕ) {n : ℕ} (i : Fin d → Fin n) : Set (Space d) :=
  WithLp.ofLp ⁻¹' (univ.pi fun l => Icc (b l + ((i l : ℕ) : ℝ) / k) (b l + ((i l : ℕ) + 1) / k))

/-- The centre of the cell of index `i`. -/
noncomputable def cellCenter (b : Fin d → ℝ) (k : ℕ) {n : ℕ} (i : Fin d → Fin n) : Space d :=
  WithLp.toLp 2 fun l => b l + (((i l : ℕ) : ℝ) + 1 / 2) / k

/-- Pairs `(i, i + e_j)` of successive cells in the direction `j`. -/
def succPairs (n : ℕ) (j : Fin d) : Finset ((Fin d → Fin n) × (Fin d → Fin n)) :=
  Finset.univ.filter fun p => ((p.2 j : ℕ) = p.1 j + 1) ∧ ∀ l, l ≠ j → p.2 l = p.1 l

/-- The coordinates of the centre of a cell. -/
theorem cellCenter_apply (b : Fin d → ℝ) (k : ℕ) {n : ℕ} (i : Fin d → Fin n) (l : Fin d) :
    cellCenter b k i l = b l + (((i l : ℕ) : ℝ) + 1 / 2) / k := rfl

/-- Membership in a cell, coordinatewise. -/
theorem mem_cell_iff {b : Fin d → ℝ} {k : ℕ} {n : ℕ} {i : Fin d → Fin n} {X : Space d} :
    X ∈ cell b k i ↔
      ∀ l, b l + ((i l : ℕ) : ℝ) / k ≤ X l ∧ X l ≤ b l + ((i l : ℕ) + 1) / k := by
  simp only [cell, mem_preimage, mem_univ_pi, mem_Icc]

/-- Membership in the cube, coordinatewise. -/
theorem mem_cube_iff {b : Fin d → ℝ} {L : ℝ} {X : Space d} :
    X ∈ cube b L ↔ ∀ l, b l ≤ X l ∧ X l ≤ b l + L := by
  simp only [cube, mem_preimage, mem_univ_pi, mem_Icc]

/-- The cube is compact. -/
theorem isCompact_cube (b : Fin d → ℝ) (L : ℝ) : IsCompact (cube b L) :=
  isCompact_ofLp_preimage_pi_Icc _ _

/-- A cell is compact. -/
theorem isCompact_cell (b : Fin d → ℝ) (k : ℕ) {n : ℕ} (i : Fin d → Fin n) :
    IsCompact (cell b k i) :=
  isCompact_ofLp_preimage_pi_Icc _ _

/-- The cube is measurable. -/
theorem measurableSet_cube (b : Fin d → ℝ) (L : ℝ) : MeasurableSet (cube b L) :=
  (isCompact_cube b L).isClosed.measurableSet

/-- A cell is measurable. -/
theorem measurableSet_cell (b : Fin d → ℝ) (k : ℕ) {n : ℕ} (i : Fin d → Fin n) :
    MeasurableSet (cell b k i) :=
  (isCompact_cell b k i).isClosed.measurableSet

/-- The cells of the grid fit in the cube: `(i + 1) / k ≤ L` for `i < ⌊L k⌋`. -/
theorem add_one_div_le_of_lt_cellCount {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k) {m : ℕ}
    (hm : m < cellCount L k) : ((m : ℝ) + 1) / k ≤ L := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_le_iff₀ hk']
  have h1 : ((m + 1 : ℕ) : ℝ) ≤ (cellCount L k : ℝ) := by exact_mod_cast hm
  have h2 : ((cellCount L k : ℕ) : ℝ) ≤ L * k := Nat.floor_le (by positivity)
  push_cast at h1
  linarith

/-- The centre of a cell belongs to the cell. -/
theorem cellCenter_mem_cell (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ}
    (i : Fin d → Fin n) : cellCenter b k i ∈ cell b k i := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mem_cell_iff]
  intro l
  rw [cellCenter_apply]
  constructor
  · gcongr; linarith
  · gcongr; linarith

/-- The cells of side `1 / k` indexed by `Fin (cellCount L k)` lie in the cube of side `L`. -/
theorem cell_subset_cube (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k)
    (i : Fin d → Fin (cellCount L k)) : cell b k i ⊆ cube b L := by
  intro X hX
  rw [mem_cell_iff] at hX
  rw [mem_cube_iff]
  intro l
  have h := add_one_div_le_of_lt_cellCount hL hk (i l).isLt
  have h0 : (0 : ℝ) ≤ ((i l : ℕ) : ℝ) / k := by positivity
  constructor <;> linarith [hX l]

/-- The centres of the cells lie in the cube. -/
theorem cellCenter_mem_cube (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k)
    (i : Fin d → Fin (cellCount L k)) : cellCenter b k i ∈ cube b L :=
  cell_subset_cube b hL hk i (cellCenter_mem_cell b hk i)

/-- Each coordinate of a point of a cell is within `1 / k` of the centre of the cell. -/
theorem abs_sub_cellCenter_le {b : Fin d → ℝ} {k : ℕ} (hk : 0 < k) {n : ℕ}
    {i : Fin d → Fin n} {X : Space d} (hX : X ∈ cell b k i) (l : Fin d) :
    |X l - cellCenter b k i l| ≤ 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [mem_cell_iff] at hX
  obtain ⟨h1, h2⟩ := hX l
  rw [cellCenter_apply, abs_le]
  set m : ℝ := ((i l : ℕ) : ℝ)
  have e1 : (m + 1) / k = (m + 1 / 2) / k + 1 / 2 / k := by ring
  have e2 : m / k = (m + 1 / 2) / k - 1 / 2 / k := by ring
  have e3 : 1 / 2 / (k : ℝ) ≤ 1 / k := by gcongr; norm_num
  constructor <;> linarith

/-- Every point of a cell of side `1 / k` is within distance `d / k` of its centre. -/
theorem dist_cellCenter_le (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ} {i : Fin d → Fin n}
    {X : Space d} (hX : X ∈ cell b k i) : dist X (cellCenter b k i) ≤ d / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero d
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_left (by positivity)]
  calc ∑ l, dist (X l) (cellCenter b k i l) ^ 2 ≤ ∑ _l : Fin d, (1 / k : ℝ) ^ 2 := by
        gcongr with l
        rw [Real.dist_eq]
        exact abs_sub_cellCenter_le hk hX l
    _ = d * (1 / k) ^ 2 := by simp
    _ ≤ (d : ℝ) ^ 2 * (1 / k) ^ 2 := by gcongr
    _ = (d / k) ^ 2 := by ring

/-- The centres of two successive cells are at distance `1 / k`. -/
theorem dist_cellCenter_of_mem_succPairs (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ}
    {j : Fin d} {p : (Fin d → Fin n) × (Fin d → Fin n)} (hp : p ∈ succPairs n j) :
    dist (cellCenter b k p.1) (cellCenter b k p.2) = 1 / k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [succPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hj, hl⟩ := hp
  rw [EuclideanSpace.dist_eq, Finset.sum_eq_single j]
  · have e : cellCenter b k p.1 j - cellCenter b k p.2 j = -(1 / k) := by
      rw [cellCenter_apply, cellCenter_apply, hj]
      push_cast
      ring
    rw [Real.dist_eq, e, sq_abs, neg_sq, Real.sqrt_sq (by positivity)]
  · intro l _ hlj
    rw [cellCenter_apply, cellCenter_apply, hl l hlj, dist_self]
    simp
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- A sum of nonnegative terms over the first cells of the pairs of successive cells is at most
the sum over all cells: the first cell determines the pair. -/
theorem sum_succPairs_fst_le {n : ℕ} (j : Fin d) (φ : (Fin d → Fin n) → ℝ)
    (hφ : ∀ i, 0 ≤ φ i) : ∑ p ∈ succPairs n j, φ p.1 ≤ ∑ i, φ i := by
  classical
  have hinj : Set.InjOn Prod.fst
      (↑(succPairs n j) : Set ((Fin d → Fin n) × (Fin d → Fin n))) := by
    intro p hp q hq hpq
    simp only [succPairs, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hp hq
    refine Prod.ext hpq (funext fun l => ?_)
    by_cases h : l = j
    · subst h
      exact Fin.ext (by rw [hp.1, hq.1, hpq])
    · rw [hp.2 l h, hq.2 l h, hpq]
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hφ i

/-- At most `(2 ⌈r⌉ + 1)^d` centres of cells of side `1 / k` lie in an open ball of radius
`r / k`. -/
theorem card_filter_dist_cellCenter_lt_le (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ}
    (Y : Space d) {r : ℝ} (hr : 0 ≤ r) :
    (Finset.univ.filter fun i : Fin d → Fin n => dist Y (cellCenter b k i) < r / k).card ≤
      (2 * ⌈r⌉₊ + 1) ^ d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set c : Fin d → ℝ := fun l => k * (Y l - b l) - 1 / 2 with hc
  set R : ℤ := ((⌈r⌉₊ : ℕ) : ℤ) with hR
  have hrR : r ≤ (R : ℝ) := by
    rw [hR, Int.natCast_ceil_eq_ceil hr]
    exact Int.le_ceil r
  let f : (Fin d → Fin n) → (Fin d → ℤ) := fun i l => ((i l : ℕ) : ℤ) - ⌊c l⌋
  calc _ ≤ (Fintype.piFinset fun _ : Fin d => Finset.Icc (-R) R).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro i hi
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
          rw [Finset.mem_coe, Fintype.mem_piFinset]
          intro l
          have hl := (PiLp.dist_apply_le Y (cellCenter b k i) l).trans_lt hi
          rw [Real.dist_eq, abs_lt, cellCenter_apply] at hl
          obtain ⟨hl1, hl2⟩ := hl
          set m : ℝ := ((i l : ℕ) : ℝ)
          have e : c l - m = k * (Y l - (b l + (m + 1 / 2) / k)) := by
            rw [hc]; field_simp; ring
          rw [← neg_div, div_lt_iff₀' hk'] at hl1
          rw [lt_div_iff₀' hk'] at hl2
          have hfl1 := Int.floor_le (c l)
          have hfl2 := Int.sub_one_lt_floor (c l)
          rw [Finset.mem_Icc]
          constructor
          · have : ((-R : ℤ) : ℝ) < ((((i l : ℕ) : ℤ) - ⌊c l⌋ : ℤ) : ℝ) := by
              push_cast
              linarith
            exact (Int.cast_lt.1 this).le
          · have : ((((i l : ℕ) : ℤ) - ⌊c l⌋ : ℤ) : ℝ) < ((R + 1 : ℤ) : ℝ) := by
              push_cast
              linarith
            exact Int.lt_add_one_iff.1 (Int.cast_lt.1 this)
        · intro i _ i' _ h
          funext l
          have := congr_fun h l
          simp only [f, sub_left_inj, Nat.cast_inj] at this
          exact Fin.ext this
    _ = (2 * ⌈r⌉₊ + 1) ^ d := by
        rw [Fintype.card_piFinset_const, Int.card_Icc]
        congr 1
        omega

/-- The volume of a box `∏ₗ sₗ` of `ℝ^d`. -/
theorem volume_ofLp_preimage_pi {s : Fin d → Set ℝ} (hs : ∀ l, MeasurableSet (s l)) :
    volume (WithLp.ofLp ⁻¹' univ.pi s : Set (Space d)) = ∏ l, volume (s l) := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hs).nullMeasurableSet, volume_pi_pi]

/-- The volume of the cube of side `L ≥ 0` is `L^d`. -/
theorem volume_real_cube (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume.real (cube b L) = L ^ d := by
  rw [measureReal_def, cube, volume_ofLp_preimage_pi fun l => measurableSet_Icc]
  simp only [Real.volume_Icc, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hL]

/-- A cell of side `1 / k` has volume `k^{-d}`. -/
theorem volume_real_cell (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ} (i : Fin d → Fin n) :
    volume.real (cell b k i) = 1 / (k : ℝ) ^ d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [measureReal_def, cell, volume_ofLp_preimage_pi fun l => measurableSet_Icc]
  have e : ∀ l, b l + (((i l : ℕ) : ℝ) + 1) / k - (b l + ((i l : ℕ) : ℝ) / k) = 1 / k :=
    fun l => by ring
  simp only [Real.volume_Icc, e, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / k), one_div_pow]

/-- A set covered by the cells of index in `S` has volume at most `#S / k^d`. -/
theorem volume_real_le_card_div (b : Fin d → ℝ) {k : ℕ} (hk : 0 < k) {n : ℕ}
    {S : Finset (Fin d → Fin n)} {G : Set (Space d)} (hG : G ⊆ ⋃ i ∈ S, cell b k i) :
    volume.real G ≤ S.card / (k : ℝ) ^ d := by
  have hfin : volume (⋃ i ∈ S, cell b k i) ≠ ⊤ :=
    (S.isCompact_biUnion fun i _ => isCompact_cell b k i).measure_lt_top.ne
  calc volume.real G ≤ volume.real (⋃ i ∈ S, cell b k i) := measureReal_mono hG hfin
    _ ≤ ∑ i ∈ S, volume.real (cell b k i) := measureReal_biUnion_finset_le _ _
    _ = S.card / (k : ℝ) ^ d := by
        rw [Finset.sum_congr rfl fun i _ => volume_real_cell b hk i, Finset.sum_const,
          nsmul_eq_mul, mul_one_div]

/-- The part of the cube not covered by the cells has volume at most `L^d - (⌊L k⌋ / k)^d`. -/
theorem volume_real_cube_diff_cells_le (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) {k : ℕ}
    (hk : 0 < k) :
    volume.real (cube b L \ ⋃ i : Fin d → Fin (cellCount L k), cell b k i) ≤
      L ^ d - ((cellCount L k : ℝ) / k) ^ d := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set n := cellCount L k
  set t : ℝ := (n : ℝ) / k with ht
  have ht0 : 0 ≤ t := by positivity
  have htL : t ≤ L := by
    rw [ht, div_le_iff₀ hk']
    exact Nat.floor_le (by positivity)
  set H : Set (Space d) := WithLp.ofLp ⁻¹' (univ.pi fun l => Ico (b l) (b l + t)) with hH
  have hHm : MeasurableSet H :=
    (PiLp.volume_preserving_ofLp (Fin d)).measurable
      (MeasurableSet.univ_pi fun l => measurableSet_Ico)
  have hHU : H ⊆ ⋃ i : Fin d → Fin n, cell b k i := by
    intro X hX
    simp only [hH, mem_preimage, mem_univ_pi, mem_Ico] at hX
    have hpos : ∀ l, 0 ≤ k * (X l - b l) := fun l =>
      mul_nonneg hk'.le (by linarith [(hX l).1])
    have hlt : ∀ l, ⌊k * (X l - b l)⌋₊ < n := fun l => by
      rw [Nat.floor_lt (hpos l), ← lt_div_iff₀' hk']
      linarith [(hX l).2]
    refine mem_iUnion.2 ⟨fun l => ⟨⌊k * (X l - b l)⌋₊, hlt l⟩, ?_⟩
    rw [mem_cell_iff]
    intro l
    have h1 := Nat.floor_le (hpos l)
    have h2 := Nat.lt_floor_add_one (k * (X l - b l))
    have h3 : (⌊k * (X l - b l)⌋₊ : ℝ) / k ≤ X l - b l := by
      rw [div_le_iff₀' hk']
      exact h1
    have h4 : X l - b l ≤ ((⌊k * (X l - b l)⌋₊ : ℝ) + 1) / k := by
      rw [le_div_iff₀' hk']
      exact h2.le
    constructor <;> linarith
  have hHcube : H ⊆ cube b L := by
    intro X hX
    simp only [hH, mem_preimage, mem_univ_pi, mem_Ico] at hX
    rw [mem_cube_iff]
    intro l
    constructor <;> linarith [hX l]
  have hcube : volume (cube b L) ≠ ⊤ := (isCompact_cube b L).measure_lt_top.ne
  have hvH : volume.real H = t ^ d := by
    rw [measureReal_def, hH, volume_ofLp_preimage_pi fun l => measurableSet_Ico]
    simp only [Real.volume_Ico, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0]
  calc volume.real (cube b L \ ⋃ i : Fin d → Fin n, cell b k i)
      ≤ volume.real (cube b L \ H) :=
        measureReal_mono (sdiff_subset_sdiff_right hHU)
          (measure_ne_top_of_subset sdiff_subset hcube)
    _ = volume.real (cube b L) - volume.real H := measureReal_sdiff hHcube hHm hcube
    _ = L ^ d - t ^ d := by rw [volume_real_cube b hL, hvH]

/-- The part of the cube not covered by the cells of side `1 / k` has a volume tending to `0`
as `k → ∞`. -/
theorem tendsto_volume_real_cube_diff_cells (b : Fin d → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    Tendsto (fun k : ℕ => volume.real
      (cube b L \ ⋃ i : Fin d → Fin (cellCount L k), cell b k i)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (cellCount L k : ℝ) / k) atTop (𝓝 L) :=
    (tendsto_nat_floor_mul_div_atTop hL).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => L ^ d - ((cellCount L k : ℝ) / k) ^ d) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := L ^ d)).sub (h1.pow d)
    rwa [sub_self] at h
  refine squeeze_zero' (Eventually.of_forall fun k => measureReal_nonneg) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact volume_real_cube_diff_cells_le b hL hk

end Grid

section Counting

open Classical in
/-- If every point lies in at most `N` of the measurable sets `B i ⊆ S`, `i ∈ s`, then
`∑ᵢ ∫_{B i} f ≤ N ∫_S f` for every nonnegative function `f` integrable on `S`. -/
theorem sum_setIntegral_le_mul_setIntegral {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {B : ι → Set α} {S : Set α} (hB : ∀ i ∈ s, MeasurableSet (B i))
    (hBS : ∀ i ∈ s, B i ⊆ S) {N : ℕ} (hN : ∀ x, (s.filter fun i => x ∈ B i).card ≤ N)
    {f : α → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf : IntegrableOn f S μ) :
    ∑ i ∈ s, ∫ x in B i, f x ∂μ ≤ N * ∫ x in S, f x ∂μ := by
  have h1 : ∀ i ∈ s, ∫ x in B i, f x ∂μ = ∫ x in S, (B i).indicator f x ∂μ := by
    intro i hi
    rw [setIntegral_indicator (hB i hi), inter_eq_right.2 (hBS i hi)]
  have hint : ∀ i ∈ s, Integrable ((B i).indicator f) (μ.restrict S) :=
    fun i hi => hf.indicator (hB i hi)
  rw [Finset.sum_congr rfl h1, ← integral_finsetSum s hint, ← integral_const_mul]
  refine integral_mono (integrable_finsetSum s hint) (hf.const_mul _) fun x => ?_
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN x) (hf0 x)

/-- **Markov's inequality for finite sums.** For nonnegative `q` and `t > 0`,
`#{i ∈ s | t < q i} ≤ t⁻¹ ∑_{i ∈ s} q i`. -/
theorem card_filter_lt_le_sum_div {ι : Type*} (s : Finset ι) {q : ι → ℝ} (hq : ∀ i ∈ s, 0 ≤ q i)
    {t : ℝ} (ht : 0 < t) : ((s.filter fun i => t < q i).card : ℝ) ≤ (∑ i ∈ s, q i) / t := by
  rw [le_div_iff₀ ht]
  calc ((s.filter fun i => t < q i).card : ℝ) * t = ∑ i ∈ s.filter (fun i => t < q i), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s.filter (fun i => t < q i), q i :=
        Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
    _ ≤ ∑ i ∈ s, q i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i hi _ => hq i hi

end Counting

end SandpileBall
