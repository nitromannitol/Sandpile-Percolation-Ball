import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Blocks and slots near the witness

Section 5 of the proof, paragraph "Choice of positions and conditioning", the placement after
display `(k)`. Let `E` be a real inner product space, `x₀ ∈ E` a centre, `e₁, e₂` orthonormal and
`n` a unit vector. The anchor of block `b` is

  `a_b = x₀ + σ (⌊b / N⌋ e₁ + (b mod N) e₂)`,

so that the blocks `b < N²` fill an `N × N` square mesh of spacing `σ` in the plane of `e₁, e₂`,
and slot `m` of block `b` is the point `a_b + m l n`, `m < k`. Each slot is then moved by at most
`ρ` (to a nearby bond). For moved points `y` with `8 ρ ≤ l`:

* two slots of one block are at distance in `[3 l / 4, k l]` (`slot_dist_bounds`), and the
  direction between them is within `4 ρ / l` of `n` or of `-n` (`slot_direction`);
* slots of distinct blocks are at distance at least `σ - (k - 1) l - 2 ρ`
  (`slot_dist_of_block_ne`); this needs `k l` small against `σ`, since `n` may lie in the plane
  of the mesh;
* all slots lie within `2 σ N + (k - 1) l + ρ` of `x₀` (`norm_slot_sub_le`).

If every point of a ball has a point of a given set within `ρ`, such moves exist
(`exists_slot_moves`); in `ℝ^d`, a point of a cube of side `L` containing `p` lies within `√d L`
of `p` (`norm_sub_le_sqrt_mul_of_abs_le`).

## Main definitions

* `SandpileBall.blockAnchor`: the anchor `a_b` of block `b`.
* `SandpileBall.slotPoint`: the slot `a_b + m l n`.

## Main statements

* `SandpileBall.le_norm_blockAnchor_sub`, `SandpileBall.norm_blockAnchor_sub_le`: anchors of
  distinct blocks are `σ`-separated, and they lie within `2 σ N` of the centre.
* `SandpileBall.slot_dist_bounds`, `SandpileBall.slot_direction`,
  `SandpileBall.norm_blockAnchor_sub_le_dist`, `SandpileBall.slot_dist_of_block_ne`,
  `SandpileBall.norm_slot_sub_le`,
  `SandpileBall.slot_injective`: the geometry of the moved slots.
* `SandpileBall.norm_inv_norm_smul_sub_le`: `|u/|u| - w/|w|| ≤ 2 |u - w| / |w|`.
* `SandpileBall.exists_slot_moves`, `SandpileBall.norm_sub_le_sqrt_mul_of_abs_le`: the moves.
-/

open RealInnerProductSpace

namespace SandpileBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The anchor `a_b = x₀ + σ (⌊b / N⌋ e₁ + (b mod N) e₂)` of block `b`. -/
noncomputable def blockAnchor (x₀ e₁ e₂ : E) (σ : ℝ) (N b : ℕ) : E :=
  x₀ + σ • (((b / N : ℕ) : ℝ) • e₁ + ((b % N : ℕ) : ℝ) • e₂)

/-- The slot `a_b + m l n` of slot `m` in block `b`. -/
noncomputable def slotPoint (x₀ e₁ e₂ n : E) (σ l : ℝ) (N b m : ℕ) : E :=
  blockAnchor x₀ e₁ e₂ σ N b + ((m : ℝ) * l) • n

/-- Distinct natural numbers differ by at least one. -/
lemma one_le_abs_natCast_sub {p q : ℕ} (h : p ≠ q) : 1 ≤ |(p : ℝ) - q| := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have h' : (p : ℝ) + 1 ≤ q := by exact_mod_cast h
    rw [abs_sub_comm, abs_of_pos (by linarith)]
    linarith
  · have h' : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
    rw [abs_of_pos (by linarith)]
    linarith

/-- Natural numbers below `k` differ by at most `k - 1`. -/
lemma abs_natCast_sub_le {p q k : ℕ} (hp : p < k) (hq : q < k) : |(p : ℝ) - q| ≤ k - 1 := by
  have hp' : (p : ℝ) + 1 ≤ k := by exact_mod_cast hp
  have hq' : (q : ℝ) + 1 ≤ k := by exact_mod_cast hq
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rw [abs_sub_le_iff]
  constructor <;> linarith

variable {x₀ e₁ e₂ n : E} {σ l ρ : ℝ} {N : ℕ}

/-- For orthonormal `e₁, e₂`, the coefficients of `α e₁ + β e₂` are bounded by its norm. -/
lemma abs_le_norm_smul_add_smul (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0)
    (α β : ℝ) : |α| ≤ ‖α • e₁ + β • e₂‖ ∧ |β| ≤ ‖α • e₁ + β • e₂‖ := by
  have h₁ : ⟪α • e₁ + β • e₂, e₁⟫ = α := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm, he, he₁]
    ring
  have h₂ : ⟪α • e₁ + β • e₂, e₂⟫ = β := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      he, he₂]
    ring
  constructor
  · have := abs_real_inner_le_norm (α • e₁ + β • e₂) e₁
    rwa [h₁, he₁, mul_one] at this
  · have := abs_real_inner_le_norm (α • e₁ + β • e₂) e₂
    rwa [h₂, he₂, mul_one] at this

lemma blockAnchor_sub_blockAnchor (b b' : ℕ) :
    blockAnchor x₀ e₁ e₂ σ N b - blockAnchor x₀ e₁ e₂ σ N b' =
      σ • ((((b / N : ℕ) : ℝ) - (b' / N : ℕ)) • e₁ + (((b % N : ℕ) : ℝ) - (b' % N : ℕ)) • e₂) := by
  simp only [blockAnchor, sub_smul, smul_add, smul_sub]
  abel

/-- **Separation of the anchors.** Anchors of distinct blocks are at distance at least `σ`. -/
theorem le_norm_blockAnchor_sub (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0)
    (hσ : 0 ≤ σ) {b b' : ℕ} (hb : b ≠ b') :
    σ ≤ ‖blockAnchor x₀ e₁ e₂ σ N b - blockAnchor x₀ e₁ e₂ σ N b'‖ := by
  rw [blockAnchor_sub_blockAnchor, norm_smul, Real.norm_of_nonneg hσ]
  refine le_mul_of_one_le_right hσ ?_
  have hc := abs_le_norm_smul_add_smul he₁ he₂ he ((((b / N : ℕ) : ℝ) - (b' / N : ℕ)))
    ((((b % N : ℕ) : ℝ) - (b' % N : ℕ)))
  by_cases hq : b / N = b' / N
  · have hr : b % N ≠ b' % N := by
      intro hr
      apply hb
      rw [← Nat.div_add_mod b N, ← Nat.div_add_mod b' N, hq, hr]
    exact (one_le_abs_natCast_sub hr).trans hc.2
  · exact (one_le_abs_natCast_sub hq).trans hc.1

/-- **The anchors near the centre.** The anchors of the blocks `b < N²` lie within `2 σ N` of the
centre. -/
theorem norm_blockAnchor_sub_le (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hσ : 0 ≤ σ) {b : ℕ}
    (hb : b < N * N) : ‖blockAnchor x₀ e₁ e₂ σ N b - x₀‖ ≤ 2 * σ * N := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at hb
  have hq : ((b / N : ℕ) : ℝ) ≤ N := by exact_mod_cast ((Nat.div_lt_iff_lt_mul hN).2 hb).le
  have hr : ((b % N : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.mod_lt b hN).le
  have hsub : blockAnchor x₀ e₁ e₂ σ N b - x₀ =
      σ • (((b / N : ℕ) : ℝ) • e₁ + ((b % N : ℕ) : ℝ) • e₂) := by
    rw [blockAnchor, add_sub_cancel_left]
  rw [hsub, norm_smul, Real.norm_of_nonneg hσ]
  have h := norm_add_le (((b / N : ℕ) : ℝ) • e₁) (((b % N : ℕ) : ℝ) • e₂)
  rw [norm_smul, norm_smul, he₁, he₂, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at h
  calc σ * ‖((b / N : ℕ) : ℝ) • e₁ + ((b % N : ℕ) : ℝ) • e₂‖ ≤ σ * (N + N) := by
        gcongr
        linarith
    _ = 2 * σ * N := by ring

lemma slotPoint_sub_slotPoint (b b' m m' : ℕ) :
    slotPoint x₀ e₁ e₂ n σ l N b m - slotPoint x₀ e₁ e₂ n σ l N b' m' =
      (blockAnchor x₀ e₁ e₂ σ N b - blockAnchor x₀ e₁ e₂ σ N b') +
        (((m : ℝ) - m') * l) • n := by
  simp only [slotPoint, sub_mul, sub_smul]
  abel

omit [InnerProductSpace ℝ E] in
/-- Moving two points by at most `ρ` each moves their difference by at most `2 ρ`. -/
lemma norm_sub_sub_sub_le_of_le {y y' p p' : E} (hy : ‖y - p‖ ≤ ρ) (hy' : ‖y' - p'‖ ≤ ρ) :
    ‖(y - y') - (p - p')‖ ≤ 2 * ρ := by
  have h : (y - y') - (p - p') = (y - p) - (y' - p') := by abel
  rw [h]
  calc ‖(y - p) - (y' - p')‖ ≤ ‖y - p‖ + ‖y' - p'‖ := norm_sub_le _ _
    _ ≤ 2 * ρ := by linarith

/-- **Directions.** `|u/|u| - w/|w|| ≤ 2 |u - w| / |w|` for `w ≠ 0`. -/
theorem norm_inv_norm_smul_sub_le {u w : E} (hw : w ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖w‖⁻¹ • w‖ ≤ 2 * ‖u - w‖ / ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  have key : ‖u‖⁻¹ • u - ‖w‖⁻¹ • w = ‖w‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • u := by
    rw [smul_sub, sub_smul]
    abel
  have h₁ : ‖‖w‖⁻¹ • (u - w)‖ = ‖u - w‖ / ‖w‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  have h₂ : ‖(‖u‖⁻¹ - ‖w‖⁻¹) • u‖ ≤ ‖u - w‖ / ‖w‖ := by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [smul_zero, norm_zero]
      positivity
    · have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
      have h : (‖u‖⁻¹ - ‖w‖⁻¹) * ‖u‖ = (‖w‖ - ‖u‖) / ‖w‖ := by
        field_simp
      rw [norm_smul, Real.norm_eq_abs, ← abs_of_pos hu', ← abs_mul, abs_of_pos hu', h, abs_div,
        abs_of_pos hw']
      gcongr
      rw [norm_sub_rev]
      exact abs_norm_sub_norm_le w u
  rw [key]
  calc ‖‖w‖⁻¹ • (u - w) + (‖u‖⁻¹ - ‖w‖⁻¹) • u‖
      ≤ ‖‖w‖⁻¹ • (u - w)‖ + ‖(‖u‖⁻¹ - ‖w‖⁻¹) • u‖ := norm_add_le _ _
    _ ≤ ‖u - w‖ / ‖w‖ + ‖u - w‖ / ‖w‖ := by rw [h₁]; gcongr
    _ = 2 * ‖u - w‖ / ‖w‖ := by ring

variable {J k : ℕ}

/-- **Distances within a block.** If each slot is moved by at most `ρ` with `8 ρ ≤ l`, two
distinct slots of one block are at distance in `[3 l / 4, k l]`. -/
theorem slot_dist_bounds (hn : ‖n‖ = 1) (hl : 0 ≤ l) (hρl : 8 * ρ ≤ l)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    (b : Fin J) {c c' : Fin k} (hcc : c ≠ c') :
    3 * l / 4 ≤ dist (y (b, c)) (y (b, c')) ∧ dist (y (b, c)) (y (b, c')) ≤ k * l := by
  have hm := norm_sub_sub_sub_le_of_le (hy (b, c)) (hy (b, c'))
  rw [slotPoint_sub_slotPoint, sub_self, zero_add] at hm
  dsimp only at hm
  set t : ℝ := ((c : ℝ) - c') * l with ht
  have h₁ := one_le_abs_natCast_sub (Fin.val_injective.ne hcc)
  have h₂ := abs_natCast_sub_le c.2 c'.2
  have hw : ‖t • n‖ = |(c : ℝ) - c'| * l := by
    rw [norm_smul, Real.norm_eq_abs, hn, mul_one, ht, abs_mul, abs_of_nonneg hl]
  have hu := norm_sub_norm_le (t • n) (y (b, c) - y (b, c'))
  have hu' := norm_sub_norm_le (y (b, c) - y (b, c')) (t • n)
  rw [norm_sub_rev (t • n)] at hu
  rw [dist_eq_norm]
  have h₃ : l ≤ |(c : ℝ) - c'| * l := le_mul_of_one_le_left hl h₁
  have h₄ : |(c : ℝ) - c'| * l ≤ (k - 1) * l := mul_le_mul_of_nonneg_right h₂ hl
  constructor <;> linarith

/-- **Directions within a block.** If each slot is moved by at most `ρ`, the unit vector from
one slot of a block to another is within `4 ρ / l` of `n` or of `-n`. -/
theorem slot_direction (hn : ‖n‖ = 1) (hl : 0 < l)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    (b : Fin J) {c c' : Fin k} (hcc : c ≠ c') :
    ‖(dist (y (b, c)) (y (b, c')))⁻¹ • (y (b, c) - y (b, c')) - n‖ ≤ 4 * ρ / l ∨
      ‖(dist (y (b, c)) (y (b, c')))⁻¹ • (y (b, c) - y (b, c')) + n‖ ≤ 4 * ρ / l := by
  have hm := norm_sub_sub_sub_le_of_le (hy (b, c)) (hy (b, c'))
  rw [slotPoint_sub_slotPoint, sub_self, zero_add] at hm
  dsimp only at hm
  set t : ℝ := ((c : ℝ) - c') * l with ht
  have h₁ := one_le_abs_natCast_sub (Fin.val_injective.ne hcc)
  have hlt : l ≤ |t| := by
    rw [ht, abs_mul, abs_of_pos hl]
    exact le_mul_of_one_le_left hl.le h₁
  have hw : ‖t • n‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
  have hw0 : t • n ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    linarith
  have hdir := norm_inv_norm_smul_sub_le (u := y (b, c) - y (b, c')) hw0
  have hbound : 2 * ‖y (b, c) - y (b, c') - t • n‖ / ‖t • n‖ ≤ 4 * ρ / l := by
    rw [hw, div_le_div_iff₀ (by linarith) hl]
    have hρ : 0 ≤ ρ := by
      have := norm_nonneg (y (b, c) - y (b, c') - t • n)
      linarith
    calc 2 * ‖y (b, c) - y (b, c') - t • n‖ * l ≤ 2 * (2 * ρ) * l := by gcongr
      _ = 4 * ρ * l := by ring
      _ ≤ 4 * ρ * |t| := by gcongr
  have hunit : ‖t • n‖⁻¹ • t • n = (|t|⁻¹ * t) • n := by rw [hw, smul_smul]
  rw [dist_eq_norm]
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hcc) with hlt' | hlt'
  · right
    have htn : t < 0 := by
      rw [ht]
      have : (c : ℝ) < c' := by exact_mod_cast hlt'
      exact mul_neg_of_neg_of_pos (by linarith) hl
    rw [hunit, abs_of_neg htn, inv_neg, neg_mul, inv_mul_cancel₀ htn.ne, neg_smul, one_smul,
      sub_neg_eq_add] at hdir
    exact hdir.trans hbound
  · left
    have htp : 0 < t := by
      rw [ht]
      have : (c' : ℝ) < c := by exact_mod_cast hlt'
      exact mul_pos (by linarith) hl
    rw [hunit, abs_of_pos htp, inv_mul_cancel₀ htp.ne', one_smul] at hdir
    exact hdir.trans hbound

/-- If each slot is moved by at most `ρ`, the anchors of the blocks of two slots are at
distance at most the distance of the slots plus `(k - 1) l + 2 ρ`. -/
theorem norm_blockAnchor_sub_le_dist (hn : ‖n‖ = 1) (hl : 0 ≤ l)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    (i j : Fin J × Fin k) :
    ‖blockAnchor x₀ e₁ e₂ σ N i.1 - blockAnchor x₀ e₁ e₂ σ N j.1‖ ≤
      dist (y i) (y j) + (k - 1) * l + 2 * ρ := by
  have hm := norm_sub_sub_sub_le_of_le (hy i) (hy j)
  rw [slotPoint_sub_slotPoint] at hm
  have h₂ := abs_natCast_sub_le i.2.2 j.2.2
  set A := blockAnchor x₀ e₁ e₂ σ N i.1 - blockAnchor x₀ e₁ e₂ σ N j.1
  set w := ((((i.2 : ℕ) : ℝ) - (j.2 : ℕ)) * l) • n
  have hs : ‖w‖ ≤ (k - 1) * l := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hl, hn, mul_one]
    exact mul_le_mul_of_nonneg_right h₂ hl
  have h₃ : ‖A‖ ≤ ‖y i - y j‖ + ‖(y i - y j) - (A + w)‖ + ‖w‖ := by
    have e : A = (y i - y j) - ((y i - y j) - (A + w)) - w := by abel
    calc ‖A‖ = ‖(y i - y j) - ((y i - y j) - (A + w)) - w‖ := by rw [← e]
      _ ≤ ‖(y i - y j) - ((y i - y j) - (A + w))‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖y i - y j‖ + ‖(y i - y j) - (A + w)‖ + ‖w‖ := by
          gcongr
          exact norm_sub_le _ _
  rw [dist_eq_norm]
  linarith

/-- **Distances between blocks.** If each slot is moved by at most `ρ`, slots of distinct blocks
are at distance at least `σ - (k - 1) l - 2 ρ`. -/
theorem slot_dist_of_block_ne (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0)
    (hn : ‖n‖ = 1) (hσ : 0 ≤ σ) (hl : 0 ≤ l)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ)
    {i j : Fin J × Fin k} (hij : i.1 ≠ j.1) :
    σ - (k - 1) * l - 2 * ρ ≤ dist (y i) (y j) := by
  have ha := le_norm_blockAnchor_sub (x₀ := x₀) (N := N) he₁ he₂ he hσ
    (Fin.val_injective.ne hij)
  have h := norm_blockAnchor_sub_le_dist hn hl hy i j
  linarith

/-- The slots of the blocks `b < N²` lie within `2 σ N + (k - 1) l` of the centre. -/
theorem norm_slotPoint_sub_le (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1) (hσ : 0 ≤ σ)
    (hl : 0 ≤ l) (hJ : J ≤ N * N) (i : Fin J × Fin k) :
    ‖slotPoint x₀ e₁ e₂ n σ l N i.1 i.2 - x₀‖ ≤ 2 * σ * N + (k - 1) * l := by
  have ha := norm_blockAnchor_sub_le (x₀ := x₀) he₁ he₂ hσ (lt_of_lt_of_le i.1.2 hJ)
  have hm : ((i.2 : ℕ) : ℝ) ≤ k - 1 := by
    have : ((i.2 : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast i.2.2
    linarith
  have e : slotPoint x₀ e₁ e₂ n σ l N i.1 i.2 - x₀ =
      (blockAnchor x₀ e₁ e₂ σ N i.1 - x₀) + (((i.2 : ℕ) : ℝ) * l) • n := by
    rw [slotPoint]
    abel
  rw [e]
  have hs : ‖(((i.2 : ℕ) : ℝ) * l) • n‖ ≤ (k - 1) * l := by
    rw [norm_smul, hn, mul_one, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right hm hl
  exact (norm_add_le _ _).trans (by linarith)

/-- **Moved slots near the centre.** If each slot of the blocks `b < N²` is moved by at most
`ρ`, all slots lie within `2 σ N + (k - 1) l + ρ` of the centre. -/
theorem norm_slot_sub_le (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1) (hσ : 0 ≤ σ)
    (hl : 0 ≤ l) (hJ : J ≤ N * N) {y : Fin J × Fin k → E}
    (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ) (i : Fin J × Fin k) :
    ‖y i - x₀‖ ≤ 2 * σ * N + (k - 1) * l + ρ := by
  have h := norm_slotPoint_sub_le (x₀ := x₀) he₁ he₂ hn hσ hl hJ i
  have e : y i - x₀ = (y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2) +
      (slotPoint x₀ e₁ e₂ n σ l N i.1 i.2 - x₀) := by abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith [hy i])

/-- **The moved slots are distinct.** If `8 ρ ≤ l`, `0 < l` and `(k - 1) l + 2 ρ < σ`, the moved
slots are pairwise distinct. -/
theorem slot_injective (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he : ⟪e₁, e₂⟫ = 0) (hn : ‖n‖ = 1)
    (hσ : 0 ≤ σ) (hl : 0 < l) (hρl : 8 * ρ ≤ l) (hkσ : (k - 1) * l + 2 * ρ < σ)
    {y : Fin J × Fin k → E} (hy : ∀ i, ‖y i - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ) :
    Function.Injective y := by
  intro i j hij
  by_contra hne
  have hd : dist (y i) (y j) = 0 := by rw [hij, dist_self]
  by_cases hb : i.1 = j.1
  · have hc : i.2 ≠ j.2 := fun hc => hne (Prod.ext hb hc)
    obtain ⟨b, c⟩ := i
    obtain ⟨b', c'⟩ := j
    simp only at hb hc hd
    subst hb
    have := (slot_dist_bounds hn hl.le hρl hy b hc).1
    linarith
  · have := slot_dist_of_block_ne he₁ he₂ he hn hσ hl.le hy hb
    linarith

/-- **Existence of the moves.** If every point within `R` of the centre has a point `pos a`,
`a ∈ G`, within `ρ`, and `2 σ N + (k - 1) l ≤ R`, then each slot of the blocks `b < N²` can be
moved by at most `ρ` to a point `pos a`, `a ∈ G`. -/
theorem exists_slot_moves {α : Type*} {pos : α → E} {G : Set α} {R : ℝ}
    (hnear : ∀ p : E, ‖p - x₀‖ ≤ R → ∃ a ∈ G, ‖pos a - p‖ ≤ ρ) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (hn : ‖n‖ = 1) (hσ : 0 ≤ σ) (hl : 0 ≤ l) (hJ : J ≤ N * N)
    (hR : 2 * σ * N + (k - 1) * l ≤ R) :
    ∃ e : Fin J × Fin k → α,
      ∀ i, e i ∈ G ∧ ‖pos (e i) - slotPoint x₀ e₁ e₂ n σ l N i.1 i.2‖ ≤ ρ := by
  choose e he using fun i : Fin J × Fin k =>
    hnear _ ((norm_slotPoint_sub_le (x₀ := x₀) he₁ he₂ hn hσ hl hJ i).trans hR)
  exact ⟨e, he⟩

/-- **Cubes.** In `ℝ^d`, if `|y_i - p_i| ≤ L` for every coordinate, then `|y - p| ≤ √d L`. -/
theorem norm_sub_le_sqrt_mul_of_abs_le {d : ℕ} {y p : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hL : 0 ≤ L) (h : ∀ i, |y i - p i| ≤ L) : ‖y - p‖ ≤ √d * L := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i, ‖(y - p) i‖ ^ 2 ≤ (d : ℝ) * L ^ 2 := by
    calc ∑ i, ‖(y - p) i‖ ^ 2 ≤ ∑ _i : Fin d, L ^ 2 := by
          gcongr with i
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact h i
      _ = d * L ^ 2 := by simp
  calc √(∑ i, ‖(y - p) i‖ ^ 2) ≤ √(d * L ^ 2) := Real.sqrt_le_sqrt hsum
    _ = √d * L := by rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hL]

end SandpileBall
