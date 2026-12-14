import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Medians of real probability laws

A real number `c` is a *median* of a measure `μ` on `ℝ` when each of the open half-lines
`(c, ∞)` and `(-∞, c)` has mass at most `1/2`. Every probability measure on `ℝ` has a median:
the supremum `median μ` of the set of `x` with `μ (-∞, x) ≤ 1/2` is one, by continuity of `μ`
from below along increasing sequences of half-lines.

Medians are located by tail bounds: if `μ (-∞, a) < 1/2` then every median is at least `a`, and
if `μ (b, ∞) < 1/2` then every median is at most `b`. Hence a median lies in `[a, b]` as soon as
`μ` gives mass less than `1/2` to the complement of `[a, b]`, for instance when `μ` is
concentrated on `[a, b]`.

For a real random variable `X` on a probability space `(Ω, P)`, the medians of the law
`P.map X` are the numbers `c` with `P {c < X} ≤ 1/2` and `P {X < c} ≤ 1/2`. For a mixture
`P.bind κ` of laws `κ ω` on `ℝ`, they are the numbers `c` with `∫ κ ω (c, ∞) dP ≤ 1/2` and
`∫ κ ω (-∞, c) dP ≤ 1/2`.

Finally, `exists_strictMono_forall_tendsto` is the diagonal extraction for sequences of medians:
countably many eventually bounded real sequences converge simultaneously along one subsequence.

## Main definitions

* `IsMedian μ c`: `μ (Ioi c) ≤ 1/2` and `μ (Iio c) ≤ 1/2`.
* `median μ`: the largest median of a probability measure `μ` on `ℝ`.

## Main statements

* `isMedian_median`, `exists_isMedian`: existence of medians.
* `isMedian_iff_le_measure`: for a probability measure, `c` is a median if and only if
  `1/2 ≤ μ (Iic c)` and `1/2 ≤ μ (Ici c)`.
* `IsMedian.measure_Ioi_le_of_le`, `IsMedian.measure_Iio_le_of_le`, ...: tail bounds beyond a
  median.
* `IsMedian.le_of_measure_Iio_lt`, `IsMedian.le_of_measure_Ioi_lt`, `IsMedian.mem_Icc`,
  `IsMedian.mem_Icc_of_ae`, `IsMedian.abs_le`: location of medians.
* `isMedian_map_iff`, `exists_isMedian_map`, `IsMedian.mem_Icc_of_map`: medians of the law of a
  random variable.
* `isMedian_bind_iff`, `exists_isMedian_bind`: medians of a mixture.
* `exists_strictMono_forall_tendsto`: diagonal extraction.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace SandpileBall

/-! ### Two complementary masses -/

section Complement

/-- If `x + y = 1` in `ℝ≥0∞`, then `x ≤ 1/2` if and only if `1/2 ≤ y`. -/
private theorem le_inv_two_iff_of_add_eq_one {x y : ℝ≥0∞} (h : x + y = 1) :
    x ≤ 2⁻¹ ↔ 2⁻¹ ≤ y := by
  constructor
  · intro hx
    by_contra hy
    rw [not_le] at hy
    have := ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) hx) hx hy
    rw [h, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this
  · intro hy
    by_contra hx
    rw [not_le] at hx
    have := ENNReal.add_lt_add_of_lt_of_le (by simp) hx hy
    rw [h, ENNReal.inv_two_add_inv_two] at this
    exact lt_irrefl _ this

/-- If `x + y = 1` in `ℝ≥0∞`, then `x < 1/2` if and only if `1/2 < y`. -/
private theorem lt_inv_two_iff_of_add_eq_one {x y : ℝ≥0∞} (h : x + y = 1) :
    x < 2⁻¹ ↔ 2⁻¹ < y := by
  rw [← not_le, ← not_le, le_inv_two_iff_of_add_eq_one ((add_comm y x).trans h)]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem measure_Iio_add_measure_Ici (a : ℝ) : μ (Iio a) + μ (Ici a) = 1 := by
  rw [← compl_Iio]
  exact prob_add_prob_compl measurableSet_Iio

private theorem measure_Ioi_add_measure_Iic (a : ℝ) : μ (Ioi a) + μ (Iic a) = 1 := by
  rw [← compl_Ioi]
  exact prob_add_prob_compl measurableSet_Ioi

end Complement

/-! ### Medians of a measure on the line -/

section Median

variable {μ : Measure ℝ} {a b c t B : ℝ}

/-- `c` is a median of the measure `μ` on `ℝ`: both open half-lines `(c, ∞)` and `(-∞, c)` have
mass at most `1/2`. -/
def IsMedian (μ : Measure ℝ) (c : ℝ) : Prop :=
  μ (Ioi c) ≤ 2⁻¹ ∧ μ (Iio c) ≤ 2⁻¹

theorem IsMedian.measure_Ioi_le (h : IsMedian μ c) : μ (Ioi c) ≤ 2⁻¹ := h.1

theorem IsMedian.measure_Iio_le (h : IsMedian μ c) : μ (Iio c) ≤ 2⁻¹ := h.2

/-- Above a median, the upper tail has mass at most `1/2`. -/
theorem IsMedian.measure_Ioi_le_of_le (h : IsMedian μ c) (ht : c ≤ t) : μ (Ioi t) ≤ 2⁻¹ :=
  (measure_mono (Ioi_subset_Ioi ht)).trans h.1

/-- Below a median, the lower tail has mass at most `1/2`. -/
theorem IsMedian.measure_Iio_le_of_le (h : IsMedian μ c) (ht : t ≤ c) : μ (Iio t) ≤ 2⁻¹ :=
  (measure_mono (Iio_subset_Iio ht)).trans h.2

/-- Strictly above a median, the closed upper tail has mass at most `1/2`. -/
theorem IsMedian.measure_Ici_le_of_lt (h : IsMedian μ c) (ht : c < t) : μ (Ici t) ≤ 2⁻¹ :=
  (measure_mono (Ici_subset_Ioi.2 ht)).trans h.1

/-- Strictly below a median, the closed lower tail has mass at most `1/2`. -/
theorem IsMedian.measure_Iic_le_of_lt (h : IsMedian μ c) (ht : t < c) : μ (Iic t) ≤ 2⁻¹ :=
  (measure_mono (Iic_subset_Iio.2 ht)).trans h.2

/-- For a probability measure, `c` is a median if and only if both closed half-lines `(-∞, c]`
and `[c, ∞)` have mass at least `1/2`. -/
theorem isMedian_iff_le_measure [IsProbabilityMeasure μ] :
    IsMedian μ c ↔ 2⁻¹ ≤ μ (Iic c) ∧ 2⁻¹ ≤ μ (Ici c) := by
  rw [IsMedian, le_inv_two_iff_of_add_eq_one (measure_Ioi_add_measure_Iic c),
    le_inv_two_iff_of_add_eq_one (measure_Iio_add_measure_Ici c)]

/-- The largest median of a probability measure `μ` on `ℝ`: the supremum of the set of `x` with
`μ (-∞, x) ≤ 1/2`. -/
noncomputable def median (μ : Measure ℝ) : ℝ :=
  sSup {x | μ (Iio x) ≤ 2⁻¹}

private theorem nonempty_setOf_measure_Iio_le [IsProbabilityMeasure μ] :
    {x | μ (Iio x) ≤ 2⁻¹}.Nonempty := by
  have hlim : Tendsto (fun x => μ (Ici x)) atBot (𝓝 1) := by
    simpa using tendsto_measure_Ici_atBot μ
  obtain ⟨x, hx⟩ := (hlim.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).exists
  exact ⟨x, (le_inv_two_iff_of_add_eq_one (measure_Iio_add_measure_Ici x)).2 hx.le⟩

private theorem bddAbove_setOf_measure_Iio_le [IsProbabilityMeasure μ] :
    BddAbove {x | μ (Iio x) ≤ 2⁻¹} := by
  have hlim : Tendsto (fun x => μ (Iic x)) atTop (𝓝 1) := by
    simpa using tendsto_measure_Iic_atTop μ
  obtain ⟨b, hb⟩ := (hlim.eventually (lt_mem_nhds ENNReal.one_half_lt_one)).exists
  refine ⟨b, fun x hx => ?_⟩
  by_contra hxb
  rw [not_le] at hxb
  exact (hb.trans_le (measure_mono (Iic_subset_Iio.2 hxb))).not_ge hx

/-- `median μ` is a median of the probability measure `μ`. -/
theorem isMedian_median (μ : Measure ℝ) [IsProbabilityMeasure μ] : IsMedian μ (median μ) := by
  set S := {x | μ (Iio x) ≤ 2⁻¹}
  have hne : S.Nonempty := nonempty_setOf_measure_Iio_le
  have hbdd : BddAbove S := bddAbove_setOf_measure_Iio_le
  constructor
  · -- `(c, ∞)` is the increasing union of the half-lines `[u n, ∞)` for `u n ↓ c`, and each
    -- `u n > c` lies outside `S`.
    obtain ⟨u, hu_anti, hu_gt, hu_lim⟩ := exists_seq_strictAnti_tendsto (median μ)
    have hU : Ioi (median μ) = ⋃ n, Ici (u n) := by
      ext s
      simp only [mem_Ioi, mem_iUnion, mem_Ici]
      refine ⟨fun hs => ?_, fun ⟨n, hn⟩ => (hu_gt n).trans_le hn⟩
      obtain ⟨n, hn⟩ := (hu_lim.eventually (gt_mem_nhds hs)).exists
      exact ⟨n, hn.le⟩
    rw [hU, Monotone.measure_iUnion fun m n hmn => Ici_subset_Ici.2 (hu_anti.antitone hmn)]
    refine iSup_le fun n => ?_
    have hn : u n ∉ S := fun hmem => (hu_gt n).not_ge (le_csSup hbdd hmem)
    rw [Set.mem_ofPred_eq, not_le] at hn
    exact (le_inv_two_iff_of_add_eq_one
      ((add_comm _ _).trans (measure_Iio_add_measure_Ici (u n)))).2 hn.le
  · -- `(-∞, c)` is the increasing union of the half-lines `(-∞, u n)` for `u n ↑ c`, and each
    -- `u n < c` lies below some element of `S`.
    obtain ⟨u, hu_mono, hu_lt, hu_lim⟩ := exists_seq_strictMono_tendsto (median μ)
    have hU : Iio (median μ) = ⋃ n, Iio (u n) := by
      ext s
      simp only [mem_Iio, mem_iUnion]
      refine ⟨fun hs => (hu_lim.eventually (lt_mem_nhds hs)).exists, fun ⟨n, hn⟩ =>
        hn.trans (hu_lt n)⟩
    rw [hU, Monotone.measure_iUnion fun m n hmn => Iio_subset_Iio (hu_mono.monotone hmn)]
    refine iSup_le fun n => ?_
    obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup hne (hu_lt n)
    exact (measure_mono (Iio_subset_Iio hus.le)).trans hs

/-- **Existence of medians.** Every probability measure on `ℝ` has a median. -/
theorem exists_isMedian (μ : Measure ℝ) [IsProbabilityMeasure μ] : ∃ c, IsMedian μ c :=
  ⟨median μ, isMedian_median μ⟩

/-- If the open lower tail at `a` has mass less than `1/2`, every median is at least `a`. -/
theorem IsMedian.le_of_measure_Iio_lt [IsProbabilityMeasure μ] (h : IsMedian μ c)
    (ha : μ (Iio a) < 2⁻¹) : a ≤ c := by
  by_contra hac
  rw [not_le] at hac
  exact ((lt_inv_two_iff_of_add_eq_one (measure_Iio_add_measure_Ici a)).1 ha).not_ge
    (h.measure_Ici_le_of_lt hac)

/-- If the open upper tail at `b` has mass less than `1/2`, every median is at most `b`. -/
theorem IsMedian.le_of_measure_Ioi_lt [IsProbabilityMeasure μ] (h : IsMedian μ c)
    (hb : μ (Ioi b) < 2⁻¹) : c ≤ b := by
  by_contra hcb
  rw [not_le] at hcb
  exact ((lt_inv_two_iff_of_add_eq_one (measure_Ioi_add_measure_Iic b)).1 hb).not_ge
    (h.measure_Iic_le_of_lt hcb)

/-- If the complement of `[a, b]` has mass less than `1/2`, every median lies in `[a, b]`. -/
theorem IsMedian.mem_Icc [IsProbabilityMeasure μ] (h : IsMedian μ c)
    (hab : μ (Icc a b)ᶜ < 2⁻¹) : c ∈ Icc a b :=
  ⟨h.le_of_measure_Iio_lt ((measure_mono fun x (hx : x < a) (hx' : x ∈ Icc a b) =>
      (not_le.2 hx) hx'.1).trans_lt hab),
    h.le_of_measure_Ioi_lt ((measure_mono fun x (hx : b < x) (hx' : x ∈ Icc a b) =>
      (not_le.2 hx) hx'.2).trans_lt hab)⟩

/-- The medians of a probability measure concentrated on `[a, b]` lie in `[a, b]`. -/
theorem IsMedian.mem_Icc_of_ae [IsProbabilityMeasure μ] (h : IsMedian μ c)
    (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) : c ∈ Icc a b :=
  h.mem_Icc ((ae_iff.1 hab).trans_lt (by simp))

/-- The medians of a probability measure concentrated on `[-B, B]` are at most `B` in absolute
value. -/
theorem IsMedian.abs_le [IsProbabilityMeasure μ] (h : IsMedian μ c) (hB : ∀ᵐ x ∂μ, |x| ≤ B) :
    |c| ≤ B :=
  _root_.abs_le.2 (h.mem_Icc_of_ae (hB.mono fun _ hx => _root_.abs_le.1 hx))

end Median

/-! ### Medians of random variables and of mixtures -/

section RandomVariable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {a b c : ℝ}

/-- `c` is a median of the law of `X` if and only if `P {c < X} ≤ 1/2` and `P {X < c} ≤ 1/2`. -/
theorem isMedian_map_iff (hX : AEMeasurable X P) :
    IsMedian (P.map X) c ↔ P {ω | c < X ω} ≤ 2⁻¹ ∧ P {ω | X ω < c} ≤ 2⁻¹ := by
  rw [IsMedian, Measure.map_apply_of_aemeasurable hX measurableSet_Ioi,
    Measure.map_apply_of_aemeasurable hX measurableSet_Iio]
  rfl

/-- A real random variable on a probability space has a median. -/
theorem exists_isMedian_map [IsProbabilityMeasure P] (hX : AEMeasurable X P) :
    ∃ c, P {ω | c < X ω} ≤ 2⁻¹ ∧ P {ω | X ω < c} ≤ 2⁻¹ := by
  obtain ⟨c, hc⟩ := exists_isMedian (P.map X)
  exact ⟨c, (isMedian_map_iff hX).1 hc⟩

/-- If `X` lies outside `[a, b]` with probability less than `1/2`, every median of the law of
`X` lies in `[a, b]`. -/
theorem IsMedian.mem_Icc_of_map [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (h : IsMedian (P.map X) c) (hab : P {ω | X ω ∉ Icc a b} < 2⁻¹) : c ∈ Icc a b := by
  refine h.mem_Icc ?_
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Icc.compl]
  exact hab

/-- `c` is a median of the mixture `P.bind κ` of the laws `κ ω` if and only if the averaged
tails `∫ κ ω (c, ∞) dP` and `∫ κ ω (-∞, c) dP` are at most `1/2`. -/
theorem isMedian_bind_iff {κ : Ω → Measure ℝ} (hκ : AEMeasurable κ P) :
    IsMedian (P.bind κ) c ↔ ∫⁻ ω, κ ω (Ioi c) ∂P ≤ 2⁻¹ ∧ ∫⁻ ω, κ ω (Iio c) ∂P ≤ 2⁻¹ := by
  rw [IsMedian, Measure.bind_apply measurableSet_Ioi hκ, Measure.bind_apply measurableSet_Iio hκ]

/-- A mixture of probability laws on `ℝ` has a median. -/
theorem exists_isMedian_bind [IsProbabilityMeasure P] {κ : Ω → Measure ℝ}
    (hκ : AEMeasurable κ P) (hκ₁ : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω)) :
    ∃ c, ∫⁻ ω, κ ω (Ioi c) ∂P ≤ 2⁻¹ ∧ ∫⁻ ω, κ ω (Iio c) ∂P ≤ 2⁻¹ := by
  have := isProbabilityMeasure_bind hκ hκ₁
  obtain ⟨c, hc⟩ := exists_isMedian (P.bind κ)
  exact ⟨c, (isMedian_bind_iff hκ).1 hc⟩

end RandomVariable

/-! ### Diagonal extraction -/

section Diagonal

/-- **Diagonal extraction.** Countably many eventually bounded real sequences `n ↦ u k n`
converge simultaneously along one subsequence `φ`.

The sequence `n ↦ (u k n)_k`, truncated where it exceeds the bounds, lies in a product of compact
intervals, which is a compact metrizable subset of `ℕ → ℝ`. -/
theorem exists_strictMono_forall_tendsto {u : ℕ → ℕ → ℝ}
    (hu : ∀ k, ∃ B, ∀ᶠ n in atTop, |u k n| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ L : ℕ → ℝ, ∀ k, Tendsto (fun n => u k (φ n)) atTop (𝓝 (L k)) := by
  choose B hB using hu
  classical
  let v : ℕ → ℕ → ℝ := fun n k => if |u k n| ≤ B k then u k n else 0
  have hv : ∀ n, v n ∈ Set.pi univ fun k => Icc (-|B k|) |B k| := by
    intro n k _
    by_cases h : |u k n| ≤ B k
    · simpa only [v, h, ↓reduceIte, mem_Icc] using abs_le.1 (h.trans (le_abs_self _))
    · simp only [v, h, ↓reduceIte]
      exact ⟨neg_nonpos.2 (abs_nonneg _), abs_nonneg _⟩
  obtain ⟨L, -, φ, hφ, hlim⟩ := (isCompact_univ_pi fun k => isCompact_Icc).tendsto_subseq hv
  refine ⟨φ, hφ, L, fun k => ?_⟩
  refine (tendsto_pi_nhds.1 hlim k).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (hB k)] with n hn
  simp only [Function.comp_apply, v, hn, ↓reduceIte]

end Diagonal

end SandpileBall
