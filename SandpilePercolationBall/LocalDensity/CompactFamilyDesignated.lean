import SandpilePercolationBall.LocalDensity.CompactFamilyPairs

/-!
# Designated sets of a forcing

For an integrable function `f` on a measure space, a measurable set `J`, a continuous `Ψ : ℝ → ℝ`
and `c ∈ ℝ`, consider the measure of the set `{X ∈ J : Ψ(f(X)) > c}`. For the contradiction
argument of Section 3.2 this is used with `Ψ(y) = σ (y / (2 d a) - d_*)`, `c = 6 ν`, `σ = ±1`.

## Main results

* `isOpen_setOf_lt_measure`: for every `t`, the set of `f ∈ L¹` with `μ{X ∈ J : Ψ(f(X)) > c} > t`
  is open. Indeed, if `f_n → f` in `L¹`, then along a subsequence `f_n → f` almost everywhere, so
  `1_{Ψ(f) > c} ≤ liminf 1_{Ψ(f_n) > c}` almost everywhere, and Fatou's lemma gives
  `μ{Ψ(f) > c} ≤ liminf μ{Ψ(f_n) > c}`: the measure is lower semicontinuous.
* `exists_rat_cube_mem_subset_ball`: every point of the open unit ball lies in a closed cube with
  rational corner and rational side contained in the ball.
* `exists_designated_of_not_ae_eq`: if `f ≠ 2 d a d_*` on a subset of the unit ball of positive
  measure, then there are a rational closed cube `J ⊆ B₁`, a sign `σ` and a rational `ν > 0` with
  `|{X ∈ J : σ (f(X) / (2 d a) - d_*) > 6 ν}| > 0`. Indeed the set where `f ≠ 2 d a d_*` is the
  countable union of these sets.
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Lower semicontinuity of the measure of a superlevel set -/

section Open

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {J : Set α} {Ψ : ℝ → ℝ} {c : ℝ}

/-- **Lower semicontinuity.** For a measurable `J`, a continuous `Ψ`, and `c ∈ ℝ`, `t ∈ [0, ∞]`,
the set of `f ∈ L¹(μ)` with `μ{X ∈ J : c < Ψ(f(X))} > t` is open. -/
theorem isOpen_setOf_lt_measure (hJ : MeasurableSet J) (hΨ : Continuous Ψ) (t : ℝ≥0∞) :
    IsOpen {f : Lp ℝ 1 μ | t < μ {X | X ∈ J ∧ c < Ψ (f X)}} := by
  set S : Lp ℝ 1 μ → Set α := fun f => {X | X ∈ J ∧ c < Ψ (f X)} with hS_def
  have hS : ∀ f, MeasurableSet (S f) := fun f => hJ.inter
    (measurableSet_lt measurable_const (hΨ.measurable.comp (Lp.stronglyMeasurable f).measurable))
  have hc : IsClosed {f : Lp ℝ 1 μ | μ (S f) ≤ t} := by
    refine isClosed_of_closure_subset fun f hf => ?_
    obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.1 hf
    obtain ⟨ns, -, hns⟩ := exists_subseq_ae_tendsto_of_tendsto_L1 hlim
    have hle : ∀ᵐ X ∂μ, (S f).indicator (1 : α → ℝ≥0∞) X ≤
        liminf (fun i => (S (g (ns i))).indicator (1 : α → ℝ≥0∞) X) atTop := by
      filter_upwards [hns] with X hX
      by_cases hXf : X ∈ S f
      · rw [indicator_of_mem hXf]
        have hev : ∀ᶠ i in atTop, X ∈ S (g (ns i)) :=
          (((hΨ.tendsto _).comp hX).eventually (lt_mem_nhds hXf.2)).mono fun i hi => ⟨hXf.1, hi⟩
        exact le_liminf_of_le (h := hev.mono fun i hi => by rw [indicator_of_mem hi])
      · rw [indicator_of_notMem hXf]
        exact zero_le
    change μ (S f) ≤ t
    calc μ (S f) = ∫⁻ X, (S f).indicator 1 X ∂μ := (lintegral_indicator_one (hS f)).symm
      _ ≤ ∫⁻ X, liminf (fun i => (S (g (ns i))).indicator (1 : α → ℝ≥0∞) X) atTop ∂μ :=
          lintegral_mono_ae hle
      _ ≤ liminf (fun i => ∫⁻ X, (S (g (ns i))).indicator 1 X ∂μ) atTop :=
          lintegral_liminf_le fun i => measurable_one.indicator (hS _)
      _ = liminf (fun i => μ (S (g (ns i)))) atTop := by
          simp_rw [lintegral_indicator_one (hS _)]
      _ ≤ t := liminf_le_of_frequently_le' (Frequently.of_forall fun i => hg (ns i))
  have e : {f : Lp ℝ 1 μ | t < μ {X | X ∈ J ∧ c < Ψ (f X)}} = {f | μ (S f) ≤ t}ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, mem_compl_iff, not_le, S]
  rw [e]
  exact hc.isOpen_compl

end Open

/-! ### Rational cubes in the unit ball -/

section Cubes

/-- The Euclidean norm is at most the sum of the absolute values of the coordinates. -/
private theorem norm_le_sum_abs_coord (x : Space d) : ‖x‖ ≤ ∑ i, |x i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => abs_nonneg _

/-- **Rational cubes.** Every point `X` of the open unit ball lies in a closed cube with rational
corner and rational side `L > 0`, contained in the open unit ball. -/
theorem exists_rat_cube_mem_subset_ball {X : Space d} (hX : X ∈ ball (0 : Space d) 1) :
    ∃ (b : Fin d → ℚ) (L : ℚ), 0 < L ∧ X ∈ cube (fun i => (b i : ℝ)) L ∧
      cube (fun i => (b i : ℝ)) L ⊆ ball (0 : Space d) 1 := by
  rw [mem_ball_zero_iff] at hX
  have hδ : 0 < (1 - ‖X‖) / (d + 1) := div_pos (by linarith) (by positivity)
  obtain ⟨L, hL0, hLδ⟩ := exists_rat_btwn hδ
  have hL0' : (0 : ℝ) < L := hL0
  choose b hb using fun i : Fin d => exists_rat_btwn (sub_lt_self (X i) hL0')
  refine ⟨b, L, by exact_mod_cast hL0,
    mem_cube_iff.2 fun i => ⟨(hb i).2.le, by linarith [(hb i).1]⟩, fun Y hY => ?_⟩
  rw [mem_cube_iff] at hY
  have hcoord : ∀ i, |(Y - X) i| ≤ L := fun i => by
    rw [PiLp.sub_apply, abs_le]
    constructor <;> linarith [(hb i).1, (hb i).2, (hY i).1, (hY i).2]
  have hsum : ‖Y - X‖ ≤ d * L :=
    (norm_le_sum_abs_coord _).trans ((Finset.sum_le_sum fun i _ => hcoord i).trans (by simp))
  have hdL : (d : ℝ) * L < 1 - ‖X‖ := by
    rw [lt_div_iff₀ (by positivity)] at hLδ
    nlinarith
  rw [mem_ball_zero_iff]
  calc ‖Y‖ = ‖X + (Y - X)‖ := by rw [add_sub_cancel]
    _ ≤ ‖X‖ + ‖Y - X‖ := norm_add_le _ _
    _ < 1 := by linarith

end Cubes

/-! ### Designated sets -/

section Designated

/-- **Designated sets.** Let `a > 0`, `d ≥ 1`. If `f ≠ 2 d a d_*` on a subset of positive measure
of the open unit ball, then there are a closed cube `J` with rational corner and side `L > 0`,
contained in the unit ball, a sign `σ ∈ {1, -1}` and a rational `ν > 0` such that
`{X ∈ J : 6 ν < σ (f(X) / (2 d a) - d_*)}` has positive measure. -/
theorem exists_designated_of_not_ae_eq (hd : 0 < d) {a dstar : ℝ} (ha : 0 < a)
    {f : Space d → ℝ}
    (h : ¬ f =ᵐ[volume.restrict (ball (0 : Space d) 1)] fun _ => 2 * d * a * dstar) :
    ∃ (b : Fin d → ℚ) (L : ℚ) (σ : ℝ) (ν : ℚ), 0 < L ∧
      cube (fun i => (b i : ℝ)) L ⊆ ball (0 : Space d) 1 ∧ (σ = 1 ∨ σ = -1) ∧ 0 < ν ∧
      0 < volume {X | X ∈ cube (fun i => (b i : ℝ)) L ∧
        6 * (ν : ℝ) < σ * (f X / (2 * d * a) - dstar)} := by
  have hda : 0 < 2 * (d : ℝ) * a := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  set U : (Fin d → ℚ) × ℚ × Bool × ℚ → Set (Space d) := fun i =>
    {X | 0 < i.2.1 ∧ cube (fun l => (i.1 l : ℝ)) i.2.1 ⊆ ball (0 : Space d) 1 ∧ 0 < i.2.2.2 ∧
      X ∈ cube (fun l => (i.1 l : ℝ)) i.2.1 ∧
      6 * (i.2.2.2 : ℝ) < (if i.2.2.1 then 1 else -1) * (f X / (2 * d * a) - dstar)} with hU
  have hpos : volume ({X | ¬ f X = 2 * d * a * dstar} ∩ ball (0 : Space d) 1) ≠ 0 := by
    rw [← Measure.restrict_apply' measurableSet_ball]
    exact fun h0 => h (ae_iff.2 h0)
  have hcover : {X | ¬ f X = 2 * d * a * dstar} ∩ ball (0 : Space d) 1 ⊆ ⋃ i, U i := by
    rintro X ⟨hXf, hXB⟩
    obtain ⟨b, L, hL, hXJ, hJB⟩ := exists_rat_cube_mem_subset_ball hXB
    set y := f X / (2 * d * a) - dstar with hy
    have hy0 : y ≠ 0 := by
      intro h0
      apply hXf
      rw [hy, sub_eq_zero, div_eq_iff hda.ne'] at h0
      rw [h0]
      ring
    rcases hy0.lt_or_gt with hneg | hpos
    · obtain ⟨ν, hν0, hν⟩ := exists_rat_btwn (div_pos (neg_pos.2 hneg) (by norm_num : (0 : ℝ) < 6))
      refine mem_iUnion.2 ⟨(b, L, false, ν), hL, hJB, by exact_mod_cast hν0, hXJ, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith
    · obtain ⟨ν, hν0, hν⟩ := exists_rat_btwn (div_pos hpos (by norm_num : (0 : ℝ) < 6))
      refine mem_iUnion.2 ⟨(b, L, true, ν), hL, hJB, by exact_mod_cast hν0, hXJ, ?_⟩
      simp only [↓reduceIte, one_mul]
      linarith
  obtain ⟨i, hi⟩ : ∃ i, volume (U i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hpos (measure_mono_null hcover ((measure_iUnion_null_iff).2 hall))
  obtain ⟨X₀, hX₀⟩ := nonempty_of_measure_ne_zero hi
  obtain ⟨hL, hJB, hν, -, -⟩ := hX₀
  refine ⟨i.1, i.2.1, if i.2.2.1 then 1 else -1, i.2.2.2, hL, hJB, ?_, hν,
    pos_iff_ne_zero.2 fun h0 => hi (measure_mono_null (fun X hX => hX.2.2.2) h0)⟩
  by_cases hs : i.2.2.1 <;> simp [hs]

end Designated

end SandpileBall
