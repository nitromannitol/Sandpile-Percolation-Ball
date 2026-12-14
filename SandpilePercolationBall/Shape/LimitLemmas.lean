import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# General limit lemmas for the shape theorem

This file collects three general facts used when passing to the limit in the shape theorem.

* **Subsequence principle.** A property holds eventually along `ℕ` as soon as every strictly
  increasing extraction has a further extraction along which it holds eventually
  (`eventually_atTop_of_forall_subseq`); likewise for convergence along any filter
  (`tendsto_atTop_of_forall_subseq`).
* **Hausdorff convergence.** `hausdorffEDist (A n) B → 0` if and only if, for every `ε > 0`,
  eventually every point of `A n` is `ε`-close to `B` and every point of `B` is `ε`-close to
  `A n` (`tendsto_hausdorffEDist_zero_iff`). For a closed ball `B = B̄(c, b)` in a real normed
  space the first condition reads `A n ⊆ B̄(c, b + ε)` (`tendsto_hausdorffEDist_closedBall_iff`).
* **Support of a density.** For a nonnegative locally integrable density `σ` on a proper metric
  space, almost every point where `σ > 0` sees positive mass in every ball around it
  (`ae_setIntegral_ball_pos`).
-/

open MeasureTheory Filter Topology Metric Set

namespace SandpileBall

/-! ### The subsequence principle -/

section Subsequence

variable {α : Type*}

/-- A property holds eventually along `ℕ` if it holds somewhere along every strictly
increasing extraction. -/
theorem eventually_atTop_of_forall_strictMono_exists {P : ℕ → Prop}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ n, P (ψ n)) : ∀ᶠ n in atTop, P n := by
  by_contra hP
  obtain ⟨ψ, hψ, hψP⟩ := extraction_of_frequently_atTop (not_eventually.mp hP)
  obtain ⟨n, hn⟩ := h ψ hψ
  exact hψP n hn

/-- **Subsequence principle for eventual properties.** If every strictly increasing extraction
`ψ` has a further strictly increasing extraction `ψ'` along which `P` holds eventually, then `P`
holds eventually. -/
theorem eventually_atTop_of_forall_subseq {P : ℕ → Prop}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∀ᶠ j in atTop, P (ψ (ψ' j))) :
    ∀ᶠ n in atTop, P n := by
  refine eventually_atTop_of_forall_strictMono_exists fun ψ hψ => ?_
  obtain ⟨ψ', -, hψ'⟩ := h ψ hψ
  obtain ⟨j, hj⟩ := hψ'.exists
  exact ⟨ψ' j, hj⟩

/-- **Subsequence principle for convergence.** A sequence converges along a filter `f` if every
strictly increasing extraction `ψ` has a further strictly increasing extraction `ψ'` along
which it converges along `f`. -/
theorem tendsto_atTop_of_forall_subseq {x : ℕ → α} {f : Filter α}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ Tendsto (fun j => x (ψ (ψ' j))) atTop f) :
    Tendsto x atTop f := fun _ hs =>
  eventually_atTop_of_forall_subseq fun ψ hψ =>
    let ⟨ψ', hψ'm, hψ'⟩ := h ψ hψ
    ⟨ψ', hψ'm, hψ' hs⟩

end Subsequence

/-! ### Hausdorff convergence -/

section Hausdorff

variable {ι E : Type*} {l : Filter ι}

section PseudoMetric

variable [PseudoMetricSpace E] {A : ι → Set E} {B : Set E}

/-- Hausdorff convergence from two-sided `ε`-closeness: if for every `ε > 0`, eventually every
point of `A n` lies within `ε` of `B` and every point of `B` lies within `ε` of `A n`, then the
Hausdorff distance from `A n` to `B` tends to zero. -/
theorem tendsto_hausdorffEDist_zero_of_forall
    (h₁ : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ A n, ∃ y ∈ B, dist x y ≤ ε)
    (h₂ : ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ B, ∃ x ∈ A n, dist x y ≤ ε) :
    Tendsto (fun n => hausdorffEDist (A n) B) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, -, hδ0, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have hδ : 0 < δ := ENNReal.ofReal_pos.mp hδ0
  filter_upwards [h₁ δ hδ, h₂ δ hδ] with n hn₁ hn₂
  refine le_trans (hausdorffEDist_le_of_mem_edist (fun x hx => ?_) fun y hy => ?_) hδε.le
  · obtain ⟨y, hy, hxy⟩ := hn₁ x hx
    exact ⟨y, hy, by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hxy⟩
  · obtain ⟨x, hx, hxy⟩ := hn₂ y hy
    exact ⟨x, hx, by rw [edist_dist, dist_comm]; exact ENNReal.ofReal_le_ofReal hxy⟩

/-- Converse of `tendsto_hausdorffEDist_zero_of_forall`: Hausdorff convergence gives two-sided
`ε`-closeness, eventually, for every `ε > 0`. -/
theorem eventually_forall_dist_lt_of_tendsto_hausdorffEDist
    (h : Tendsto (fun n => hausdorffEDist (A n) B) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, (∀ x ∈ A n, ∃ y ∈ B, dist x y < ε) ∧ ∀ y ∈ B, ∃ x ∈ A n, dist x y < ε := by
  filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with n hn
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_edist_lt_of_hausdorffEDist_lt hx hn
    exact ⟨y, hy, edist_lt_ofReal.mp hxy⟩
  · obtain ⟨x, hx, hxy⟩ :=
      exists_edist_lt_of_hausdorffEDist_lt hy (hausdorffEDist_comm (s := A n) ▸ hn)
    exact ⟨x, hx, by rw [dist_comm]; exact edist_lt_ofReal.mp hxy⟩

/-- Hausdorff convergence is two-sided `ε`-closeness, eventually, for every `ε > 0`. -/
theorem tendsto_hausdorffEDist_zero_iff :
    Tendsto (fun n => hausdorffEDist (A n) B) l (𝓝 0) ↔ ∀ ε > 0,
      ∀ᶠ n in l, (∀ x ∈ A n, ∃ y ∈ B, dist x y < ε) ∧ ∀ y ∈ B, ∃ x ∈ A n, dist x y < ε := by
  refine ⟨fun h ε hε => eventually_forall_dist_lt_of_tendsto_hausdorffEDist h hε, fun h => ?_⟩
  refine tendsto_hausdorffEDist_zero_of_forall (fun ε hε => ?_) fun ε hε => ?_
  · filter_upwards [h ε hε] with n hn x hx
    obtain ⟨y, hy, hxy⟩ := hn.1 x hx
    exact ⟨y, hy, hxy.le⟩
  · filter_upwards [h ε hε] with n hn y hy
    obtain ⟨x, hx, hxy⟩ := hn.2 y hy
    exact ⟨x, hx, hxy.le⟩

/-- Hausdorff convergence to a closed ball gives, for every `ε > 0`, eventually
`A n ⊆ B̄(c, b + ε)` and every point of `B̄(c, b)` within `ε` of `A n`. -/
theorem eventually_subset_closedBall_of_tendsto_hausdorffEDist {c : E} {b : ℝ}
    (h : Tendsto (fun n => hausdorffEDist (A n) (closedBall c b)) l (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in l, A n ⊆ closedBall c (b + ε) ∧ ∀ y ∈ closedBall c b, ∃ x ∈ A n, dist x y < ε := by
  filter_upwards [eventually_forall_dist_lt_of_tendsto_hausdorffEDist h hε] with n hn
  refine ⟨fun x hx => ?_, hn.2⟩
  obtain ⟨y, hy, hxy⟩ := hn.1 x hx
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle x y c]

end PseudoMetric

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ι → Set E}

/-- In a real normed space, a point at distance at most `b + ε` from `c` lies within `ε` of the
closed ball `B̄(c, b)`, for `b, ε ≥ 0`. -/
theorem exists_mem_closedBall_dist_le {c x : E} {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (hx : dist x c ≤ b + ε) : ∃ y ∈ closedBall c b, dist x y ≤ ε := by
  by_cases hxc : dist x c ≤ b
  · exact ⟨x, hxc, by simpa using hε⟩
  push Not at hxc
  have hr : 0 < dist c x := by rw [dist_comm]; linarith
  set t := b / dist c x
  have ht0 : 0 ≤ t := div_nonneg hb hr.le
  have ht1 : t ≤ 1 := (div_le_one hr).mpr (by rw [dist_comm]; exact hxc.le)
  refine ⟨AffineMap.lineMap c x t, ?_, ?_⟩
  · rw [mem_closedBall, dist_lineMap_left, Real.norm_of_nonneg ht0,
      div_mul_cancel₀ b hr.ne']
  · rw [dist_comm, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr ht1), sub_mul,
      one_mul, div_mul_cancel₀ b hr.ne', dist_comm]
    linarith

/-- **Hausdorff convergence to a closed ball.** In a real normed space, if for every `ε > 0`
eventually `A n ⊆ B̄(c, b + ε)` and every point of `B̄(c, b)` lies within `ε` of a point of
`A n`, then `A n → B̄(c, b)` in Hausdorff distance. -/
theorem tendsto_hausdorffEDist_closedBall {c : E} {b : ℝ} (hb : 0 ≤ b)
    (h₁ : ∀ ε > 0, ∀ᶠ n in l, A n ⊆ closedBall c (b + ε))
    (h₂ : ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ closedBall c b, ∃ x ∈ A n, dist x y ≤ ε) :
    Tendsto (fun n => hausdorffEDist (A n) (closedBall c b)) l (𝓝 0) := by
  refine tendsto_hausdorffEDist_zero_of_forall (fun ε hε => ?_) h₂
  filter_upwards [h₁ ε hε] with n hn x hx
  exact exists_mem_closedBall_dist_le hb hε.le (hn hx)

/-- Hausdorff convergence to a closed ball in a real normed space, as an equivalence. -/
theorem tendsto_hausdorffEDist_closedBall_iff {c : E} {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun n => hausdorffEDist (A n) (closedBall c b)) l (𝓝 0) ↔ ∀ ε > 0,
      ∀ᶠ n in l, A n ⊆ closedBall c (b + ε) ∧ ∀ y ∈ closedBall c b, ∃ x ∈ A n, dist x y < ε := by
  refine ⟨fun h ε hε => eventually_subset_closedBall_of_tendsto_hausdorffEDist h hε,
    fun h => tendsto_hausdorffEDist_closedBall hb (fun ε hε => ?_) fun ε hε => ?_⟩
  · filter_upwards [h ε hε] with n hn using hn.1
  · filter_upwards [h ε hε] with n hn y hy
    obtain ⟨x, hx, hxy⟩ := hn.2 y hy
    exact ⟨x, hx, hxy.le⟩

end Normed

end Hausdorff

/-! ### Support of a density -/

section Support

variable {α : Type*} [PseudoMetricSpace α] [ProperSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α}

/-- **Support of a density.** Let `σ ≥ 0` be locally integrable on a proper metric space. Then
for almost every `x` with `σ x > 0`, every ball around `x` carries positive mass of `σ`. -/
theorem ae_setIntegral_ball_pos {σ : α → ℝ} (hσ : LocallyIntegrable σ μ)
    (hσ0 : 0 ≤ᵐ[μ] σ) :
    ∀ᵐ x ∂μ, 0 < σ x → ∀ r > 0, 0 < ∫ y in ball x r, σ y ∂μ := by
  set S : Set (α × ℝ) := {p | 0 < p.2 ∧ ∫ y in ball p.1 p.2, σ y ∂μ = 0}
  obtain ⟨T, hTS, hTc, hTU⟩ :=
    TopologicalSpace.isOpen_biUnion_countable S (fun p => ball p.1 p.2) fun _ _ => isOpen_ball
  have hzero : ∀ p ∈ S, ∀ᵐ y ∂μ, y ∈ ball p.1 p.2 → σ y = 0 := by
    intro p hp
    have hint : IntegrableOn σ (ball p.1 p.2) μ :=
      (hσ.integrableOn_isCompact (isCompact_closedBall p.1 p.2)).mono_set ball_subset_closedBall
    exact (ae_restrict_iff' measurableSet_ball).mp
      ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae hσ0) hint).mp hp.2)
  have hT : ∀ᵐ y ∂μ, ∀ p ∈ T, y ∈ ball p.1 p.2 → σ y = 0 :=
    (ae_ball_iff hTc).mpr fun p hp => hzero p (hTS hp)
  filter_upwards [hT] with x hx hpos r hr
  refine lt_of_le_of_ne (integral_nonneg_of_ae (ae_restrict_of_ae hσ0)) fun h0 => ?_
  have hmem : x ∈ ⋃ p ∈ S, ball p.1 p.2 :=
    mem_biUnion (x := (x, r)) ⟨hr, h0.symm⟩ (mem_ball_self hr)
  rw [← hTU] at hmem
  obtain ⟨p, hpT, hxp⟩ := mem_iUnion₂.mp hmem
  exact hpos.ne' (hx p hpT hxp)

end Support

end SandpileBall
