import SandpilePercolationBall.Lattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Slope volume: counting the sets of a covering of a ball

Let `F` be a function on a finite set `A` and `Φ : A → ℝ^d`. For every slope `b ∈ ℝ^d` some
`x ∈ A` maximizes `F - ⟪b, Φ⟫` over `A`, so the *slope sets*
`𝒮(x) = {b ∈ 𝔅 | x maximizes F - ⟪b, Φ⟫ over A}`
cover any set of slopes `𝔅`. If two slopes supported at the same site `x` are at distance at most
`K T(x)`, then `𝒮(x)` lies in a closed ball of radius `K T(x)`, and comparing volumes gives,
for `𝔅` a closed ball of radius `r`,
`r ^ d ≤ ∑_{x ∈ A, 𝒮(x) ≠ ∅} (K T(x)) ^ d`.
Splitting the sum according to whether `T(x)` exceeds a cutoff `T₀`,
`r ^ d ≤ K ^ d ∑_{x ∈ A, T(x) > T₀} T(x) ^ d + #{x ∈ A | 𝒮(x) ≠ ∅, T(x) ≤ T₀} (K T₀) ^ d`.
Hence, if the sites with a large threshold carry a small part of `r ^ d`, many distinct sites
with a bounded threshold support slopes.

The statements only use the covering and the diameter bounds, not the way the sets `𝒮(x)` arise.

## Main results

* `volume_le_volume_closedBall_of_forall_dist_le`: a set of diameter at most `δ` has volume at
  most that of a closed ball of radius `δ`.
* `volume_le_sum_volume_closedBall_of_subset_biUnion`: the volume comparison for a covering.
* `pow_le_sum_pow_of_subset_biUnion`: the same for a covering of a closed ball, in terms of radii.
* `pow_le_sum_add_card_mul`: the same, split at a threshold cutoff.
* `subset_biUnion_setOf_isMaxOn`: the slope sets of the maximizers cover every set of slopes.
-/

open MeasureTheory Metric Finset
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Volumes of balls and of sets of bounded diameter -/

/-- The volume of a closed ball of radius `r ≥ 0` in `ℝ^d` is `r ^ d` times the volume of the unit
ball. -/
theorem volume_closedBall_eq_ofReal_pow_mul (x : Space d) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (r ^ d) * volume (ball (0 : Space d) 1) := by
  rw [Measure.addHaar_closedBall volume x hr, finrank_euclideanSpace_fin]

/-- A set of `ℝ^d` in which any two points are at distance at most `δ` has volume at most that of
a closed ball of radius `δ`. -/
theorem volume_le_volume_closedBall_of_forall_dist_le {S : Set (Space d)} {δ : ℝ}
    (hS : ∀ b ∈ S, ∀ b' ∈ S, dist b b' ≤ δ) :
    volume S ≤ volume (closedBall (0 : Space d) δ) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  · rw [← Measure.addHaar_closedBall_center volume b₀]
    exact measure_mono fun b hb => mem_closedBall.2 (hS b hb b₀ hb₀)

/-! ### Coverings of a ball by sets of bounded diameter -/

open scoped Classical in
/-- **Slope volume.** Let a set `U ⊆ ℝ^d` be covered by sets `𝒮 x`, `x ∈ A`, such that any two
points of `𝒮 x` are at distance at most `δ x`. Then the volume of `U` is at most the sum of the
volumes of the closed balls of radius `δ x` over the `x ∈ A` with `𝒮 x ≠ ∅`. -/
theorem volume_le_sum_volume_closedBall_of_subset_biUnion {ι : Type*} {A : Finset ι}
    {𝒮 : ι → Set (Space d)} {δ : ι → ℝ} {U : Set (Space d)} (hcover : U ⊆ ⋃ x ∈ A, 𝒮 x)
    (hdiam : ∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ δ x) :
    volume U ≤ ∑ x ∈ A with (𝒮 x).Nonempty, volume (closedBall (0 : Space d) (δ x)) :=
  calc volume U ≤ volume (⋃ x ∈ A, 𝒮 x) := measure_mono hcover
    _ ≤ ∑ x ∈ A, volume (𝒮 x) := measure_biUnion_finset_le A 𝒮
    _ = ∑ x ∈ A with (𝒮 x).Nonempty, volume (𝒮 x) :=
      (sum_filter_of_ne fun _ _ hx => nonempty_of_measure_ne_zero hx).symm
    _ ≤ _ := sum_le_sum fun x hx =>
      volume_le_volume_closedBall_of_forall_dist_le (hdiam x (mem_filter.1 hx).1)

open scoped Classical in
/-- **Slope volume for a ball.** Let the closed ball of radius `r ≥ 0` about `b₀` be covered by
sets `𝒮 x`, `x ∈ A`, such that any two points of `𝒮 x` are at distance at most `δ x`. Then
`r ^ d ≤ ∑_{x ∈ A, 𝒮 x ≠ ∅} δ x ^ d`. -/
theorem pow_le_sum_pow_of_subset_biUnion {ι : Type*} {A : Finset ι} {𝒮 : ι → Set (Space d)}
    {δ : ι → ℝ} {b₀ : Space d} {r : ℝ} (hr : 0 ≤ r) (hcover : closedBall b₀ r ⊆ ⋃ x ∈ A, 𝒮 x)
    (hdiam : ∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ δ x) :
    r ^ d ≤ ∑ x ∈ A with (𝒮 x).Nonempty, δ x ^ d := by
  have hV₀ : volume (ball (0 : Space d) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hV : volume (ball (0 : Space d) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hδ : ∀ x ∈ {x ∈ A | (𝒮 x).Nonempty}, 0 ≤ δ x := fun x hx => by
    obtain ⟨hxA, b, hb⟩ := mem_filter.1 hx
    exact (dist_self b).symm.le.trans (hdiam x hxA b hb b hb)
  have key : ENNReal.ofReal (r ^ d) * volume (ball (0 : Space d) 1) ≤
      ENNReal.ofReal (∑ x ∈ A with (𝒮 x).Nonempty, δ x ^ d) * volume (ball (0 : Space d) 1) := by
    rw [← volume_closedBall_eq_ofReal_pow_mul b₀ hr,
      ENNReal.ofReal_sum_of_nonneg fun x hx => pow_nonneg (hδ x hx) d, sum_mul]
    refine (volume_le_sum_volume_closedBall_of_subset_biUnion hcover hdiam).trans
      (sum_le_sum fun x hx => ?_)
    rw [volume_closedBall_eq_ofReal_pow_mul 0 (hδ x hx)]
  exact (ENNReal.ofReal_le_ofReal_iff (sum_nonneg fun x hx => pow_nonneg (hδ x hx) d)).1
    ((ENNReal.mul_le_mul_iff_left hV₀ hV).1 key)

open scoped Classical in
/-- **Slope volume, split at a cutoff.** Let the closed ball of radius `r ≥ 0` about `b₀` be
covered by sets `𝒮 x`, `x ∈ A`, such that any two points of `𝒮 x` are at distance at most
`K T x`, where `K ≥ 0`. For every cutoff `T₀ ≥ 0`,
`r ^ d ≤ K ^ d ∑_{x ∈ A, T x > T₀} T x ^ d + #{x ∈ A | 𝒮 x ≠ ∅, T x ≤ T₀} (K T₀) ^ d`. -/
theorem pow_le_sum_add_card_mul {ι : Type*} {A : Finset ι} {𝒮 : ι → Set (Space d)}
    {T : ι → ℝ} {K T₀ : ℝ} {b₀ : Space d} {r : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K) (hT₀ : 0 ≤ T₀)
    (hcover : closedBall b₀ r ⊆ ⋃ x ∈ A, 𝒮 x)
    (hdiam : ∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ K * T x) :
    r ^ d ≤ K ^ d * ∑ x ∈ A with T₀ < T x, T x ^ d +
      #{x ∈ A | (𝒮 x).Nonempty ∧ T x ≤ T₀} * (K * T₀) ^ d := by
  have h := pow_le_sum_pow_of_subset_biUnion hr hcover hdiam
  rw [← sum_filter_add_sum_filter_not _ (fun x => T₀ < T x), filter_filter,
    filter_filter] at h
  simp_rw [not_lt] at h
  refine h.trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg
      (fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.2⟩)
      fun x hx _ => ?_).trans (sum_le_sum fun x _ => (mul_pow K (T x) d).le)
    exact pow_nonneg (mul_nonneg hK (hT₀.trans (mem_filter.1 hx).2.le)) d
  · rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun x hx => ?_
    obtain ⟨hxA, ⟨b, hb⟩, hxT⟩ := mem_filter.1 hx
    exact pow_le_pow_left₀ ((dist_self b).symm.le.trans (hdiam x hxA b hb b hb))
      (mul_le_mul_of_nonneg_left hxT hK) d

/-! ### Slope sets of maximizers -/

/-- Over a nonempty finite set `A`, every slope `b` has a maximizer of `F - ⟪b, Φ⟫`. -/
theorem exists_isMaxOn_sub_inner {ι : Type*} {A : Finset ι} (hA : A.Nonempty) (F : ι → ℝ)
    (Φ : ι → Space d) (b : Space d) :
    ∃ x ∈ A, IsMaxOn (fun y => F y - ⟪b, Φ y⟫_ℝ) (A : Set ι) x := by
  obtain ⟨x, hx, hmax⟩ := exists_max_image A (fun y => F y - ⟪b, Φ y⟫_ℝ) hA
  exact ⟨x, hx, isMaxOn_iff.2 fun y hy => hmax y hy⟩

/-- Over a nonempty finite set `A`, the slope sets
`{b ∈ U | x maximizes F - ⟪b, Φ⟫ over A}`, `x ∈ A`, cover every set of slopes `U`. -/
theorem subset_biUnion_setOf_isMaxOn {ι : Type*} {A : Finset ι} (hA : A.Nonempty) (F : ι → ℝ)
    (Φ : ι → Space d) (U : Set (Space d)) :
    U ⊆ ⋃ x ∈ A, {b | b ∈ U ∧ IsMaxOn (fun y => F y - ⟪b, Φ y⟫_ℝ) (A : Set ι) x} := by
  intro b hb
  obtain ⟨x, hx, hmax⟩ := exists_isMaxOn_sub_inner hA F Φ b
  exact Set.mem_biUnion hx ⟨hb, hmax⟩

end SandpileBall
