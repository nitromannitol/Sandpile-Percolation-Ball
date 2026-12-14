import SandpilePercolationBall.LocalDensity.SlopeVolume
import SandpilePercolationBall.Percolation.Ergodic

/-!
# Slope volume: many maximizers with a bounded threshold

Let `T : Config d → ℝ` be a threshold at the origin, with `𝔼[T ^ d] < ∞`, and let the threshold at
a site `x` be `T(θ_x ω)`, where `θ_x = shiftConfig x` is the translation by `x`. Suppose that a
closed ball of slopes of radius `c R` is covered by sets `𝒮 x` indexed by sites `x` of a set `A`
contained in the box `[-ρ R, ρ R]^d`, and that any two slopes of `𝒮 x` are at distance at most
`K T(θ_x ω)`. Comparing volumes (`pow_le_sum_add_card_mul`),
`(c R) ^ d ≤ K ^ d ∑_{x ∈ A, T(θ_x ω) > T₀} T(θ_x ω) ^ d + n (K T₀) ^ d`,
where `n = #{x ∈ A | 𝒮 x ≠ ∅, T(θ_x ω) ≤ T₀}`.
The first sum is at most the sum of the nonnegative stationary field
`T(θ_x ω) ^ d 1_{T(θ_x ω) > T₀}` over the cube `[-N, N]^d` about the origin, `N = ⌈ρ R⌉`, and by
the ergodic theorem on such cubes it is eventually at most
`(2 ρ + 1) ^ d R ^ d 𝔼[T ^ d 1_{T > T₀}]` up to a small error. Since `𝔼[T ^ d 1_{T > T₀}] → 0` as
`T₀ → ∞`, for a large cutoff the first term is at most half of `(c R) ^ d`, and so at least
`c ^ d R ^ d / (2 (K T₀) ^ d)` distinct sites `x ∈ A` with `𝒮 x ≠ ∅` have `T(θ_x ω) ≤ T₀`.

Only an upper bound on a sum of nonnegative terms is used, so the enclosing cube centred at the
origin suffices, and the almost sure event does not depend on `A` or on the sets `𝒮 x`, which may
depend on the configuration in an arbitrary way.

## Main definitions

* `tailPow T t`: the truncated power `ω ↦ T(ω) ^ d 1_{T(ω) > t}`.

## Main results

* `tendsto_integral_tailPow`: `𝔼[T ^ d 1_{T > t}] → 0` as `t → ∞`.
* `ae_tendsto_cubeAverage_tailPow`, `ae_eventually_sum_tailPow_le`: the ergodic theorem for the
  truncated powers, for all integer cutoffs simultaneously.
* `ae_eventually_exists_card_le`: the counting bound, almost surely for all data at once.
* `eventually_ae_eventually_exists_card_le`: the counting bound for every large cutoff `T₀`.
* `eventually_ae_eventually_exists_card_le_isMaxOn`: the same for the slope sets of the maximizers
  of `F - ⟪b, Φ⟫`.
-/

open MeasureTheory Filter Topology Metric Finset
open scoped InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Truncated powers of a threshold -/

/-- The part of `T ^ d` where the threshold `T` exceeds `t`: `ω ↦ T(ω) ^ d 1_{T(ω) > t}`. -/
noncomputable def tailPow (T : Config d → ℝ) (t : ℝ) : Config d → ℝ :=
  {ω | t < T ω}.indicator fun ω => T ω ^ d

theorem tailPow_apply (T : Config d → ℝ) (t : ℝ) (ω : Config d) :
    tailPow T t ω = if t < T ω then T ω ^ d else 0 := by
  simp [tailPow, Set.indicator_apply]

theorem tailPow_nonneg (T : Config d → ℝ) {t : ℝ} (ht : 0 ≤ t) (ω : Config d) :
    0 ≤ tailPow T t ω := by
  rw [tailPow_apply]
  split_ifs with h
  · exact pow_nonneg (ht.trans h.le) d
  · exact le_rfl

theorem integrable_tailPow {μ : Measure (Config d)} {T : Config d → ℝ} (hT : AEMeasurable T μ)
    (hTd : Integrable (fun ω => T ω ^ d) μ) (t : ℝ) : Integrable (tailPow T t) μ :=
  hTd.indicator₀ (nullMeasurableSet_lt aemeasurable_const hT)

/-- The truncated moments `𝔼[T ^ d 1_{T > t}]` tend to zero as `t → ∞`. -/
theorem tendsto_integral_tailPow {μ : Measure (Config d)} {T : Config d → ℝ}
    (hT : AEMeasurable T μ) (hTd : Integrable (fun ω => T ω ^ d) μ) :
    Tendsto (fun t : ℝ => ∫ ω, tailPow T t ω ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (f := fun _ => (0 : ℝ)) (fun ω => ‖T ω ^ d‖)
    (Eventually.of_forall fun t => (integrable_tailPow hT hTd t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun ω => norm_indicator_le_norm_self _ ω)
    hTd.norm
    (Eventually.of_forall fun ω => tendsto_const_nhds.congr'
      ((eventually_ge_atTop (T ω)).mono fun t ht => by simp [tailPow_apply, not_lt.2 ht]))
  simpa using h

/-! ### The ergodic theorem for the truncated powers -/

/-- **Ergodic theorem for the truncated powers.** Almost surely, for every integer cutoff `t`, the
averages of `T(θ_x ω) ^ d 1_{T(θ_x ω) > t}` over the cube `[-N, N]^d` converge to
`𝔼[T ^ d 1_{T > t}]` as `N → ∞`. -/
theorem ae_tendsto_cubeAverage_tailPow (p : unitInterval) {T : Config d → ℝ}
    (hT : AEMeasurable T (percolation d p))
    (hTd : Integrable (fun ω => T ω ^ d) (percolation d p)) :
    ∀ᵐ ω ∂(percolation d p), ∀ t : ℕ, Tendsto
      (fun N : ℕ => ((siteCube (d := d) N).card : ℝ)⁻¹ *
        ∑ x ∈ siteCube N, tailPow T t (shiftConfig x ω))
      atTop (𝓝 (∫ ω, tailPow T t ω ∂(percolation d p))) :=
  ae_all_iff.2 fun t => ae_tendsto_cubeAverage p (integrable_tailPow hT hTd t)

/-- Almost surely, for every integer cutoff `t` and every `ε > 0`, eventually in `N`
`∑_{x ∈ [-N, N]^d} T(θ_x ω) ^ d 1_{T(θ_x ω) > t} ≤ (2 N + 1) ^ d (𝔼[T ^ d 1_{T > t}] + ε)`. -/
theorem ae_eventually_sum_tailPow_le (p : unitInterval) {T : Config d → ℝ}
    (hT : AEMeasurable T (percolation d p))
    (hTd : Integrable (fun ω => T ω ^ d) (percolation d p)) :
    ∀ᵐ ω ∂(percolation d p), ∀ (t : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ x ∈ siteCube N, tailPow T t (shiftConfig x ω) ≤
        (2 * N + 1) ^ d * (∫ ω, tailPow T t ω ∂(percolation d p) + ε) := by
  filter_upwards [ae_tendsto_cubeAverage_tailPow p hT hTd] with ω hω t ε hε
  filter_upwards [(hω t).eventually_lt_const (lt_add_of_pos_right _ hε)] with N hN
  calc ∑ x ∈ siteCube N, tailPow T t (shiftConfig x ω)
      = ((siteCube (d := d) N).card : ℝ) * (((siteCube (d := d) N).card : ℝ)⁻¹ *
          ∑ x ∈ siteCube N, tailPow T t (shiftConfig x ω)) := (card_mul_average _ _).symm
    _ ≤ ((siteCube (d := d) N).card : ℝ) * (∫ ω, tailPow T t ω ∂(percolation d p) + ε) :=
        mul_le_mul_of_nonneg_left hN.le (Nat.cast_nonneg _)
    _ = (2 * N + 1) ^ d * (∫ ω, tailPow T t ω ∂(percolation d p) + ε) := by
        rw [card_siteCube]
        push_cast
        ring

/-! ### Counting sites with a bounded threshold -/

/-- **Many supports with a bounded threshold.** Let `T` be a threshold at the origin with
`𝔼[T ^ d] < ∞`. Almost surely the following holds for every integer cutoff `T₀` and all
`c, ρ > 0`, `K ≥ 0` with `(2 ρ + 1) ^ d K ^ d 𝔼[T ^ d 1_{T > T₀}] < c ^ d / 2`. For all large `R`,
whenever sets `𝒮 x` indexed by a finite set `A ⊆ [-ρ R, ρ R]^d` cover the closed ball of radius
`c R` about the origin, and any two points of `𝒮 x` are at distance at most `K T(θ_x ω)`, there are
at least `c ^ d R ^ d / (2 (K T₀) ^ d)` sites `x ∈ A` with `𝒮 x ≠ ∅` and `T(θ_x ω) ≤ T₀`. -/
theorem ae_eventually_exists_card_le (p : unitInterval) {T : Config d → ℝ}
    (hT : AEMeasurable T (percolation d p))
    (hTd : Integrable (fun ω => T ω ^ d) (percolation d p)) :
    ∀ᵐ ω ∂(percolation d p), ∀ (T₀ : ℕ) (c ρ K : ℝ), 0 < c → 0 < ρ → 0 ≤ K →
      (2 * ρ + 1) ^ d * K ^ d * ∫ ω, tailPow T T₀ ω ∂(percolation d p) < c ^ d / 2 →
      ∀ᶠ R in atTop, ∀ (A : Finset (Site d)) (𝒮 : Site d → Set (Space d)),
        (∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        closedBall (0 : Space d) (c * R) ⊆ ⋃ x ∈ A, 𝒮 x →
        (∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ K * T (shiftConfig x ω)) →
        ∃ B ⊆ A, c ^ d / (2 * (K * T₀) ^ d) * R ^ d ≤ B.card ∧
          ∀ x ∈ B, (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀ := by
  filter_upwards [ae_tendsto_cubeAverage_tailPow p hT hTd] with ω hω
  intro T₀ c ρ K hc hρ hK hsmall
  -- Eventually in `N`, the scaled cube average is below `c ^ d / 2`.
  have hN : ∀ᶠ N : ℕ in atTop, (2 * ρ + 1) ^ d * K ^ d *
      (((siteCube (d := d) N).card : ℝ)⁻¹ * ∑ x ∈ siteCube N, tailPow T T₀ (shiftConfig x ω)) <
      c ^ d / 2 :=
    ((hω T₀).const_mul _).eventually_lt_const hsmall
  have hceil : Tendsto (fun R : ℝ => ⌈ρ * R⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hρ)
  filter_upwards [hceil.eventually hN, eventually_ge_atTop 3] with R hR hR3
  intro A 𝒮 hA hcover hdiam
  classical
  have hR0 : 0 ≤ R := by linarith
  have hρR : 0 ≤ ρ * R := mul_nonneg hρ.le hR0
  have hnn : ∀ x, 0 ≤ tailPow T T₀ (shiftConfig x ω) := fun x =>
    tailPow_nonneg T (Nat.cast_nonneg T₀) _
  -- The sites of `A` lie in the cube `[-N, N]^d`, `N = ⌈ρ R⌉`, which has at most
  -- `((2 ρ + 1) R) ^ d` sites.
  have hAN : A ⊆ siteCube ⌈ρ * R⌉₊ := fun x hx => mem_siteCube.2 fun i => by
    have h : |(x i : ℝ)| ≤ (⌈ρ * R⌉₊ : ℝ) := (hA x hx i).trans (Nat.le_ceil _)
    exact_mod_cast h
  have hcard : ((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ) ≤ ((2 * ρ + 1) * R) ^ d := by
    rw [card_siteCube]
    push_cast
    have h₁ : (⌈ρ * R⌉₊ : ℝ) < ρ * R + 1 := Nat.ceil_lt_add_one hρR
    have h₂ : (2 * ρ + 1) * R = 2 * (ρ * R) + R := by ring
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  -- The sum over the sites of `A` with a large threshold.
  have hsum : ∑ x ∈ A with (T₀ : ℝ) < T (shiftConfig x ω), T (shiftConfig x ω) ^ d ≤
      ((2 * ρ + 1) * R) ^ d * (((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ)⁻¹ *
        ∑ x ∈ siteCube ⌈ρ * R⌉₊, tailPow T T₀ (shiftConfig x ω)) := by
    calc ∑ x ∈ A with (T₀ : ℝ) < T (shiftConfig x ω), T (shiftConfig x ω) ^ d
        = ∑ x ∈ A, tailPow T T₀ (shiftConfig x ω) := by
          rw [sum_filter]
          exact sum_congr rfl fun x _ => (tailPow_apply _ _ _).symm
      _ ≤ ∑ x ∈ siteCube ⌈ρ * R⌉₊, tailPow T T₀ (shiftConfig x ω) :=
          sum_le_sum_of_subset_of_nonneg hAN fun x _ _ => hnn x
      _ = ((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ) *
          (((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ)⁻¹ *
            ∑ x ∈ siteCube ⌈ρ * R⌉₊, tailPow T T₀ (shiftConfig x ω)) :=
          (card_mul_average _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (sum_nonneg fun x _ => hnn x))
  -- The volume comparison.
  have hdet := pow_le_sum_add_card_mul (T := fun x => T (shiftConfig x ω))
    (mul_nonneg hc.le hR0) hK (Nat.cast_nonneg T₀) hcover hdiam
  refine ⟨{x ∈ A | (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀}, filter_subset _ _, ?_,
    fun x hx => (mem_filter.1 hx).2⟩
  have key : c ^ d * R ^ d / 2 ≤
      (#{x ∈ A | (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀} : ℝ) * (K * T₀) ^ d := by
    have h₁ : K ^ d * ∑ x ∈ A with (T₀ : ℝ) < T (shiftConfig x ω), T (shiftConfig x ω) ^ d ≤
        R ^ d * (c ^ d / 2) := by
      refine (mul_le_mul_of_nonneg_left hsum (pow_nonneg hK d)).trans ?_
      rw [show K ^ d * (((2 * ρ + 1) * R) ^ d * (((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ)⁻¹ *
          ∑ x ∈ siteCube ⌈ρ * R⌉₊, tailPow T T₀ (shiftConfig x ω))) =
          R ^ d * ((2 * ρ + 1) ^ d * K ^ d * (((siteCube (d := d) ⌈ρ * R⌉₊).card : ℝ)⁻¹ *
            ∑ x ∈ siteCube ⌈ρ * R⌉₊, tailPow T T₀ (shiftConfig x ω))) by
          rw [mul_pow]
          ring]
      exact mul_le_mul_of_nonneg_left hR.le (pow_nonneg hR0 d)
    rw [mul_pow] at hdet
    linarith
  rcases (pow_nonneg (mul_nonneg hK (Nat.cast_nonneg T₀)) d).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, div_zero, zero_mul]
    exact Nat.cast_nonneg _
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- **Many supports with a bounded threshold, for every large cutoff.** Let `T` be a threshold at
the origin with `𝔼[T ^ d] < ∞`, and let `c, ρ > 0` and `K ≥ 0`. For every large integer cutoff
`T₀`, almost surely, for all large `R`: whenever sets `𝒮 x` indexed by a finite set
`A ⊆ [-ρ R, ρ R]^d` cover the closed ball of radius `c R` about the origin, and any two points of
`𝒮 x` are at distance at most `K T(θ_x ω)`, there are at least `c ^ d R ^ d / (2 (K T₀) ^ d)`
sites `x ∈ A` with `𝒮 x ≠ ∅` and `T(θ_x ω) ≤ T₀`. -/
theorem eventually_ae_eventually_exists_card_le (p : unitInterval) {T : Config d → ℝ}
    (hT : AEMeasurable T (percolation d p))
    (hTd : Integrable (fun ω => T ω ^ d) (percolation d p)) {c ρ K : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (hK : 0 ≤ K) :
    ∀ᶠ T₀ : ℕ in atTop, ∀ᵐ ω ∂(percolation d p), ∀ᶠ R in atTop,
      ∀ (A : Finset (Site d)) (𝒮 : Site d → Set (Space d)),
        (∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        closedBall (0 : Space d) (c * R) ⊆ ⋃ x ∈ A, 𝒮 x →
        (∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ K * T (shiftConfig x ω)) →
        ∃ B ⊆ A, c ^ d / (2 * (K * T₀) ^ d) * R ^ d ≤ B.card ∧
          ∀ x ∈ B, (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀ := by
  have h₀ : Tendsto (fun T₀ : ℕ =>
      (2 * ρ + 1) ^ d * K ^ d * ∫ ω, tailPow T T₀ ω ∂(percolation d p)) atTop (𝓝 0) := by
    simpa using ((tendsto_integral_tailPow hT hTd).comp
      tendsto_natCast_atTop_atTop).const_mul ((2 * ρ + 1) ^ d * K ^ d)
  filter_upwards [h₀.eventually_lt_const (by positivity : (0 : ℝ) < c ^ d / 2)] with T₀ hT₀
  filter_upwards [ae_eventually_exists_card_le p hT hTd] with ω hω
  exact hω T₀ c ρ K hc hρ hK hT₀

/-- **Many maximizers with a bounded threshold.** Let `T` be a threshold at the origin with
`𝔼[T ^ d] < ∞`, and let `c, ρ > 0` and `K ≥ 0`. For every large integer cutoff `T₀`, almost
surely, for all large `R` the following holds. Let `A ⊆ [-ρ R, ρ R]^d` be a nonempty finite set of
sites, `F : Site d → ℝ` and `Φ : Site d → ℝ^d`, and suppose that any two slopes `b, b'` with
`|b|, |b'| ≤ c R` for which the same site `x ∈ A` maximizes `F - ⟪b, Φ⟫` and `F - ⟪b', Φ⟫` over
`A` satisfy `|b - b'| ≤ K T(θ_x ω)`. Then at least `c ^ d R ^ d / (2 (K T₀) ^ d)` sites `x ∈ A`
with `T(θ_x ω) ≤ T₀` maximize `F - ⟪b, Φ⟫` over `A` for some slope `|b| ≤ c R`. -/
theorem eventually_ae_eventually_exists_card_le_isMaxOn (p : unitInterval) {T : Config d → ℝ}
    (hT : AEMeasurable T (percolation d p))
    (hTd : Integrable (fun ω => T ω ^ d) (percolation d p)) {c ρ K : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (hK : 0 ≤ K) :
    ∀ᶠ T₀ : ℕ in atTop, ∀ᵐ ω ∂(percolation d p), ∀ᶠ R in atTop,
      ∀ (A : Finset (Site d)) (F : Site d → ℝ) (Φ : Site d → Space d), A.Nonempty →
        (∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        (∀ x ∈ A, ∀ b ∈ closedBall (0 : Space d) (c * R), ∀ b' ∈ closedBall (0 : Space d) (c * R),
          IsMaxOn (fun y => F y - ⟪b, Φ y⟫_ℝ) (A : Set (Site d)) x →
          IsMaxOn (fun y => F y - ⟪b', Φ y⟫_ℝ) (A : Set (Site d)) x →
          dist b b' ≤ K * T (shiftConfig x ω)) →
        ∃ B ⊆ A, c ^ d / (2 * (K * T₀) ^ d) * R ^ d ≤ B.card ∧
          ∀ x ∈ B, T (shiftConfig x ω) ≤ T₀ ∧ ∃ b ∈ closedBall (0 : Space d) (c * R),
            IsMaxOn (fun y => F y - ⟪b, Φ y⟫_ℝ) (A : Set (Site d)) x := by
  filter_upwards [eventually_ae_eventually_exists_card_le p hT hTd hc hρ hK] with T₀ hT₀
  filter_upwards [hT₀] with ω hω
  filter_upwards [hω] with R hR
  intro A F Φ hA hbox hdiam
  obtain ⟨B, hBA, hcard, hB⟩ := hR A
    (fun x => {b | b ∈ closedBall (0 : Space d) (c * R) ∧
      IsMaxOn (fun y => F y - ⟪b, Φ y⟫_ℝ) (A : Set (Site d)) x})
    hbox (subset_biUnion_setOf_isMaxOn hA F Φ _)
    fun x hx b hb b' hb' => hdiam x hx b hb.1 b' hb'.1 hb.2 hb'.2
  refine ⟨B, hBA, hcard, fun x hx => ⟨(hB x hx).2, ?_⟩⟩
  obtain ⟨b, hb, hmax⟩ := (hB x hx).1
  exact ⟨b, hb, hmax⟩

end SandpileBall
