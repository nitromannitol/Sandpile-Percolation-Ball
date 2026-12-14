import SandpilePercolationBall.LocalDensity.ProtectShift
import SandpilePercolationBall.LocalDensity.ProtectMoment
import SandpilePercolationBall.LocalDensity.ProtectMeasurable
import SandpilePercolationBall.LocalDensity.ProtectProb
import SandpilePercolationBall.LocalDensity.ProtectBase
import SandpilePercolationBall.LocalDensity.ProtectMomentMeas
import SandpilePercolationBall.Percolation.Ergodic

/-!
# Protecting sums against cancellation

Section 6.3 of the source (`sec:pattern`). The files are:

* `ProtectDef`: patterns of centres, choice lists, exceptional patterns, the marking, and the
  induction proving (protect) for an abstract moment `β`.
* `ProtectNeutral`: sums of admissible lists are neutral poles on the infinite cluster.
* `ProtectShift`: translation covariance of exceptional patterns and stationarity of the marking.
* `ProtectMeasurable`: measurability (or null measurability) of the exceptional patterns and of
  the marking.
* `ProtectProb`: `P(x marked) → 0` as `s₀ → ∞`, from the per-pattern failure bounds.
* `ProtectBase`: the deterministic part of the base case: allowed nonempty sums are not
  compactly representable under the splitting property of Proposition `row`.
* `ProtectMoment`: the moment `β(f) = ∑_x f(x) Φ(x)_i` against a coordinate lift.
* `ProtectMomentMeas`: the events `{f neutral on V, |β(f)| < t}` are null measurable.

This file specializes the marking to the moment against the coordinate lift.

## Main statements

* `SandpileBall.isMarkedSite_liftMoment_shiftConfig_iff`,
  `SandpileBall.ae_isMarkedSite_liftMoment_shiftConfig_iff`: stationarity of the marking.
* `SandpileBall.nullMeasurableSet_isMarkedSite_liftMoment`: the marking is null measurable.
* `SandpileBall.ae_tendsto_card_isMarkedSite_liftMoment`: almost surely, the proportion of marked
  sites in `[-N, N]^d` tends to `P(0 marked)`.
* `SandpileBall.tendsto_percolation_isMarkedSite_liftMoment`: `P(x marked) → 0` as `s₀ → ∞`.
* `SandpileBall.protect_coordinateLift`: **(protect)** against any coordinate lift: if every
  nonzero choice of an admissible list is at an unmarked centre and some choice is nonzero, then
  `|∑_x f(x) Φ(x)_i| ≥ exp (-P₀ - s^{1.3})` for the sum `f` of the list.
-/

namespace SandpileBall

open MeasureTheory Filter Topology Finset

variable {d : ℕ} {P : ProtectSetup d} {s₀ : ℕ} {ω : Config d}

/-- **Stationarity of the marking for the lift moment.** If coordinate lifts of `ω` exist and are
unique up to constants, then `x` is marked for `shiftConfig v ω` if and only if `x + v` is marked
for `ω`. -/
theorem isMarkedSite_liftMoment_shiftConfig_iff (hU : CoordinateLiftsUnique ω)
    (hex : ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ) (i : Fin d) (v x : Site d) :
    IsMarkedSite P (liftMoment i) s₀ (shiftConfig v ω) x ↔
      IsMarkedSite P (liftMoment i) s₀ ω (x + v) :=
  isMarkedSite_shiftConfig_iff (fun _ hf => liftMoment_shiftConfig hU hex v hf i) x

/-- **Stationarity of the marking for the lift moment, almost surely.** -/
theorem ae_isMarkedSite_liftMoment_shiftConfig_iff {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (P : ProtectSetup d) (s₀ : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂percolation d p, ∀ v x : Site d,
      IsMarkedSite P (liftMoment i) s₀ (shiftConfig v ω) x ↔
        IsMarkedSite P (liftMoment i) s₀ ω (x + v) := by
  filter_upwards [hae] with ω hω v x
  exact isMarkedSite_liftMoment_shiftConfig_iff hω.1 hω.2 i v x

/-- **The failure probability of a pattern does not depend on its translate.** If almost surely
coordinate lifts exist and are unique up to constants, the probability that the pattern of size
`2^j s₀` with left endpoint `v` is exceptional does not depend on `v`. No measurability is needed:
the events for `v` and for `0` agree, up to a null set, through the measure preserving shift. -/
theorem measure_isExceptionalPattern_liftMoment_eq {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (P : ProtectSetup d) (i : Fin d) (s₀ j : ℕ) (v : Site d) :
    percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j v} =
      percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} := by
  have hmp : MeasurePreserving (shiftConfigEquiv v) (percolation d p) (percolation d p) := by
    simpa using measurePreserving_shiftConfig p v
  have hae' : {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j v} =ᵐ[percolation d p]
      shiftConfigEquiv v ⁻¹' {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} := by
    filter_upwards [hae] with ω hω
    have h := isExceptionalPattern_shiftConfig_iff (P := P) (s₀ := s₀) (j := j) (start := 0)
      fun _ hf => liftMoment_shiftConfig hω.1 hω.2 v hf i
    rw [zero_add] at h
    simp only [Set.preimage, coe_shiftConfigEquiv]
    exact propext h.symm
  rw [measure_congr hae', hmp.measure_preimage_equiv]

/-- **`P(x marked) → 0` for the lift moment**, from the failure bounds of the patterns with left
endpoint `0`: `exp (C s₀ - c s₀^{1.404})` at the initial size and `exp (-c s^{1.3})`,
`s = 2^j s₀`, above. -/
theorem tendsto_percolation_isMarkedSite_liftMoment {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (P : ProtectSetup d) (i : Fin d) (x : Site d) {C c : ℝ} (hc : 0 < c)
    (h0 : ∀ᶠ s₀ : ℕ in atTop,
      percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0} ≤
        ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ))))
    (hj : ∀ᶠ s₀ : ℕ in atTop, ∀ j, 1 ≤ j →
      percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} ≤
        ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))) :
    Tendsto (fun s₀ : ℕ => percolation d p {ω | IsMarkedSite P (liftMoment i) s₀ ω x})
      atTop (𝓝 0) := by
  refine tendsto_measure_isMarkedSite (C := C) _ P _ x hc ?_ ?_
  · filter_upwards [h0] with s₀ h start
    rwa [measure_isExceptionalPattern_liftMoment_eq hae]
  · filter_upwards [hj] with s₀ h j start hj
    rw [measure_isExceptionalPattern_liftMoment_eq hae]
    exact h j hj

/-- **(protect) against a coordinate lift.** Let coordinate lifts of `ω` be unique up to
constants and let `Φ` be one of them. If every nonzero choice of an admissible list for the
pattern of size `s = 2^j s₀` is at an unmarked centre and some choice is nonzero, then the sum `f`
of the list satisfies `|∑_x f(x) Φ(x)_i| ≥ exp (-P₀ - s^{1.3})`; the sum may be taken over any
finite set off which `f` vanishes. -/
theorem protect_coordinateLift (hU : CoordinateLiftsUnique ω) {z : Site d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω z Φ) (i : Fin d) {j : ℕ} {start : Site d}
    {c : ℤ → Site d → ℤ} (hc : IsAdmissibleList P s₀ ω j start c)
    (hne : ∃ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0)
    (hun : ∀ p ∈ patternPositions s₀ P.b₀ j, c p ≠ 0 →
      ¬ IsMarkedSite P (liftMoment i) s₀ ω (patternCentre P start p))
    {T : Finset (Site d)} (hT : ∀ x, x ∉ T → listPole P s₀ j c x = 0) :
    protectBound d s₀ j ≤ |∑ x ∈ T, (listPole P s₀ j c x : ℝ) * Φ x i| := by
  rw [← liftMoment_eq hU hΦ hc.isNeutralPoleOn hT i]
  exact protect_of_forall hc hne hun

/-- **The marking is null measurable**, when almost surely coordinate lifts exist and are unique
up to constants. -/
theorem nullMeasurableSet_isMarkedSite_liftMoment {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (P : ProtectSetup d) (hE : MeasurableSet P.E) (s₀ : ℕ) (i : Fin d) (x : Site d) :
    NullMeasurableSet {ω | IsMarkedSite P (liftMoment i) s₀ ω x} (percolation d p) :=
  nullMeasurableSet_isMarkedSite _ hE (fun f t => nullMeasurableSet_liftMoment p hae i f t) s₀ x

/-- **Frequency of a null measurable event.** For a null measurable event `A`, almost surely the
proportion of sites `x ∈ ℤ^d ∩ [-N, N]^d` such that `shiftConfig x ω ∈ A` tends to `ℙ_p(A)`. -/
theorem ae_tendsto_card_filter_shiftConfig_mem_of_null (p : unitInterval) {A : Set (Config d)}
    [DecidablePred (· ∈ A)] (hA : NullMeasurableSet A (percolation d p)) :
    ∀ᵐ ω ∂(percolation d p), Tendsto
      (fun N : ℕ => ((siteCube (d := d) N).card : ℝ)⁻¹ *
        ({x ∈ siteCube N | shiftConfig x ω ∈ A} : Finset (Site d)).card)
      atTop (𝓝 ((percolation d p).real A)) := by
  have h := ae_tendsto_cubeAverage p (F := A.indicator 1)
    ((integrable_const (1 : ℝ)).indicator₀ hA)
  rw [integral_indicator₀ hA] at h
  simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one] at h
  filter_upwards [h] with ω hω
  refine hω.congr fun N => ?_
  congr 1
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : shiftConfig x ω ∈ A <;> simp [hx]

open Classical in
/-- **Frequency of the marked sites.** If almost surely coordinate lifts exist and are unique up
to constants, then almost surely the proportion of marked sites in `ℤ^d ∩ [-N, N]^d` tends to the
probability that the origin is marked. -/
theorem ae_tendsto_card_isMarkedSite_liftMoment {p : unitInterval}
    (hae : ∀ᵐ ω ∂percolation d p,
      CoordinateLiftsUnique ω ∧ ∃ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ)
    (P : ProtectSetup d) (hE : MeasurableSet P.E) (s₀ : ℕ) (i : Fin d) :
    ∀ᵐ ω ∂percolation d p, Tendsto
      (fun N : ℕ => ((siteCube (d := d) N).card : ℝ)⁻¹ *
        ({x ∈ siteCube N | IsMarkedSite P (liftMoment i) s₀ ω x} : Finset (Site d)).card)
      atTop (𝓝 ((percolation d p).real {ω | IsMarkedSite P (liftMoment i) s₀ ω 0})) := by
  filter_upwards [ae_tendsto_card_filter_shiftConfig_mem_of_null p
    (nullMeasurableSet_isMarkedSite_liftMoment hae P hE s₀ i 0),
    ae_isMarkedSite_liftMoment_shiftConfig_iff hae P s₀ i] with ω h1 h2
  refine h1.congr fun N => ?_
  congr 3
  refine filter_congr fun x _ => ?_
  rw [h2 x 0, zero_add]

end SandpileBall
