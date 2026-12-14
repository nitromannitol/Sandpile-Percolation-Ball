import SandpilePercolationBall.LocalDensity.StationaryThresholdLocal
import SandpilePercolationBall.LocalDensity.StationaryThresholdTail
import SandpilePercolationBall.LocalDensity.StationaryThresholdMajorant

/-!
# Stationary thresholds

The Lipschitz bound for supporting slopes uses, at a site `x` of the infinite cluster `V` and at
every radius `s` beyond a threshold `T(x)`, the torsion bound and the linear and quadratic lift
approximations with a small fixed relative error `ε` (`LocalLiftProps ω x s ε C`). The counting
argument for the maximizers needs these thresholds to be stationary, `T(x) = T(θ_x ω)` with
`θ_x = shiftConfig x`, and to have a finite moment of order `d`.

## Construction

The properties are canonical (they do not refer to the Green function or to the random scales of
Dario and Gu), and they are translation covariant (`LocalLiftProps.shiftConfig_iff`). So the
threshold is built at the origin only. Let `localFailure ε C k` be the event that the origin lies
in `V` and the properties at the origin fail at some radius `s ≥ 2^k`. Beyond a deterministic
level, this event is contained, up to a null set, in the union of two failures of the local
inputs at scales `s ≥ 2^k` (`exists_localLiftProps`): the density estimate at the origin, and
the bound `T_G ≤ s^{1/(4d)}` on the Green thresholds within distance `10 (s + 1)`. Both have
stretched exponential tails, so the outer probability of `localFailure ε C k` is at most
`A 2^{-(d+1) k}` (`exists_measure_localFailure_le`). The events need not be measurable; the
measurable majorant `exists_measurable_majorant` produces a measurable `T ≥ 1` with
`𝔼[T^d] < ∞` and `T ≥ 2^{k+1}` on `localFailure ε C k` outside a null set. If `s ≥ T(θ_x ω)` and
`2^k ≤ s < 2^{k+1}`, then `θ_x ω ∉ localFailure ε C k`, so the properties hold at the origin of
`θ_x ω` at the radius `s`, hence at `x` for `ω`.

The torsion constant `C` depends only on `d`, `p` and `κ` (through the conductivity and the
constant of the Green function estimate), and not on `ε`; the threshold `T` depends on `ε`.

## Main results

* `exists_measure_localFailure_le`: the tail of the failures at the origin.
* `exists_stationaryThreshold`: the stationary threshold.
* `ae_exists_isCoordinateLift`: almost surely a coordinate lift exists.
-/

open MeasureTheory Filter

namespace SandpileBall

variable {d : ℕ}

/-- The failure of the local properties beyond the scale `2^k` at the origin: the origin lies in
the infinite cluster and `LocalLiftProps ω 0 s ε C` fails at some radius `s ≥ 2^k`. -/
def localFailure (ε C : ℝ) (k : ℕ) : Set (Config d) :=
  {ω | (0 : Site d) ∈ infiniteCluster ω ∧ ∃ s : ℝ, (2 : ℝ) ^ k ≤ s ∧ ¬ LocalLiftProps ω 0 s ε C}

/-- `1 ≤ (2^m)^{k₀} ((1/2)^m)^k` for `k ≤ k₀`. -/
private lemma one_le_two_pow_pow_mul {m k k₀ : ℕ} (hk : k ≤ k₀) :
    1 ≤ ((2 : ℝ) ^ m) ^ k₀ * ((1 / 2 : ℝ) ^ m) ^ k := by
  have h₁ : ((1 / 2 : ℝ) ^ m) ^ k₀ ≤ ((1 / 2 : ℝ) ^ m) ^ k :=
    pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hk
  have h₂ : ((2 : ℝ) ^ m) ^ k₀ * ((1 / 2 : ℝ) ^ m) ^ k₀ = 1 := by
    rw [← mul_pow, ← mul_pow]
    norm_num
  calc (1 : ℝ) = ((2 : ℝ) ^ m) ^ k₀ * ((1 / 2 : ℝ) ^ m) ^ k₀ := h₂.symm
    _ ≤ ((2 : ℝ) ^ m) ^ k₀ * ((1 / 2 : ℝ) ^ m) ^ k :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)

/-- **Tail of the local failures.** Let `d ≥ 2`, `θ(p) > 0`, `κ > 0`, and assume the density and
Green function estimates of Dario and Gu. There is a constant `C > 0` (depending only on `d`,
`p`, `κ`) such that for every `ε > 0` and every `m`, the outer probability that the origin lies
in the infinite cluster and `LocalLiftProps ω 0 s ε C` fails at some radius `s ≥ 2^k` is at most
`A (2^{-(m+1)})^k` for some `A`. -/
theorem exists_measure_localFailure_le (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hθ : 0 < percolationProbability d p) (hκ : 0 < κ)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ m : ℕ, ∃ A : ℝ, ∀ k : ℕ,
      percolation d p (localFailure (d := d) ε C k) ≤
        ENNReal.ofReal (A * ((1 / 2 : ℝ) ^ (m + 1)) ^ k) := by
  obtain ⟨Cg, c, M, hCg, hc, hMtail, hGae⟩ := exists_greenThreshold hd hgreen
  set a := homogenizedConductivity d p κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  set θ := percolationProbability d p
  set C₀ := densityConstant d 10
  obtain ⟨C, hC, hloc⟩ := exists_localLiftProps hd ha hθ C₀ Cg
  refine ⟨C, hC, fun ε hε m => ?_⟩
  obtain ⟨S₁, -, hS₁⟩ := hloc ε hε
  obtain ⟨A₁, hA₁, hdensity⟩ := exists_measure_densityFailure_le hd hdens m
  set μ : ℝ := 1 / (4 * (d : ℝ)) with hμ_def
  have hμ : 0 < μ := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  obtain ⟨A₂, hA₂, hgreenTail⟩ := exists_measure_greenFailure_le hCg hc hMtail hμ m
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt S₁ (by norm_num : (1 : ℝ) < 2)
  set r : ℝ := (1 / 2 : ℝ) ^ (m + 1) with hr
  have hr₀ : 0 ≤ r := by positivity
  set A₃ : ℝ := ((2 : ℝ) ^ (m + 1)) ^ k₀ with hA₃
  refine ⟨A₁ + A₂ + A₃, fun k => ?_⟩
  have hA₃r : 0 ≤ A₃ * r ^ k := by positivity
  by_cases hk : k₀ ≤ k
  · -- Beyond the level `k₀`, a failure forces a failure of one of the local inputs.
    set G : Set (Config d) := {ω | ¬ ((∃ g, IsNormalizedGreenFunction d a ω g) ∧
      ∀ g, IsNormalizedGreenFunction d a ω g →
        HasGreenAsymptotics d a Cg ω g (fun y => max (M y ω) 1))}
    set D : Set (Config d) := {ω | ∃ s ≥ (2 : ℝ) ^ k,
      ¬ HasDensityAt ω θ ((10 : ℕ) : ℝ) (densityConstant d ((10 : ℕ) : ℝ)) 0 s}
    set E : Set (Config d) := {ω | ∃ s : ℝ, (2 : ℝ) ^ k ≤ s ∧ ∃ y : Site d,
      dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 10 * (s + 1) ∧ s ^ μ < max (M y ω) 1}
    have hG : percolation d p G = 0 := ae_iff.1 hGae
    have hS₁k : S₁ ≤ (2 : ℝ) ^ k :=
      hk₀.le.trans (pow_le_pow_right₀ (by norm_num) hk)
    have hsub : localFailure (d := d) ε C k ⊆ G ∪ (D ∪ E) := by
      rintro ω ⟨h0, s, hs, hnot⟩
      by_contra hω
      simp only [Set.mem_union, not_or] at hω
      obtain ⟨hωG, hωD, hωE⟩ := hω
      simp only [G, Set.mem_ofPred_eq, not_not] at hωG
      obtain ⟨⟨g, hg⟩, hall⟩ := hωG
      have hcond : ∀ s' ≥ (2 : ℝ) ^ k, HasDensityAt ω θ 10 C₀ 0 s' ∧
          ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean 0) ≤ 10 * (s' + 1) →
            max (M y ω) 1 ≤ s' ^ (1 / (4 * (d : ℝ))) := by
        intro s' hs'
        refine ⟨?_, fun y _ hy => ?_⟩
        · by_contra h
          refine hωD ⟨s', hs', ?_⟩
          simpa only [Nat.cast_ofNat] using h
        · by_contra h
          exact hωE ⟨s', hs', y, hy, not_le.1 h⟩
      exact hnot (hS₁ ω g _ hg (hall g hg) (fun y => le_max_right _ _) 0 h0 ((2 : ℝ) ^ k)
        hcond s (max_le hs (hS₁k.trans hs)))
    calc percolation d p (localFailure ε C k)
        ≤ percolation d p (G ∪ (D ∪ E)) := measure_mono hsub
      _ ≤ percolation d p G + percolation d p (D ∪ E) := measure_union_le _ _
      _ ≤ 0 + (percolation d p D + percolation d p E) :=
          add_le_add hG.le (measure_union_le _ _)
      _ ≤ 0 + (ENNReal.ofReal (A₁ * r ^ k) + ENNReal.ofReal (A₂ * r ^ k)) :=
          add_le_add le_rfl (add_le_add (hdensity k) (hgreenTail k))
      _ = ENNReal.ofReal ((A₁ + A₂) * r ^ k) := by
          rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      _ ≤ ENNReal.ofReal ((A₁ + A₂ + A₃) * r ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [add_mul (A₁ + A₂)]
          linarith
  · -- Below the level `k₀`, the bound exceeds one.
    have h₁ : 1 ≤ A₃ * r ^ k := one_le_two_pow_pow_mul (not_le.1 hk).le
    have h₂ : 1 ≤ (A₁ + A₂ + A₃) * r ^ k := by
      have : 0 ≤ (A₁ + A₂) * r ^ k := by positivity
      linarith [add_mul (A₁ + A₂) A₃ (r ^ k)]
    calc percolation d p (localFailure ε C k) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((A₁ + A₂ + A₃) * r ^ k) := ENNReal.ofReal_le_ofReal h₂

/-- **Stationary thresholds.** Let `d ≥ 2`, `θ(p) > 0`, `κ > 0`, and assume the density and Green
function estimates of Dario and Gu. There is a constant `C > 0`, depending only on `d`, `p` and
`κ`, such that for every `ε > 0` there is a measurable threshold `T ≥ 1` at the origin with
`𝔼[T^d] < ∞` such that almost surely, for every site `x` of the infinite cluster and every radius
`s ≥ T(shiftConfig x ω)`, the local properties `LocalLiftProps ω x s ε C` hold: the torsion bound
`τ_{V ∩ B_s(x)}(x) ≤ C s²`, the linear approximation `|Φ(y) - Φ(x) - (y - x)| ≤ ε s` for every
coordinate lift `Φ` and the quadratic lifts with error `ε s²`, at the sites of the infinite
cluster within distance `s + 1` of `x`. -/
theorem exists_stationaryThreshold (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hθ : 0 < percolationProbability d p) (hκ : 0 < κ)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ T : Config d → ℝ, Measurable T ∧ (∀ ω, 1 ≤ T ω) ∧
      Integrable (fun ω => T ω ^ d) (percolation d p) ∧
      ∀ᵐ ω ∂(percolation d p), ∀ x ∈ infiniteCluster ω, ∀ s : ℝ,
        T (shiftConfig x ω) ≤ s → LocalLiftProps ω x s ε C := by
  obtain ⟨C, hC, hfail⟩ := exists_measure_localFailure_le hd hθ hκ hdens hgreen
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨A, hA⟩ := hfail ε hε d
  obtain ⟨T, hTm, hT1, hTint, N, hNm, hN0, hTN⟩ :=
    exists_measurable_majorant (μ := percolation d p) (localFailure ε C) d
      (tsum_two_pow_mul_measure_ne_top _ d hA)
  refine ⟨T, hTm, hT1, hTint, ?_⟩
  have hshift : ∀ᵐ ω ∂(percolation d p), ∀ x : Site d, shiftConfig x ω ∉ N := by
    rw [ae_all_iff]
    intro x
    have h₁ : percolation d p (shiftConfig x ⁻¹' N) = 0 := by
      rw [(measurePreserving_shiftConfig p x).measure_preimage hNm.nullMeasurableSet, hN0]
    exact measure_eq_zero_iff_ae_notMem.1 h₁
  filter_upwards [hshift] with ω hω x hx s hs
  have h0 : (0 : Site d) ∈ infiniteCluster (shiftConfig x ω) := by
    rw [mem_infiniteCluster_shiftConfig, zero_add]
    exact hx
  have hs₁ : 1 ≤ s := (hT1 _).trans hs
  obtain ⟨k, hk₁, hk₂⟩ := exists_nat_pow_near hs₁ (by norm_num : (1 : ℝ) < 2)
  have hloc : LocalLiftProps (shiftConfig x ω) 0 s ε C := by
    by_contra hcon
    have h₁ := hTN (shiftConfig x ω) (hω x) k ⟨h0, s, hk₁, hcon⟩
    linarith
  simpa only [zero_add] using LocalLiftProps.shiftConfig_iff.1 hloc

/-- **Coordinate lifts exist.** Under the hypotheses of `exists_stationaryThreshold`, almost
surely there is a coordinate lift at every site of the infinite cluster. -/
theorem ae_exists_isCoordinateLift (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hθ : 0 < percolationProbability d p) (hκ : 0 < κ)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) :
    ∀ᵐ ω ∂(percolation d p), ∀ x ∈ infiniteCluster ω,
      ∃ Φ : Site d → Space d, IsCoordinateLift ω x Φ := by
  obtain ⟨C, -, hT⟩ := exists_stationaryThreshold hd hθ hκ hdens hgreen
  obtain ⟨T, -, -, -, hae⟩ := hT 1 one_pos
  filter_upwards [hae] with ω hω x hx
  exact (hω x hx _ le_rfl).exists_isCoordinateLift

end SandpileBall
