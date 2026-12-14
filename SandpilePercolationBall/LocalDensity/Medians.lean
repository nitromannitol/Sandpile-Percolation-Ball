import SandpilePercolationBall.LocalDensity.Laws
import SandpilePercolationBall.Probability.Median

/-!
# Choosing one scalar: medians at the anchor and the subsequences

Let `D_m = V ∩ B_m(0)` and let the pair `(ω, r)` have the annealed law at radius `m`
(`annealedMeasure p m`). The *anchor* `x₀` of `D_m` is its site nearest to the origin, ties being
broken lexicographically (`nearestSite ω 0 m`). The *anchored value* is
`X_m = v_{D_m}(r)(x₀) / m²`, and `X_m = 0` if `D_m` is empty (`anchoredValue`). It is a measurable
function of `(ω, r)`; its law under the annealed law is `anchoredLaw d p m`, and `anchoredMedian`
is a median `d_m` of this law:
`P_ann(X_m > d_m) ≤ 1/2` and `P_ann(X_m < d_m) ≤ 1/2`.

Assume `d ≥ 2`, `θ, κ > 0`, and that the Green function input with the conductivity `θ κ` and the
density input with the density `θ` hold almost surely.

* **Bounded medians** (`exists_forall_abs_anchoredMedian_le`). The medians `d_m` are bounded.
  The laws of the interpolations `Ṽ_m` are tight, so `‖Ṽ_m‖ ≤ B₀` with probability at least `3/4`
  for every `m`, and the interpolation error at the sites of `D_m` is at most `1` with probability
  tending to one. On both events `|X_m| ≤ B₀ + 1`, an event of probability more than `1/2` for
  large `m`, so `|d_m| ≤ B₀ + 1` for large `m`; finitely many further medians are bounded.
* **Subsequences** (`nonempty_medianSubseq`). For a fixed integer `K`, there are parent radii
  `l_j → ∞` along which the laws of `Ṽ_{l_j}` converge weakly to a law `Q` and, for every `k`, the
  medians at the child radii `⌊l_j / (K k)⌋` converge to a number `d^{(k)}`; and integers
  `k_i → ∞` with `d^{(k_i)} → d_*`. The first is Prokhorov's theorem, the second a diagonal
  extraction among countably many bounded sequences, the third Bolzano–Weierstrass. The limit law
  `Q` is concentrated on the limit profiles (`MedianSubseq.ae_mem_limitProfiles`).
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The value at the anchor -/

section Anchored

/-- The scaled value `v_{D_m}(r)(x₀) / m²` of the phase potential of `D_m = V ∩ B_m(0)` at the
anchor `x₀` of `D_m`, its site nearest to the origin; `0` if `D_m` is empty. -/
noncomputable def anchoredValue (ω : Config d) (m : ℕ) (r : Site d → UnitAddCircle) : ℝ :=
  anchorValue ω 0 m (ballPhasePotential ω m r) / (m : ℝ) ^ 2

variable {ω : Config d} {m : ℕ} {r : Site d → UnitAddCircle}

theorem anchoredValue_of_nearestSite_eq_some {x : Site d} (h : nearestSite ω 0 m = some x) :
    anchoredValue ω m r = ballPhasePotential ω m r x / (m : ℝ) ^ 2 := by
  rw [anchoredValue, anchorValue_of_nearestSite_eq_some h]

theorem anchoredValue_of_nearestSite_eq_none (h : nearestSite ω 0 m = none) :
    anchoredValue ω m r = 0 := by
  rw [anchoredValue, anchorValue_of_clusterBall_eq_empty (nearestSite_eq_none_iff.1 h),
    zero_div]

/-- The anchored value is a measurable function of the pair `(ω, r)`. -/
theorem measurable_anchoredValue (m : ℕ) :
    Measurable fun q : Config d × (Site d → UnitAddCircle) => anchoredValue q.1 m q.2 :=
  measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => nearestSite q.1 0 m)
    (F := fun o q => o.elim 0 (fun x => phasePotential q.1 (clusterBall q.1 0 m) q.2 x) /
      (m : ℝ) ^ 2)
    (fun o => measurable_fst (measurableSet_nearestSite_eq 0 m o)) fun o => by
      cases o with
      | none =>
        simp only [Option.elim_none, zero_div]
        exact measurable_const
      | some x => exact (measurable_phasePotential_clusterBall 0 m x).div_const _

variable (d) in
/-- The law of the anchored value `X_m` under the annealed law at radius `m`. -/
noncomputable def anchoredLaw (p : unitInterval) (m : ℕ) : Measure ℝ :=
  (annealedMeasure (d := d) p m).map fun q => anchoredValue q.1 m q.2

instance (p : unitInterval) (m : ℕ) : IsProbabilityMeasure (anchoredLaw d p m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

variable (d) in
/-- The median `d_m` of the anchored value `X_m` under the annealed law at radius `m`. -/
noncomputable def anchoredMedian (p : unitInterval) (m : ℕ) : ℝ :=
  median (anchoredLaw d p m)

theorem isMedian_anchoredMedian (p : unitInterval) (m : ℕ) :
    IsMedian (anchoredLaw d p m) (anchoredMedian d p m) :=
  isMedian_median _

/-- **The median property.** `P_ann(X_m > d_m) ≤ 1/2` and `P_ann(X_m < d_m) ≤ 1/2`. -/
theorem annealedMeasure_anchoredMedian_le (p : unitInterval) (m : ℕ) :
    annealedMeasure (d := d) p m {q | anchoredMedian d p m < anchoredValue q.1 m q.2} ≤ 2⁻¹ ∧
      annealedMeasure (d := d) p m {q | anchoredValue q.1 m q.2 < anchoredMedian d p m} ≤ 2⁻¹ :=
  (isMedian_map_iff (measurable_anchoredValue m).aemeasurable).1 (isMedian_anchoredMedian p m)

end Anchored

/-! ### Bounded medians -/

section Bounded

/-- An eventually bounded real sequence is bounded. -/
private theorem exists_forall_abs_le_of_eventually {u : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ n in atTop, |u n| ≤ B) : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ n, |u n| ≤ B' := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 h
  set S := ∑ i ∈ Finset.range n₀, |u i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨max B 0 + S, by positivity, fun n => ?_⟩
  rcases lt_or_ge n n₀ with hn | hn
  · have := Finset.single_le_sum (f := fun i => |u i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 hn)
    linarith [le_max_right B 0]
  · linarith [hn₀ n hn, le_max_left B 0]

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **The medians are bounded.** There is `B ≥ 0` with `|d_m| ≤ B` for every radius `m`. -/
theorem exists_forall_abs_anchoredMedian_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m, |anchoredMedian d p m| ≤ B := by
  set ε : ℝ≥0∞ := 2⁻¹ / 2 with hε_def
  have hε : 0 < ε := ENNReal.half_pos (by norm_num)
  obtain ⟨A, hA, hAμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_interpLaw hd hθ hκ hgreen hdens) ε hε
  obtain ⟨B₀, hB₀⟩ := hA.isBounded.exists_norm_le
  set B : ℝ := max B₀ 0 + 1 with hB_def
  have herr := tendsto_interp_error hd hθ hκ hgreen hdens (p := p) one_pos
  have hev := (tendsto_order.1 herr).2 ε hε
  refine exists_forall_abs_le_of_eventually (B := B) ?_
  filter_upwards [hev] with m hm
  set E := {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
    1 < |extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
      ((m : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 m q.2 x / (m : ℝ) ^ 2|}
  set F := {q : Config d × (Site d → UnitAddCircle) |
    scaledInterp q.1 m (ballPhasePotential q.1 m q.2) ∈ Aᶜ}
  have hF : annealedMeasure p m F ≤ ε := by
    rw [← interpLaw_apply hA.isClosed.measurableSet.compl]
    exact hAμ _ ⟨interpLaw p m, ⟨m, rfl⟩, rfl⟩
  have hsub : {q : Config d × (Site d → UnitAddCircle) |
      anchoredValue q.1 m q.2 ∉ Set.Icc (-B) B} ⊆ F ∪ E := by
    intro q hq
    by_contra hFE
    simp only [Set.mem_union, not_or, F, E, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not,
      not_exists, not_and, not_lt] at hFE
    obtain ⟨hVA, herrq⟩ := hFE
    apply hq
    rw [Set.mem_Icc, ← abs_le]
    cases hx : nearestSite q.1 0 m with
    | none =>
      rw [anchoredValue_of_nearestSite_eq_none hx, abs_zero]
      positivity
    | some x =>
      rw [anchoredValue_of_nearestSite_eq_some hx]
      have hxD := mem_clusterBall_of_nearestSite_eq_some hx
      have h₁ := herrq x hxD
      have h₂ : |extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
          ((m : ℝ)⁻¹ • toEuclidean x)| ≤ B₀ :=
        ((scaledInterp q.1 m (ballPhasePotential q.1 m q.2)).norm_coe_le_norm _).trans
          (hB₀ _ hVA)
      have h₃ := abs_sub_abs_le_abs_sub (ballPhasePotential q.1 m q.2 x / (m : ℝ) ^ 2)
        (extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
          ((m : ℝ)⁻¹ • toEuclidean x))
      rw [abs_sub_comm] at h₃
      linarith [le_max_left B₀ 0]
  refine abs_le.2 ((isMedian_anchoredMedian p m).mem_Icc_of_map
    (measurable_anchoredValue m).aemeasurable ?_)
  calc annealedMeasure p m {q | anchoredValue q.1 m q.2 ∉ Set.Icc (-B) B}
      ≤ annealedMeasure p m F + annealedMeasure p m E :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ < ε + ε := ENNReal.add_lt_add_of_le_of_lt (measure_ne_top _ _) hF hm
    _ = 2⁻¹ := ENNReal.add_halves _

end Bounded

/-! ### The subsequences -/

section Subsequences

variable (d) in
/-- **The subsequences of Section 3.2** for a fixed integer `K`: parent radii `l_j → ∞` along
which the laws of the interpolations `Ṽ_{l_j}` converge weakly to `Q`, the limits
`d^{(k)} = lim_j d_{⌊l_j / (K k)⌋}` of the medians at the child radii for every `k`, and integers
`k_i → ∞` with `d^{(k_i)} → d_*`. -/
structure MedianSubseq (p : unitInterval) (K : ℕ) where
  /-- The parent radii `l_j`. -/
  l : ℕ → ℕ
  strictMono_l : StrictMono l
  /-- The weak limit of the laws of `Ṽ_{l_j}`. -/
  Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)
  tendsto_interpLaw : Tendsto (fun j => interpLaw p (l j)) atTop (𝓝 Q)
  /-- The limits `d^{(k)}` of the medians at the child radii `⌊l_j / (K k)⌋`. -/
  dk : ℕ → ℝ
  tendsto_anchoredMedian :
    ∀ k, Tendsto (fun j => anchoredMedian d p (l j / (K * k))) atTop (𝓝 (dk k))
  /-- The integers `k_i → ∞`. -/
  ks : ℕ → ℕ
  strictMono_ks : StrictMono ks
  /-- The limit `d_* = lim_i d^{(k_i)}`. -/
  dstar : ℝ
  tendsto_dk : Tendsto (fun i => dk (ks i)) atTop (𝓝 dstar)

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Existence of the subsequences.** For every integer `K` there are parent radii `l_j → ∞`
with `Law(Ṽ_{l_j}) → Q` weakly and `d_{⌊l_j / (K k)⌋} → d^{(k)}` for every `k`, and integers
`k_i → ∞` with `d^{(k_i)} → d_*`. -/
theorem nonempty_medianSubseq (K : ℕ) : Nonempty (MedianSubseq d p K) := by
  obtain ⟨B, -, hB⟩ := exists_forall_abs_anchoredMedian_le hd hθ hκ hgreen hdens (p := p)
  obtain ⟨ψ, hψ, Q, hQ⟩ := exists_subseq_tendsto_interpLaw hd hθ hκ hgreen hdens (p := p) id
  obtain ⟨φ, hφ, dk, hdk⟩ := exists_strictMono_forall_tendsto
    (u := fun k n => anchoredMedian d p (ψ n / (K * k)))
    fun k => ⟨B, Eventually.of_forall fun n => hB _⟩
  have hdkB : ∀ k, dk k ∈ Set.Icc (-B) B := fun k =>
    isClosed_Icc.mem_of_tendsto (hdk k) (Eventually.of_forall fun n => abs_le.1 (hB _))
  obtain ⟨dstar, -, χ, hχ, hdstar⟩ := isCompact_Icc.tendsto_subseq (x := dk) hdkB
  exact ⟨⟨fun j => ψ (φ j), hψ.comp hφ, Q, hQ.comp hφ.tendsto_atTop, dk, hdk, χ, hχ, dstar,
    hdstar⟩⟩

/-- **The limit law is concentrated on the limit profiles.** -/
theorem MedianSubseq.ae_mem_limitProfiles {K : ℕ} (S : MedianSubseq d p K) :
    ∀ᵐ W ∂(S.Q : Measure C(closedBall (0 : Space d) 1, ℝ)), W ∈ limitProfiles d θ κ :=
  ae_mem_limitProfiles_of_tendsto hd hθ hκ hgreen hdens S.strictMono_l.tendsto_atTop
    S.tendsto_interpLaw

end Subsequences

end SandpileBall
