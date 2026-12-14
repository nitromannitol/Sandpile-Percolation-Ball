import SandpilePercolationBall.LocalDensity.RowProduct
import SandpilePercolationBall.LocalDensity.AssemblyMeasurable
import SandpilePercolationBall.LocalDensity.PhaseStationarity
import SandpilePercolationBall.LocalDensity.StationaryThresholdProps
import SandpilePercolationBall.Shape.TorsionEstimate
import SandpilePercolationBall.Percolation.Ergodic
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Bad centres: torsion tests, local Haar probabilities and counting

This file collects three facts about the centres `z` of the local density argument at which
something goes wrong.

* **Torsion tests.** `IsTorsionGoodAt ω κ χ A m z` says that the torsion `T_z` of the cluster
  sites of `B_{C_A m}(z)` is within `χ m²` of the paraboloid `((C_A m)² - |y - z|²) / (2 d κ)` at
  the cluster sites `y` with `|y - z| ≤ m + 1`, and that the torsion of `D_m(z) = V ∩ B_m(z)` at
  `z` is within `χ m²` of `m² / (2 d κ)`. Under the Green function and density inputs, the
  torsion estimate shows that almost surely the tests hold at the origin for all large `m` when
  the origin lies in the infinite cluster; hence the probability that the origin is a cluster
  site at which the tests fail tends to zero.
* **Local Haar probabilities.** Along a median sequence `m_j`, on the events `E_m` of
  Proposition `row` the local Haar law coincides with the Haar law on the annihilator of
  `LL(S_0)`, whose annealed probability of the test event tends to zero. By Markov's inequality,
  the probability that the local Haar probability of the test event exceeds `q > 0` tends to
  zero.
* **Counting.** By the ergodic theorem, almost surely the number of sites `x ∈ [-ρ R, ρ R]^d`
  with `θ_x ω ∈ B` is eventually at most `a R^d` whenever `(2 ρ + 1)^d ℙ(B) < a`.

## Main statements

* `isTorsionGoodAt_shiftConfig_zero_iff`, `mem_haarBadSet_shiftConfig_iff`: translation
  covariance of the two families of tests.
* `tendsto_measure_not_isTorsionGoodAt`: the torsion tests fail at a cluster site with vanishing
  probability.
* `tendsto_measure_haarBadSet`: the local Haar probabilities are small with probability tending
  to one along a median sequence.
* `ae_eventually_card_le_of_shiftConfig_mem`: counting the centres at which a measurable event
  holds.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Events that eventually hold almost surely -/

/-- If almost every point lies in the measurable sets `G m` for all large `m`, then the measure of
the complement of `G m` tends to zero. -/
theorem tendsto_measure_compl_of_ae_eventually_mem {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {G : ℕ → Set α} (hG : ∀ m, MeasurableSet (G m))
    (h : ∀ᵐ x ∂μ, ∀ᶠ m in atTop, x ∈ G m) :
    Tendsto (fun m => μ (G m)ᶜ) atTop (𝓝 0) := by
  have h' := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop
    MeasurableSet.empty (fun m => (hG m).compl) (μ := μ)
    (h.mono fun x hx => hx.mono fun m hm => by simp [hm])
  simpa using h'

/-! ### The torsion tests -/

/-- The torsion tests at a centre `z`. -/
def IsTorsionGoodAt (ω : Config d) (κ χ : ℝ) (A m : ℕ) (z : Site d) : Prop :=
  (∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) ≤ m + 1 →
      |localTorsion ω A m z y - ((torsionRadius d A * m : ℝ) ^ 2 -
        dist (toEuclidean y) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤ χ * m ^ 2) ∧
    |torsion ω (clusterBall ω z m) z - m ^ 2 / (2 * d * κ)| ≤ χ * m ^ 2

/-- **Translation covariance of the local torsion.** The torsion `T_0` of the shifted
configuration `shiftConfig z ω` is the translate of the torsion `T_z` of `ω`. -/
theorem localTorsion_shiftConfig (ω : Config d) (A m : ℕ) (z y : Site d) :
    localTorsion (shiftConfig z ω) A m 0 y = localTorsion ω A m z (y + z) := by
  rw [localTorsion, localTorsion, torsion_shiftConfig, zero_add]

/-- The Euclidean distance between lattice sites is translation invariant. -/
theorem dist_toEuclidean_add_right (y z : Site d) :
    dist (toEuclidean (y + z)) (toEuclidean z) = dist (toEuclidean y) (toEuclidean 0) := by
  rw [dist_eq_norm, dist_eq_norm, toEuclidean_add, toEuclidean_zero, add_sub_cancel_right,
    sub_zero]

/-- **Translation covariance of the torsion tests.** The torsion tests at the origin for the
shifted configuration `shiftConfig z ω` are the torsion tests at `z` for `ω`. -/
theorem isTorsionGoodAt_shiftConfig_zero_iff {ω : Config d} {κ χ : ℝ} {A m : ℕ} {z : Site d} :
    IsTorsionGoodAt (shiftConfig z ω) κ χ A m 0 ↔ IsTorsionGoodAt ω κ χ A m z := by
  have hτ : torsion (shiftConfig z ω) (clusterBall (shiftConfig z ω) 0 m) 0 =
      torsion ω (clusterBall ω z m) z := by
    rw [torsion_shiftConfig, zero_add]
  unfold IsTorsionGoodAt
  rw [hτ]
  refine and_congr_left' ⟨fun h y hy hyz => ?_, fun h y hy hy0 => ?_⟩
  · have h' := h (y - z) (by rwa [mem_infiniteCluster_shiftConfig, sub_add_cancel])
      (by rwa [← dist_toEuclidean_add_right (y - z) z, sub_add_cancel])
    rwa [localTorsion_shiftConfig, ← dist_toEuclidean_add_right (y - z) z,
      sub_add_cancel] at h'
  · rw [mem_infiniteCluster_shiftConfig] at hy
    rw [← dist_toEuclidean_add_right y z] at hy0 ⊢
    rw [localTorsion_shiftConfig]
    exact h (y + z) hy hy0

/-- The torsion tests at the origin form a measurable event. -/
theorem measurableSet_isTorsionGoodAt_zero (κ χ : ℝ) (A m : ℕ) :
    MeasurableSet {ω : Config d | IsTorsionGoodAt ω κ χ A m 0} := by
  have hle : ∀ (r : ℝ) (y : Site d) (c : ℝ), Measurable fun ω : Config d =>
      |torsion ω (clusterBall ω 0 r) y - c| ≤ χ * m ^ 2 := fun r y c =>
    measurableSet_setOfPred.1 (measurableSet_le
      (continuous_abs.measurable.comp ((measurable_torsion_clusterBall 0 r y).sub_const c))
      measurable_const)
  exact measurableSet_setOfPred.2 ((Measurable.forall fun y =>
    (measurable_mem_infiniteCluster y).imp (measurable_const.imp (hle _ y _))).and (hle _ 0 _))

/-- The event that the origin is a site of the infinite cluster at which the torsion tests fail is
measurable. -/
theorem measurableSet_mem_infiniteCluster_and_not_isTorsionGoodAt_zero (κ χ : ℝ) (A m : ℕ) :
    MeasurableSet {ω : Config d | 0 ∈ infiniteCluster ω ∧ ¬ IsTorsionGoodAt ω κ χ A m 0} :=
  (measurableSet_mem_infiniteCluster 0).inter (measurableSet_isTorsionGoodAt_zero κ χ A m).compl

/-- `log^s l ≤ l` for all large integers `l`. -/
theorem eventually_log_rpow_le_natCast (s : ℝ) :
    ∀ᶠ l : ℕ in atTop, Real.log l ^ s ≤ l := by
  have h := ((isLittleO_log_rpow_rpow_atTop (s := 1) s one_pos).comp_tendsto
    tendsto_natCast_atTop_atTop).bound one_pos
  filter_upwards [h] with l hl
  simp only [Function.comp, Real.rpow_one, Real.norm_eq_abs, one_mul, Nat.abs_cast] at hl
  exact (le_abs_self _).trans hl

/-- **The torsion tests hold eventually.** Under the Green function input with conductivity
`θ κ` and the density input with density `θ`, if the origin lies in the infinite cluster then the
torsion tests at the origin hold for all large `m`. -/
theorem eventually_isTorsionGoodAt_zero (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
    {χ : ℝ} (hχ : 0 < χ) (A : ℕ) :
    ∀ᶠ m : ℕ in atTop, 0 ∈ infiniteCluster ω → IsTorsionGoodAt ω κ χ A m 0 := by
  obtain ⟨C₂, -, htors⟩ := torsion_estimate_of_hasGreenInput hd hκ hθ hgreen hdens
  have hC2 : (2 : ℝ) ≤ torsionRadius d A := by
    have h : 2 ≤ torsionRadius d A := by
      unfold torsionRadius
      nlinarith
    exact_mod_cast h
  set C : ℝ := (torsionRadius d A : ℝ) with hC_def
  have hC0 : 0 < C := by linarith
  filter_upwards [htors 2 (χ / C ^ 2) (by positivity), htors 2 χ hχ,
    eventually_log_rpow_le_natCast C₂, eventually_ge_atTop (torsionRadius d A)]
    with m h₁ h₂ hlog hmC h0
  have hmC' : C ≤ m := by
    rw [hC_def]
    exact_mod_cast hmC
  have hbox : ∀ i, (|(0 : Site d) i| : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) := fun i => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hm2 : (m : ℝ) ≤ (m : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hCm2 : C * m ≤ (m : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    nlinarith
  have hmCm : (m : ℝ) ≤ C * m := by nlinarith
  refine ⟨fun y hy hyd => ?_, ?_⟩
  · have h := h₁ 0 hbox (C * m) (hlog.trans hmCm) hCm2 y hy
    have hmax : max 0 ((C * m) ^ 2 - dist (toEuclidean y) (toEuclidean 0) ^ 2) =
        (C * m) ^ 2 - dist (toEuclidean y) (toEuclidean 0) ^ 2 :=
      max_eq_right (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg (by nlinarith) 2))
    have heq : χ / C ^ 2 * (C * m) ^ 2 = χ * m ^ 2 := by
      field_simp
    rw [hmax, heq] at h
    exact h
  · have h := h₂ 0 hbox m hlog hm2 0 h0
    rwa [dist_self, zero_pow two_ne_zero, sub_zero, max_eq_right (sq_nonneg _)] at h

/-- **Torsion tests at the origin.** Under the Green function input with conductivity `θ κ` and
the density input with density `θ`, the probability that the origin lies in the infinite cluster
and the torsion tests at the origin fail tends to zero. -/
theorem tendsto_measure_not_isTorsionGoodAt (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ)
    (hin : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω ∧ HasDensityInput d θ ω)
    {χ : ℝ} (hχ : 0 < χ) (A : ℕ) :
    Tendsto (fun m : ℕ => percolation d p
      {ω | 0 ∈ infiniteCluster ω ∧ ¬ IsTorsionGoodAt ω κ χ A m 0}) atTop (𝓝 0) := by
  have h := tendsto_measure_compl_of_ae_eventually_mem (μ := percolation d p)
    (G := fun m => {ω | 0 ∈ infiniteCluster ω → IsTorsionGoodAt ω κ χ A m 0})
    (fun m => measurableSet_setOfPred.2 ((measurable_mem_infiniteCluster 0).imp
      (measurableSet_setOfPred.1 (measurableSet_isTorsionGoodAt_zero κ χ A m))))
    (hin.mono fun ω hω => eventually_isTorsionGoodAt_zero hd hθ hκ hω.1 hω.2 hχ A)
  refine h.congr fun m => ?_
  congr 1
  ext ω
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_imp]

/-! ### Local Haar probabilities of the test events -/

/-- The event that the local Haar probability of the test event at the origin exceeds `q`. -/
def haarBadSet (A m : ℕ) (lam η q : ℝ) : Set (Config d) :=
  {ω | ENNReal.ofReal q < localHaar ω 0 m A (testEvent ω 0 m lam η)}

/-- The event `haarBadSet A m lam η q` is measurable. -/
theorem measurableSet_haarBadSet (A m : ℕ) (lam η q : ℝ) :
    MeasurableSet (haarBadSet (d := d) A m lam η q) :=
  measurableSet_lt measurable_const (measurable_localHaar_testEvent 0 m A lam η)

/-- **Translation covariance.** The shifted configuration `shiftConfig z ω` lies in
`haarBadSet A m lam η q` exactly when the local Haar probability of the test event at `z`
exceeds `q`. -/
theorem mem_haarBadSet_shiftConfig_iff {ω : Config d} {z : Site d} {A m : ℕ} {lam η q : ℝ} :
    shiftConfig z ω ∈ haarBadSet A m lam η q ↔
      ENNReal.ofReal q < localHaar ω z m A (testEvent ω z m lam η) := by
  rw [haarBadSet, Set.mem_ofPred_eq, localHaar_testEvent_shiftConfig]

/-- **Markov bound.** The probability of `haarBadSet A m lam η q` is at most the probability of
the complement of `E m` plus the annealed probability of the test event, divided by `q`. -/
theorem measure_haarBadSet_le {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}
    (hrow : RowProperty d p A K E) (m : ℕ) (lam : ℝ) {η q : ℝ} (hq : 0 < q) :
    percolation d p (haarBadSet A m lam η q) ≤
      (percolation d p (E m)ᶜ + annealedProb (d := d) p (fun ω => cubeSites ω 0 (m + 1))
        (fun ω => testEvent ω 0 m lam η)) / ENNReal.ofReal q := by
  have hf := measurable_localHaar_testEvent (d := d) 0 m A lam η
  have hEc := (hrow.measurableSet m).compl
  have hpt : ∀ᵐ ω ∂percolation d p, localHaar ω 0 m A (testEvent ω 0 m lam η) ≤
      (E m)ᶜ.indicator 1 ω + haarAnnihilator (compactLattice ω (cubeSites ω 0 (m + 1)))
        (testEvent ω 0 m lam η) := by
    filter_upwards [hrow.ae_localHaar_eq_haarAnnihilator] with ω hω
    by_cases hE : ω ∈ E m
    · rw [hω m 0 (by rwa [shiftConfig_zero]),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hE), zero_add]
    · rw [Set.indicator_of_mem (Set.mem_compl hE), Pi.one_apply]
      exact prob_le_one.trans le_self_add
  calc percolation d p (haarBadSet A m lam η q)
      ≤ percolation d p {ω | ENNReal.ofReal q ≤ localHaar ω 0 m A (testEvent ω 0 m lam η)} :=
        measure_mono fun _ hω => (show ENNReal.ofReal q < _ from hω).le
    _ ≤ (∫⁻ ω, localHaar ω 0 m A (testEvent ω 0 m lam η) ∂percolation d p) /
          ENNReal.ofReal q :=
        meas_ge_le_lintegral_div hf.aemeasurable (ENNReal.ofReal_pos.2 hq).ne'
          ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr ?_ / _
        refine (lintegral_mono_ae hpt).trans_eq ?_
        rw [lintegral_add_left (measurable_one.indicator hEc), lintegral_indicator_one hEc]
        rfl

/-- Along a median sequence the local Haar probabilities are small with probability tending
to one. -/
theorem tendsto_measure_haarBadSet {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}
    (hrow : RowProperty d p A K E) {lam : ℝ} {ms : ℕ → ℕ} (hms : StrictMono ms)
    (hmed : ∀ η : ℝ, 0 < η → Tendsto (fun j => annealedProb (d := d) p
      (fun ω => cubeSites ω 0 (ms j + 1)) (fun ω => testEvent ω 0 (ms j) lam η)) atTop (𝓝 0))
    {η q : ℝ} (hη : 0 < η) (hq : 0 < q) :
    Tendsto (fun j => percolation d p (haarBadSet A (ms j) lam η q)) atTop (𝓝 0) := by
  have hE : Tendsto (fun m => percolation d p (E m)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hrow.tendsto (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun m => (prob_compl_eq_one_sub (hrow.measurableSet m)).symm
  have hsum := (hE.comp hms.tendsto_atTop).add (hmed η hη)
  rw [add_zero] at hsum
  have hdiv := ENNReal.Tendsto.div_const hsum (Or.inr (ENNReal.ofReal_pos.2 hq).ne')
  rw [ENNReal.zero_div] at hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv (fun _ => zero_le)
    fun j => measure_haarBadSet_le hrow (ms j) lam hq

/-! ### Counting the centres at which an event holds -/

/-- **Counting bad centres.** For a measurable event `B`, almost surely, for all `ρ > 0` and
`a` with `(2 ρ + 1)^d ℙ(B) < a`, for all large `R` every finite set of sites in `[-ρ R, ρ R]^d`
at which the shifted configuration lies in `B` has at most `a R^d` elements. -/
theorem ae_eventually_card_le_of_shiftConfig_mem {p : unitInterval} {B : Set (Config d)}
    (hB : MeasurableSet B) :
    ∀ᵐ ω ∂percolation d p, ∀ ρ a : ℝ, 0 < ρ → (2 * ρ + 1) ^ d * (percolation d p).real B < a →
      ∀ᶠ R : ℝ in atTop, ∀ F : Finset (Site d), (∀ x ∈ F, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        (∀ x ∈ F, shiftConfig x ω ∈ B) → (F.card : ℝ) ≤ a * R ^ d := by
  classical
  filter_upwards [ae_tendsto_card_filter_shiftConfig_mem p hB] with ω hω
  intro ρ a hρ ha
  have hpos : (0 : ℝ) < (2 * ρ + 1) ^ d := by positivity
  have hlt : (percolation d p).real B < a / (2 * ρ + 1) ^ d := by
    rwa [lt_div_iff₀ hpos, mul_comm]
  have ha0 : 0 ≤ a / (2 * ρ + 1) ^ d := measureReal_nonneg.trans hlt.le
  have hceil : Tendsto (fun R : ℝ => ⌈ρ * R⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hρ)
  filter_upwards [hceil.eventually (hω.eventually_lt_const hlt), eventually_ge_atTop 3]
    with R hR hR3
  intro F hF hFB
  have hρR : 0 ≤ ρ * R := mul_nonneg hρ.le (by linarith)
  set N := ⌈ρ * R⌉₊ with hN
  have hFN : F ⊆ {x ∈ siteCube N | shiftConfig x ω ∈ B} := fun x hx =>
    Finset.mem_filter.2 ⟨mem_siteCube.2 fun i => by
      have h : |(x i : ℝ)| ≤ (N : ℝ) := (hF x hx i).trans (Nat.le_ceil _)
      exact_mod_cast h, hFB x hx⟩
  have hcard : ((siteCube (d := d) N).card : ℝ) ≤ ((2 * ρ + 1) * R) ^ d := by
    rw [card_siteCube]
    push_cast
    have h₁ : (N : ℝ) < ρ * R + 1 := Nat.ceil_lt_add_one hρR
    have h₂ : (2 * ρ + 1) * R = 2 * (ρ * R) + R := by ring
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hne : ((siteCube (d := d) N).card : ℝ) ≠ 0 := by
    rw [card_siteCube]
    positivity
  calc (F.card : ℝ)
      ≤ ({x ∈ siteCube N | shiftConfig x ω ∈ B} : Finset (Site d)).card := by
        exact_mod_cast Finset.card_le_card hFN
    _ = ((siteCube (d := d) N).card : ℝ) * (((siteCube (d := d) N).card : ℝ)⁻¹ *
          ({x ∈ siteCube N | shiftConfig x ω ∈ B} : Finset (Site d)).card) :=
        (mul_inv_cancel_left₀ hne _).symm
    _ ≤ ((2 * ρ + 1) * R) ^ d * (a / (2 * ρ + 1) ^ d) :=
        mul_le_mul hcard hR.le (by positivity) (by positivity)
    _ = a * R ^ d := by
        rw [mul_pow]
        field_simp

end SandpileBall
