import SandpilePercolationBall.LocalDensity.Medians
import SandpilePercolationBall.LocalDensity.RowProduct
import SandpilePercolationBall.LocalDensity.AnnealedProductLocal
import SandpilePercolationBall.LocalDensity.PhaseStationarity
import SandpilePercolationBall.LocalDensity.StationaryThresholdProps

/-!
# The anchored event of a child ball

For a centre `z`, a radius `m`, a direction `σ` and a threshold `c`, the *anchored event* at `z`
is the event on the phases `r` of `S_z = V ∩ Q_{m+1}(z)` that the value of the phase potential
`v_{D_m(z)}(r)` at the anchor of `D_m(z) = V ∩ B_m(z)`, divided by `m²`, exceeds `c` in the
direction `σ`: `σ (v_{D_m(z)}(r)(x₀) / m² - c) > 0`. It is read from the cluster ball `D_m(z)`,
hence local in `Q_{m+1}(z)`.

Its local Haar probability is a measurable and stationary function of the configuration, so
its annealed probability at `z` is that at the origin. At the origin and on the event `E_m` of
Proposition `row` the local Haar law is the Haar law of the annihilator of `LL(S_0)`, whose
annealed probability of the anchored event is the annealed law of `{σ (X_m - c) > 0}`. For the
median `c = d_m` and `σ = ±1` this is at most `1/2`.

## Main definitions

* `anchorEvent σ c z m`: the anchored event at the centre `z`.

## Main statements

* `isLocalPhaseEvent_anchorEvent`: locality in `Q_{m+1}(z)`.
* `measurableSet_anchorEvent_prod`, `measurable_localHaar_anchorEvent`: measurability.
* `localHaar_anchorEvent_shiftConfig`, `lintegral_localHaar_anchorEvent`: stationarity.
* `RowProperty.lintegral_localHaar_anchorEvent_le`: the median bound.
-/

open MeasureTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The event -/

/-- The anchored event at the centre `z`: the phases `r` of `T` such that the value at the anchor
of `D_m(z)` of the phase potential of `r` (extended by zero), divided by `m²`, exceeds `c` in the
direction `σ`. -/
def anchorEvent (σ c : ℝ) (z : Site d) (m : ℕ) (T : Finset (Site d)) (ω : Config d) :
    Set (T → UnitAddCircle) :=
  ballPhaseEvent z m (fun D _ v => 0 < σ * ((nearestIn z D).elim 0 v / (m : ℝ) ^ 2 - c)) T ω

theorem mem_anchorEvent {σ c : ℝ} {z : Site d} {m : ℕ} {T : Finset (Site d)} {ω : Config d}
    {r : T → UnitAddCircle} :
    r ∈ anchorEvent σ c z m T ω ↔
      0 < σ * (anchorValue ω z m (phasePotential ω (clusterBall ω z m) (extendPhase r)) /
        (m : ℝ) ^ 2 - c) :=
  Iff.rfl

/-- The anchored event at `z` is local in `Q_{m+1}(z)`. -/
theorem isLocalPhaseEvent_anchorEvent (σ c : ℝ) (z : Site d) (m : ℕ) :
    IsLocalPhaseEvent (latticeCube z (m + 1)) (anchorEvent σ c z m) :=
  isLocalPhaseEvent_ballPhaseEvent z m _

/-! ### Measurability -/

/-- The anchored event, as a set of pairs `(ω, r)` of a configuration and a phase on `T`, is
measurable. -/
theorem measurableSet_anchorEvent_prod (σ c : ℝ) (z : Site d) (m : ℕ) (T : Finset (Site d)) :
    MeasurableSet {q : Config d × (T → UnitAddCircle) | q.2 ∈ anchorEvent σ c z m T q.1} := by
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (T → UnitAddCircle) => clusterBall q.1 z m)
    (F := fun D q => 0 < σ * ((nearestIn z D).elim 0
      (phasePotential q.1 D (extendPhase q.2)) / (m : ℝ) ^ 2 - c))
    (fun D => measurable_fst (measurableSet_clusterBall_eq z m D)) fun D => ?_)
  cases nearestIn z D with
  | none =>
    simp only [Option.elim_none]
    exact measurable_const
  | some x =>
    exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const
      ((((measurable_phasePotential_prod measurable_extendPhase_apply D x).div_const _).sub_const
        c).const_mul σ))

/-- **Measurability of the local Haar probability of the anchored event.** -/
theorem measurable_localHaar_anchorEvent (σ c : ℝ) (z : Site d) (m A : ℕ) :
    Measurable fun ω => localHaar ω z m A (anchorEvent σ c z m (cubeSites ω z (m + 1)) ω) :=
  measurable_localHaar z m A fun T => measurableSet_anchorEvent_prod σ c z m T

/-! ### Stationarity -/

/-- **Translation covariance of the anchored events.** Let `e` be the translation `s ↦ s + v`
from `S_z` for `shiftConfig v ω` onto `S_{z + v}` for `ω`. A phase `r` on `S_{z + v}` lies in the
anchored event at `z + v` of `ω` if and only if its pullback `r ∘ e` lies in the anchored event
at `z` of `shiftConfig v ω`. -/
private theorem comp_mem_anchorEvent_shiftConfig_iff {σ c : ℝ} {v z : Site d} {m : ℕ}
    {ω : Config d} {e : cubeSites (shiftConfig v ω) z (m + 1) → cubeSites ω (z + v) (m + 1)}
    (he : ∀ s, (e s : Site d) = s + v) (r : cubeSites ω (z + v) (m + 1) → UnitAddCircle) :
    (fun s => r (e s)) ∈ anchorEvent σ c z m _ (shiftConfig v ω) ↔
      r ∈ anchorEvent σ c (z + v) m _ ω := by
  have hext : extendPhase (fun s => r (e s)) = fun y => extendPhase r (y + v) :=
    funext (extendPhase_comp_of_coe_eq_add he (fun _ hx => mem_cubeSites_shiftConfig.2 hx) r)
  have key : (fun x => phasePotential (shiftConfig v ω) (clusterBall (shiftConfig v ω) z m)
      (fun y => extendPhase r (y + v)) (x - v)) =
        phasePotential ω (clusterBall ω (z + v) m) (extendPhase r) := funext fun x => by
    rw [phasePotential_shiftConfig v ω (fun _ => mem_clusterBall_shiftConfig), sub_add_cancel]
  rw [mem_anchorEvent, mem_anchorEvent, hext, anchorValue_shiftConfig, key]

/-- The local Haar probability of the anchored event at `z` for `shiftConfig v ω` is that of the
anchored event at `z + v` for `ω`. -/
private theorem localHaar_anchorEvent_shiftConfig' (σ c : ℝ) (v z : Site d) (m A : ℕ)
    (ω : Config d) :
    localHaar (shiftConfig v ω) z m A
        (anchorEvent σ c z m (cubeSites (shiftConfig v ω) z (m + 1)) (shiftConfig v ω)) =
      localHaar ω (z + v) m A (anchorEvent σ c (z + v) m (cubeSites ω (z + v) (m + 1)) ω) := by
  have he : ∀ s, (cubeSitesShiftEquiv v z (m + 1) ω s : Site d) = s + v := fun _ => rfl
  rw [localHaar, localHaar, ← comap_localLattice_shiftConfig ω he,
    haarAnnihilator_comap_reindex_apply]
  congr 1
  ext r
  exact comp_mem_anchorEvent_shiftConfig_iff he r

/-- **Stationarity of the local Haar probabilities of the anchored events.** For the environment
`shiftConfig z ω` seen from `z`, the local Haar probability of the anchored event at the origin
is that of the anchored event at `z` for `ω`. -/
theorem localHaar_anchorEvent_shiftConfig (σ c : ℝ) (z : Site d) (m A : ℕ) (ω : Config d) :
    localHaar (shiftConfig z ω) 0 m A
        (anchorEvent σ c 0 m (cubeSites (shiftConfig z ω) 0 (m + 1)) (shiftConfig z ω)) =
      localHaar ω z m A (anchorEvent σ c z m (cubeSites ω z (m + 1)) ω) := by
  have h := localHaar_anchorEvent_shiftConfig' σ c z 0 m A ω
  rw [zero_add] at h
  exact h

/-- The annealed local Haar probability of the anchored event at `z` is that at the origin. -/
theorem lintegral_localHaar_anchorEvent (p : unitInterval) (σ c : ℝ) (z : Site d) (m A : ℕ) :
    ∫⁻ ω, localHaar ω z m A (anchorEvent σ c z m (cubeSites ω z (m + 1)) ω) ∂percolation d p =
      ∫⁻ ω, localHaar ω 0 m A (anchorEvent σ c 0 m (cubeSites ω 0 (m + 1)) ω) ∂percolation d p :=
  (lintegral_congr fun ω => (localHaar_anchorEvent_shiftConfig σ c z m A ω).symm).trans
    ((measurePreserving_shiftConfig p z).lintegral_comp
      (measurable_localHaar_anchorEvent σ c 0 m A))

/-! ### The median bound -/

/-- **The median bound.** At the median `c = d_m` and for `σ = ±1`, the annealed local Haar
probability of the anchored event at the origin is at most the probability of the complement of
`E m` plus `1/2`. -/
theorem RowProperty.lintegral_localHaar_anchorEvent_le {p : unitInterval} {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) (m : ℕ) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∫⁻ ω, localHaar ω 0 m A
        (anchorEvent σ (anchoredMedian d p m) 0 m (cubeSites ω 0 (m + 1)) ω) ∂percolation d p ≤
      percolation d p (E m)ᶜ + 2⁻¹ := by
  set c := anchoredMedian d p m
  have hEc := (hrow.measurableSet m).compl
  have hpt : ∀ᵐ ω ∂percolation d p,
      localHaar ω 0 m A (anchorEvent σ c 0 m (cubeSites ω 0 (m + 1)) ω) ≤
        (E m)ᶜ.indicator 1 ω + haarAnnihilator (compactLattice ω (cubeSites ω 0 (m + 1)))
          (anchorEvent σ c 0 m (cubeSites ω 0 (m + 1)) ω) := by
    filter_upwards [hrow.ae_localHaar_eq_haarAnnihilator] with ω hω
    by_cases hE : ω ∈ E m
    · rw [hω m 0 (by rwa [shiftConfig_zero]),
        Set.indicator_of_notMem (Set.notMem_compl_iff.2 hE), zero_add]
    · rw [Set.indicator_of_mem (Set.mem_compl hE), Pi.one_apply]
      exact prob_le_one.trans le_self_add
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left (measurable_one.indicator hEc), lintegral_indicator_one hEc]
  gcongr
  have hset : MeasurableSet
      {q : Config d × (Site d → UnitAddCircle) | 0 < σ * (anchoredValue q.1 m q.2 - c)} :=
    measurableSet_lt measurable_const (((measurable_anchoredValue m).sub_const c).const_mul σ)
  calc ∫⁻ ω, haarAnnihilator (compactLattice ω (cubeSites ω 0 (m + 1)))
        (anchorEvent σ c 0 m (cubeSites ω 0 (m + 1)) ω) ∂percolation d p
      = annealedMeasure p m
          {q : Config d × (Site d → UnitAddCircle) | 0 < σ * (anchoredValue q.1 m q.2 - c)} :=
        (annealedMeasure_eq_annealedProb hset).symm
    _ ≤ 2⁻¹ := by
      obtain ⟨h₁, h₂⟩ := annealedMeasure_anchoredMedian_le (d := d) p m
      rcases hσ with rfl | rfl
      · refine (measure_mono fun q hq => ?_).trans h₁
        simp only [Set.mem_ofPred_eq, one_mul, sub_pos] at hq ⊢
        exact hq
      · refine (measure_mono fun q hq => ?_).trans h₂
        simp only [Set.mem_ofPred_eq, neg_one_mul, neg_pos, sub_neg] at hq ⊢
        exact hq

end SandpileBall
