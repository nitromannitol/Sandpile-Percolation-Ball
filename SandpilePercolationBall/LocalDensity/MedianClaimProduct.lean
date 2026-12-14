import SandpilePercolationBall.LocalDensity.MedianClaimEvent
import SandpilePercolationBall.LocalDensity.AnnealedProduct

/-!
# Probability that all designated children exceed the median

Let `z_i`, `i ∈ I`, be distinct centres on a row at spacing at least `K m`, and let `S` contain
the sets `S_{z_i} = V ∩ Q_{m+1}(z_i)`. For a phase `r` Haar distributed on the annihilator of
`LL(S)` and real functions `u_i` harmonic on `V ∩ Q_{A m}(z_i)`, consider the event that, for
every `i ∈ I`, the anchored value of the phase potential of `D_m(z_i)` for the phase `r - u_i`
exceeds the median `d_m` in the direction `σ = ±1`.

* **Product bound** (`RowProperty.ae_haar_forall_anchor_le`). Almost surely, the Haar probability
  of this event is at most the product of the local Haar probabilities of the anchored events,
  plus the indicator that `E_m(z_i)` fails at some `i`. Indeed the event only reads `r` on
  `⋃_i S_{z_i}`, and on a good row the restrictions shifted by `-u_i` are independent with laws
  the local Haar laws.
* **Annealed bound** (`prob_all_children_exceed_le`). Integrating, the annealed product
  comparison and the median bound at each centre give the bound
  `(1/2 + ε_m)^{#I} + #I ε_m` with `ε_m → 0`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The value at the anchor of the phase potential of `D_m(w)` only depends on the phase on
`S_w = V ∩ Q_{m+1}(w)`. -/
private theorem anchorValue_phasePotential_congr {ω : Config d} {w : Site d} {m : ℕ}
    {F F' : Site d → UnitAddCircle} (h : ∀ x ∈ cubeSites ω w (m + 1), F x = F' x) :
    anchorValue ω w m (phasePotential ω (clusterBall ω w m) F) =
      anchorValue ω w m (phasePotential ω (clusterBall ω w m) F') := by
  have hc := phasePotential_congr (ω := ω) (D := clusterBall ω w m) (r := F) (r' := F')
    fun x hx => h x (hx.elim (fun hx => clusterBall_subset_cubeSites ω w m hx)
      fun hx => stencil_clusterBall_subset_cubeSites ω w m hx)
  cases hn : nearestSite ω w m with
  | none =>
    rw [anchorValue_of_clusterBall_eq_empty (nearestSite_eq_none_iff.1 hn),
      anchorValue_of_clusterBall_eq_empty (nearestSite_eq_none_iff.1 hn)]
  | some x =>
    rw [anchorValue_of_nearestSite_eq_some hn, anchorValue_of_nearestSite_eq_some hn]
    exact hc x (Or.inl (mem_clusterBall_of_nearestSite_eq_some hn))

/-- The product bound on a row on which the product formula holds. -/
private theorem haarAnnihilator_forall_anchor_le_prod {ω : Config d} {m A : ℕ} {σ c : ℝ}
    {n : ℕ} {I : Finset (Fin n)} {z : Fin n → Site d} (hinj : Set.InjOn z I)
    {S : Finset (Site d)} (hS : ∀ i ∈ I, cubeSites ω (z i) (m + 1) ⊆ S)
    {u : Fin n → Site d → ℝ} (hu : ∀ i ∈ I, ∀ x ∈ latticeCube (z i) (A * m),
      x ∈ infiniteCluster ω → laplacian ω (u i) x = 0)
    (hprod : ∀ u' : I.image z → Site d → ℝ,
      (∀ w : I.image z, ∀ x ∈ latticeCube (w : Site d) (A * m), x ∈ infiniteCluster ω →
        laplacian ω (u' w) x = 0) →
      ∀ B : (w : I.image z) → Set (cubeSites ω w (m + 1) → UnitAddCircle),
      haarAnnihilator (compactLattice ω ((I.image z).biUnion fun w => cubeSites ω w (m + 1)))
          {r | ∀ w, restrictPieces r w +
            (fun s : cubeSites ω w (m + 1) => (u' w s : UnitAddCircle)) ∈ B w} =
        ∏ w : I.image z, localHaar ω w m A (B w)) :
    haarAnnihilator (compactLattice ω S) {r | ∀ i ∈ I, 0 < σ * (anchorValue ω (z i) m
        (phasePotential ω (clusterBall ω (z i) m)
          fun x => extendPhase r x - (u i x : UnitAddCircle)) / (m : ℝ) ^ 2 - c)} ≤
      ∏ i ∈ I, localHaar ω (z i) m A
        (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω) := by
  have hex : ∀ w : I.image z, ∃ i ∈ I, z i = w := fun w => Finset.mem_image.1 w.2
  choose ι hιI hιz using hex
  have hS' : ((I.image z).biUnion fun w => cubeSites ω w (m + 1)) ⊆ S := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
    exact hS i hi hxw
  have hu' : ∀ w : I.image z, ∀ x ∈ latticeCube (w : Site d) (A * m), x ∈ infiniteCluster ω →
      laplacian ω (fun y => -u (ι w) y) x = 0 := by
    intro w x hx hxV
    rw [laplacian_neg_apply, hu (ι w) (hιI w) x (by rwa [hιz w]) hxV, neg_zero]
  have hsub : {r : S → UnitAddCircle | ∀ i ∈ I, 0 < σ * (anchorValue ω (z i) m
      (phasePotential ω (clusterBall ω (z i) m)
        fun x => extendPhase r x - (u i x : UnitAddCircle)) / (m : ℝ) ^ 2 - c)} ⊆
      (fun r (s : (I.image z).biUnion fun w => cubeSites ω w (m + 1)) => r ⟨s, hS' s.2⟩) ⁻¹'
        {r' | ∀ w : I.image z, restrictPieces r' w + (fun s : cubeSites ω w (m + 1) =>
          ((-u (ι w) s : ℝ) : UnitAddCircle)) ∈
            anchorEvent σ c w m (cubeSites ω w (m + 1)) ω} := by
    intro r hr w
    have h := hr (ι w) (hιI w)
    rw [hιz w] at h
    refine mem_anchorEvent.2 ?_
    rwa [anchorValue_phasePotential_congr
      (F' := fun x => extendPhase r x - (u (ι w) x : UnitAddCircle)) fun x hx => ?_]
    have hxS : x ∈ S := hS' (Finset.mem_biUnion.2 ⟨w, w.2, hx⟩)
    rw [extendPhase_of_mem _ hx, extendPhase_of_mem _ hxS]
    simp only [Pi.add_apply, restrictPieces, AddCircle.coe_neg, sub_eq_add_neg]
  refine (measure_mono hsub).trans ((Measure.le_map_apply
    (Measurable.of_eval fun s => measurable_pi_apply _).aemeasurable _).trans ?_)
  rw [map_restrict_haarAnnihilator_compactLattice hS',
    hprod (fun w y => -u (ι w) y) hu' fun w => anchorEvent σ c w m (cubeSites ω w (m + 1)) ω]
  exact ((Finset.prod_coe_sort (s := I.image z) (f := fun y =>
    localHaar ω y m A (anchorEvent σ c y m (cubeSites ω y (m + 1)) ω))).trans
      (Finset.prod_image hinj)).le

/-- **Product bound for the anchored events.** Almost surely, for every `m ≥ 1`, all distinct
centres `z_i`, `i ∈ I`, on a row at spacing at least `K m`, every finite set `S` containing the
sets `S_{z_i}` and all real functions `u_i` harmonic on `V ∩ Q_{A m}(z_i)`: the Haar probability,
on the annihilator of `LL(S)`, that the anchored value at every `z_i` of the phase potential of
`D_m(z_i)` for the phase `r - u_i` exceeds `c` in the direction `σ` is at most the product of the
local Haar probabilities of the anchored events, plus the indicator that `E_m(z_i)` fails at some
`i ∈ I`. -/
theorem RowProperty.ae_haar_forall_anchor_le {p : unitInterval} {A K : ℕ}
    {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ m : ℕ, 1 ≤ m → ∀ (σ c : ℝ) (n : ℕ) (I : Finset (Fin n))
      (z : Fin n → Site d), Set.InjOn z I → IsRow (I.image z) (K * m) →
      ∀ S : Finset (Site d), (∀ i ∈ I, cubeSites ω (z i) (m + 1) ⊆ S) →
      ∀ u : Fin n → Site d → ℝ, (∀ i ∈ I, ∀ x ∈ latticeCube (z i) (A * m),
        x ∈ infiniteCluster ω → laplacian ω (u i) x = 0) →
      haarAnnihilator (compactLattice ω S) {r | ∀ i ∈ I, 0 < σ * (anchorValue ω (z i) m
          (phasePotential ω (clusterBall ω (z i) m)
            fun x => extendPhase r x - (u i x : UnitAddCircle)) / (m : ℝ) ^ 2 - c)} ≤
        (∏ i ∈ I, localHaar ω (z i) m A (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω)) +
          {ω' : Config d | ∃ i ∈ I, shiftConfig (z i) ω' ∉ E m}.indicator 1 ω := by
  filter_upwards [hrow.ae_haarAnnihilator_setOf_forall_add_mem] with ω hω
  intro m hm σ c n I z hinj hZ S hS u hu
  by_cases hbad : ∃ i ∈ I, shiftConfig (z i) ω ∉ E m
  · rw [Set.indicator_of_mem (s := {ω' : Config d | ∃ i ∈ I, shiftConfig (z i) ω' ∉ E m}) hbad,
      Pi.one_apply]
    exact prob_le_one.trans le_add_self
  · push Not at hbad
    have hEZ : ∀ w ∈ I.image z, shiftConfig w ω ∈ E m := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
      exact hbad i hi
    exact le_add_right (haarAnnihilator_forall_anchor_le_prod hinj hS hu (hω m hm _ hZ hEZ))

/-- **Probability that all designated children exceed the median.** -/
theorem prob_all_children_exceed_le {p : unitInterval} (hgood : GoodCubeEstimate d p)
    {A K : ℕ} {E : ℕ → Set (Config d)} (hrow : RowProperty d p A K E) :
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧ ∀ m : ℕ, 1 ≤ m → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ (n : ℕ) (I : Finset (Fin n)) (z : Fin n → Site d), Set.InjOn z I →
      IsRow (I.image z) (K * m) →
      ∃ g : Config d → ℝ≥0∞, Measurable g ∧
        ∫⁻ ω, g ω ∂percolation d p ≤ (2⁻¹ + ε m) ^ I.card + I.card * ε m ∧
        ∀ᵐ ω ∂percolation d p, ∀ S : Finset (Site d), (∀ i ∈ I, cubeSites ω (z i) (m + 1) ⊆ S) →
          ∀ u : Fin n → Site d → ℝ, (∀ i ∈ I, ∀ x ∈ latticeCube (z i) (A * m),
            x ∈ infiniteCluster ω → laplacian ω (u i) x = 0) →
          haarAnnihilator (compactLattice ω S) {r | ∀ i ∈ I, 0 < σ * (anchorValue ω (z i) m
              (phasePotential ω (clusterBall ω (z i) m)
                fun x => extendPhase r x - (u i x : UnitAddCircle)) / (m : ℝ) ^ 2 -
              anchoredMedian d p m)} ≤ g ω := by
  obtain ⟨εp, hεp, hprod⟩ := exists_tendsto_lintegral_prod_localHaar hgood A
  have hE : Tendsto (fun m => percolation d p (E m)ᶜ) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.sub tendsto_const_nhds hrow.tendsto (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at h
    exact h.congr fun m => (prob_compl_eq_one_sub (hrow.measurableSet m)).symm
  refine ⟨fun m => 2 * εp m + percolation d p (E m)ᶜ, ?_, fun m hm σ hσ n I z hinj hZ => ?_⟩
  · have h := (ENNReal.Tendsto.const_mul hεp (Or.inr (ENNReal.ofNat_ne_top (n := 2)))).add hE
    rwa [mul_zero, add_zero] at h
  set c := anchoredMedian d p m
  set Bad : Set (Config d) := {ω' : Config d | ∃ i ∈ I, shiftConfig (z i) ω' ∉ E m} with hBad
  have hBadU : Bad = ⋃ i ∈ I, shiftConfig (z i) ⁻¹' (E m)ᶜ := by
    ext ω
    simp only [hBad, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_compl_iff,
      exists_prop]
  have hBadm : MeasurableSet Bad := by
    rw [hBadU]
    exact Finset.measurableSet_biUnion I fun i _ =>
      (measurePreserving_shiftConfig p (z i)).measurable (hrow.measurableSet m).compl
  have hφ : ∀ i ∈ I, Measurable fun ω =>
      localHaar ω (z i) m A (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω) :=
    fun i _ => measurable_localHaar_anchorEvent σ c (z i) m A
  refine ⟨fun ω => (∏ i ∈ I, localHaar ω (z i) m A
      (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω)) + Bad.indicator 1 ω,
    (Finset.measurable_prod I hφ).add (measurable_one.indicator hBadm), ?_, ?_⟩
  · have hK : 2 * ((A + 3) * m) < K * m := by
      have h₁ : 2 * (A + 3) < K := by have := hrow.lt; omega
      calc 2 * ((A + 3) * m) = 2 * (A + 3) * m := by ring
        _ < K * m := Nat.mul_lt_mul_of_pos_right h₁ hm
    have hm' : m + 1 ≤ (A + 1) * m + 2 := by
      have : m ≤ (A + 1) * m := Nat.le_mul_of_pos_left m A.succ_pos
      omega
    have hloc : ∀ i ∈ I, IsLocalPhaseEvent (latticeCube (z i) ((A + 1) * m + 2))
        (anchorEvent σ c (z i) m) := fun i _ =>
      (isLocalPhaseEvent_anchorEvent σ c (z i) m).mono (latticeCube_mono hm')
    have hdist : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
        ∃ k, 2 * (((A + 3) * m : ℕ) : ℤ) < |z i k - z j k| := fun i hi j hj hij =>
      hZ.exists_lt_abs_sub hK (Finset.mem_image_of_mem z hi) (Finset.mem_image_of_mem z hj)
        fun h => hij (hinj hi hj h)
    have h₁ := (hprod m hm I z (fun i => anchorEvent σ c (z i) m) hloc hdist).1
    have h₂ : ∀ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A
        (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω) ∂percolation d p ≤
          2⁻¹ + (2 * εp m + percolation d p (E m)ᶜ) := fun i _ => by
      rw [lintegral_localHaar_anchorEvent]
      refine (hrow.lintegral_localHaar_anchorEvent_le m hσ).trans ?_
      rw [add_comm]
      gcongr
      exact le_add_self
    have h₃ : ∫⁻ ω, Bad.indicator 1 ω ∂percolation d p ≤ I.card * percolation d p (E m)ᶜ := by
      rw [lintegral_indicator_one hBadm, hBadU]
      refine (measure_biUnion_finset_le I _).trans_eq ?_
      rw [Finset.sum_congr rfl fun i _ => (measurePreserving_shiftConfig p (z i)).measure_preimage
        (hrow.measurableSet m).compl.nullMeasurableSet, Finset.sum_const, nsmul_eq_mul]
    calc ∫⁻ ω, (∏ i ∈ I, localHaar ω (z i) m A
          (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω)) + Bad.indicator 1 ω
          ∂percolation d p
        = ∫⁻ ω, ∏ i ∈ I, localHaar ω (z i) m A
            (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω) ∂percolation d p +
          ∫⁻ ω, Bad.indicator 1 ω ∂percolation d p :=
        lintegral_add_left (Finset.measurable_prod I hφ) _
      _ ≤ (∏ i ∈ I, ∫⁻ ω, localHaar ω (z i) m A
            (anchorEvent σ c (z i) m (cubeSites ω (z i) (m + 1)) ω) ∂percolation d p) +
          2 * I.card * εp m + I.card * percolation d p (E m)ᶜ := add_le_add h₁ h₃
      _ ≤ (2⁻¹ + (2 * εp m + percolation d p (E m)ᶜ)) ^ I.card +
          2 * I.card * εp m + I.card * percolation d p (E m)ᶜ := by
        gcongr
        exact Finset.prod_le_pow_card _ _ _ h₂
      _ = (2⁻¹ + (2 * εp m + percolation d p (E m)ᶜ)) ^ I.card +
          I.card * (2 * εp m + percolation d p (E m)ᶜ) := by ring
  · filter_upwards [hrow.ae_haar_forall_anchor_le] with ω hω S hS u hu
    exact hω m hm σ c n I z hinj hZ S hS u hu

end SandpileBall
