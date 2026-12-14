import SandpilePercolationBall.LocalDensity.LawsUniform
import SandpilePercolationBall.LocalDensity.LawsMeasurable

/-!
# Tightness of the laws of the interpolations

Under the annealed law `annealedMeasure p m` of the pair `(ω, r)`, the interpolation
`Ṽ_m = Ṽ_m(ω, r) ∈ C(B̄₁)` of the scaled phase potential is a random continuous function on the
closed unit ball (`measurable_scaledInterp`); its law is `interpLaw p m`.

**Tightness of mixtures** (`isTightMeasureSet_range_map_compProd`). Let `Y` be a complete
separable metric space and let `F_m(ω, r) ∈ Y` be measurable. Suppose that for almost every `ω`,
every sequence `F_{m_k}(ω, r_k)` has a convergent subsequence. Then the laws of `F_m` under
`P ⊗ κ_m` form a tight family. Indeed, let `(g_l)` be dense and
`U_{j,L} = ⋃_{l < L} B(g_l, 1 / (j + 1))`. For almost every `ω` and every `j` there is `L` with
`F_m(ω, r) ∈ U_{j,L}` for all `m, r` (otherwise a sequence avoiding `U_{j,L}` for `L = 0, 1, …`
would have a convergent subsequence, whose limit lies in some `B(g_l, 1 / (2j + 2))`). The events
`G_{j,L}` that the kernels give no mass to `F_m ∉ U_{j,L}`, for all `m`, are measurable and
increase in `L` to a full event; choosing `L_j` with `P(G_{j,L_j}ᶜ) ≤ ε_j`, `∑ ε_j ≤ ε`, the set
`⋂_j ⋃_{l < L_j} B̄(g_l, 1 / (j + 1))` is closed and totally bounded, hence compact, and its
complement has probability at most `ε` under every law.

**Theorem** (`isTightMeasureSet_interpLaw`). If the Green function input with the conductivity
`θ κ` and the density input with the density `θ` hold almost surely, `θ, κ > 0`, `d ≥ 2`, the laws
of `Ṽ_m` are tight; by Prokhorov's theorem every sequence of them has a weakly convergent
subsequence (`exists_subseq_tendsto_interpLaw`). The scaled heights have deterministically bounded
masses, so the pairs `(Ṽ_m, μ_m)` stay in a fixed compact set of
`C(B̄₁) × 𝓜(B̄₁)` up to probability `ε` (`exists_isCompact_prod_scaledHeights`).
-/

open MeasureTheory Filter Topology Metric ProbabilityTheory
open scoped ENNReal NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Tightness of mixtures -/

section Abstract

variable {Ω R Y : Type*} [MeasurableSpace Ω] [MeasurableSpace R] [MetricSpace Y]
  [TopologicalSpace.SeparableSpace Y] [CompleteSpace Y] [Nonempty Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **Tightness of mixtures.** If for almost every `ω` every sequence `F_{m_k}(ω, r_k)` has a
convergent subsequence, then the laws of `F_m` under `P ⊗ κ_m` form a tight family. -/
theorem isTightMeasureSet_range_map_compProd {P : Measure Ω} [IsProbabilityMeasure P]
    {κ : ℕ → Kernel Ω R} [∀ m, IsMarkovKernel (κ m)] {F : ℕ → Ω × R → Y}
    (hF : ∀ m, Measurable (F m))
    (h : ∀ᵐ ω ∂P, ∀ (m : ℕ → ℕ) (r : ℕ → R), ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y : Y,
      Tendsto (fun k => F (m (ψ k)) (ω, r (ψ k))) atTop (𝓝 y)) :
    IsTightMeasureSet (Set.range fun m => (P ⊗ₘ κ m).map (F m)) := by
  set g := TopologicalSpace.denseSeq Y
  have hg : DenseRange g := TopologicalSpace.denseRange_denseSeq Y
  set U : ℕ → ℕ → Set Y := fun j L => ⋃ l ∈ Finset.range L, ball (g l) (1 / (j + 1))
    with hU_def
  have hUo : ∀ j L, IsOpen (U j L) := fun j L => isOpen_biUnion fun l _ => isOpen_ball
  have hUmono : ∀ j, Monotone (U j) := fun j L L' hLL' =>
    Set.iUnion₂_mono' fun l hl =>
      ⟨l, Finset.mem_range.2 ((Finset.mem_range.1 hl).trans_le hLL'), le_rfl⟩
  -- almost every `ω` has all its values in some `U j L`
  have hA : ∀ᵐ ω ∂P, ∀ j, ∃ L, ∀ m r, F m (ω, r) ∈ U j L := by
    filter_upwards [h] with ω hω j
    by_contra hc
    push Not at hc
    choose m r hmr using hc
    obtain ⟨ψ, hψ, y, hy⟩ := hω m r
    have hj : (0 : ℝ) < 1 / (j + 1) := by positivity
    obtain ⟨l, hl⟩ := hg.exists_dist_lt y (half_pos hj)
    obtain ⟨k, hk₁, hk₂⟩ := ((Metric.tendsto_nhds.1 hy _ (half_pos hj)).and
      (hψ.tendsto_atTop.eventually_gt_atTop l)).exists
    refine hmr (ψ k) (Set.mem_iUnion₂.2 ⟨l, Finset.mem_range.2 hk₂, ?_⟩)
    rw [mem_ball]
    calc dist (F (m (ψ k)) (ω, r (ψ k))) (g l)
        ≤ dist (F (m (ψ k)) (ω, r (ψ k))) y + dist y (g l) := dist_triangle _ _ _
      _ < 1 / (j + 1) / 2 + 1 / (j + 1) / 2 := add_lt_add hk₁ hl
      _ = 1 / (j + 1) := add_halves _
  -- the events that the kernels give no mass to the complement of `U j L`
  set G : ℕ → ℕ → Set Ω := fun j L => {ω | ∀ m, κ m ω {r | F m (ω, r) ∉ U j L} = 0}
    with hG_def
  have hGm : ∀ j L, MeasurableSet (G j L) := fun j L => by
    simp only [hG_def, Set.ofPred_forall]
    exact MeasurableSet.iInter fun m => ((κ m).measurable_kernel_prodMk_left
      ((hF m) (hUo j L).measurableSet.compl)) (measurableSet_singleton 0)
  have hAG : ∀ᵐ ω ∂P, ∀ j, ∃ L, ω ∈ G j L := by
    filter_upwards [hA] with ω hω j
    obtain ⟨L, hL⟩ := hω j
    refine ⟨L, fun m => ?_⟩
    have : {r | F m (ω, r) ∉ U j L} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun r hr => hr (hL m r)
    rw [this, measure_empty]
  have hlim : ∀ j, Tendsto (fun L => P (G j L)ᶜ) atTop (𝓝 0) := by
    intro j
    have hanti : Antitone fun L => (G j L)ᶜ := fun L L' hLL' =>
      Set.compl_subset_compl.2 fun ω hω m =>
        measure_mono_null (fun r hr hU => hr (hUmono j hLL' hU)) (hω m)
    have h₁ := tendsto_measure_iInter_atTop (μ := P)
      (fun L => (hGm j L).compl.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h₀ : P (⋂ L, (G j L)ᶜ) = 0 := by
      refine measure_mono_null (t := {ω | ¬∀ j, ∃ L, ω ∈ G j L}) (fun ω hω hall => ?_)
        (ae_iff.1 hAG)
      obtain ⟨L, hL⟩ := hall j
      exact Set.mem_iInter.1 hω L hL
    rw [h₀] at h₁
    exact h₁
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨ε', hε'pos, hε'sum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  have hL : ∀ j, ∃ L, P (G j L)ᶜ ≤ ε' j := fun j =>
    (((tendsto_order.1 (hlim j)).2 _ (ENNReal.coe_pos.2 (hε'pos j))).exists).imp
      fun _ h => h.le
  choose L hLj using hL
  -- the compact set
  set A : Set Y := ⋂ j, ⋃ l ∈ Finset.range (L j), closedBall (g l) (1 / (j + 1)) with hA_def
  have hAc : IsClosed A :=
    isClosed_iInter fun j => isClosed_biUnion_finset fun l _ => isClosed_closedBall
  have hAt : TotallyBounded A := by
    rw [Metric.totallyBounded_iff]
    intro δ hδ
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
    refine ⟨g '' (Finset.range (L j) : Set ℕ), (Finset.range (L j)).finite_toSet.image g,
      fun y hy => ?_⟩
    obtain ⟨l, hl, hyl⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hy j)
    exact Set.mem_iUnion₂.2 ⟨g l, ⟨l, Finset.mem_coe.2 hl, rfl⟩,
      (mem_closedBall.1 hyl).trans_lt hj⟩
  refine ⟨A, hAt.isCompact_of_isClosed hAc, ?_⟩
  rintro _ ⟨m, rfl⟩
  rw [Measure.map_apply (hF m) hAc.measurableSet.compl]
  calc (P ⊗ₘ κ m) (F m ⁻¹' Aᶜ) ≤ (P ⊗ₘ κ m) (⋃ j, F m ⁻¹' (U j (L j))ᶜ) := by
        refine measure_mono fun q hq => ?_
        simp only [Set.mem_preimage, Set.mem_compl_iff, hA_def, Set.mem_iInter,
          not_forall] at hq
        obtain ⟨j, hj⟩ := hq
        refine Set.mem_iUnion.2 ⟨j, fun hU => hj ?_⟩
        obtain ⟨l, hl, hql⟩ := Set.mem_iUnion₂.1 hU
        exact Set.mem_iUnion₂.2 ⟨l, hl, ball_subset_closedBall hql⟩
    _ ≤ ∑' j, (P ⊗ₘ κ m) (F m ⁻¹' (U j (L j))ᶜ) := measure_iUnion_le _
    _ ≤ ∑' j, (ε' j : ℝ≥0∞) := ENNReal.tsum_le_tsum fun j => by
        rw [Measure.compProd_apply ((hF m) (hUo j (L j)).measurableSet.compl)]
        calc ∫⁻ ω, κ m ω (Prod.mk ω ⁻¹' (F m ⁻¹' (U j (L j))ᶜ)) ∂P
            ≤ ∫⁻ ω, (G j (L j))ᶜ.indicator 1 ω ∂P := lintegral_mono fun ω => by
              by_cases hω : ω ∈ G j (L j)
              · calc κ m ω (Prod.mk ω ⁻¹' (F m ⁻¹' (U j (L j))ᶜ)) = 0 := hω m
                  _ ≤ _ := bot_le
              · rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply]
                exact prob_le_one
          _ = P (G j (L j))ᶜ := lintegral_indicator_one (hGm j (L j)).compl
          _ ≤ ε' j := hLj j
    _ ≤ ε := hε'sum.le

end Abstract

/-! ### The laws of the interpolations -/

section Laws

/-- The interpolation `Ṽ_m(ω, r)` of the scaled phase potential is a measurable function of the
pair `(ω, r)`. -/
theorem measurable_scaledInterp (m : ℕ) :
    Measurable fun q : Config d × (Site d → UnitAddCircle) =>
      scaledInterp q.1 m (ballPhasePotential q.1 m q.2) :=
  measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => clusterBall q.1 0 m)
    (F := fun D q => interpMap D m fun x => phasePotential q.1 D q.2 x / (m : ℝ) ^ 2)
    (fun D => measurable_fst (measurableSet_clusterBall_eq 0 m D))
    fun D => (interpMap D m).continuous.measurable.comp
      (Measurable.of_eval fun x => (measurable_phasePotential_uncurry D x).div_const _)

/-- The law of the interpolation `Ṽ_m` under the annealed law at radius `m`. -/
noncomputable def interpLaw (p : unitInterval) (m : ℕ) :
    ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ) :=
  ⟨(annealedMeasure p m).map fun q => scaledInterp q.1 m (ballPhasePotential q.1 m q.2),
    inferInstance⟩

theorem interpLaw_apply {p : unitInterval} {m : ℕ} {A : Set C(closedBall (0 : Space d) 1, ℝ)}
    (hA : MeasurableSet A) :
    (interpLaw (d := d) p m : Measure C(closedBall (0 : Space d) 1, ℝ)) A =
      annealedMeasure p m {q | scaledInterp q.1 m (ballPhasePotential q.1 m q.2) ∈ A} :=
  Measure.map_apply (measurable_scaledInterp m) hA

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Tightness of the laws of the interpolations.** -/
theorem isTightMeasureSet_interpLaw :
    IsTightMeasureSet {((μ : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)) :
      Measure C(closedBall (0 : Space d) 1, ℝ)) | μ ∈ Set.range (interpLaw p)} := by
  have h := isTightMeasureSet_range_map_compProd (P := percolation d p)
    (κ := fun m => phaseKernel 0 (m + 1))
    (F := fun m q => scaledInterp q.1 m (ballPhasePotential q.1 m q.2)) measurable_scaledInterp
    (by
      filter_upwards [hgreen, hdens] with ω hg hd' m r
      exact exists_subseq_tendsto_scaledInterp_of_seq hd hθ hκ hg hd' m r)
  convert h using 1
  ext μ
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨interpLaw p m, ⟨m, rfl⟩, rfl⟩

/-- **Weakly convergent subsequences** (Prokhorov). Every sequence of laws of the
interpolations has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_interpLaw (m : ℕ → ℕ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ),
      Tendsto (fun k => interpLaw p (m (ψ k))) atTop (𝓝 Q) := by
  have hK := isCompact_closure_of_isTightMeasureSet
    (isTightMeasureSet_interpLaw hd hθ hκ hgreen hdens)
  obtain ⟨Q, -, ψ, hψ, hQ⟩ := hK.tendsto_subseq (x := fun k => interpLaw p (m k))
    fun k => subset_closure ⟨m k, rfl⟩
  exact ⟨ψ, hψ, Q, hQ⟩

/-- **Tightness of the pairs.** For every `ε > 0` there is a compact set `𝒦` of pairs of a
continuous function and a finite measure on the closed unit ball such that, for every `m`, the
annealed probability that `(Ṽ_m, μ_m) ∉ 𝒦` is at most `ε`. -/
theorem exists_isCompact_prod_scaledHeights {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (C(closedBall (0 : Space d) 1, ℝ) × FiniteMeasure (closedBall (0 : Space d) 1)),
      IsCompact K ∧ ∀ m, annealedMeasure p m
        {q | (scaledInterp q.1 m (ballPhasePotential q.1 m q.2),
          scaledHeights q.1 m (ballPhasePotential q.1 m q.2)) ∉ K} ≤ ε := by
  obtain ⟨A, hA, hAμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
    (isTightMeasureSet_interpLaw hd hθ hκ hgreen hdens) ε hε
  refine ⟨A ×ˢ {μ | μ.mass ≤ Real.toNNReal (5 ^ d * (2 * d))},
    hA.prod (isCompact_setOfPred_mass_le _), fun m => ?_⟩
  refine le_trans (measure_mono fun q hq => ?_) ((interpLaw_apply hA.isClosed.measurableSet.compl
    (p := p) (m := m)).symm.le.trans (hAμ _ ⟨interpLaw p m, ⟨m, rfl⟩, rfl⟩))
  refine fun hqA => hq ⟨hqA, ?_⟩
  exact scaledHeights_mass_le (by positivity) fun x hx =>
    (le_abs_self _).trans (abs_laplacian_phasePotential_le q.1 _ q.2 hx)

end Laws

end SandpileBall
