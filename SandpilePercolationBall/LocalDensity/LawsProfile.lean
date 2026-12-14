import SandpilePercolationBall.Continuum.CellLemmaCompact
import SandpilePercolationBall.Continuum.LatticeCompactness
import SandpilePercolationBall.Lifts.ForcingLimitClosed
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# The set of limit profiles is closed

Let `B̄₁` be the closed unit ball of `ℝᵈ` and `B₁` the open one. For `θ, κ ∈ ℝ`, the *limit
profiles* (`limitProfiles d θ κ`) are the continuous functions `W` on `B̄₁` which vanish on the
unit sphere and solve `θ κ ΔW = -f` weakly in `B₁` (for the extension `extendBall W` of `W` to
`ℝᵈ`), for some measurable `f` with `0 ≤ f ≤ (2 d - 1) θ`.

## Main results

* `exists_density_of_integral_le`: a finite measure `ν` carried by a compact set `K` with
  `∫ φ dν ≤ C ∫ φ dX` for all continuous, compactly supported `φ ≥ 0` has a measurable density
  `f` with `0 ≤ f ≤ C` everywhere and `f = 0` outside `K`.
* `isClosed_limitProfiles`: the limit profiles form a closed set for uniform convergence.

## Proof

For a compact `K'` and `r > 0`, the thickened indicator `φ` of `K'` is continuous, compactly
supported, with values in `[0, 1]`, equal to `1` on `K'` and to `0` off `cthickening r K'`, so
`ν K' ≤ ∫ φ dν ≤ C ∫ φ ≤ C vol(cthickening r K')`; letting `r → 0` gives `ν K' ≤ C vol(K')`, and
inner regularity gives `ν ≤ C vol`. The Radon–Nikodym derivative of `ν`, truncated at `C` and
restricted to `K`, is the density.

Let `W_k → W` uniformly with `W_k` limit profiles, with densities `f_k`. The finite measures
`μ_k = 1_{B̄₁} f_k dX` have mass at most `(2 d - 1) θ vol(B̄₁)` and are carried by `B̄₁`, so they
lie in a compact set of finite measures (Prokhorov) and have a cluster point `μ`. Integration
against a bounded continuous function is continuous on finite measures. For a smooth `φ` with
compact support in `B₁`, `∫ φ dμ_k = -∫ W_k θ κ Δφ → -∫ W θ κ Δφ`, hence `∫ φ dμ = -∫ W θ κ Δφ`;
and for continuous compactly supported `φ ≥ 0`, `∫ φ dμ_k ≤ (2 d - 1) θ ∫ φ`, a closed condition,
hence `∫ φ dμ ≤ (2 d - 1) θ ∫ φ`. The density `f` of `μ` then solves `θ κ ΔW = -f` in `B₁`. The
boundary condition passes to the limit pointwise.
-/

open MeasureTheory Filter Topology Metric Set Laplacian
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SandpileBall

variable {d : ℕ}

section Density

variable {ν : Measure (Space d)} [IsFiniteMeasure ν] {C : ℝ}

/-- A finite measure with `∫ φ dν ≤ C ∫ φ dX` for all continuous, compactly supported `φ ≥ 0`
gives mass at most `C · vol(K)` to every compact set `K`. -/
theorem measure_le_ofReal_mul_volume_of_integral_le (hC : 0 ≤ C)
    (hle : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → (∀ X, 0 ≤ φ X) →
      ∫ X, φ X ∂ν ≤ C * ∫ X, φ X) {K : Set (Space d)} (hK : IsCompact K) :
    ν K ≤ ENNReal.ofReal C * volume K := by
  have key : ∀ r > 0, ν.real K ≤ C * volume.real (cthickening r K) := by
    intro r hr
    set φ : Space d → ℝ := fun X => (thickenedIndicator hr K X : ℝ) with hφ_def
    have hφc : Continuous φ := NNReal.continuous_coe.comp (thickenedIndicator hr K).continuous
    have hφ0 : ∀ X, 0 ≤ φ X := fun X => NNReal.coe_nonneg _
    have hφ1 : ∀ X, φ X ≤ 1 := fun X => by
      simp only [hφ_def]
      exact_mod_cast thickenedIndicator_le_one hr K X
    have hφs : ∀ X ∉ cthickening r K, φ X = 0 := fun X hX => by
      simp only [hφ_def]
      rw [thickenedIndicator_zero hr K fun h => hX (thickening_subset_cthickening _ _ h),
        NNReal.coe_zero]
    have hφcs : HasCompactSupport φ := HasCompactSupport.intro hK.cthickening hφs
    have hfin : volume (cthickening r K) ≠ ∞ := hK.cthickening.measure_lt_top.ne
    have hmeas : MeasurableSet (cthickening r K) := isClosed_cthickening.measurableSet
    have h1 : ν.real K ≤ ∫ X, φ X ∂ν := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hK.measurableSet)
        (hφc.integrable_of_hasCompactSupport hφcs) fun X => ?_
      by_cases hX : X ∈ K
      · rw [indicator_of_mem hX, hφ_def]
        simp only [thickenedIndicator_one hr K hX, NNReal.coe_one, Pi.one_apply, le_refl]
      · simp [hX, hφ0 X]
    have h2 : ∫ X, φ X ≤ volume.real (cthickening r K) := by
      rw [← integral_indicator_one hmeas]
      refine integral_mono_of_nonneg (ae_of_all _ hφ0)
        ((integrableOn_const hfin).integrable_indicator hmeas) (ae_of_all _ fun X => ?_)
      by_cases hX : X ∈ cthickening r K
      · simpa [hX] using hφ1 X
      · simp [hX, hφs X hX]
    exact h1.trans ((hle φ hφc hφcs hφ0).trans (mul_le_mul_of_nonneg_left h2 hC))
  have hlim : Tendsto (fun r => C * volume.real (cthickening r K)) (𝓝[>] 0)
      (𝓝 (C * volume.real K)) :=
    (((ENNReal.tendsto_toReal hK.measure_lt_top.ne).comp
      (tendsto_measure_cthickening_of_isCompact hK)).mono_left nhdsWithin_le_nhds).const_mul C
  have hreal : ν.real K ≤ C * volume.real K :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  calc ν K = ENNReal.ofReal (ν.real K) := (ENNReal.ofReal_toReal (measure_ne_top ν K)).symm
    _ ≤ ENNReal.ofReal (C * volume.real K) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal C * volume K := by
        rw [ENNReal.ofReal_mul hC, measureReal_def,
          ENNReal.ofReal_toReal (hK.measure_lt_top (μ := volume)).ne]

/-- **Densities of measures dominated by Lebesgue measure.** A finite measure `ν` carried by a
compact set `K`, with `∫ φ dν ≤ C ∫ φ dX` for every continuous, compactly supported `φ ≥ 0`, has a
measurable density `f` with `0 ≤ f ≤ C` everywhere and `f = 0` outside `K`:
`∫ φ dν = ∫ φ f dX` for every bounded continuous `φ`. -/
theorem exists_density_of_integral_le (hC : 0 ≤ C) {K : Set (Space d)} (hK : IsCompact K)
    (hνK : ν Kᶜ = 0)
    (hle : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → (∀ X, 0 ≤ φ X) →
      ∫ X, φ X ∂ν ≤ C * ∫ X, φ X) :
    ∃ f : Space d → ℝ, Measurable f ∧ (∀ X, 0 ≤ f X) ∧ (∀ X, f X ≤ C) ∧ (∀ X ∉ K, f X = 0) ∧
      ∀ φ : Space d →ᵇ ℝ, ∫ X, φ X ∂ν = ∫ X, φ X * f X := by
  have hle' : ν ≤ ENNReal.ofReal C • volume := by
    refine Measure.le_iff.2 fun s hs => ?_
    rw [hs.measure_eq_iSup_isCompact ν, Measure.smul_apply, smul_eq_mul]
    refine iSup₂_le fun K' hK's => iSup_le fun hK' => ?_
    exact (measure_le_ofReal_mul_volume_of_integral_le hC hle hK').trans
      (mul_le_mul_right (measure_mono hK's) _)
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le_smul hle'
  set ρ := ν.rnDeriv volume
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hρC : ∀ᵐ X ∂volume, ρ X ≤ ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρm fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact Measure.le_iff'.1 hle' s
  have hρ0 : ∀ᵐ X ∂volume, X ∉ K → ρ X = 0 := by
    have h : ∫⁻ X in Kᶜ, ρ X = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hνK]
    rw [lintegral_eq_zero_iff hρm] at h
    exact ((ae_restrict_iff' hK.measurableSet.compl).1 h).mono fun X hX hXK => hX hXK
  refine ⟨K.indicator fun X => min (ρ X).toReal C,
    (hρm.ennreal_toReal.min measurable_const).indicator hK.measurableSet,
    fun X => indicator_nonneg (fun X _ => le_min ENNReal.toReal_nonneg hC) X, fun X => ?_,
    fun X hX => indicator_of_notMem hX _, fun φ => ?_⟩
  · by_cases hX : X ∈ K
    · rw [indicator_of_mem hX]
      exact min_le_right _ _
    · rw [indicator_of_notMem hX]
      exact hC
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
    rw [integral_withDensity_eq_integral_toReal_smul hρm (Measure.rnDeriv_lt_top _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hρC, hρ0] with X hXC hX0
    by_cases hX : X ∈ K
    · rw [smul_eq_mul, mul_comm, indicator_of_mem hX,
        min_eq_left (ENNReal.toReal_le_of_le_ofReal hC hXC)]
    · rw [hX0 hX, indicator_of_notMem hX]
      simp

end Density

/-- The limit profiles: continuous functions `W` on the closed unit ball which vanish on the unit
sphere and solve `θ κ ΔW = -f` weakly in the open unit ball, for a measurable `f` with
`0 ≤ f ≤ (2 d - 1) θ`. -/
def limitProfiles (d : ℕ) (θ κ : ℝ) : Set C(closedBall (0 : Space d) 1, ℝ) :=
  {W | (∀ X : closedBall (0 : Space d) 1, ‖(X : Space d)‖ = 1 → W X = 0) ∧
    ∃ f : Space d → ℝ, Measurable f ∧ (∀ X, 0 ≤ f X) ∧ (∀ X, f X ≤ (2 * d - 1) * θ) ∧
      IsWeakLaplacianEqOn (θ * κ) (extendBall W) (fun X => -f X) (ball 0 1)}

/-- For a measurable `g` with `0 ≤ g ≤ M`, the measure `1_{B̄₁} g dX` is a finite measure of mass
at most `M · vol(B̄₁)`, carried by the closed unit ball `B̄₁`. -/
theorem exists_finiteMeasure_closedBall_density {M : ℝ} {g : Space d → ℝ} (hgm : Measurable g)
    (hg0 : ∀ X, 0 ≤ g X) (hgM : ∀ X, g X ≤ M) :
    ∃ μ : FiniteMeasure (Space d),
      μ.mass ≤ (M * volume.real (closedBall (0 : Space d) 1)).toNNReal ∧
      μ (closedBall (0 : Space d) 1)ᶜ = 0 ∧
      ∀ φ : Space d → ℝ, ∫ X, φ X ∂(μ : Measure (Space d)) =
        ∫ X in closedBall (0 : Space d) 1, g X * φ X := by
  set B := closedBall (0 : Space d) 1 with hB_def
  have hM : 0 ≤ M := (hg0 0).trans (hgM 0)
  have hB : volume B < ∞ := measure_closedBall_lt_top
  set m := (volume.restrict B).withDensity fun X => ENNReal.ofReal (g X) with hm_def
  have hmB : m univ ≤ ENNReal.ofReal M * volume B := by
    rw [hm_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ X in B, ENNReal.ofReal (g X) ≤ ∫⁻ _ in B, ENNReal.ofReal M :=
          lintegral_mono fun X => ENNReal.ofReal_le_ofReal (hgM X)
      _ = ENNReal.ofReal M * volume B := setLIntegral_const _ _
  have : IsFiniteMeasure m := ⟨hmB.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)⟩
  refine ⟨⟨m, inferInstance⟩, ?_, ?_, fun φ => ?_⟩
  · rw [← ENNReal.coe_le_coe]
    refine (FiniteMeasure.ennreal_mass (μ := ⟨m, inferInstance⟩)).trans_le
      (hmB.trans (le_of_eq ?_))
    change _ = ENNReal.ofReal _
    rw [ENNReal.ofReal_mul hM, measureReal_def, ENNReal.ofReal_toReal hB.ne]
  · refine (FiniteMeasure.null_iff_toMeasure_null _ _).2 ?_
    refine withDensity_absolutelyContinuous _ _ ?_
    rw [Measure.restrict_apply isClosed_closedBall.measurableSet.compl, compl_inter_self,
      measure_empty]
  · change ∫ X, φ X ∂m = _
    rw [hm_def, integral_withDensity_eq_integral_toReal_smul hgm.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun X => ?_)
    simp only [ENNReal.toReal_ofReal (hg0 X), smul_eq_mul]

/-- **The limit profiles form a closed set** for uniform convergence. -/
theorem isClosed_limitProfiles (d : ℕ) (θ κ : ℝ) : IsClosed (limitProfiles d θ κ) := by
  refine isClosed_of_closure_subset fun W hW => ?_
  obtain ⟨Wk, hWk, hlim⟩ := mem_closure_iff_seq_limit.1 hW
  choose hsph f hfm hf0 hfM hweak using hWk
  set M : ℝ := (2 * d - 1) * θ with hM_def
  have hM : 0 ≤ M := (hf0 0 0).trans (hfM 0 0)
  refine ⟨fun X hX => ?_, ?_⟩
  · refine tendsto_nhds_unique (((continuous_eval_const X).tendsto W).comp hlim) ?_
    simp only [Function.comp_def, hsph _ X hX]
    exact tendsto_const_nhds
  choose μk hμmass hμsupp hμint using
    fun k => exists_finiteMeasure_closedBall_density (hfm k) (hf0 k) (hfM k)
  have hS : IsCompact
      {μ : FiniteMeasure (Space d) |
        μ.mass ≤ (M * volume.real (closedBall (0 : Space d) 1)).toNNReal ∧
          μ (closedBall (0 : Space d) 1)ᶜ = 0} :=
    isCompact_setOfPred_finiteMeasure_le_of_isCompact _ (isCompact_closedBall _ _)
  obtain ⟨μ, hμS, hμ⟩ := hS.exists_clusterPt (f := map μk atTop)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun k => ⟨hμmass k, hμsupp k⟩)))
  have hclus : ∀ φ : Space d →ᵇ ℝ, MapClusterPt (∫ X, φ X ∂(μ : Measure (Space d))) atTop
      (fun k => ∫ X, φ X ∂(μk k : Measure (Space d))) := fun φ =>
    MapClusterPt.continuousAt_comp
      (FiniteMeasure.continuous_integral_boundedContinuousFunction φ).continuousAt hμ
  have hlimit : ∀ (φ : Space d →ᵇ ℝ) (L : ℝ),
      Tendsto (fun k => ∫ X, φ X ∂(μk k : Measure (Space d))) atTop (𝓝 L) →
      ∫ X, φ X ∂(μ : Measure (Space d)) = L := fun φ L h =>
    eq_of_nhds_neBot (ClusterPt.mono (hclus φ) h)
  have hbound : ∀ (φ : Space d →ᵇ ℝ) (c : ℝ),
      (∀ k, ∫ X, φ X ∂(μk k : Measure (Space d)) ≤ c) →
      ∫ X, φ X ∂(μ : Measure (Space d)) ≤ c := fun φ c h => by
    have hmap : map (fun k => ∫ X, φ X ∂(μk k : Measure (Space d))) atTop ≤ 𝓟 (Iic c) :=
      le_principal_iff.2 (mem_map.2 (Eventually.of_forall h))
    have hc := mem_closure_iff_clusterPt.2 (ClusterPt.mono (hclus φ) hmap)
    rwa [closure_Iic] at hc
  have hle : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → (∀ X, 0 ≤ φ X) →
      ∫ X, φ X ∂(μ : Measure (Space d)) ≤ M * ∫ X, φ X := by
    intro φ hφ hφc hφ0
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
    have hφi : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
    refine hbound (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC) _ fun k => ?_
    change ∫ X, φ X ∂(μk k : Measure (Space d)) ≤ _
    rw [hμint k]
    calc ∫ X in closedBall (0 : Space d) 1, f k X * φ X
          ≤ ∫ X in closedBall (0 : Space d) 1, M * φ X :=
          integral_mono_of_nonneg (ae_of_all _ fun X => mul_nonneg (hf0 k X) (hφ0 X))
            (hφi.integrableOn.const_mul M)
            (ae_of_all _ fun X => mul_le_mul_of_nonneg_right (hfM k X) (hφ0 X))
      _ = M * ∫ X in closedBall (0 : Space d) 1, φ X := integral_const_mul _ _
      _ ≤ M * ∫ X, φ X :=
          mul_le_mul_of_nonneg_left (setIntegral_le_integral hφi (ae_of_all _ hφ0)) hM
  obtain ⟨g, hgm, hg0, hgM, -, hg⟩ := exists_density_of_integral_le (ν := (μ : Measure (Space d)))
    hM (isCompact_closedBall 0 1) ((FiniteMeasure.null_iff_toMeasure_null _ _).1 hμS.2) hle
  refine ⟨g, hgm, hg0, hgM, fun φ hφ hφc hφO => ?_⟩
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  set ψ : Space d → ℝ := fun X => θ * κ * Δ φ X with hψ_def
  have hψ : Continuous ψ := continuous_const.mul (continuous_laplacian hφ2)
  have hψc : HasCompactSupport ψ := (hasCompactSupport_laplacian hφc).mul_left
  have hconv : Tendsto (fun k => ∫ X, extendBall (Wk k) X * ψ X) atTop
      (𝓝 (∫ X, extendBall W X * ψ X)) := by
    refine tendsto_integral_mul_of_tendsto (O := univ)
      (Eventually.of_forall fun k => (continuous_extendBall _).continuousOn)
      (continuous_extendBall W).continuousOn (fun K _ _ ε hε => ?_) hψ hψc (subset_univ _)
    exact (Metric.tendsto_nhds.1 hlim ε hε).mono fun k hk X _ =>
      (abs_extendBall_sub_le _ _ X).trans hk.le
  have hkeq : ∀ k, ∫ X, φ X ∂(μk k : Measure (Space d)) = -∫ X, extendBall (Wk k) X * ψ X := by
    intro k
    have h : ∫ X, extendBall (Wk k) X * ψ X = ∫ X, -f k X * φ X := hweak k φ hφ hφc hφO
    rw [hμint k, setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_, h]
    · simp only [neg_mul, integral_neg, neg_neg]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hX (ball_subset_closedBall (hφO h)),
        mul_zero]
  obtain ⟨C, hC⟩ := hφ2.continuous.bounded_above_of_compact_support hφc
  set φb := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ2.continuous C hC with hφb_def
  have h1 : ∫ X, φ X ∂(μ : Measure (Space d)) = -∫ X, extendBall W X * ψ X :=
    hlimit φb _ (hconv.neg.congr fun k => (hkeq k).symm)
  have h2 : ∫ X, φ X ∂(μ : Measure (Space d)) = ∫ X, φ X * g X := hg φb
  change ∫ X, extendBall W X * ψ X = ∫ X, -g X * φ X
  simp only [neg_mul, integral_neg, mul_comm (g _)]
  linarith

end SandpileBall
