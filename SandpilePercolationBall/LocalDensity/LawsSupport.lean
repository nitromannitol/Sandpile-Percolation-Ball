import SandpilePercolationBall.LocalDensity.LawsTight

/-!
# Interpolation error and the support of limit laws

Assume `d ≥ 2`, `θ, κ > 0`, and that the Green function input with the conductivity `θ κ` and the
density input with the density `θ` hold almost surely.

**Theorem** (`tendsto_interp_error`). For every `ε > 0`, the annealed probability that
`max_{x ∈ D_m} |Ṽ_m(x / m) - v_m(x) / m²| > ε` tends to `0`. This follows from the uniform
interpolation error for each good configuration by dominated convergence.

**Theorem** (`ae_mem_limitProfiles_of_tendsto`). Every weak limit `Q` of the laws of the
interpolations `Ṽ_{m_k}`, `m_k → ∞`, is concentrated on the limit profiles: continuous functions
`W` on the closed unit ball, vanishing on the unit sphere, with `θ κ ΔW = -f` weakly in the unit
ball for a measurable `0 ≤ f ≤ (2d - 1) θ`. Indeed, under the phase law `L r = 0` in `𝕋` on `D_m`
almost surely, so for every `δ > 0` the annealed probability that `Ṽ_m` lies in the open
`δ`-thickening of the (closed) set of limit profiles tends to `1`; by the portmanteau theorem
`Q` gives full mass to the closed `δ`-thickening, and the intersection of these thickenings is
the set of limit profiles.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The event that the interpolation error exceeds `ε` at some site of `D_m` is measurable. -/
theorem measurableSet_interpError (m : ℕ) (ε : ℝ) :
    MeasurableSet {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
      ε < |extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
          ((m : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 m q.2 x / (m : ℝ) ^ 2|} := by
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => clusterBall q.1 0 m)
    (F := fun D q => ∃ x ∈ D, ε < |extendBall
      (interpMap D m fun y => phasePotential q.1 D q.2 y / (m : ℝ) ^ 2)
        ((m : ℝ)⁻¹ • toEuclidean x) - phasePotential q.1 D q.2 x / (m : ℝ) ^ 2|)
    (fun D => measurable_fst (measurableSet_clusterBall_eq 0 m D)) fun D => ?_)
  have hV : Measurable fun q : Config d × (Site d → UnitAddCircle) =>
      interpMap D m fun y => phasePotential q.1 D q.2 y / (m : ℝ) ^ 2 :=
    (interpMap D m).continuous.measurable.comp
      (Measurable.of_eval fun x => (measurable_phasePotential_uncurry D x).div_const _)
  refine Measurable.exists fun x => measurable_const.and (measurableSet_setOfPred.1 ?_)
  refine measurableSet_lt measurable_const (continuous_abs.measurable.comp (Measurable.sub ?_
    ((measurable_phasePotential_uncurry D x).div_const _)))
  exact (continuous_eval_const (ballRetraction ((m : ℝ)⁻¹ • toEuclidean x))).measurable.comp hV

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **The interpolation error tends to zero in annealed probability.** For every `ε > 0`, the
annealed probability that `|Ṽ_m(x / m) - v_m(x) / m²| > ε` at some site `x ∈ D_m` tends to `0`. -/
theorem tendsto_interp_error {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => annealedMeasure p m
      {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
        ε < |extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
          ((m : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 m q.2 x / (m : ℝ) ^ 2|})
      atTop (𝓝 0) := by
  refine tendsto_annealedMeasure_of_ae (fun m => measurableSet_interpError m ε) ?_
  filter_upwards [hgreen, hdens] with ω hg hd'
  filter_upwards [eventually_forall_abs_scaledInterp_sub_le hd hθ hκ hg hd' hε] with m hm
  refine ae_of_all _ fun r hr => ?_
  obtain ⟨x, hx, hlt⟩ := hr
  exact (hm r x hx).not_gt hlt

/-- **Limit laws are concentrated on the limit profiles.** If the laws of the interpolations
`Ṽ_{m_k}` converge weakly to `Q` along radii `m_k → ∞`, then `Q`-almost every `W` is a limit
profile. -/
theorem ae_mem_limitProfiles_of_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)}
    (hQ : Tendsto (fun k => interpLaw p (m k)) atTop (𝓝 Q)) :
    ∀ᵐ W ∂(Q : Measure C(closedBall (0 : Space d) 1, ℝ)), W ∈ limitProfiles d θ κ := by
  set G := limitProfiles d θ κ
  have hGc : IsClosed G := isClosed_limitProfiles d θ κ
  have hF : ∀ n : ℕ, (Q : Measure _) (cthickening (1 / ((n : ℝ) + 1)) G) = 1 := by
    intro n
    set δ : ℝ := 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    set U := thickening δ G
    have hU : IsOpen U := isOpen_thickening
    set E : ℕ → Set (Config d × (Site d → UnitAddCircle)) :=
      fun m => {q | scaledInterp q.1 m (ballPhasePotential q.1 m q.2) ∉ U}
    have hE : ∀ m, MeasurableSet (E m) := fun m =>
      (measurable_scaledInterp m) hU.measurableSet.compl
    have h₀ : Tendsto (fun m => annealedMeasure p m (E m)) atTop (𝓝 0) := by
      refine tendsto_annealedMeasure_of_ae_forall hE ?_
      filter_upwards [hgreen, hdens] with ω hg hd'
      filter_upwards [eventually_scaledInterp_mem_of_isOpen hd hθ hκ hg hd' hU
        (self_subset_thickening hδ G)] with m hm r hr hrU
      exact hrU (hm r hr)
    have hlow : ∀ k, 1 - annealedMeasure p (m k) (E (m k)) ≤
        (interpLaw (d := d) p (m k) : Measure _) (cthickening δ G) := fun k => by
      have e : (interpLaw (d := d) p (m k) : Measure _) Uᶜ = annealedMeasure p (m k) (E (m k)) :=
        interpLaw_apply hU.measurableSet.compl
      rw [← e, tsub_le_iff_right]
      calc (1 : ℝ≥0∞) = (interpLaw (d := d) p (m k) : Measure _) U +
            (interpLaw (d := d) p (m k) : Measure _) Uᶜ :=
            ((measure_add_measure_compl hU.measurableSet).trans measure_univ).symm
        _ ≤ _ := add_le_add_left (measure_mono (thickening_subset_cthickening δ G)) _
    have h₁ : Tendsto (fun k => (interpLaw (d := d) p (m k) : Measure _) (cthickening δ G)) atTop
        (𝓝 1) := by
      have h₄ := ENNReal.Tendsto.sub tendsto_const_nhds (h₀.comp hm)
        (Or.inl ENNReal.one_ne_top)
      rw [tsub_zero] at h₄
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h₄ tendsto_const_nhds hlow
        fun k => prob_le_one
    have h₂ := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ
      (isClosed_cthickening (δ := δ) (E := G))
    rw [h₁.limsup_eq] at h₂
    exact le_antisymm prob_le_one h₂
  have hsub : (⋂ n : ℕ, cthickening (1 / ((n : ℝ) + 1)) G) ⊆ G := by
    intro X hX
    rw [← hGc.closure_eq, mem_closure_iff_infEDist_zero]
    have htend : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' htend fun n =>
      mem_cthickening_iff.1 (Set.mem_iInter.1 hX n))
  have hae : ∀ n : ℕ, ∀ᵐ W ∂(Q : Measure _), W ∈ cthickening (1 / ((n : ℝ) + 1)) G :=
    fun n => mem_ae_iff.2 ((prob_compl_eq_zero_iff isClosed_cthickening.measurableSet).2 (hF n))
  filter_upwards [ae_all_iff.2 hae] with W hW
  exact hsub (Set.mem_iInter.2 hW)

end SandpileBall
