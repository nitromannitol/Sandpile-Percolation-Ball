import SandpilePercolationBall.LocalDensity.ForcingLower
import SandpilePercolationBall.LocalDensity.LawsSupport

/-!
# Scaled limits of phase potentials have forcing at least half the density

Assume `d ≥ 2`, `θ, κ > 0`, and that the Green function input with the conductivity `θ κ` and the
density input with the density `θ` hold. Let `D_m = V ∩ B_m(0)` and `v_m(r) = v_{D_m}(r)`.

**Theorem** (`exists_subseq_tendsto_scaledInterp_mem_limitProfilesLower`). For radii `m_k → ∞`
and phases `r_k` with `L r_k = 0` in `𝕋` on `D_{m_k}`, along a subsequence the interpolations
`Ṽ_{m_k}(r_k)` converge uniformly to a limit profile whose forcing `f` satisfies moreover
`f ≥ θ / 2` almost everywhere in the unit ball.

The scaled charges `μ_k = m_k^{-d} ∑_{x ∈ D_{m_k}} L v_{m_k}(x) δ_{x / m_k}` converge weakly along
a subsequence to `f dX`, and `θ κ ΔW = -f` weakly in the unit ball, as for `limitProfiles`. The
Laplacian `L v_m` is an integer valued function, burnable on `D_m`. Let `0 < r' < r < s` with
`B̄_s(c)` in the unit ball and `φ` a cut-off equal to one on `B̄_r(c)` and vanishing off
`B_s(c)`. The sites `x ∈ V` with `x / m ∈ B_r(c)` lie in `D_m`, and the burnable bound
(`eventually_sum_ge_of_isBurnable`) gives eventually
`2 m^{-d} ∑ L v_m ≥ θ (2d |B_{r'}(c)| - (2d - 1) |B_r(c)|) - ε` over them. Since `L v_m ≥ 0`
and `0 ≤ φ ≤ 1`, the pairing of `μ_k` with `φ` is at least that sum, so
`∫_{B_s(c)} f ≥ ∫ φ f ≥ θ (2d |B_{r'}(c)| - (2d - 1) |B_r(c)|) / 2`, and
`ae_le_of_forall_le_setIntegral_ball` gives `f ≥ θ / 2` almost everywhere in the unit ball.

**Theorem** (`eventually_scaledInterp_mem_of_limitProfilesLower_subset`). For every open `U`
containing `limitProfilesLower d θ κ`, for all large `m`, `Ṽ_m(r) ∈ U` for every phase `r` with
`L r = 0` in `𝕋` on `D_m`.

**Theorem** (`ae_mem_limitProfilesLower_of_tendsto`). If the Green function and density inputs
hold almost surely, every weak limit `Q` of the laws of `Ṽ_{m_k}`, `m_k → ∞`, is concentrated on
`limitProfilesLower d θ κ`: under the phase law `L r = 0` on `D_m` almost surely, so the annealed
probability that `Ṽ_m` lies in the open `δ`-thickening of this closed set tends to one, and the
portmanteau theorem concludes.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

section Configuration

variable (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ) {ω : Config d}
  (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Scaled limits are limit profiles with the lower bound.** For radii `m_k → ∞` and phases
`r_k` with `L r_k = 0` in `𝕋` on `D_{m_k}`, along a subsequence the interpolations `Ṽ_{m_k}(r_k)`
converge uniformly on the closed unit ball to a limit profile whose forcing is at least `θ / 2`
almost everywhere in the unit ball. -/
theorem exists_subseq_tendsto_scaledInterp_mem_limitProfilesLower {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) (r : ℕ → Site d → UnitAddCircle)
    (hr : ∀ k, ∀ x ∈ clusterBall ω 0 (m k), laplacian ω (r k) x = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W ∈ limitProfilesLower d θ κ,
      Tendsto (fun k => scaledInterp ω (m (φ k)) (ballPhasePotential ω (m (φ k)) (r (φ k))))
        atTop (𝓝 W) := by
  obtain ⟨ι, hι, W, hWc, hW0, hconv, hlim⟩ :=
    exists_subseq_tendsto_scaledInterp hd hθ hκ hgreen hdens hm r
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hM : (0 : ℝ) ≤ 2 * d - 1 := by linarith
  have hl : Tendsto (fun k => (m (ι k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hm.comp hι.tendsto_atTop)
  -- the Laplacians are integer valued, stable and burnable on `D_m`
  choose s hs _ hburn using fun k =>
    exists_laplacian_phasePotential (coe_clusterBall_subset (ω := ω) 0 (m k : ℝ)) (hr k)
  have hIcc : ∀ k, ∀ x ∈ clusterBall ω 0 (m (ι k)),
      0 ≤ laplacian ω (ballPhasePotential ω (m (ι k)) (r (ι k))) x ∧
        laplacian ω (ballPhasePotential ω (m (ι k)) (r (ι k))) x ≤ 2 * d - 1 :=
    fun k _ hx => laplacian_phasePotential_mem_Icc (coe_clusterBall_subset 0 _) (hr (ι k)) hx
  -- the scaled charges
  set F : ℕ → Site d → ℝ := fun k y => if y ∈ clusterBall ω 0 (m (ι k)) then
    laplacian ω (ballPhasePotential ω (m (ι k)) (r (ι k))) y else 0 with hF_def
  have hF0 : ∀ k y, 0 ≤ F k y := fun k y => by
    by_cases hy : y ∈ clusterBall ω 0 (m (ι k))
    · simp only [hF_def, hy, ↓reduceIte]
      exact (hIcc k y hy).1
    · simp only [hF_def, hy, ↓reduceIte, le_refl]
  have hFM : ∀ k y, F k y ≤ 2 * d - 1 := fun k y => by
    by_cases hy : y ∈ clusterBall ω 0 (m (ι k))
    · simp only [hF_def, hy, ↓reduceIte]
      exact (hIcc k y hy).2
    · simp only [hF_def, hy, ↓reduceIte]
      exact hM
  have hFs : ∀ k, Function.support (F k) ⊆
      {y | dist (toEuclidean y) (toEuclidean (0 : Site d)) ≤ 1 * (m (ι k) : ℝ)} :=
    fun k y hy => by
      by_cases hyD : y ∈ clusterBall ω 0 (m (ι k))
      · rw [Set.mem_ofPred_eq, one_mul]
        exact (mem_clusterBall.1 hyD).2.le
      · exact absurd (by simp only [hF_def, hyD, ↓reduceIte]) hy
  obtain ⟨ψ, hψ, ν, hν⟩ :=
    exists_subseq_tendsto_integral _ hl (fun _ => 0) 1 (2 * d - 1) F hF0 hFM hFs
  have hψt := hψ.tendsto_atTop
  have hlψ : Tendsto (fun j => (m (ι (ψ j)) : ℝ)) atTop atTop := hl.comp hψt
  have hνK : (ν : Measure (Space d)) (closedBall 0 1)ᶜ = 0 :=
    measure_compl_closedBall_eq_zero_of_tendsto (z := fun _ => 0) (f := fun j => F (ψ j))
      hlψ (fun j => hFs (ψ j)) hν
  -- domination by `(2d - 1) θ` times Lebesgue measure
  have hle : ∀ g : Space d → ℝ, Continuous g → HasCompactSupport g → (∀ X, 0 ≤ g X) →
      ∫ X, g X ∂(ν : Measure (Space d)) ≤ (2 * d - 1) * θ * ∫ X, g X := by
    intro g hg hgc hg0
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
    have h₁ := hν (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
    have hdensk : ∀ᶠ j in atTop,
        HasDensityAt ω θ 2 (densityConstant d 2) 0 (m (ι (ψ j)) : ℝ) := by
      obtain ⟨_, -, hK⟩ := hdens
      obtain ⟨T, -, -, hT⟩ := hK 2
      filter_upwards [hlψ.eventually_ge_atTop (T 0)] with j hj
      exact hT 0 _ hj
    have h₂ := (tendsto_inv_pow_mul_finsum_ite_mem_clusterBall hlψ hdensk g hg hgc).const_mul
      ((2 : ℝ) * d - 1)
    have hlim' := le_of_tendsto_of_tendsto' h₁ h₂ fun j =>
      scaledPairing_le_mul_finsum_ite (Nat.cast_nonneg _) hg0
        (fun y hy => by simp only [hF_def, hy, ↓reduceIte])
        (fun y hy => (hFM (ψ j) y).trans_eq' (by simp only [hF_def, hy, ↓reduceIte]))
    have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
    have hind : ∫ Y, g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y ≤ θ * ∫ Y, g Y := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun Y => mul_nonneg (hg0 Y)
        (Set.indicator_nonneg (fun _ _ => hθ.le) Y)) (hgi.const_mul θ) (ae_of_all _ fun Y => ?_)
      change g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y ≤ θ * g Y
      by_cases hY : Y ∈ ball (0 : Space d) 1
      · rw [Set.indicator_of_mem hY, mul_comm]
      · rw [Set.indicator_of_notMem hY, mul_zero]
        exact mul_nonneg hθ.le (hg0 Y)
    calc ∫ X, g X ∂(ν : Measure (Space d))
        ≤ (2 * d - 1) * ∫ Y, g Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y := hlim'
      _ ≤ (2 * d - 1) * (θ * ∫ Y, g Y) := mul_le_mul_of_nonneg_left hind hM
      _ = (2 * d - 1) * θ * ∫ X, g X := by ring
  obtain ⟨f, hfm, hf0, hfC, -, hfint⟩ := exists_density_of_integral_le (ν := (ν : Measure _))
    (mul_nonneg hM hθ.le) (isCompact_closedBall (0 : Space d) 1) hνK hle
  -- the weak equation
  have hweq : IsWeakLaplacianEqOn (θ * κ) W (fun X => -f X) (ball 0 1) := by
    refine isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput hd (mul_pos hθ hκ) hθ hgreen hdens
      hlψ isOpen_ball hWc.continuousOn hfm
      (fun _ _ _ => ⟨(2 * d - 1) * θ, fun X _ => by rw [abs_of_nonneg (hf0 X)]; exact hfC X⟩)
      (v := fun j => ballPhasePotential ω (m (ι (ψ j))) (r (ι (ψ j)))) ?_ ?_ ?_
    · intro K _ hK ε hε
      filter_upwards [hψt.eventually (hconv (ε / 2) (half_pos hε)),
        hlψ.eventually_gt_atTop 0] with j hj hRj x hxV hxK
      exact (hj x (mem_clusterBall_of_smul_mem_ball hRj hxV (hK hxK))).trans_lt
        (half_lt_self hε)
    · intro K _ hK
      refine ⟨2 * d, (hlψ.eventually_gt_atTop 0).mono fun j hRj x hxV hxK => ?_⟩
      exact abs_laplacian_phasePotential_le ω _ _
        (mem_clusterBall_of_smul_mem_ball hRj hxV (hK hxK))
    · intro g hg hgc hgU
      obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgc
      have h₁ := hν (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
      rw [hfint] at h₁
      refine h₁.congr' ?_
      filter_upwards [hlψ.eventually_gt_atTop 0] with j hRj
      exact scaledPairing_ite_eq hRj _ hgU
  -- the lower bound on balls
  have hlow : ∀ c r' r₁ s₁, 0 < r' → r' < r₁ → r₁ < s₁ → closedBall c s₁ ⊆ ball (0 : Space d) 1 →
      θ / 2 * (2 * d * volume.real (ball c r') - (2 * d - 1) * volume.real (ball c r₁)) ≤
        ∫ X in ball c s₁, f X := by
    intro c r' r₁ s₁ hr' hr'r hrs hcs
    obtain ⟨g, L, hgL, hg01, hg1, hg0⟩ := exists_lipschitzWith_cutoff c hrs
    have hgc : Continuous g := hgL.continuous
    have hgb : ∀ X, ‖g X‖ ≤ 1 := fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg01 X).1]
      exact (hg01 X).2
    have h₁ := hν (BoundedContinuousFunction.ofNormedAddCommGroup g hgc 1 hgb)
    rw [hfint] at h₁
    have hsub : ∀ j, 0 < (m (ι (ψ j)) : ℝ) →
        {x | x ∈ infiniteCluster ω ∧ (m (ι (ψ j)) : ℝ)⁻¹ • toEuclidean x ∈ ball c r₁} ⊆
          (clusterBall ω 0 (m (ι (ψ j))) : Set (Site d)) := fun j hRj x hx =>
      mem_clusterBall_of_smul_mem_ball hRj hx.1
        (hcs (ball_subset_closedBall (ball_subset_ball hrs.le hx.2)))
    have hburn' : ∀ᶠ j in atTop, IsBurnable ω (s (ι (ψ j)))
        {x | x ∈ infiniteCluster ω ∧ (m (ι (ψ j)) : ℝ)⁻¹ • toEuclidean x ∈ ball c r₁} :=
      (hlψ.eventually_gt_atTop 0).mono fun j hRj => (hburn (ι (ψ j))).mono (hsub j hRj)
    have hbound : θ / 2 * (2 * d * volume.real (ball c r') -
        (2 * d - 1) * volume.real (ball c r₁)) ≤ ∫ X, g X * f X := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hsum := eventually_sum_ge_of_isBurnable hdens (R := fun j => (m (ι (ψ j)) : ℝ))
        (s := fun j => s (ι (ψ j))) hlψ hr'r hburn' (mul_pos two_pos hε)
      have hge : ∀ᶠ j in atTop, θ / 2 * (2 * d * volume.real (ball c r') -
          (2 * d - 1) * volume.real (ball c r₁)) - ε ≤
            scaledPairing (m (ι (ψ j)) : ℝ) 0 (F (ψ j)) g := by
        filter_upwards [hsum, hlψ.eventually_gt_atTop 0] with j hj hRj
        have hfin := finite_setOf_mem_infiniteCluster_smul_mem_ball ω hRj c r₁
        have hsE : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧
            (m (ι (ψ j)) : ℝ)⁻¹ • toEuclidean x ∈ ball c r₁), (s (ι (ψ j)) x : ℝ) =
            ∑ x ∈ hfin.toFinset, (s (ι (ψ j)) x : ℝ) :=
          finsum_mem_eq_finite_toFinset_sum (fun x => (s (ι (ψ j)) x : ℝ)) hfin
        rw [hsE] at hj
        have hED : ∀ x ∈ hfin.toFinset, x ∈ clusterBall ω 0 (m (ι (ψ j))) := fun x hx =>
          hsub j hRj ((Set.Finite.mem_toFinset hfin).1 hx)
        have hEsub : hfin.toFinset ⊆ siteBall 0 (1 * (m (ι (ψ j)) : ℝ)) := fun x hx => by
          rw [mem_siteBall, one_mul]
          exact (mem_clusterBall.1 (hED x hx)).2.le
        have hFE : ∀ x ∈ hfin.toFinset,
            F (ψ j) x * g (scaledPos (m (ι (ψ j)) : ℝ) 0 x) = (s (ι (ψ j)) x : ℝ) := by
          intro x hx
          have hx' := (Set.Finite.mem_toFinset hfin).1 hx
          have hgx : g (scaledPos (m (ι (ψ j)) : ℝ) 0 x) = 1 := by
            rw [scaledPos, toEuclidean_zero, sub_zero]
            exact hg1 _ (ball_subset_closedBall hx'.2)
          rw [hgx, mul_one]
          simp only [hF_def, hED x hx, ↓reduceIte]
          exact hs (ι (ψ j)) x (hED x hx)
        rw [scaledPairing_eq_sum (hFs (ψ j)) g]
        have hP : 0 ≤ ((m (ι (ψ j)) : ℝ))⁻¹ ^ d := by positivity
        have hmono : ∑ x ∈ hfin.toFinset, (s (ι (ψ j)) x : ℝ) ≤
            ∑ y ∈ siteBall 0 (1 * (m (ι (ψ j)) : ℝ)),
              F (ψ j) y * g (scaledPos (m (ι (ψ j)) : ℝ) 0 y) := by
          rw [← Finset.sum_congr rfl hFE]
          exact Finset.sum_le_sum_of_subset_of_nonneg hEsub fun y _ _ =>
            mul_nonneg (hF0 (ψ j) y) (hg01 _).1
        have := mul_le_mul_of_nonneg_left hmono hP
        linarith
      exact sub_le_iff_le_add.1 (ge_of_tendsto h₁ hge)
    have hfi : IntegrableOn f (ball c s₁) :=
      Measure.integrableOn_of_bounded (M := (2 * d - 1) * θ) measure_ball_lt_top.ne
        hfm.aestronglyMeasurable
        (ae_of_all _ fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (hf0 X)]; exact hfC X)
    have hgfi : IntegrableOn (fun X => g X * f X) (ball c s₁) :=
      Measure.integrableOn_of_bounded (M := (2 * d - 1) * θ) measure_ball_lt_top.ne
        (hgc.measurable.mul hfm).aestronglyMeasurable (ae_of_all _ fun X => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg01 X).1 (hf0 X))]
          calc g X * f X ≤ 1 * f X := mul_le_mul_of_nonneg_right (hg01 X).2 (hf0 X)
            _ ≤ (2 * d - 1) * θ := by rw [one_mul]; exact hfC X)
    have hball : ∫ X, g X * f X ≤ ∫ X in ball c s₁, f X := by
      have e : ∫ X, g X * f X = ∫ X in ball c s₁, g X * f X := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_).symm
        rw [mem_ball, not_lt] at hX
        rw [hg0 X hX, zero_mul]
      rw [e]
      refine setIntegral_mono_on hgfi hfi measurableSet_ball fun X _ => ?_
      calc g X * f X ≤ 1 * f X := mul_le_mul_of_nonneg_right (hg01 X).2 (hf0 X)
        _ = f X := one_mul _
    exact hbound.trans hball
  have hflow := ae_le_of_forall_le_setIntegral_ball (by omega) isOpen_ball hfm hf0 hfC hlow
  refine ⟨ι ∘ ψ, hι.comp hψ, ContinuousMap.restrict (closedBall (0 : Space d) 1) ⟨W, hWc⟩,
    ⟨fun X hX => hW0 X hX.ge, f, hfm, hf0, hfC, hflow, ?_⟩, hlim.comp hψt⟩
  rw [extendBall_restrict hWc hW0]
  exact hweq

/-- **Uniform proximity to the limit profiles with the lower bound.** For every open set `U` of
continuous functions on the closed unit ball containing `limitProfilesLower d θ κ`, for all large
`m`, `Ṽ_m(r) ∈ U` for every phase `r` with `L r = 0` in `𝕋` on `D_m`. -/
theorem eventually_scaledInterp_mem_of_limitProfilesLower_subset
    {U : Set C(closedBall (0 : Space d) 1, ℝ)} (hU : IsOpen U)
    (hGU : limitProfilesLower d θ κ ⊆ U) :
    ∀ᶠ m : ℕ in atTop, ∀ r : Site d → UnitAddCircle,
      (∀ x ∈ clusterBall ω 0 m, laplacian ω r x = 0) →
        scaledInterp ω m (ballPhasePotential ω m r) ∈ U := by
  by_contra h
  rw [not_eventually] at h
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop h
  push Not at hφP
  choose r hr hrU using hφP
  obtain ⟨ψ, -, W, hW, hlim⟩ := exists_subseq_tendsto_scaledInterp_mem_limitProfilesLower hd hθ
    hκ hgreen hdens hφ.tendsto_atTop r hr
  obtain ⟨k, hk⟩ := (hlim.eventually (hU.mem_nhds (hGU hW))).exists
  exact hrU (ψ k) hk

end Configuration

section Laws

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **Limit laws are concentrated on the limit profiles with the lower bound.** If the laws of
the interpolations `Ṽ_{m_k}` converge weakly to `Q` along radii `m_k → ∞`, then `Q`-almost every
`W` is a limit profile whose forcing is at least `θ / 2` almost everywhere in the unit ball. -/
theorem ae_mem_limitProfilesLower_of_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)}
    (hQ : Tendsto (fun k => interpLaw p (m k)) atTop (𝓝 Q)) :
    ∀ᵐ W ∂(Q : Measure C(closedBall (0 : Space d) 1, ℝ)), W ∈ limitProfilesLower d θ κ := by
  set G := limitProfilesLower d θ κ
  have hGc : IsClosed G := isClosed_limitProfilesLower (by omega) θ κ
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
      filter_upwards [eventually_scaledInterp_mem_of_limitProfilesLower_subset hd hθ hκ hg hd' hU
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

end Laws

end SandpileBall
