import SandpilePercolationBall.LocalDensity.AssemblyBad
import SandpilePercolationBall.LocalDensity.Medians
import SandpilePercolationBall.LocalDensity.MedianClaimIdent
import SandpilePercolationBall.LocalDensity.ForcingLowerLimit

/-!
# The median limit from the identification of the limit law

Assume `d ≥ 2`, `θ, κ > 0`, and that the Green function input with the conductivity `θ κ` and the
density input with the density `θ` hold almost surely. Let `l_j → ∞` be parent radii such that the
laws of the interpolations `Ṽ_{l_j}` converge weakly to `Q`, and suppose that `Q`-almost surely
`W(X) = d_* (1 - |X|²)`. Put `lam = 2 d κ d_*`.

**Theorem** (`medianLimit_of_ae_eq`). For every `η > 0` the annealed probability of the test event
`max_{x ∈ D_{l_j}} |v_{l_j}(x) - lam τ_{D_{l_j}}(x)| > η l_j²` tends to `0`: `MedianLimit d p lam`.

**Theorem** (`one_half_le_of_ae_eq`). `lam ≥ 1 / 2`.

## Proof

Let `W_*(X) = d_* (1 - |X|²)`. By the portmanteau theorem applied to the closed set
`{W : ‖W - W_*‖ ≥ η / 3}`, which is `Q`-null, `Ṽ_{l_j} → W_*` in annealed probability. On `D_m`,
`m = l_j`,
`|v_m(x) - lam τ(x)| ≤ m² |v_m(x)/m² - Ṽ_m(x/m)| + m² ‖Ṽ_m - W_*‖ + |m² W_*(x/m) - lam τ(x)|`.
The first term is at most `η m² / 3` outside an event of vanishing annealed probability
(`tendsto_interp_error`), the second outside the event above, and since
`m² W_*(x/m) = d_* (m² - |x|²)` and `lam / (2 d κ) = d_*`, the torsion estimate
(`torsion_estimate_of_hasGreenInput`) bounds the third by `η m² / 3` for all large `m`, almost
surely. The lower bound follows from `ae_mem_limitProfilesLower_of_tendsto` and
`one_half_le_two_mul_mul_of_mem_limitProfilesLower`.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The test event, as a set of pairs `(ω, r)`, is measurable. -/
theorem measurableSet_testEvent_pair (m : ℕ) (lam η : ℝ) :
    MeasurableSet {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
      η * (m : ℝ) ^ 2 < |phasePotential q.1 (clusterBall q.1 0 m) q.2 x -
        lam * torsion q.1 (clusterBall q.1 0 m) x|} := by
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => clusterBall q.1 0 m)
    (F := fun D q => ∃ x ∈ D, η * (m : ℝ) ^ 2 <
      |phasePotential q.1 D q.2 x - lam * torsion q.1 D x|)
    (fun D => measurable_fst (measurableSet_clusterBall_eq 0 m D)) fun D => ?_)
  refine Measurable.exists fun x => measurable_const.and (measurableSet_setOfPred.1 ?_)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_phasePotential_uncurry D x).sub
      (((measurable_torsion D x).comp measurable_fst).const_mul lam)))

/-- The event that the torsion function is far from the scaled paraboloid is measurable. -/
theorem measurableSet_torsionError_pair (m : ℕ) (lam c ε : ℝ) :
    MeasurableSet {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
      ε * (m : ℝ) ^ 2 < |lam * torsion q.1 (clusterBall q.1 0 m) x -
        c * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2)|} := by
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => clusterBall q.1 0 m)
    (F := fun D q => ∃ x ∈ D, ε * (m : ℝ) ^ 2 <
      |lam * torsion q.1 D x - c * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2)|)
    (fun D => measurable_fst (measurableSet_clusterBall_eq 0 m D)) fun D => ?_)
  refine Measurable.exists fun x => measurable_const.and (measurableSet_setOfPred.1 ?_)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((((measurable_torsion D x).comp measurable_fst).const_mul lam).sub measurable_const))

/-- The squeeze `0 ≤ u ≤ a + b + c` with `a, b, c → 0`. -/
private lemma tendsto_zero_of_le_add {u a b c : ℕ → ℝ≥0∞} (ha : Tendsto a atTop (𝓝 0))
    (hb : Tendsto b atTop (𝓝 0)) (hc : Tendsto c atTop (𝓝 0)) (h : ∀ j, u j ≤ a j + b j + c j) :
    Tendsto u atTop (𝓝 0) := by
  have hs : Tendsto (fun j => a j + b j + c j) atTop (𝓝 0) := by
    simpa only [add_zero] using (ha.add hb).add hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le) h

variable (hd : 2 ≤ d) {p : unitInterval} {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
  (hgreen : ∀ᵐ ω ∂percolation d p, HasGreenInput d (θ * κ) ω)
  (hdens : ∀ᵐ ω ∂percolation d p, HasDensityInput d θ ω)
include hd hθ hκ hgreen hdens

/-- **The torsion function is close to the scaled paraboloid.** Almost surely, for all large `m`,
`|lam τ_{D_m}(x) - d_* (m² - |x|²)| ≤ ε m²` on `D_m`, where `lam = 2 d κ d_*`. -/
theorem tendsto_annealedMeasure_torsionError (dstar : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ => annealedMeasure p m
      {q : Config d × (Site d → UnitAddCircle) | ∃ x ∈ clusterBall q.1 0 m,
        ε * (m : ℝ) ^ 2 < |2 * d * κ * dstar * torsion q.1 (clusterBall q.1 0 m) x -
          dstar * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2)|}) atTop (𝓝 0) := by
  set lam : ℝ := 2 * d * κ * dstar with hlam
  refine tendsto_annealedMeasure_of_ae (fun m => measurableSet_torsionError_pair m lam dstar ε) ?_
  filter_upwards [hgreen, hdens] with ω hg hd'
  obtain ⟨C₂, -, hT⟩ := torsion_estimate_of_hasGreenInput hd hκ hθ hg hd'
  set ε' : ℝ := ε / (|lam| + 1) with hε'
  have hε'0 : 0 < ε' := by positivity
  filter_upwards [hT 1 ε' hε'0, eventually_log_rpow_le_natCast C₂] with m hm hlog
  refine ae_of_all _ fun r ⟨x, hx, hlt⟩ => ?_
  obtain ⟨hxV, hxd⟩ := mem_clusterBall.1 hx
  rw [toEuclidean_zero, dist_zero_right] at hxd
  have h₁ := hm 0 (fun i => by simp) m hlog (by rw [Real.rpow_one]) x hxV
  rw [toEuclidean_zero, dist_zero_right] at h₁
  have hsq : ‖toEuclidean x‖ ^ 2 < (m : ℝ) ^ 2 := by
    have := norm_nonneg (toEuclidean x)
    nlinarith
  rw [max_eq_right (by linarith)] at h₁
  have hd0 : (0 : ℝ) < 2 * d * κ := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  have e : lam * torsion ω (clusterBall ω 0 m) x - dstar * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2) =
      lam * (torsion ω (clusterBall ω 0 m) x -
        ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * κ)) := by
    rw [hlam]
    field_simp
  rw [e, abs_mul] at hlt
  have h₂ : |lam| * |torsion ω (clusterBall ω 0 m) x -
      ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * κ)| ≤ |lam| * (ε' * (m : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  have h₃ : |lam| * (ε' * (m : ℝ) ^ 2) ≤ ε * (m : ℝ) ^ 2 := by
    have h₄ : |lam| * ε' ≤ ε := by
      rw [hε', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg lam]
    calc |lam| * (ε' * (m : ℝ) ^ 2) = (|lam| * ε') * (m : ℝ) ^ 2 := by ring
      _ ≤ ε * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h₄ (by positivity)
  linarith

/-- **The median limit.** Let the parent radii `l_j → ∞` be such that the laws of `Ṽ_{l_j}`
converge weakly to `Q`, and `Q`-almost surely `W(X) = d_* (1 - |X|²)`. Then for every `η > 0`
the annealed probability of the test event with `lam = 2 d κ d_*` at radius `l_j` tends to `0`. -/
theorem medianLimit_of_ae_eq {l : ℕ → ℕ} (hl : StrictMono l)
    {Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)}
    (hQ : Tendsto (fun j => interpLaw p (l j)) atTop (𝓝 Q)) {dstar : ℝ}
    (hW : ∀ᵐ W ∂(Q : Measure C(closedBall (0 : Space d) 1, ℝ)),
      ∀ X : closedBall (0 : Space d) 1, W X = dstar * (1 - ‖(X : Space d)‖ ^ 2)) :
    MedianLimit d p (2 * d * κ * dstar) := by
  set lam : ℝ := 2 * d * κ * dstar with hlam
  refine ⟨l, hl, fun η hη => ?_⟩
  have hη3 : 0 < η / 3 := by positivity
  set Wst : C(closedBall (0 : Space d) 1, ℝ) :=
    ⟨fun X => dstar * (1 - ‖(X : Space d)‖ ^ 2), by fun_prop⟩ with hWst
  set F : Set C(closedBall (0 : Space d) 1, ℝ) := {W | η / 3 ≤ dist W Wst} with hF
  have hFc : IsClosed F := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hQF : (Q : Measure _) F = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hW] with W hW' hWF
    have hWe : W = Wst := ContinuousMap.ext hW'
    rw [hF, Set.mem_ofPred_eq, hWe, dist_self] at hWF
    linarith
  -- the three error events
  set E₁ : ℕ → Set (Config d × (Site d → UnitAddCircle)) := fun m =>
    {q | ∃ x ∈ clusterBall q.1 0 m,
      η / 3 < |extendBall (scaledInterp q.1 m (ballPhasePotential q.1 m q.2))
        ((m : ℝ)⁻¹ • toEuclidean x) - ballPhasePotential q.1 m q.2 x / (m : ℝ) ^ 2|} with hE₁
  set E₂ : ℕ → Set (Config d × (Site d → UnitAddCircle)) := fun m =>
    {q | scaledInterp q.1 m (ballPhasePotential q.1 m q.2) ∈ F} with hE₂
  set E₃ : ℕ → Set (Config d × (Site d → UnitAddCircle)) := fun m =>
    {q | ∃ x ∈ clusterBall q.1 0 m,
      η / 3 * (m : ℝ) ^ 2 < |lam * torsion q.1 (clusterBall q.1 0 m) x -
        dstar * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2)|} with hE₃
  set T : ℕ → Set (Config d × (Site d → UnitAddCircle)) := fun m =>
    {q | ∃ x ∈ clusterBall q.1 0 m, η * (m : ℝ) ^ 2 <
      |phasePotential q.1 (clusterBall q.1 0 m) q.2 x -
        lam * torsion q.1 (clusterBall q.1 0 m) x|} with hT
  have hl' : Tendsto l atTop atTop := hl.tendsto_atTop
  have h₁ : Tendsto (fun j => annealedMeasure p (l j) (E₁ (l j))) atTop (𝓝 0) :=
    (tendsto_interp_error hd hθ hκ hgreen hdens hη3).comp hl'
  have h₂ : Tendsto (fun j => annealedMeasure p (l j) (E₂ (l j))) atTop (𝓝 0) := by
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hQ hFc
    rw [hQF] at hlim
    have h := tendsto_of_le_liminf_of_limsup_le zero_le hlim
    refine h.congr fun j => ?_
    exact interpLaw_apply hFc.measurableSet
  have h₃ : Tendsto (fun j => annealedMeasure p (l j) (E₃ (l j))) atTop (𝓝 0) :=
    (tendsto_annealedMeasure_torsionError hd hθ hκ hgreen hdens dstar hη3).comp hl'
  have hsub : ∀ m, T m ⊆ E₁ m ∪ E₂ m ∪ E₃ m := by
    intro m q hq
    obtain ⟨x, hx, hlt⟩ := hq
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hn₁, hn₂⟩, hn₃⟩ := hnot
    simp only [hE₁, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn₁
    simp only [hE₂, Set.mem_ofPred_eq, hF, not_le] at hn₂
    simp only [hE₃, Set.mem_ofPred_eq, not_exists, not_and, not_lt] at hn₃
    have k₁ := hn₁ x hx
    have k₃ := hn₃ x hx
    obtain ⟨-, hxd⟩ := mem_clusterBall.1 hx
    rw [toEuclidean_zero, dist_zero_right] at hxd
    have hm : (0 : ℝ) < m := (norm_nonneg _).trans_lt hxd
    set X : Space d := (m : ℝ)⁻¹ • toEuclidean x with hX
    have hXn : ‖X‖ = ‖toEuclidean x‖ / m := by
      rw [hX, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hm, inv_mul_eq_div]
    have hXb : X ∈ closedBall (0 : Space d) 1 := by
      rw [mem_closedBall_zero_iff, hXn, div_le_one hm]
      exact hxd.le
    set V := scaledInterp q.1 m (ballPhasePotential q.1 m q.2) with hV
    set φ := phasePotential q.1 (clusterBall q.1 0 m) q.2 x with hφ
    have hφb : ballPhasePotential q.1 m q.2 x = φ := rfl
    rw [hφb] at k₁
    have k₂ : |extendBall V X - extendBall Wst X| < η / 3 :=
      (abs_extendBall_sub_le V Wst X).trans_lt hn₂
    have hWX : (m : ℝ) ^ 2 * extendBall Wst X = dstar * ((m : ℝ) ^ 2 - ‖toEuclidean x‖ ^ 2) := by
      rw [extendBall_of_mem Wst hXb, hWst, ContinuousMap.coe_mk, hXn]
      field_simp
    have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
    have a₁ : |φ - (m : ℝ) ^ 2 * extendBall V X| ≤ (m : ℝ) ^ 2 * (η / 3) := by
      have e : φ - (m : ℝ) ^ 2 * extendBall V X =
          -((m : ℝ) ^ 2 * (extendBall V X - φ / (m : ℝ) ^ 2)) := by
        field_simp
        ring
      rw [e, abs_neg, abs_mul, abs_of_pos hm2]
      exact mul_le_mul_of_nonneg_left k₁ hm2.le
    have a₂ : |(m : ℝ) ^ 2 * extendBall V X - (m : ℝ) ^ 2 * extendBall Wst X| ≤
        (m : ℝ) ^ 2 * (η / 3) := by
      rw [← mul_sub, abs_mul, abs_of_pos hm2]
      exact mul_le_mul_of_nonneg_left k₂.le hm2.le
    have a₃ : |(m : ℝ) ^ 2 * extendBall Wst X - lam * torsion q.1 (clusterBall q.1 0 m) x| ≤
        η / 3 * (m : ℝ) ^ 2 := by
      rw [hWX, abs_sub_comm]
      exact k₃
    have a₄ := abs_sub_le φ ((m : ℝ) ^ 2 * extendBall V X)
      (lam * torsion q.1 (clusterBall q.1 0 m) x)
    have a₅ := abs_sub_le ((m : ℝ) ^ 2 * extendBall V X) ((m : ℝ) ^ 2 * extendBall Wst X)
      (lam * torsion q.1 (clusterBall q.1 0 m) x)
    linarith
  have hTm : ∀ m, MeasurableSet (T m) := fun m => measurableSet_testEvent_pair m lam η
  have hle : ∀ j, annealedMeasure p (l j) (T (l j)) ≤ annealedMeasure p (l j) (E₁ (l j)) +
      annealedMeasure p (l j) (E₂ (l j)) + annealedMeasure p (l j) (E₃ (l j)) := fun j =>
    (measure_mono (hsub (l j))).trans ((measure_union_le _ _).trans
      (add_le_add (measure_union_le _ _) le_rfl))
  refine (tendsto_zero_of_le_add h₁ h₂ h₃ hle).congr fun j => ?_
  exact annealedMeasure_eq_annealedProb (hTm (l j))

/-- **The lower bound `lam ≥ 1/2`.** If the laws of `Ṽ_{l_j}` converge weakly to `Q` and
`Q`-almost surely `W(X) = d_* (1 - |X|²)`, then `1 / 2 ≤ 2 d κ d_*`. -/
theorem one_half_le_of_ae_eq {l : ℕ → ℕ} (hl : StrictMono l)
    {Q : ProbabilityMeasure C(closedBall (0 : Space d) 1, ℝ)}
    (hQ : Tendsto (fun j => interpLaw p (l j)) atTop (𝓝 Q)) {dstar : ℝ}
    (hW : ∀ᵐ W ∂(Q : Measure C(closedBall (0 : Space d) 1, ℝ)),
      ∀ X : closedBall (0 : Space d) 1, W X = dstar * (1 - ‖(X : Space d)‖ ^ 2)) :
    1 / 2 ≤ 2 * d * κ * dstar := by
  have h := hW.and (ae_mem_limitProfilesLower_of_tendsto hd hθ hκ hgreen hdens
    hl.tendsto_atTop hQ)
  obtain ⟨W, hW', hWl⟩ := h.exists
  exact one_half_le_two_mul_mul_of_mem_limitProfilesLower hθ hWl hW'

end SandpileBall
