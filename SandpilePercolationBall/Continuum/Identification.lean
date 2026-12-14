import SandpilePercolationBall.Continuum.IdentificationZeroSet
import SandpilePercolationBall.Continuum.MaximumPrinciple
import SandpilePercolationBall.Continuum.ProfileLemmas
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Identification of the limiting odometer

Let `d ≥ 2`, `a > 0`, `ρ > 0`, `b = ballRadius d ρ`, `B = ball 0 b` and `P = odometerProfile d a ρ`.
Let `U : ℝ^d → ℝ` and a density `σ` satisfy

* `0 ≤ σ ≤ M` almost everywhere;
* `a Δ U = σ - δ₀` in the sense of distributions on `ℝ^d`: `∫ U · a Δφ = ∫ σ φ - φ(0)` for every
  test function `φ`, and likewise `∫ P · a Δφ = ∫ ρ 1_B φ - φ(0)`;
* `U - P` agrees away from the origin with a continuous function on `ℝ^d`;
* `U ≥ 0` away from the origin, and `U` vanishes outside a bounded set;
* `σ = ρ` almost everywhere on `{X ≠ 0, U X > 0}`;
* nondegeneracy: for some `c > 0` and almost every `X` with `σ(X) > 0`, for all small `ε > 0`
  there is `Y ∈ ball X ε` with `U(Y) ≥ c ε²`.

**Theorem** (`eq_odometerProfile_of_weak_obstacle`): `U = P` away from the origin, and
`σ = ρ 1_B` almost everywhere.

## Proof

Let `Z` be the continuous function equal to `U - P` away from the origin. Since `P` is locally
integrable (`locallyIntegrable_odometerProfile`), subtracting the two weak equations gives
`∫ Z · a Δφ = ∫ (σ - ρ 1_B) φ` for every test function `φ`: the Dirac masses cancel.

* `σ = 0` almost everywhere on `{X ≠ 0, U X = 0}` (`IsWeakLaplacianEqOn.ae_eq_zero_of_eq_zero`),
  hence `σ ≤ ρ` almost everywhere.
* On `{Z > 0}`, away from the origin, `U > P ≥ 0`, so `σ = ρ ≥ ρ 1_B`: `Z` is weakly subharmonic
  on the bounded open set `{Z > 0}` and vanishes on its frontier, so `Z ≤ 0` by the maximum
  principle.
* On `{Z < 0}`, away from the origin, `P > U ≥ 0`, so the point lies in `B` and
  `σ ≤ ρ = ρ 1_B`: `-Z` is weakly subharmonic on `{-Z > 0}`, so `Z ≥ 0`.
-/

open MeasureTheory Laplacian Set Filter Topology Metric Function Module Real

namespace SandpileBall

/-! ### A maximum principle for the positive part -/

section PositivePart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [Nontrivial E]

/-- A continuous function that is weakly subharmonic on the bounded open set where it is
positive is nonpositive. -/
theorem nonpos_of_isWeakSubharmonicOn_setOf_pos {W : E → ℝ} (hW : Continuous W)
    (hb : Bornology.IsBounded {X | 0 < W X}) (h : IsWeakSubharmonicOn W {X | 0 < W X} μ)
    (X : E) : W X ≤ 0 := by
  have hO : IsOpen {X | 0 < W X} := isOpen_lt continuous_const hW
  by_contra hX
  push Not at hX
  have hfr : ∀ Y ∈ frontier {X | 0 < W X}, W Y ≤ 0 := fun Y hY => by
    rw [hO.frontier_eq] at hY
    exact not_lt.1 hY.2
  linarith [h.le_of_forall_frontier_le hb hO hW.continuousOn hfr X hX]

end PositivePart

variable {d : ℕ} {a ρ : ℝ}

/-! ### Local integrability of the profile -/

private lemma integrableOn_pow_mul_fundamentalSolution (hd : 2 ≤ d) (a : ℝ) :
    IntegrableOn (fun y : ℝ => y ^ (d - 1) * fundamentalSolution d a y) (Ioo 0 1) := by
  rcases hd.eq_or_lt with rfl | hd₃
  · have hc : Continuous fun y : ℝ => -(y * log y) / (2 * π * a) :=
      continuous_mul_log.neg.div_const _
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun y _ => ?_)
      measurableSet_Ioo
    simp only [fundamentalSolution, ↓reduceIte]
    ring
  · have hd₂ : d ≠ 2 := by omega
    have hc : Continuous fun y : ℝ => y / (d * (d - 2) * unitBallVolume d * a) :=
      continuous_id.div_const _
    refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun y hy => ?_)
      measurableSet_Ioo
    simp only [fundamentalSolution, hd₂, ↓reduceIte]
    rw [← mul_div_assoc, ← rpow_natCast, ← rpow_add hy.1, Nat.cast_sub (by omega)]
    norm_num

private lemma locallyIntegrable_fundamentalSolution_norm (hd : 2 ≤ d) (a : ℝ) :
    LocallyIntegrable fun X : Space d => fundamentalSolution d a ‖X‖ := by
  have : NeZero d := ⟨by omega⟩
  intro X
  rcases eq_or_ne X 0 with rfl | hX
  · refine ⟨ball 0 1, ball_mem_nhds _ one_pos, ?_⟩
    rw [integrableOn_fun_norm_addHaar volume, finrank_euclideanSpace_fin]
    simpa only [smul_eq_mul] using integrableOn_pow_mul_fundamentalSolution hd a
  · have hX' : 0 < ‖X‖ := norm_pos_iff.2 hX
    refine ⟨closedBall X (‖X‖ / 2), closedBall_mem_nhds X (by positivity), ?_⟩
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) fun Y hY => ?_
    have hY0 : ‖Y‖ ≠ 0 := by
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hY
      have h1 := norm_sub_norm_le X Y
      have h2 : 0 < ‖Y‖ := by linarith
      exact h2.ne'
    exact ((continuousAt_fundamentalSolution hY0).comp
      continuous_norm.continuousAt).continuousWithinAt

/-- For `d ≥ 2` and `ρ > 0`, the profile `U` is locally integrable on `ℝ^d`. -/
theorem locallyIntegrable_odometerProfile (hd : 2 ≤ d) (hρ : 0 < ρ) (a : ℝ) :
    LocallyIntegrable (odometerProfile d a ρ) := by
  have hfun : odometerProfile d a ρ = fun X =>
      poleProfile d a ρ X + fundamentalSolution d a ‖X‖ := by
    funext X
    rw [poleProfile_eq_sub]
    ring
  rw [hfun]
  exact (continuous_poleProfile hρ).locallyIntegrable.add
    (locallyIntegrable_fundamentalSolution_norm hd a)

/-! ### The identification theorem -/

/-- **Identification of the limiting odometer.** Let `d ≥ 2`, `a > 0`, `ρ > 0` and
`P = odometerProfile d a ρ`, with `b = ballRadius d ρ`. Let `0 ≤ σ ≤ M` almost everywhere, and
let `U` solve `a Δ U = σ - δ₀` weakly on `ℝ^d`, where `P` solves `a Δ P = ρ 1_{B_b} - δ₀` weakly.
Assume that `U - P` agrees away from the origin with a continuous function, that `U ≥ 0` away
from the origin, that `U` vanishes outside a bounded set, that `σ = ρ` almost everywhere on
`{X ≠ 0, U X > 0}`, and the nondegeneracy condition: for some `c > 0` and almost every `X` with
`σ(X) > 0`, for all small `ε > 0` there is `Y ∈ ball X ε` with `c ε² ≤ U(Y)`.
Then `U = P` away from the origin and `σ = ρ 1_{B_b}` almost everywhere. -/
theorem eq_odometerProfile_of_weak_obstacle {M c : ℝ} {U σ : Space d → ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hρ : 0 < ρ) (hσ : ∀ᵐ X, 0 ≤ σ X ∧ σ X ≤ M)
    (hU : ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ X, U X * (a * Δ φ X) = (∫ X, σ X * φ X) - φ 0)
    (hP : ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ →
      ∫ X, odometerProfile d a ρ X * (a * Δ φ X) =
        (∫ X, (ball 0 (ballRadius d ρ)).indicator (fun _ => ρ) X * φ X) - φ 0)
    (hUP : ∃ Z : Space d → ℝ, Continuous Z ∧ ∀ X ≠ 0, U X - odometerProfile d a ρ X = Z X)
    (hU0 : ∀ X ≠ 0, 0 ≤ U X) (hUb : Bornology.IsBounded (support U))
    (hσU : ∀ᵐ X, X ≠ 0 → 0 < U X → σ X = ρ) (hc : 0 < c)
    (hnd : ∀ᵐ X, 0 < σ X → ∀ᶠ ε in 𝓝[>] 0, ∃ Y ∈ ball X ε, c * ε ^ 2 ≤ U Y) :
    (∀ X ≠ 0, U X = odometerProfile d a ρ X) ∧
      σ =ᵐ[volume] (ball 0 (ballRadius d ρ)).indicator fun _ => ρ := by
  obtain ⟨Z, hZc, hUZ⟩ := hUP
  have : NeZero d := ⟨by omega⟩
  set P := odometerProfile d a ρ
  set b := ballRadius d ρ
  set χ : Space d → ℝ := (ball 0 b).indicator fun _ => ρ with hχdef
  have hM : 0 ≤ M := by
    obtain ⟨X, hX⟩ := hσ.exists
    linarith [hX.1, hX.2]
  have hne : ∀ᵐ X : Space d, X ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  have hPc : ContinuousOn P {X | X ≠ 0} := continuousOn_odometerProfile hρ
  have hUc : ContinuousOn U {X | X ≠ 0} :=
    (hZc.continuousOn.add hPc).congr fun X hX => by
      rw [Pi.add_apply, ← hUZ X hX]
      ring
  have hPloc : LocallyIntegrable P := locallyIntegrable_odometerProfile hd hρ a
  have hχi : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Integrable fun X => χ X * φ X := fun φ hφ hφc => by
    have h1 : (fun X => χ X * φ X) = (ball 0 b).indicator fun X => ρ * φ X := by
      funext X
      rw [hχdef, indicator_mul_left]
    rw [h1]
    exact ((hφ.integrable_of_hasCompactSupport hφc).const_mul ρ).indicator measurableSet_ball
  -- the weak equation for `Z`: the Dirac masses cancel
  have hZweak : ∀ φ : Space d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ →
      HasCompactSupport φ → ∫ X, Z X * (a * Δ φ X) = (∫ X, σ X * φ X) - ∫ X, χ X * φ X := by
    intro φ hφ hφc
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hψc : Continuous fun X => a * Δ φ X := continuous_const.mul (continuous_laplacian hφ2)
    have hψs : HasCompactSupport fun X => a * Δ φ X := (hasCompactSupport_laplacian hφc).mul_left
    have hZi : Integrable fun X => Z X * (a * Δ φ X) :=
      (hZc.mul hψc).integrable_of_hasCompactSupport hψs.mul_left
    have hPi : Integrable fun X => P X * (a * Δ φ X) :=
      hPloc.integrable_smul_right_of_hasCompactSupport hψc hψs
    have hUe : (fun X => U X * (a * Δ φ X)) =ᵐ[volume]
        fun X => Z X * (a * Δ φ X) + P X * (a * Δ φ X) := by
      filter_upwards [hne] with X hX
      rw [← hUZ X hX]
      ring
    have hUi : Integrable fun X => U X * (a * Δ φ X) := (hZi.add hPi).congr hUe.symm
    have hZe : (fun X => Z X * (a * Δ φ X)) =ᵐ[volume]
        fun X => U X * (a * Δ φ X) - P X * (a * Δ φ X) := by
      filter_upwards [hne] with X hX
      rw [← hUZ X hX]
      ring
    rw [integral_congr_ae hZe, integral_sub hUi hPi, hU φ hφ hφc, hP φ hφ hφc]
    ring
  have hmulΔ : ∀ (W φ : Space d → ℝ),
      a * ∫ X, W X * Δ φ X = ∫ X, W X * (a * Δ φ X) := fun W φ => by
    rw [← integral_const_mul]
    congr 1
    funext X
    ring
  -- `σ = 0` almost everywhere on the zero set of `U`
  have hweakO : IsWeakLaplacianEqOn a U σ {X | X ≠ 0} := by
    intro φ hφ hφc hφO
    have h0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => hφO h rfl
    rw [hU φ hφ hφc, h0, sub_zero]
  have hzero : ∀ᵐ X, X ≠ 0 → U X = 0 → σ X = 0 :=
    hweakO.ae_eq_zero_of_eq_zero isOpen_compl_singleton ha hM hUc hU0
      (hσ.mono fun X hX _ => hX.1) (hσ.mono fun X hX _ => hX.2) hc (hnd.mono fun X hX _ => hX)
  have hσρ : ∀ᵐ X, X ≠ 0 → σ X ≤ ρ := by
    filter_upwards [hzero, hσU] with X h1 h2 hX
    rcases (hU0 X hX).eq_or_lt with h | h
    · rw [h1 hX h.symm]
      exact hρ.le
    · rw [h2 hX h]
  -- `Z` vanishes outside a bounded set
  have hZsupp : support Z ⊆ {0} ∪ support U ∪ ball 0 b := by
    intro X hX
    by_cases hX0 : X = 0
    · exact Or.inl (Or.inl hX0)
    by_cases hUX : U X = 0
    · refine Or.inr (mem_ball_zero_iff.2 ?_)
      by_contra hb'
      have hPX : P X = 0 := odometerProfile_of_ballRadius_le (not_lt.1 hb')
      exact hX (by rw [← hUZ X hX0, hUX, hPX, sub_zero])
    · exact Or.inl (Or.inr hUX)
  have hZb : Bornology.IsBounded (support Z) :=
    ((Bornology.isBounded_singleton.union hUb).union isBounded_ball).subset hZsupp
  -- `Z ≤ 0`
  have hZle : ∀ X, Z X ≤ 0 := by
    refine nonpos_of_isWeakSubharmonicOn_setOf_pos (μ := volume) hZc
      (hZb.subset fun X hX => ne_of_gt hX) ?_
    intro φ hφ hφc hφO hφ0
    have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hφc
    have h1 : ∫ X, σ X * φ X = ∫ X, ρ * φ X := by
      refine integral_congr_ae ?_
      filter_upwards [hσU, hne] with X h1 h2
      by_cases hφX : φ X = 0
      · simp [hφX]
      have hZX : 0 < Z X := hφO (subset_tsupport φ hφX)
      have hPX : 0 ≤ P X := odometerProfile_nonneg hd ha hρ h2
      have hUX : U X = Z X + P X := by rw [← hUZ X h2]; ring
      rw [h1 h2 (by linarith)]
    have h2 : ∫ X, χ X * φ X ≤ ∫ X, ρ * φ X :=
      integral_mono (hχi φ hφ.continuous hφc) (hφi.const_mul ρ) fun X =>
        mul_le_mul_of_nonneg_right (indicator_le_self' (fun _ _ => hρ.le) X) (hφ0 X)
    have h3 : 0 ≤ a * ∫ X, Z X * Δ φ X := by
      rw [hmulΔ, hZweak φ hφ hφc, h1]
      linarith
    exact (mul_nonneg_iff_of_pos_left ha).1 h3
  -- `Z ≥ 0`
  have hZge : ∀ X, 0 ≤ Z X := by
    have key := nonpos_of_isWeakSubharmonicOn_setOf_pos (μ := volume) (W := fun X => -Z X)
      hZc.neg (hZb.subset fun X hX => by
        have hX' : 0 < -Z X := hX
        exact fun h => by simp [h] at hX') ?_
    · exact fun X => by linarith [key X]
    intro φ hφ hφc hφO hφ0
    have h1 : ∫ X, σ X * φ X ≤ ∫ X, χ X * φ X := by
      refine integral_mono_of_nonneg ?_ (hχi φ hφ.continuous hφc) ?_
      · filter_upwards [hσ] with X hX
        exact mul_nonneg hX.1 (hφ0 X)
      · filter_upwards [hσρ, hne] with X h1 h2
        by_cases hφX : φ X = 0
        · simp [hφX]
        have hZX : 0 < -Z X := hφO (subset_tsupport φ hφX)
        have hXb : ‖X‖ < b := by
          by_contra hb'
          have hPX : P X = 0 := odometerProfile_of_ballRadius_le (not_lt.1 hb')
          have hUX := hU0 X h2
          have hUZX := hUZ X h2
          linarith
        rw [hχdef, indicator_of_mem (mem_ball_zero_iff.2 hXb)]
        exact mul_le_mul_of_nonneg_right (h1 h2) (hφ0 X)
    have h3 : 0 ≤ a * ∫ X, -Z X * Δ φ X := by
      have h4 : a * ∫ X, -Z X * Δ φ X = -∫ X, Z X * (a * Δ φ X) := by
        rw [hmulΔ, ← integral_neg]
        congr 1
        funext X
        ring
      rw [h4, hZweak φ hφ hφc]
      linarith
    exact (mul_nonneg_iff_of_pos_left ha).1 h3
  -- conclusion
  have hUeq : ∀ X ≠ 0, U X = P X := fun X hX => by
    have h1 := hUZ X hX
    rw [le_antisymm (hZle X) (hZge X)] at h1
    linarith
  refine ⟨hUeq, ?_⟩
  filter_upwards [hσU, hzero, hne] with X h1 h2 h3
  by_cases hXb : ‖X‖ < b
  · have hpos : 0 < P X := odometerProfile_pos hd ha hρ (norm_pos_iff.2 h3) hXb
    rw [h1 h3 (by rw [hUeq X h3]; exact hpos), hχdef, indicator_of_mem (mem_ball_zero_iff.2 hXb)]
  · have hPX : P X = 0 := odometerProfile_of_ballRadius_le (not_lt.1 hXb)
    rw [h2 h3 (by rw [hUeq X h3, hPX]), hχdef,
      indicator_of_notMem (by rwa [mem_ball_zero_iff])]

end SandpileBall
