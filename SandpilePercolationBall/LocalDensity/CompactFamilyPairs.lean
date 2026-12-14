import SandpilePercolationBall.LocalDensity.Laws
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Limit profiles together with their forcing

Let `B₁` be the open unit ball of `ℝᵈ`, `B̄₁` the closed one, and `L¹(B₁)` the space of integrable
functions on `B₁` with the `L¹` norm. For `θ, κ ∈ ℝ`, the *profile pairs* (`profilePairs d θ κ`)
are the pairs `(W, f) ∈ C(B̄₁) × L¹(B₁)` with `W = 0` on the unit sphere, `0 ≤ f ≤ (2d - 1) θ`
almost everywhere, and `θ κ ΔW = -f` weakly in `B₁` (for the extension `extendBall W` of `W` to
`ℝᵈ`). These are the limit profiles of `LawsProfile` together with their forcing.

## Main results

* `isClosed_profilePairs`: the profile pairs form a closed subset of `C(B̄₁) × L¹(B₁)`.
* `eq_of_mem_profilePairs`: **the profile determines the forcing.** If `(W, f)` and `(W, f')`
  are profile pairs, then `f = f'` in `L¹(B₁)`: the two weak equations give `∫ (f - f') φ = 0`
  for every test function `φ` supported in `B₁`, and smooth compactly supported functions
  separate locally integrable functions.
* `exists_mem_profilePairs_of_mem_limitProfiles`: every limit profile `W` has a forcing `f` with
  `(W, f)` a profile pair.

## Proof of closedness

The boundary condition is closed for uniform convergence. Convergence in `L¹` implies almost
everywhere convergence along a subsequence, so the bounds on `f` are closed. For a test function
`φ`, both sides of the weak equation are continuous: `W ↦ ∫ extendBall W · θ κ Δφ` is Lipschitz for
the uniform distance, and `f ↦ ∫_{B₁} f φ` is Lipschitz for the `L¹` distance since `φ` is
bounded.
-/

open MeasureTheory Filter Topology Metric Set Laplacian
open scoped ENNReal NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Two facts on `L¹` -/

section L1

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A sequence converging in `L¹` has a subsequence converging almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_L1 {f : ℕ → Lp ℝ 1 μ} {g : Lp ℝ 1 μ}
    (h : Tendsto f atTop (𝓝 g)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ X ∂μ, Tendsto (fun i => f (ns i) X) atTop (𝓝 (g X)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' f g).1 h)).exists_seq_tendsto_ae

/-- Integration against a bounded measurable function is continuous on `L¹`. -/
theorem continuous_integral_mul_of_abs_le {φ : α → ℝ} (hφ : AEStronglyMeasurable φ μ) {C : ℝ}
    (hC : ∀ X, |φ X| ≤ C) : Continuous fun f : Lp ℝ 1 μ => ∫ X, f X * φ X ∂μ := by
  set C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hC' : ∀ X, |φ X| ≤ C' := fun X => (hC X).trans (le_max_left _ _)
  have hint : ∀ f : Lp ℝ 1 μ, Integrable (fun X => f X * φ X) μ := fun f =>
    (L1.integrable_coeFn f).mul_bdd hφ
      (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hC' X))
  refine (LipschitzWith.of_dist_le_mul (K := C') fun f g => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, L1.norm_eq_integral_norm, ← integral_sub (hint f) (hint g),
    ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae ((hint f).sub (hint g)).abs
    ((L1.integrable_coeFn (f - g)).norm.const_mul _) ?_)
  filter_upwards [Lp.coeFn_sub f g] with X hX
  rw [hX, Pi.sub_apply, ← sub_mul, abs_mul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC' X) (abs_nonneg _)

end L1

/-! ### Integrals against test functions supported in the unit ball -/

section Ball

variable {φ : Space d → ℝ}

/-- For `φ` vanishing off the unit ball, the integral of `g φ` over `ℝᵈ` is its integral over the
ball. -/
theorem integral_mul_eq_setIntegral_ball (hφB : tsupport φ ⊆ ball (0 : Space d) 1)
    (g : Space d → ℝ) :
    ∫ X, g X * φ X = ∫ X in ball (0 : Space d) 1, g X * φ X :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hX (hφB h), mul_zero]).symm

/-- A continuous compactly supported function is bounded. -/
theorem exists_forall_abs_le_of_hasCompactSupport (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∃ C, ∀ X, |φ X| ≤ C := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact ⟨C, fun X => (Real.norm_eq_abs _).symm.trans_le (hC X)⟩

/-- For a continuous `φ` with compact support in the unit ball, `f ↦ ∫ f φ` is continuous on
`L¹(B₁)`. -/
theorem continuous_integral_L1_mul (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ ball (0 : Space d) 1) :
    Continuous fun f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)) => ∫ X, f X * φ X := by
  obtain ⟨C, hC⟩ := exists_forall_abs_le_of_hasCompactSupport hφ hφc
  simp_rw [integral_mul_eq_setIntegral_ball hφB]
  exact continuous_integral_mul_of_abs_le hφ.aestronglyMeasurable hC

/-- For an integrable `ψ`, `W ↦ ∫ extendBall W · ψ` is continuous on `C(B̄₁)`. -/
theorem continuous_integral_extendBall_mul {ψ : Space d → ℝ} (hψ : Integrable ψ) :
    Continuous fun W : C(closedBall (0 : Space d) 1, ℝ) => ∫ X, extendBall W X * ψ X := by
  have hint : ∀ W : C(closedBall (0 : Space d) 1, ℝ), Integrable fun X => extendBall W X * ψ X :=
    fun W => hψ.bdd_mul (continuous_extendBall W).aestronglyMeasurable
      (Eventually.of_forall fun X => W.norm_coe_le_norm _)
  set K : ℝ≥0 := ⟨∫ X, |ψ X|, integral_nonneg fun X => abs_nonneg _⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun W W' => ?_).continuous
  rw [Real.dist_eq, ← integral_sub (hint W) (hint W')]
  change _ ≤ (∫ X, |ψ X|) * dist W W'
  rw [← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono ((hint W).sub (hint W')).abs
    (hψ.abs.mul_const _) fun X => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_extendBall_sub_le W W' X) (abs_nonneg _)

end Ball

/-! ### Profile pairs -/

/-- The profile pairs: pairs `(W, f)` of a continuous function on the closed unit ball and an
integrable function on the open unit ball such that `W` vanishes on the unit sphere,
`0 ≤ f ≤ (2 d - 1) θ` almost everywhere, and `θ κ ΔW = -f` weakly in the open unit ball. -/
def profilePairs (d : ℕ) (θ κ : ℝ) :
    Set (C(closedBall (0 : Space d) 1, ℝ) × Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1))) :=
  {p | (∀ X : closedBall (0 : Space d) 1, ‖(X : Space d)‖ = 1 → p.1 X = 0) ∧
    (∀ᵐ X ∂(volume.restrict (ball (0 : Space d) 1)), 0 ≤ p.2 X ∧ p.2 X ≤ (2 * d - 1) * θ) ∧
    IsWeakLaplacianEqOn (θ * κ) (extendBall p.1) (fun X => -p.2 X) (ball 0 1)}

variable {θ κ : ℝ}

/-- **The profile pairs form a closed set** in `C(B̄₁) × L¹(B₁)`. -/
theorem isClosed_profilePairs (d : ℕ) (θ κ : ℝ) : IsClosed (profilePairs d θ κ) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.1 hp
  have h₁ : Tendsto (fun n => (q n).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  have h₂ : Tendsto (fun n => (q n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hlim
  refine ⟨fun X hX => ?_, ?_, fun φ hφ hφc hφB => ?_⟩
  · refine tendsto_nhds_unique (((continuous_eval_const X).tendsto p.1).comp h₁) ?_
    simp only [Function.comp_def, (hq _).1 X hX]
    exact tendsto_const_nhds
  · obtain ⟨ns, -, hns⟩ := exists_subseq_ae_tendsto_of_tendsto_L1 h₂
    filter_upwards [ae_all_iff.2 fun n => (hq n).2.1, hns] with X hX hXlim
    exact isClosed_Icc.mem_of_tendsto hXlim (Eventually.of_forall fun i => hX (ns i))
  · have hψ : Integrable fun X => θ * κ * Δ φ X :=
      (continuous_const.mul (continuous_laplacian (hφ.of_le (by simp)))
        ).integrable_of_hasCompactSupport (hasCompactSupport_laplacian hφc).mul_left
    have hφ' : Continuous φ := hφ.continuous
    have hL := ((continuous_integral_extendBall_mul hψ).tendsto p.1).comp h₁
    have hR := ((continuous_integral_L1_mul hφ' hφc hφB).tendsto p.2).comp h₂
    have heq : ∀ n, ∫ X, extendBall (q n).1 X * (θ * κ * Δ φ X) =
        -∫ X, (q n).2 X * φ X := fun n => by
      rw [(hq n).2.2 φ hφ hφc hφB, ← integral_neg]
      simp only [neg_mul]
    change ∫ X, extendBall p.1 X * (θ * κ * Δ φ X) = ∫ X, -p.2 X * φ X
    simp only [neg_mul, integral_neg]
    exact tendsto_nhds_unique hL (hR.neg.congr fun n => (heq n).symm)

/-- **The profile determines the forcing.** If `(W, f)` and `(W, f')` are profile pairs, then
`f = f'` in `L¹(B₁)`. -/
theorem eq_of_mem_profilePairs {W : C(closedBall (0 : Space d) 1, ℝ)}
    {f f' : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1))} (h : (W, f) ∈ profilePairs d θ κ)
    (h' : (W, f') ∈ profilePairs d θ κ) : f = f' := by
  have hB : IsOpen (ball (0 : Space d) 1) := isOpen_ball
  have hint : ∀ g : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
      IntegrableOn (fun X => g X) (ball (0 : Space d) 1) := fun g => L1.integrable_coeFn g
  have hloc : LocallyIntegrableOn (fun X => f X - f' X) (ball (0 : Space d) 1) :=
    ((hint f).sub (hint f')).locallyIntegrableOn
  have hzero := hB.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hφc hφB => by
    obtain ⟨C, hC⟩ := exists_forall_abs_le_of_hasCompactSupport hφ.continuous hφc
    have hm : ∀ g : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)),
        IntegrableOn (fun X => g X * φ X) (ball (0 : Space d) 1) := fun g =>
      (hint g).mul_bdd hφ.continuous.aestronglyMeasurable
        (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hC X))
    have e : ∫ X, -f X * φ X = ∫ X, -f' X * φ X := by
      rw [← h.2.2 φ hφ hφc hφB, ← h'.2.2 φ hφ hφc hφB]
    simp only [neg_mul, integral_neg, neg_inj, integral_mul_eq_setIntegral_ball hφB] at e
    simp only [smul_eq_mul, mul_sub]
    calc ∫ X, φ X * f X - φ X * f' X = ∫ X, (f X - f' X) * φ X := by
          congr 1
          funext X
          ring
      _ = ∫ X in ball (0 : Space d) 1, (f X - f' X) * φ X :=
          integral_mul_eq_setIntegral_ball hφB _
      _ = ∫ X in ball (0 : Space d) 1, (f X * φ X - f' X * φ X) := by
          congr 1
          funext X
          ring
      _ = 0 := by rw [integral_sub (hm f) (hm f'), e, sub_self]
  refine Lp.ext_iff.2 ?_
  filter_upwards [(ae_restrict_iff' measurableSet_ball).2 hzero] with X hX
  exact sub_eq_zero.1 hX

/-- **Every limit profile has a forcing.** If `W` is a limit profile, there is `f ∈ L¹(B₁)` with
`(W, f)` a profile pair. -/
theorem exists_mem_profilePairs_of_mem_limitProfiles {W : C(closedBall (0 : Space d) 1, ℝ)}
    (hW : W ∈ limitProfiles d θ κ) :
    ∃ f : Lp ℝ 1 (volume.restrict (ball (0 : Space d) 1)), (W, f) ∈ profilePairs d θ κ := by
  obtain ⟨hsph, g, hgm, hg0, hgM, hweak⟩ := hW
  have hfin : IsFiniteMeasure (volume.restrict (ball (0 : Space d) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hgL : MemLp g 1 (volume.restrict (ball (0 : Space d) 1)) :=
    MemLp.of_bound hgm.aestronglyMeasurable ((2 * d - 1) * θ)
      (Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 X)]
        exact hgM X)
  have hae := hgL.coeFn_toLp
  refine ⟨hgL.toLp g, hsph, ?_, fun φ hφ hφc hφB => ?_⟩
  · filter_upwards [hae] with X hX
    rw [hX]
    exact ⟨hg0 X, hgM X⟩
  · rw [hweak φ hφ hφc hφB, integral_mul_eq_setIntegral_ball hφB,
      integral_mul_eq_setIntegral_ball hφB]
    refine integral_congr_ae ?_
    filter_upwards [hae] with X hX
    simp only [hX]

end SandpileBall
