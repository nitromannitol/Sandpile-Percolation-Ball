import SandpilePercolationBall.LocalDensity.TaylorPointCount
import SandpilePercolationBall.Lifts.ForcingLimit
import SandpilePercolationBall.Continuum.LatticeCompactness
import SandpilePercolationBall.Continuum.NewtonC1Weak
import SandpilePercolationBall.Continuum.CriticalSet
import SandpilePercolationBall.Shape.Representation
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.Floor

/-!
# The forcing density of a scaled limit

Let `V` be the infinite cluster of `ω`, and let `θ, κ > 0` be such that the Green function input
holds with the conductivity `θ κ` and the density input with the density `θ` (both hold in a good
environment, with `θ = θ(p)`; the local density hypothesis of a good environment is not used). Let
`R_k = n_k^{1/d} → ∞`, `O ⊆ ℝ^d` open, and `v_k` integer valued with `L v_k` stable and burnable
on `{x ∈ V : x / R_k ∈ B}` for all large `k`, for every ball `B` with `B̄ ⊆ O`, and with
`v_k(x) / R_k² → W(x / R_k)` locally uniformly on `O`, `W` continuous on `O` (the hypotheses of
the local density theorem).

**Theorem** (`exists_forcing_density`, `IsGoodEnvironment.exists_forcing_density`). There is a
measurable `g` with `-κ ΔW = g` weakly on `O` and `1 / 2 ≤ g ≤ 2d - 1` almost everywhere on `O`.
Moreover `W` is `C¹` on `O` and its critical set `{X ∈ O : ∇W(X) = 0}` is a null set.

## Proof

Fix `J ∈ ℕ` and `U = O ∩ B_J(0)`. The charges `F_k = 1_{x ∈ V, |x| ≤ J R_k} · min(max(L v_k, 0),
2d - 1)` are bounded and supported in the balls of radius `J R_k`, so along a subsequence their
scaled pairings converge to `∫ φ σ` for a measurable `0 ≤ σ ≤ 2d - 1`
(`exists_subseq_tendsto_scaledPairing`). Stability bounds `0 ≤ L v_k ≤ 2d - 1` uniformly on
compact subsets of `O` (`eventually_forall_mem_Icc_of_isStableOn`), so for test functions
supported in `U` the truncation is eventually invisible, and the weak forcing limit theorem
(`isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput`) gives `θ κ ΔW = -σ` weakly on `U`.

Testing with Lipschitz cut-offs of balls:
* `F_k ≤ (2d - 1) 1_V` and the density of the cluster give `∫_{B_r(c)} σ ≤ (2d - 1) θ |B_s(c)|`
  for `r < s`;
* for `B̄_r(c) ⊆ U` and `r' < r < s`, the burnable lower bound (`eventually_sum_ge_of_isBurnable`)
  gives `∫_{B_s(c)} σ ≥ θ (2d |B_{r'}(c)| - (2d - 1) |B_r(c)|) / 2`.
Letting the radii merge, `θ / 2 ≤ ⨍_B σ ≤ (2d - 1) θ` on every ball `B` with `B̄ ⊆ U`, hence
`θ / 2 ≤ σ ≤ (2d - 1) θ` almost everywhere on `U` (`ae_mem_Icc_of_forall_setIntegral_ball`).
Put `g_J = σ / θ`, so that `-κ ΔW = g_J` weakly on `U` (`IsWeakLaplacianEqOn.div_const`).

The functions `g_J` agree almost everywhere on their common domains, since a distribution
determines its density (`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`); gluing them gives
`g` (`exists_isWeakLaplacianEqOn_of_inter_ball`). No diagonal subsequence is needed, as the
conclusion does not refer to the sequence. Regularity follows from
`IsWeakLaplacianEqOn.contDiffOn_one` and `volume_fderiv_eq_zero_of_ge`.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Gluing densities defined on bounded pieces -/

/-- A bounded measurable function is locally integrable on every set. -/
private lemma locallyIntegrableOn_of_abs_le {f : Space d → ℝ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ X, |f X| ≤ B) (s : Set (Space d)) : LocallyIntegrableOn f s := by
  have h : LocallyIntegrable f := fun X =>
    ⟨ball X 1, ball_mem_nhds X one_pos, Measure.integrableOn_of_bounded (M := B)
      measure_ball_lt_top.ne hf.aestronglyMeasurable (ae_of_all _ fun Y => hB Y)⟩
  exact h.locallyIntegrableOn s

/-- **Gluing.** Let `O` be open and let `G_J` be uniformly bounded measurable functions with
`-κ ΔW = G_J` weakly on `O ∩ B_J(0)` and `a ≤ G_J ≤ b` almost everywhere there, for every
`J ∈ ℕ`. Then some measurable `g` satisfies `-κ ΔW = g` weakly on `O` and `a ≤ g ≤ b` almost
everywhere on `O`. -/
theorem exists_isWeakLaplacianEqOn_of_inter_ball {κ a b B : ℝ} {W : Space d → ℝ}
    {O : Set (Space d)} (hO : IsOpen O) (G : ℕ → Space d → ℝ) (hGm : ∀ J, Measurable (G J))
    (hGB : ∀ J X, |G J X| ≤ B)
    (hGeq : ∀ J : ℕ, IsWeakLaplacianEqOn κ W (fun X => -G J X) (O ∩ ball 0 J))
    (hGb : ∀ J : ℕ, ∀ᵐ X, X ∈ O ∩ ball 0 J → a ≤ G J X ∧ G J X ≤ b) :
    ∃ g : Space d → ℝ, Measurable g ∧ IsWeakLaplacianEqOn κ W (fun X => -g X) O ∧
      ∀ᵐ X, X ∈ O → a ≤ g X ∧ g X ≤ b := by
  set j : Space d → ℕ := fun X => ⌊‖X‖⌋₊ + 1 with hj_def
  have hj : ∀ X, X ∈ ball (0 : Space d) (j X) := fun X => by
    rw [mem_ball_zero_iff, hj_def, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hjle : ∀ X (J : ℕ), ‖X‖ < J → j X ≤ J := fun X J h => by
    have := (Nat.floor_lt (norm_nonneg X)).2 h
    simp only [hj_def]
    omega
  have hjm : Measurable j := measurable_from_nat.comp (Nat.measurable_floor.comp measurable_norm)
  -- uniqueness of the densities on the common domains
  have huniq : ∀ J J' : ℕ, ∀ᵐ X, J' ≤ J → X ∈ O ∩ ball 0 J' → G J' X = G J X := by
    intro J J'
    by_cases hJ : J' ≤ J
    swap
    · exact ae_of_all _ fun X h => absurd h hJ
    have hsub : O ∩ ball (0 : Space d) J' ⊆ O ∩ ball 0 J :=
      inter_subset_inter_right _ (ball_subset_ball (by exact_mod_cast hJ))
    have hint : ∀ J₀ φ, Continuous φ → HasCompactSupport φ →
        Integrable (fun X => G J₀ X * φ X) := fun J₀ φ hφ hφc =>
      (hφ.integrable_of_hasCompactSupport hφc).bdd_mul (hGm J₀).aestronglyMeasurable
        (ae_of_all _ fun X => (Real.norm_eq_abs _).le.trans (hGB J₀ X))
    have hzero := (hO.inter isOpen_ball).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (locallyIntegrableOn_of_abs_le (f := fun X => G J' X - G J X) ((hGm J').sub (hGm J))
        (B := 2 * B) (fun X => by
        have h₁ := hGB J' X
        have h₂ := hGB J X
        rw [abs_le] at h₁ h₂ ⊢
        constructor <;> linarith) _)
      (fun φ hφ hφc hφU => by
        have e₁ := hGeq J' φ hφ hφc hφU
        have e₂ := hGeq J φ hφ hφc (hφU.trans hsub)
        have h₁ : ∫ X, φ X • (G J' X - G J X) =
            (∫ X, G J' X * φ X) - ∫ X, G J X * φ X := by
          rw [← integral_sub (hint J' φ hφ.continuous hφc) (hint J φ hφ.continuous hφc)]
          congr 1
          funext X
          rw [smul_eq_mul]
          ring
        have h₂ : ∀ J₀, ∫ X, -G J₀ X * φ X = -∫ X, G J₀ X * φ X := fun J₀ => by
          rw [← integral_neg]
          congr 1
          funext X
          ring
        rw [h₂] at e₁ e₂
        rw [h₁]
        linarith)
    filter_upwards [hzero] with X hX _ hXU
    exact sub_eq_zero.1 (hX hXU)
  have hall : ∀ᵐ X, ∀ J J' : ℕ, J' ≤ J → X ∈ O ∩ ball 0 J' → G J' X = G J X := by
    rw [ae_all_iff]
    intro J
    rw [ae_all_iff]
    exact huniq J
  refine ⟨fun X => G (j X) X, ?_, fun φ hφ hφc hφO => ?_, ?_⟩
  · have hG2 : Measurable fun q : Space d × ℕ => G q.2 q.1 :=
      measurable_from_prod_countable_left fun J => hGm J
    exact hG2.comp (measurable_id.prodMk hjm)
  · obtain ⟨r, hr⟩ := hφc.isCompact.isBounded.subset_ball (0 : Space d)
    set J := ⌈r⌉₊
    have hJ : tsupport φ ⊆ ball 0 J := hr.trans (ball_subset_ball (Nat.le_ceil r))
    rw [hGeq J φ hφ hφc (subset_inter hφO hJ)]
    refine integral_congr_ae ?_
    filter_upwards [hall] with X hX
    by_cases hφX : φ X = 0
    · simp only [hφX, mul_zero]
    have hXs : X ∈ tsupport φ := subset_tsupport _ hφX
    have hXJ : ‖X‖ < J := mem_ball_zero_iff.1 (hJ hXs)
    rw [hX J (j X) (hjle X J hXJ) ⟨hφO hXs, hj X⟩]
  · filter_upwards [ae_all_iff.2 hGb] with X hX hXO
    exact hX (j X) ⟨hXO, hj X⟩

/-! ### The forcing density on a bounded piece -/

/-- **The forcing density on `O ∩ B_J(0)`.** Let the Green function input hold with the
conductivity `θ κ` and the density input with the density `θ`, where `θ, κ > 0`. Under the
hypotheses of the local density theorem along scales `R_k → ∞`, for every `J ∈ ℕ` there is a
measurable `σ` with `|σ| ≤ 2d - 1`, `θ κ ΔW = -σ` weakly on `O ∩ B_J(0)` and
`θ / 2 ≤ σ ≤ (2d - 1) θ` almost everywhere there. -/
theorem exists_forcing_density_inter_ball (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {v : ℕ → Site d → ℤ} {W : Space d → ℝ}
    (hW : ContinuousOn W O)
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r} ∧
        IsBurnable ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r})
    (hconv : ∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| < ε)
    (J : ℕ) :
    ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ X, |σ X| ≤ 2 * d - 1) ∧
      IsWeakLaplacianEqOn (θ * κ) W (fun X => -σ X) (O ∩ ball 0 J) ∧
      ∀ᵐ X, X ∈ O ∩ ball 0 J → θ / 2 ≤ σ X ∧ σ X ≤ (2 * d - 1) * θ := by
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set U := O ∩ ball (0 : Space d) J with hU_def
  have hU : IsOpen U := hO.inter isOpen_ball
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set M : ℝ := 2 * d - 1 with hM_def
  have hM : 0 ≤ M := by linarith
  -- the truncated charges
  set F : ℕ → Site d → ℝ := fun k =>
    Set.indicator {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k}
    (fun x => max 0 (min ((laplacian ω (v k) x : ℤ) : ℝ) M)) with hF_def
  have hF0 : ∀ k y, 0 ≤ F k y := fun k y =>
    Set.indicator_nonneg (fun _ _ => le_max_left _ _) y
  have hFM : ∀ k y, F k y ≤ M := fun k y => by
    simp only [hF_def]
    by_cases hy : y ∈ {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k}
    · rw [Set.indicator_of_mem hy]
      exact max_le hM (min_le_right _ _)
    · rw [Set.indicator_of_notMem hy]
      exact hM
  have hFs : ∀ k, Function.support (F k) ⊆
      {y | dist (toEuclidean y) (toEuclidean 0) ≤ (J : ℝ) * R k} := fun k y hy => by
    have h := Set.support_indicator_subset hy
    rw [mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
    exact h.2
  obtain ⟨ψ, hψ, σ, hσm, hσ0, hσM, hσK, hσconv⟩ :=
    exists_subseq_tendsto_scaledPairing R hR (fun _ => 0) J M F hF0 hFM hFs
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hσabs : ∀ X, |σ X| ≤ M := fun X => abs_le.2 ⟨by linarith [hσ0 X], hσM X⟩
  have hσint : Integrable σ := by
    refine (integrableOn_iff_integrable_of_support_subset
      (s := closedBall (0 : Space d) J) fun X hX => ?_).1 ?_
    · by_contra h
      exact hX (hσK X h)
    · exact Measure.integrableOn_of_bounded (isCompact_closedBall _ _).measure_lt_top.ne
        hσm.aestronglyMeasurable (M := M) (ae_of_all _ fun X => hσabs X)
  -- stability bounds on compact subsets of `O`
  have hloc : ∀ K, IsCompact K → K ⊆ O → ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ K → 0 ≤ laplacian ω (v k) x ∧ laplacian ω (v k) x ≤ 2 * d - 1 :=
    fun K hK hKO => eventually_forall_mem_Icc_of_isStableOn hO
      (fun c r hr hcr => (hstab c r hr hcr).mono fun _ h => h.1) hK hKO
  have hcast : ∀ k x, 0 ≤ laplacian ω (v k) x → laplacian ω (v k) x ≤ 2 * d - 1 →
      max 0 (min ((laplacian ω (v k) x : ℤ) : ℝ) M) = ((laplacian ω (v k) x : ℤ) : ℝ) :=
      fun k x h0 h1 => by
    have h0' : (0 : ℝ) ≤ ((laplacian ω (v k) x : ℤ) : ℝ) := by exact_mod_cast h0
    have h1' : ((laplacian ω (v k) x : ℤ) : ℝ) ≤ M := by
      rw [hM_def]
      exact_mod_cast h1
    rw [min_eq_left h1', max_eq_right h0']
  have hnorm : ∀ k x, 0 < R k → (R k)⁻¹ • toEuclidean x ∈ ball (0 : Space d) J →
      ‖toEuclidean x‖ ≤ J * R k := fun k x hRk h => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hRk,
      inv_mul_lt_iff₀ hRk] at h
    linarith
  -- the pairing equals the cluster sum for test functions supported in `U`
  have hpair : ∀ φ : Space d → ℝ, tsupport φ ⊆ U → IsCompact (tsupport φ) → ∀ᶠ k in atTop,
      scaledPairing (R k) 0 (F k) φ = (R k)⁻¹ ^ d *
        ∑ᶠ x ∈ infiniteCluster ω,
          ((laplacian ω (v k) x : ℤ) : ℝ) * φ ((R k)⁻¹ • toEuclidean x) := by
    intro φ hφU hφc
    filter_upwards [hloc _ hφc (hφU.trans inter_subset_left), hR.eventually_gt_atTop 0] with
      k hk hRk
    rw [scaledPairing, zpow_neg, zpow_natCast, inv_pow, finsum_mem_def]
    congr 1
    refine finsum_congr fun y => ?_
    rw [toEuclidean_zero, sub_zero]
    by_cases hyV : y ∈ infiniteCluster ω
    · rw [Set.indicator_of_mem hyV]
      by_cases hφy : φ ((R k)⁻¹ • toEuclidean y) = 0
      · rw [hφy, mul_zero, mul_zero]
      · have hmem : (R k)⁻¹ • toEuclidean y ∈ tsupport φ := subset_tsupport _ hφy
        obtain ⟨h0, h1⟩ := hk y hyV hmem
        have hyS : y ∈ {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k} :=
          ⟨hyV, hnorm k y hRk (hφU hmem).2⟩
        simp only [hF_def, Set.indicator_of_mem hyS, hcast k y h0 h1]
    · have hyS : y ∉ {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k} := fun h => hyV h.1
      simp only [hF_def, Set.indicator_of_notMem hyS, Set.indicator_of_notMem hyV, zero_mul]
  -- the weak equation
  have hweq : IsWeakLaplacianEqOn (θ * κ) W (fun X => -σ X) U := by
    refine isWeakLaplacianEqOn_of_tendsto_of_hasGreenInput hd (mul_pos hθ hκ) hθ hgreen hdens
      (R := fun j => R (ψ j))
      (hR.comp hψt) hU (hW.mono inter_subset_left) hσm (fun K _ _ => ⟨M, fun X _ => hσabs X⟩)
      (v := fun j x => (v (ψ j) x : ℝ)) ?_ ?_ ?_
    · intro K hK hKU ε hε
      exact hψt.eventually (hconv K hK (hKU.trans inter_subset_left) ε hε)
    · intro K hK hKU
      refine ⟨M, hψt.eventually (p := fun k => ∀ x ∈ infiniteCluster ω,
        (R k)⁻¹ • toEuclidean x ∈ K → |laplacian ω (fun y => (v k y : ℝ)) x| ≤ M)
        ((hloc K hK (hKU.trans inter_subset_left)).mono fun k hk x hx hxK => ?_)⟩
      rw [laplacian_intCast_apply]
      obtain ⟨h0, h1⟩ := hk x hx hxK
      rw [← hcast k x h0 h1, abs_of_nonneg (le_max_left _ _)]
      exact max_le hM (min_le_right _ _)
    · intro φ hφ hφc hφU
      have h₁ := tendsto_scaledPairing_of_hasCompactSupport (l := R)
        (z := fun _ => 0) (f := F) (ψ := ψ) hσconv hφ hφc
      have h₂ : ∀ᶠ j in atTop, scaledPairing (R (ψ j)) 0 (F (ψ j)) φ =
          (R (ψ j))⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω,
            laplacian ω (fun y => (v (ψ j) y : ℝ)) x * φ ((R (ψ j))⁻¹ • toEuclidean x) := by
        filter_upwards [hψt.eventually (hpair φ hφU hφc)] with j hj
        rw [hj]
        simp only [laplacian_intCast_apply]
      exact h₁.congr' h₂
  -- test functions for balls
  have hcut : ∀ (c : Space d) (r s : ℝ), r < s → ∃ φ : Space d → ℝ, Continuous φ ∧
      HasCompactSupport φ ∧ (∀ X, 0 ≤ φ X ∧ φ X ≤ 1) ∧ (∀ X ∈ closedBall c r, φ X = 1) ∧
      ∀ X, s ≤ dist X c → φ X = 0 := fun c r s hrs => by
    obtain ⟨φ, L, hφL, hφ01, hφ1, hφ0⟩ := exists_lipschitzWith_cutoff c hrs
    refine ⟨φ, hφL.continuous, HasCompactSupport.intro (isCompact_closedBall c s)
      fun X hX => hφ0 X ?_, hφ01, hφ1, hφ0⟩
    rw [mem_closedBall, not_le] at hX
    exact hX.le
  have hiφ : ∀ φ : Space d → ℝ, Continuous φ → (∀ X, 0 ≤ φ X ∧ φ X ≤ 1) →
      Integrable fun X => φ X * σ X := fun φ hφ hφ01 =>
    hσint.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ fun X => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ01 X).1]
      exact (hφ01 X).2)
  -- upper bound on balls
  have hup : ∀ (c : Space d) (r s : ℝ), r < s →
      ∫ X in ball c r, σ X ≤ M * (θ * volume.real (ball c s)) := by
    intro c r s hrs
    obtain ⟨φ, hφ, hφc, hφ01, hφ1, hφ0⟩ := hcut c r s hrs
    have h₁ := tendsto_scaledPairing_of_hasCompactSupport (l := R)
        (z := fun _ => 0) (f := F) (ψ := ψ) hσconv hφ hφc
    have h₂ := ((hdens.tendsto_card_ball hR c s).comp hψt).const_mul M
    have hle : ∀ᶠ j in atTop, scaledPairing (R (ψ j)) 0 (F (ψ j)) φ ≤
        M * ((R (ψ j))⁻¹ ^ d * ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧
          (R (ψ j))⁻¹ • toEuclidean x ∈ ball c s}, (1 : ℝ)) := by
      filter_upwards [hψt.eventually (hR.eventually_gt_atTop 0)] with j hRj
      set k := ψ j
      have hfin := finite_setOf_mem_infiniteCluster_smul_mem_ball ω hRj c s
      set E := hfin.toFinset
      have hc : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c s),
          (1 : ℝ) = E.card := by
        have h := finsum_mem_eq_finite_toFinset_sum (fun _ => (1 : ℝ)) hfin
        rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
        exact h
      rw [scaledPairing_eq_sum (hFs k) φ]
      change _ ≤ M * ((R k)⁻¹ ^ d *
        ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c s), (1 : ℝ))
      rw [hc]
      have hP : 0 ≤ (R k)⁻¹ ^ d := by positivity
      have hsum : ∑ y ∈ siteBall 0 (J * R k), F k y * φ (scaledPos (R k) 0 y) ≤ M * E.card := by
        calc ∑ y ∈ siteBall 0 (J * R k), F k y * φ (scaledPos (R k) 0 y)
            ≤ ∑ y ∈ siteBall 0 (J * R k), M * (if y ∈ E then 1 else 0) := by
              refine Finset.sum_le_sum fun y _ => ?_
              by_cases hyE : y ∈ E
              · simp only [hyE, ↓reduceIte, mul_one]
                calc F k y * φ (scaledPos (R k) 0 y) ≤ M * 1 :=
                      mul_le_mul (hFM k y) (hφ01 _).2 (hφ01 _).1 hM
                  _ = M := mul_one M
              · simp only [hyE, ↓reduceIte, mul_zero]
                rw [Set.Finite.mem_toFinset] at hyE
                by_cases hyV : y ∈ infiniteCluster ω
                · have hd : s ≤ dist (scaledPos (R k) 0 y) c := by
                    rw [scaledPos, toEuclidean_zero, sub_zero]
                    by_contra h
                    exact hyE ⟨hyV, mem_ball.2 (not_le.1 h)⟩
                  rw [hφ0 _ hd, mul_zero]
                · have hyS : y ∉ {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k} :=
                    fun h => hyV h.1
                  simp only [hF_def, Set.indicator_of_notMem hyS, zero_mul, le_refl]
          _ = M * ((siteBall 0 (J * R k)).filter (· ∈ E)).card := by
              rw [← Finset.mul_sum, Finset.sum_boole]
          _ ≤ M * E.card := by
              refine mul_le_mul_of_nonneg_left ?_ hM
              exact_mod_cast Finset.card_le_card fun x hx => (Finset.mem_filter.1 hx).2
      calc (R k)⁻¹ ^ d * ∑ y ∈ siteBall 0 (J * R k), F k y * φ (scaledPos (R k) 0 y)
          ≤ (R k)⁻¹ ^ d * (M * E.card) := mul_le_mul_of_nonneg_left hsum hP
        _ = M * ((R k)⁻¹ ^ d * E.card) := by ring
    have hlim := le_of_tendsto_of_tendsto h₁ h₂ hle
    have hball : ∫ X in ball c r, σ X ≤ ∫ X, φ X * σ X := by
      calc ∫ X in ball c r, σ X = ∫ X in ball c r, φ X * σ X := by
            refine setIntegral_congr_fun measurableSet_ball fun X hX => ?_
            rw [hφ1 X (ball_subset_closedBall hX), one_mul]
        _ ≤ ∫ X, φ X * σ X := setIntegral_le_integral (hiφ φ hφ hφ01)
            (ae_of_all _ fun X => mul_nonneg (hφ01 X).1 (hσ0 X))
    exact hball.trans hlim
  -- lower bound on balls
  have hlow : ∀ (c : Space d) (r' r s : ℝ), 0 < r' → r' < r → r < s → closedBall c r ⊆ U →
      θ * (2 * d * volume.real (ball c r') - (2 * d - 1) * volume.real (ball c r)) / 2 ≤
        ∫ X in ball c s, σ X := by
    intro c r' r s hr' hr'r hrs hcU
    obtain ⟨φ, hφ, hφc, hφ01, hφ1, hφ0⟩ := hcut c r s hrs
    have h₁ := tendsto_scaledPairing_of_hasCompactSupport (l := R)
        (z := fun _ => 0) (f := F) (ψ := ψ) hσconv hφ hφc
    have hev := hstab c r (hr'.trans hr'r) (hcU.trans inter_subset_left)
    have hbound : θ * (2 * d * volume.real (ball c r') - (2 * d - 1) * volume.real (ball c r)) /
        2 ≤ ∫ X, φ X * σ X := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hsum := eventually_sum_ge_of_isBurnable hdens (s := fun k => laplacian ω (v k))
        hR hr'r (hev.mono fun _ h => h.2) (mul_pos two_pos hε)
      have hge : ∀ᶠ j in atTop, θ * (2 * d * volume.real (ball c r') -
          (2 * d - 1) * volume.real (ball c r)) / 2 - ε ≤
            scaledPairing (R (ψ j)) 0 (F (ψ j)) φ := by
        filter_upwards [hψt.eventually hsum, hψt.eventually hev,
          hψt.eventually (hR.eventually_gt_atTop 0)] with j hj hjs hRj
        set k := ψ j
        have hfin := finite_setOf_mem_infiniteCluster_smul_mem_ball ω hRj c r
        set E := hfin.toFinset
        have hsE : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r),
            ((laplacian ω (v k) x : ℤ) : ℝ) = ∑ x ∈ E, ((laplacian ω (v k) x : ℤ) : ℝ) :=
          finsum_mem_eq_finite_toFinset_sum (fun x => ((laplacian ω (v k) x : ℤ) : ℝ)) hfin
        change _ ≤ 2 * ((R k)⁻¹ ^ d * ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧
          (R k)⁻¹ • toEuclidean x ∈ ball c r),
          ((laplacian ω (v k) x : ℤ) : ℝ)) at hj
        rw [hsE] at hj
        have hEsub : E ⊆ siteBall 0 (J * R k) := fun x hx => by
          rw [Set.Finite.mem_toFinset] at hx
          rw [mem_siteBall, toEuclidean_zero, dist_zero_right]
          exact hnorm k x hRj (hcU (ball_subset_closedBall hx.2)).2
        have hFE : ∀ x ∈ E, F k x * φ (scaledPos (R k) 0 x) = ((laplacian ω (v k) x : ℤ) : ℝ) := by
          intro x hx
          rw [Set.Finite.mem_toFinset] at hx
          have hxS : x ∈ {x | x ∈ infiniteCluster ω ∧ ‖toEuclidean x‖ ≤ J * R k} :=
            ⟨hx.1, hnorm k x hRj (hcU (ball_subset_closedBall hx.2)).2⟩
          obtain ⟨h0, hlt⟩ := hjs.1 x hx
          have h2 : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le_two_mul ω x
          have h1 : laplacian ω (v k) x ≤ 2 * d - 1 := by omega
          have hφx : φ (scaledPos (R k) 0 x) = 1 := by
            rw [scaledPos, toEuclidean_zero, sub_zero]
            exact hφ1 _ (ball_subset_closedBall hx.2)
          simp only [hF_def, Set.indicator_of_mem hxS, hcast k x h0 h1, hφx, mul_one]
        rw [scaledPairing_eq_sum (hFs k) φ]
        have hP : 0 ≤ (R k)⁻¹ ^ d := by positivity
        have hmono : ∑ x ∈ E, ((laplacian ω (v k) x : ℤ) : ℝ) ≤
            ∑ y ∈ siteBall 0 (J * R k), F k y * φ (scaledPos (R k) 0 y) := by
          rw [← Finset.sum_congr rfl hFE]
          exact Finset.sum_le_sum_of_subset_of_nonneg hEsub fun y _ _ =>
            mul_nonneg (hF0 k y) (hφ01 _).1
        have := mul_le_mul_of_nonneg_left hmono hP
        linarith
      have := ge_of_tendsto h₁ hge
      linarith
    have hball : ∫ X, φ X * σ X ≤ ∫ X in ball c s, σ X := by
      calc ∫ X, φ X * σ X = ∫ X in ball c s, φ X * σ X := by
            refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun X hX => ?_).symm
            rw [mem_ball, not_lt] at hX
            rw [hφ0 X hX, zero_mul]
        _ ≤ ∫ X in ball c s, σ X := by
            refine setIntegral_mono_on (hiφ φ hφ hφ01).integrableOn hσint.integrableOn
              measurableSet_ball fun X _ => ?_
            calc φ X * σ X ≤ 1 * σ X := mul_le_mul_of_nonneg_right (hφ01 X).2 (hσ0 X)
              _ = σ X := one_mul _
    exact hbound.trans hball
  -- bounds on ball averages
  set v₁ := volume.real (ball (0 : Space d) 1)
  have hballs : ∀ c s, 0 < s → closedBall c s ⊆ U →
      θ / 2 * volume.real (ball c s) ≤ ∫ X in ball c s, σ X ∧
        ∫ X in ball c s, σ X ≤ M * θ * volume.real (ball c s) := by
    intro c s hs hcU
    rw [measureReal_ball_eq c hs]
    constructor
    · have ht : Tendsto (fun τ : ℝ => θ * (2 * d * ((s - 2 * τ) ^ d * v₁) -
          (2 * d - 1) * ((s - τ) ^ d * v₁)) / 2) (𝓝[>] 0)
          (𝓝 (θ * (2 * d * ((s - 2 * 0) ^ d * v₁) - (2 * d - 1) * ((s - 0) ^ d * v₁)) / 2)) :=
        ((by fun_prop : Continuous fun τ : ℝ => θ * (2 * d * ((s - 2 * τ) ^ d * v₁) -
          (2 * d - 1) * ((s - τ) ^ d * v₁)) / 2).tendsto 0).mono_left nhdsWithin_le_nhds
      have hval : θ * (2 * d * ((s - 2 * 0) ^ d * v₁) - (2 * d - 1) * ((s - 0) ^ d * v₁)) / 2 =
          θ / 2 * (s ^ d * v₁) := by ring
      rw [hval] at ht
      refine le_of_tendsto ht ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hs)] with τ hτ
      obtain ⟨hτ0, hτs⟩ := hτ
      have h := hlow c (s - 2 * τ) (s - τ) s (by linarith) (by linarith) (by linarith)
        ((closedBall_subset_closedBall (by linarith)).trans hcU)
      rwa [measureReal_ball_eq c (by linarith : 0 < s - 2 * τ),
        measureReal_ball_eq c (by linarith : 0 < s - τ)] at h
    · have ht : Tendsto (fun s' : ℝ => M * (θ * (s' ^ d * v₁))) (𝓝[>] s)
          (𝓝 (M * (θ * (s ^ d * v₁)))) :=
        ((by fun_prop : Continuous fun s' : ℝ => M * (θ * (s' ^ d * v₁))).tendsto s).mono_left
          nhdsWithin_le_nhds
      have hval : M * (θ * (s ^ d * v₁)) = M * θ * (s ^ d * v₁) := by ring
      rw [hval] at ht
      refine ge_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin] with s' hs'
      have h := hup c s s' hs'
      rw [measureReal_ball_eq c (hs.trans hs')] at h
      exact h
  have hae := ae_mem_Icc_of_forall_setIntegral_ball hU hσm.aestronglyMeasurable
    (M := M) (ae_of_all _ fun X _ => hσabs X) hballs
  exact ⟨σ, hσm, hσabs, hweq, hae⟩

/-! ### The forcing density -/

/-- **The forcing density of a scaled limit.** Let the Green function input hold with the
conductivity `θ κ` and the density input with the density `θ`, where `θ, κ > 0`. Let
`N k → ∞`, `R_k = n_k^{1/d}`, and let `O` be open. Let `v_k` be integer valued
with `L v_k` stable and burnable on the cluster sites `x` with `x / R_k ∈ B`, for all large `k`
and every ball `B` with `B̄ ⊆ O`, and let `v_k / R_k² → W` locally uniformly on `O` in the
coordinates `x / R_k`, with `W` continuous on `O`. Then there is a measurable `g` with
`-κ ΔW = g` weakly on `O` and `1 / 2 ≤ g ≤ 2d - 1` almost everywhere on `O`; moreover `W` is
`C¹` on `O` and `{X ∈ O : ∇W(X) = 0}` is a null set. -/
theorem exists_forcing_density (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {v : ℕ → Site d → ℤ} {W : Space d → ℝ}
    (hW : ContinuousOn W O)
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r} ∧
        IsBurnable ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r})
    (hconv : ∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) :
    ∃ g : Space d → ℝ, Measurable g ∧ IsWeakLaplacianEqOn κ W (fun X => -g X) O ∧
      (∀ᵐ X, X ∈ O → 1 / 2 ≤ g X ∧ g X ≤ 2 * d - 1) ∧ ContDiffOn ℝ 1 W O ∧
      volume {X | X ∈ O ∧ fderiv ℝ W X = 0} = 0 := by
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN
  choose σ hσm hσB hσeq hσb using fun J : ℕ =>
    exists_forcing_density_inter_ball hd hθ hκ hgreen hdens hR hO hW hstab hconv J
  obtain ⟨g, hgm, hgeq, hgb⟩ := exists_isWeakLaplacianEqOn_of_inter_ball (a := 1 / 2)
    (b := 2 * d - 1) (B := (2 * d - 1) / θ) hO (fun J X => σ J X / θ)
    (fun J => (hσm J).div_const θ)
    (fun J X => by
      rw [abs_div, abs_of_pos hθ]
      exact div_le_div_of_nonneg_right (hσB J X) hθ.le)
    (fun J => by
      simpa only [neg_div] using
        IsWeakLaplacianEqOn.div_const (θ := θ) (κ := κ) (hσeq J) hθ.ne')
    (fun J => (hσb J).mono fun X h hX => by
      obtain ⟨h₁, h₂⟩ := h hX
      refine ⟨(le_div_iff₀ hθ).2 ?_, (div_le_iff₀ hθ).2 h₂⟩
      linarith)
  have hgabs : ∀ᵐ X, X ∈ O → |g X| ≤ 2 * d - 1 := hgb.mono fun X h hX =>
    abs_le.2 ⟨by linarith [(h hX).1, (h hX).2], (h hX).2⟩
  have hgabs' : ∀ᵐ X, X ∈ O → |(fun X => -g X) X| ≤ 2 * d - 1 :=
    hgabs.mono fun X h hX => by rw [abs_neg]; exact h hX
  exact ⟨g, hgm, hgeq, hgb,
    hgeq.contDiffOn_one hd hκ hO hW hgm.neg.aestronglyMeasurable hgabs',
    volume_fderiv_eq_zero_of_ge hd hκ hO hgeq hW hgm.aestronglyMeasurable hgabs
      (hgb.mono fun X h hX => (h hX).1)⟩

/-- **The forcing density of a scaled limit in a good environment.** See
`exists_forcing_density`; here `θ = θ(p)` and the conductivity is `θ(p) κ`. -/
theorem IsGoodEnvironment.exists_forcing_density (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {O : Set (Space d)} (hO : IsOpen O) {v : ℕ → Site d → ℤ} {W : Space d → ℝ}
    (hW : ContinuousOn W O)
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r} ∧
        IsBurnable ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (scale d (N k))⁻¹ • toEuclidean x ∈ ball c r})
    (hconv : ∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (scale d (N k))⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / scale d (N k) ^ 2 - W ((scale d (N k))⁻¹ • toEuclidean x)| < ε) :
    ∃ g : Space d → ℝ, Measurable g ∧ IsWeakLaplacianEqOn κ W (fun X => -g X) O ∧
      (∀ᵐ X, X ∈ O → 1 / 2 ≤ g X ∧ g X ≤ 2 * d - 1) ∧ ContDiffOn ℝ 1 W O ∧
      volume {X | X ∈ O ∧ fderiv ℝ W X = 0} = 0 :=
  SandpileBall.exists_forcing_density hd hθ hκ hω.green hω.density hN hO hW hstab hconv

end SandpileBall
