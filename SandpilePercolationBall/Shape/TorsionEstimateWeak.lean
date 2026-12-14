import SandpilePercolationBall.Percolation.DensityAt
import SandpilePercolationBall.Percolation.RiemannSum
import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Continuum.Mollifier
import SandpilePercolationBall.Continuum.LatticeCompactnessCount
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Weak convergence of the unit charges on balls of the infinite cluster

Let `D_k = clusterBall ω y_k r_k` be the sites of the infinite cluster `V` at distance less than
`r_k` from `y_k`, with `r_k → ∞`, and suppose that the cluster has density `θ` at the centers
`y_k` and scales `r_k` in the sense of `HasDensityAt` (radius `2`). Then the unit charges on
`D_k`, rescaled by `r_k`, converge weakly to the uniform density `θ 1_{B_1}`:
for every continuous `φ` with compact support,
`r_k^{-d} ∑_{z ∈ D_k} φ((z - y_k) / r_k) → θ ∫_{B_1} φ`.

`HasDensityAt` only applies to Lipschitz tests supported in the ball of radius `2`. A continuous
function with compact support is approximated uniformly on the unit ball by such tests
(`exists_lipschitzWith_abs_sub_le`): cut it off outside the ball of radius `3/2` and mollify at a
scale below `1/2`. The error is controlled by the number of sites in `D_k`, which is
`O(r_k^d)` by a lattice-point count.

## Main statements

* `exists_lipschitzWith_abs_sub_le`: uniform approximation on the unit ball by Lipschitz
  functions vanishing outside the ball of radius `2`.
* `card_clusterBall_mul_le`: `#D · r^{-d}` is bounded for `r ≥ 1`.
* `tendsto_inv_pow_mul_finsum_ite_mem_clusterBall`: the weak convergence.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Lipschitz approximation -/

/-- **Lipschitz approximation on the unit ball.** A continuous function `φ` with compact
support is uniformly approximated on the open unit ball, within any `η > 0`, by a bounded
Lipschitz function vanishing outside the ball of radius `2`.

The approximation is the mollification at a small scale `δ' ≤ 1/2` of `φ χ`, where the cutoff
`χ` equals `1` on the closed unit ball and vanishes outside the ball of radius `3/2`. -/
theorem exists_lipschitzWith_abs_sub_le {φ : Space d → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {η : ℝ} (hη : 0 < η) :
    ∃ ψ : Space d → ℝ, ∃ L : NNReal, ∃ B : ℝ, LipschitzWith L ψ ∧ (∀ X, |ψ X| ≤ B) ∧
      (∀ X, 2 < ‖X‖ → ψ X = 0) ∧ ∀ X ∈ ball (0 : Space d) 1, |ψ X - φ X| ≤ η := by
  set χ := radialBump (0 : Space d) 1 (3 / 2)
  set φ' : Space d → ℝ := fun X => φ X * χ X with hφ'_def
  have hφ'c : Continuous φ' := hφ.mul (continuous_radialBump _ _ _)
  have hφ'cs : HasCompactSupport φ' := hφc.mul_right
  have hloc : LocallyIntegrable φ' volume := hφ'c.locallyIntegrable
  have hφ'_eq : ∀ X ∈ closedBall (0 : Space d) 1, φ' X = φ X := fun X hX => by
    simp only [hφ'_def, χ, radialBump_eq_one (by norm_num : (1 : ℝ) < 3 / 2) hX, mul_one]
  have hφ'_zero : ∀ X : Space d, 3 / 2 ≤ ‖X‖ → φ' X = 0 := fun X hX => by
    have hX' : 3 / 2 ≤ dist X 0 := by rwa [dist_zero_right]
    simp only [hφ'_def, χ, radialBump_eq_zero (by norm_num : (1 : ℝ) < 3 / 2) hX', mul_zero]
  obtain ⟨δ, hδ, hunif⟩ :=
    Metric.uniformContinuous_iff.1 (hφ'cs.uniformContinuous_of_continuous hφ'c) η hη
  set δ' := min (δ / 2) (1 / 2) with hδ'_def
  have hδ' : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'δ : δ' < δ := (min_le_left _ _).trans_lt (by linarith)
  have hδ'h : δ' ≤ 1 / 2 := min_le_right _ _
  set ψ := mollify volume δ' φ'
  have hψ_zero : ∀ X : Space d, 2 < ‖X‖ → ψ X = 0 := by
    intro X hX
    have h := abs_mollify_sub_mollify_le (μ := volume) hδ' hloc
      (locallyIntegrable_const (0 : ℝ)) (x := X) (ε := 0) fun t ht => by
        have ht' : ‖t‖ ≤ δ' := mem_closedBall_zero_iff.1 ht
        have h₁ : ‖X‖ - ‖t‖ ≤ ‖X - t‖ := norm_sub_norm_le X t
        rw [hφ'_zero (X - t) (by linarith), sub_zero, abs_zero]
    rw [mollify_const hδ', sub_zero] at h
    exact abs_nonpos_iff.1 h
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.intro (isCompact_closedBall 0 2) fun X hX =>
      hψ_zero X (by simpa using hX)
  have hψs : ContDiff ℝ 1 ψ := contDiff_mollify hδ' hloc
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψc hψs one_ne_zero
  obtain ⟨B, hB⟩ := hψc.exists_bound_of_continuous hψs.continuous
  refine ⟨ψ, L, B, hL, fun X => by simpa using hB X, hψ_zero, fun X hX => ?_⟩
  rw [← hφ'_eq X (ball_subset_closedBall hX)]
  refine abs_mollify_sub_le hδ' hloc fun t ht => ?_
  have ht' : dist (X - t) X < δ := by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
    exact (mem_closedBall_zero_iff.1 ht).trans_lt hδ'δ
  exact (hunif ht').le

/-! ### Counting the sites of a ball -/

/-- **Lattice-point count in a ball.** For `r ≥ 1`, the number of sites of `clusterBall ω y r`
is at most `r^d` times the volume of the closed `√d`-thickening of the closed unit ball. -/
theorem card_clusterBall_mul_le (ω : Config d) (y : Site d) {r : ℝ} (hr : 1 ≤ r) :
    ((clusterBall ω y r).card : ℝ) * r⁻¹ ^ d ≤
      volume.real (cthickening √d (closedBall (0 : Space d) 1)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hfin : ∀ ε : ℝ, volume (cthickening ε (closedBall (0 : Space d) 1)) ≠ ⊤ := fun ε =>
    (isBounded_closedBall.cthickening).measure_lt_top.ne
  have hS : ∀ z ∈ clusterBall ω y r, scaledPos r y z ∈ closedBall (0 : Space d) 1 :=
    fun z hz => scaledPos_mem_closedBall hr₀ (by
      rw [one_mul]
      exact (mem_clusterBall.1 hz).2.le)
  refine (card_mul_le_volume_real_cthickening hr₀ y hS (hfin _)).trans ?_
  refine measureReal_mono (cthickening_mono ?_ _) (hfin _)
  have h₁ : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have h₂ : 0 ≤ √(d : ℝ) := Real.sqrt_nonneg _
  calc √(d : ℝ) * r⁻¹ ≤ √(d : ℝ) * 1 := mul_le_mul_of_nonneg_left h₁ h₂
    _ = √(d : ℝ) := mul_one _

/-! ### Weak convergence -/

/-- A finite sum weighted by the indicator of a finset is the sum over the finset. -/
lemma finsum_ite_mem_mul (D : Finset (Site d)) (F : Site d → ℝ) :
    ∑ᶠ z, (if z ∈ D then (1 : ℝ) else 0) * F z = ∑ z ∈ D, F z := by
  rw [finsum_eq_sum_of_support_subset _ (s := D) fun z hz => by
    rw [Finset.mem_coe]
    by_contra h
    simp [h] at hz]
  exact Finset.sum_congr rfl fun z hz => by simp [hz]

/-- The rescaled sites of `clusterBall ω y s` are the sites of the infinite cluster whose
rescaled position lies in the open unit ball. -/
lemma setOf_smul_mem_ball_eq_clusterBall (ω : Config d) (y : Site d) {s : ℝ} (hs : 0 < s) :
    {x | x ∈ infiniteCluster ω ∧ s⁻¹ • (toEuclidean x - toEuclidean y) ∈ ball (0 : Space d) 1} =
      ↑(clusterBall ω y s) := by
  ext x
  rw [Finset.mem_coe, mem_clusterBall, Set.mem_ofPred_eq, mem_ball_zero_iff, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← dist_eq_norm, inv_mul_lt_iff₀ hs, mul_one]

/-- The integral against the uniform density `θ 1_{B_1}`. -/
lemma integral_mul_indicator_ball (θ : ℝ) (φ : Space d → ℝ) :
    ∫ Y, φ Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y =
      θ * ∫ Y in ball (0 : Space d) 1, φ Y := by
  simp_rw [← Set.indicator_mul_right]
  rw [integral_indicator measurableSet_ball, integral_mul_const, mul_comm]

/-- `s^{-d}` as a real power and as a natural power of `s⁻¹`. -/
private lemma rpow_neg_natCast_eq_inv_pow {s : ℝ} (hs : 0 < s) (d : ℕ) :
    s ^ (-(d : ℝ)) = s⁻¹ ^ d := by
  rw [Real.rpow_neg hs.le, Real.rpow_natCast, inv_pow]

/-- Scalar core of the weak convergence: the three errors add up to less than `η`. -/
private lemma abs_sub_lt_of_three {S S' I I' θ c V₀ Vb η η' e : ℝ} (hη : 0 < η)
    (hη' : η' = η / (4 * (V₀ + |θ| * Vb + 1))) (hV₀ : 0 ≤ V₀) (hVb : 0 ≤ Vb)
    (h₁ : |c * S - c * S'| ≤ V₀ * η') (h₂ : |c * S' - θ * I'| ≤ e) (he : e < η / 2)
    (h₃ : |I' - I| ≤ η' * Vb) :
    |c * S - θ * I| < η := by
  have hden : 0 < 4 * (V₀ + |θ| * Vb + 1) := by positivity
  have hη'₀ : 0 ≤ η' := by rw [hη']; positivity
  have hkey : (V₀ + |θ| * Vb) * η' ≤ η / 4 := by
    rw [hη', mul_div_assoc']
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    nlinarith [abs_nonneg θ]
  have h₄ : |θ * I' - θ * I| ≤ |θ| * (η' * Vb) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left h₃ (abs_nonneg θ)
  have h₅ := abs_sub_le (c * S) (c * S') (θ * I)
  have h₆ := abs_sub_le (c * S') (θ * I') (θ * I)
  nlinarith [abs_nonneg θ]

/-- **Weak convergence of the unit charges on balls.** Let `r_k → ∞` and suppose that,
eventually, the infinite cluster has density `θ` at the center `y_k` and scale `r_k` with
radius `2` (`HasDensityAt ω θ 2 C (y k) (r k)`). Then for every continuous `φ` with compact
support, `r_k^{-d} ∑_{z ∈ D_k} φ((z - y_k) / r_k) → ∫ φ θ 1_{B_1}`, where
`D_k = clusterBall ω (y k) (r k)`. -/
theorem tendsto_inv_pow_mul_finsum_ite_mem_clusterBall {ω : Config d} {θ C : ℝ}
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {y : ℕ → Site d}
    (hdens : ∀ᶠ k in atTop, HasDensityAt ω θ 2 C (y k) (r k))
    (φ : Space d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun k => (r k)⁻¹ ^ d * ∑ᶠ z, (if z ∈ clusterBall ω (y k) (r k) then 1 else 0) *
        φ ((r k)⁻¹ • (toEuclidean z - toEuclidean (y k))))
      atTop (𝓝 (∫ Y, φ Y * (ball (0 : Space d) 1).indicator (fun _ => θ) Y)) := by
  rw [integral_mul_indicator_ball]
  simp_rw [finsum_ite_mem_mul]
  rw [Metric.tendsto_nhds]
  intro η hη
  set V₀ := volume.real (cthickening √d (closedBall (0 : Space d) 1))
  set Vb := volume.real (ball (0 : Space d) 1)
  have hV₀ : 0 ≤ V₀ := measureReal_nonneg
  have hVb : 0 ≤ Vb := measureReal_nonneg
  set η' := η / (4 * (V₀ + |θ| * Vb + 1)) with hη'_def
  have hη' : 0 < η' := by positivity
  obtain ⟨ψ, L, B, hψL, hψB, hψ2, hψφ⟩ := exists_lipschitzWith_abs_sub_le hφ hφc hη'
  have hlim : Tendsto (fun k => C * ((L : ℝ) + B) * r k ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hr).const_mul
      (C * ((L : ℝ) + B))
  filter_upwards [hdens, hr.eventually_ge_atTop 1,
    (tendsto_order.1 hlim).2 (η / 2) (by positivity)] with k hk hk₁ hke
  have hk₀ : 0 < r k := zero_lt_one.trans_le hk₁
  set D := clusterBall ω (y k) (r k)
  set X : Site d → Space d := fun z => (r k)⁻¹ • (toEuclidean z - toEuclidean (y k))
  have hXD : ∀ z ∈ D, X z ∈ ball (0 : Space d) 1 := fun z hz => by
    have := (setOf_smul_mem_ball_eq_clusterBall ω (y k) hk₀).symm ▸ Finset.mem_coe.2 hz
    exact this.2
  -- the Lipschitz test
  have h₂ := hk ψ L B 0 1 hψL hψB (fun X hX => hψ2 X hX) (by norm_num)
  rw [setOf_smul_mem_ball_eq_clusterBall ω (y k) hk₀, finsum_mem_coe_finset,
    rpow_neg_natCast_eq_inv_pow hk₀] at h₂
  -- replacing `φ` by `ψ` in the sum
  have h₁ : |(r k)⁻¹ ^ d * ∑ z ∈ D, φ (X z) - (r k)⁻¹ ^ d * ∑ z ∈ D, ψ (X z)| ≤ V₀ * η' := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
    have hsum : |∑ z ∈ D, (φ (X z) - ψ (X z))| ≤ D.card * η' := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [abs_sub_comm]
      exact hψφ (X z) (hXD z hz)
    calc (r k)⁻¹ ^ d * |∑ z ∈ D, (φ (X z) - ψ (X z))| ≤ (r k)⁻¹ ^ d * (D.card * η') :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (D.card * (r k)⁻¹ ^ d) * η' := by ring
      _ ≤ V₀ * η' := mul_le_mul_of_nonneg_right (card_clusterBall_mul_le ω (y k) hk₁) hη'.le
  -- replacing `ψ` by `φ` in the integral
  have hint : ∀ f : Space d → ℝ, Continuous f → IntegrableOn f (ball (0 : Space d) 1) :=
    fun f hf => (hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  have h₃ : |(∫ Y in ball (0 : Space d) 1, ψ Y) - ∫ Y in ball (0 : Space d) 1, φ Y| ≤
      η' * Vb := by
    rw [← integral_sub (hint ψ hψL.continuous) (hint φ hφ), ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun Y hY => ?_
    rw [Real.norm_eq_abs]
    exact hψφ Y hY
  rw [Real.dist_eq]
  exact abs_sub_lt_of_three hη hη'_def hV₀ hVb h₁ h₂ hke h₃

end SandpileBall
