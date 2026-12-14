import SandpilePercolationBall.Green.HeatKernelBody
import SandpilePercolationBall.Green.GreenFromHeatKernelStatement
import Rigidity.Proofs.Green.LazyCarneVaropoulos

/-!
# Theorem 2 of Dario and Gu in dimension two at the variance of Theorem 1

If Theorem 1 of Dario and Gu holds in dimension two with the variance `σ`
(`HeatKernelBodyD 2 p σ`), then Theorem 2 holds for the conductivity `σθ/2` of the homogenized
Green function, and the Green column exists: it is the renormalized time integral
`G(x) = ∫_0^∞ (p(t, x, y) - p(t, y, y)) dt` of the heat kernel
(`greenEstimateLP_two_of_heatKernelBody`).

The `d`-dimensional objects of `HeatKernelBodyD` are the planar ones at `d = 2`: the heat kernels
`openHeatD` and `openHeat` agree by definition, the Gaussian kernels agree since
`(2πσt)^{-2/2} = (2πσt)^{-1}` (`gaussianHeatD_two`), and the exponent `-2/2 - (1/2 - δ)` is
`-1 - (1/2 - δ)`.

The proof is that of `Rigidity.Green.supercriticalBondGreenQuantitativeTwo_of_smallTime`, with the
variance fixed instead of obtained from an existential, and with the time integral itself as the
witness, so that the Liouville theorem, which there identifies every Green column with it, is not
needed. The random constant is `K(y) = -∫_0^∞ (p(t, y, y) - θ^{-1} p̄(t, e)) dt` on
`{y ∈ 𝒞_∞}` (`greenConstant`), and the minimal scale is `max(T(y), 1)`. The small-time input is
the Carne–Varopoulos bound `heatSmallTimeTwo`.
-/

namespace SandpileBall

open MeasureTheory Set Filter

/-- In dimension two, the `d`-dimensional Gaussian kernel is the planar one. -/
theorem gaussianHeatD_two (σ t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    Rigidity.Green.gaussianHeatD 2 σ t z = Rigidity.Green.gaussianHeat σ t z := by
  unfold Rigidity.Green.gaussianHeatD Rigidity.Green.gaussianHeat
  rw [show -(((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]

/- The proof is adapted from Percolation-Rigidity, commit
bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b, file `Rigidity/Proofs/Green/PlanarGreenQuantitative.lean`,
theorem `supercriticalBondGreenQuantitativeTwo_of_smallTime`. -/
open LatticeProb.Percolation Rigidity.Green in
/-- **Theorem 2 of Dario and Gu in dimension two at the variance of Theorem 1.** If the heat kernel
satisfies Theorem 1 with the variance `σ`, then Theorem 2 holds with the conductivity `σθ/2`, the
Green column being the renormalized time integral of the heat kernel. -/
theorem greenEstimateLP_two_of_heatKernelBody {p : unitInterval}
    (hpc : LatticeProb.Percolation.criticalProbability 2 < (p : ℝ)) {σ : ℝ} (hσ : 0 < σ)
    (hT : HeatKernelBodyD 2 p σ) (hκ : 0 < σ * theta 2 p / 2) :
    GreenEstimateLP 2 le_rfl p ⟨σ * theta 2 p / 2, hκ⟩ := by
  obtain ⟨C₂, hC₂, hcv⟩ := heatSmallTimeTwo
  have hθ : 0 < theta 2 p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt 2 p hpc
  set θ := theta 2 p with hθdef
  intro δ hδ
  set δ₁ := min δ (1 / 2) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁2 : δ₁ ≤ 1 / 2 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  obtain ⟨C₁, s, hC₁, hs, hTy⟩ := hT (δ₁ / 2) (by positivity)
  set β := 3 / 2 - δ₁ / 2 with hβdef
  have hβ1 : 1 < β := by linarith
  have hβ2 : β ≤ 3 / 2 := by linarith
  have hexp : (-(((2 : ℕ) : ℝ) / 2) - (1 / 2 - δ₁ / 2) : ℝ) = -β := by
    rw [hβdef]; norm_num; ring
  have hexp2 : 2 - 2 * β = -(1 - δ₁) := by rw [hβdef]; ring
  have hθi : 0 < θ⁻¹ := inv_pos.2 hθ
  set K₀ := 2 * C₂ ^ 3 + θ⁻¹ + C₁ ^ β * Real.Gamma (β - 1) with hK₀def
  have hK₀ : 0 < K₀ := by
    have := Real.Gamma_pos_of_pos (show 0 < β - 1 by linarith)
    positivity
  set JB := (C₁ + θ⁻¹ * (4 * Real.pi * σ ^ 2)⁻¹) / (β - 1) with hJBdef
  have hJB : 0 ≤ JB := by
    have := Real.pi_pos
    have : 0 < β - 1 := by linarith
    positivity
  set Cf := max K₀ (max (affineTailConst C₁ s (1 + θ⁻¹) JB) (affineTailConst C₁ s 1 0)) with hCf
  have hCf0 : 0 < Cf := lt_of_lt_of_le hK₀ (le_max_left _ _)
  refine ⟨Cf, s, hCf0, hs, fun y => ?_⟩
  obtain ⟨T, -, -, hTtail, hTae⟩ := hTy y
  have hU := Rigidity.Percolation.ae_hasUniqueInfiniteOpenComponent (d := 2) le_rfl hpc
  have hHB : ∀ᵐ ω ∂latticeBondLaw 2 p, ∀ h : HasUniqueInfiniteOpenComponent ω,
      ∀ hy : y ∈ (uniqueInfiniteComponent h).supp,
        HeatBounds (uniqueInfiniteComponent h) y σ θ C₁ C₂ β (max (T ω) 1) := by
    filter_upwards [hTae] with ω hω h hy
    exact
      { hσ := hσ, hθ := hθ, hC₁ := hC₁, hC₂ := hC₂, hβ1 := hβ1, hβ2 := hβ2,
        hT₀ := le_max_right _ _, hy := hy,
        thm1 := fun x hx t ht hxt => by
          have := hω h hy x hx t ((le_max_right _ _).trans ht) ((le_max_left _ _).trans ht) hxt
          rw [hexp, gaussianHeatD_two] at this
          exact this
        cv := fun x hx t ht htx =>
          hcv ω (uniqueInfiniteComponent h) (uniqueInfiniteComponent_infinite h) x hx y hy t ht
            htx }
  refine ⟨fun ω => max (T ω) 1, greenConstant σ θ y,
    fun ω => zero_le_one.trans (le_max_right _ _), fun R hR => ?_, fun _ R hR => ?_, ?_⟩
  · have hMb : ∀ᵐ ω ∂latticeBondLaw 2 p, max (T ω) 1 ≤ 1 * max (T ω) 1 + 0 :=
      Eventually.of_forall fun ω => by simp
    refine (measure_le_affine_le hC₁ hs le_rfl le_rfl hTtail hMb R hR).trans
      (ENNReal.ofReal_le_ofReal ?_)
    exact mul_exp_neg_div_mono affineTailConst_pos
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hR s)
  · have hKb : ∀ᵐ ω ∂latticeBondLaw 2 p,
        |greenConstant σ θ y ω| ≤ (1 + θ⁻¹) * max (T ω) 1 + JB := by
      filter_upwards [hHB, hU] with ω hω hu
      by_cases hmem : ω ∈ infiniteComponentEvent y
      · have hy := mem_of_mem_infiniteComponentEvent hu hmem
        rw [greenConstant, Set.indicator_of_mem hmem, abs_neg]
        exact (hω hu hy).integrableOn_diag.2
      · rw [greenConstant, Set.indicator_of_notMem hmem, abs_zero]
        positivity
    refine (measure_le_affine_le hC₁ hs (le_add_of_nonneg_right hθi.le) hJB hTtail hKb R
      hR).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_exp_neg_div_mono affineTailConst_pos
      ((le_max_left _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hR s)
  filter_upwards [hHB] with ω hω
  intro h hy
  have hb := hω h hy
  refine ⟨HeatBounds.timeGreen ω (uniqueInfiniteComponent h) y, hb.isGreenColumn_timeGreen, ?_⟩
  have hKval : greenConstant σ θ y ω =
      -∫ t in Ioi (0 : ℝ), (openHeat ω t y y - θ⁻¹ * gaussianHeat σ t unitE) := by
    rw [greenConstant, Set.indicator_of_mem (mem_infiniteComponentEvent_of_mem h hy)]
  simp only [↓reduceIte, mul_one]
  rw [hKval]
  have hmain : ∀ (x : uniqueInfiniteComponent h) (z : {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}),
      z.val = latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y →
      max (T ω) 1 ≤ ‖z.val‖ →
      |HeatBounds.timeGreen ω (uniqueInfiniteComponent h) y x -
          continuumGreen 2 le_rfl ⟨σ * θ / 2, hκ⟩ z -
          -(∫ t in Ioi (0 : ℝ), (openHeat ω t y y - θ⁻¹ * gaussianHeat σ t unitE))| ≤
        K₀ / ‖z.val‖ ^ (1 - δ₁) := by
    intro x z hz hM
    have hz' : edz x.val y ≠ 0 := fun h0 => z.2 (hz.trans h0)
    have hzeq : z = ⟨edz x.val y, hz'⟩ := Subtype.ext hz
    rw [hzeq] at hM ⊢
    have hr1 : 1 ≤ ‖edz x.val y‖ := (le_max_right _ _).trans hM
    have hr0 : 0 < ‖edz x.val y‖ := lt_of_lt_of_le one_pos hr1
    refine (hb.abs_timeGreen_sub_le hM hz' hκ).trans (le_of_eq ?_)
    rw [hexp2, Real.rpow_neg hr0.le, div_eq_mul_inv]
  constructor
  · intro _ ε hε
    set L := ‖latticeEuclideanEmbedding y‖
    have hδc : 0 < 1 - δ₁ := by linarith
    refine ⟨max (max (T ω) 1) ((K₀ / ε) ^ (1 / (1 - δ₁))) + L + 1, fun x z hz hR => ?_⟩
    have hzx : ‖z.val‖ ≥ ‖latticeEuclideanEmbedding x.val‖ - L := by
      rw [hz]
      exact norm_sub_norm_le _ _
    have hr : max (max (T ω) 1) ((K₀ / ε) ^ (1 / (1 - δ₁))) ≤ ‖z.val‖ := by linarith
    have hM : max (T ω) 1 ≤ ‖z.val‖ := (le_max_left _ _).trans hr
    have hr1 : 1 ≤ ‖z.val‖ := (le_max_right _ _).trans hM
    have hr0 : 0 < ‖z.val‖ := lt_of_lt_of_le one_pos hr1
    refine (hmain x z hz hM).trans ?_
    have hq : K₀ / ε ≤ ‖z.val‖ ^ (1 - δ₁) := by
      have h1 : (K₀ / ε) ^ (1 / (1 - δ₁)) ≤ ‖z.val‖ := (le_max_right _ _).trans hr
      have h2 := Real.rpow_le_rpow (by positivity) h1 hδc.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hδc.ne', Real.rpow_one] at h2
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hε] at hq
    linarith
  · intro x z hz hM
    have hr1 : 1 ≤ ‖z.val‖ := (le_max_right _ _).trans hM
    have hr0 : 0 < ‖z.val‖ := lt_of_lt_of_le one_pos hr1
    refine (hmain x z hz hM).trans ?_
    have hpow : ‖z.val‖ ^ (1 - δ) ≤ ‖z.val‖ ^ (1 - δ₁) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have hpos : 0 < ‖z.val‖ ^ (1 - δ) := Real.rpow_pos_of_pos hr0 _
    change K₀ / ‖z.val‖ ^ (1 - δ₁) ≤ Cf / ‖z.val‖ ^ (1 - δ)
    calc K₀ / ‖z.val‖ ^ (1 - δ₁) ≤ K₀ / ‖z.val‖ ^ (1 - δ) :=
          div_le_div_of_nonneg_left hK₀.le hpos hpow
      _ ≤ Cf / ‖z.val‖ ^ (1 - δ) := by gcongr; exact le_max_left _ _

end SandpileBall
