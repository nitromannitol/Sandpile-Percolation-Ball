import SandpilePercolationBall.Green.HeatKernelBody
import SandpilePercolationBall.Green.GreenFromHeatKernelStatement
import Rigidity.Proofs.Green.BondCarneVaropoulos

/-!
# Theorem 2 of Dario and Gu for `d ≥ 3` at the variance of Theorem 1

If Theorem 1 of Dario and Gu holds with the variance `σ` (`HeatKernelBodyD d p σ`), then Theorem 2
holds for the conductivity `σθ/2` of the homogenized Green function, and the Green column exists:
it is the time integral `G = ∫_0^∞ p(t, ·, y) dt` of the heat kernel
(`greenEstimateLP_three_of_heatKernelBody`).

The proof is that of `Rigidity.Green.supercriticalBondGreenQuantitativeThree_of_heatKernel`, with
the variance fixed instead of obtained from an existential, and with the time integral itself as
the witness, so that no uniqueness theorem for Green columns is needed. With `κ = σθ/2`,
`ḡ = continuumGreen d κ` is `θ^{-1} ∫_0^∞ p̄(t, ·) dt`, `G` is a Green column, and
`|G(x) - ḡ(x - y)| ≤ C |x - y|^{2 - 2β}` with `β = d/2 + 1/2 - δ₁/2`, `δ₁ = min(δ, 1/2)`. The
small-time input is the Carne–Varopoulos bound `heatSmallTimeD_holds`.
-/

namespace SandpileBall

open MeasureTheory Set

/- The proof is adapted from Percolation-Rigidity, commit
bd2cb8821ce8e6b94c7efba1405c3bbc90e1822b, file `Rigidity/Proofs/Green/GreenQuantitativeThree.lean`,
theorem `supercriticalBondGreenQuantitativeThree_of_heatKernel`. -/
open LatticeProb.Percolation Rigidity.Green in
/-- **Theorem 2 of Dario and Gu for `d ≥ 3` at the variance of Theorem 1.** If the heat kernel
satisfies Theorem 1 with the variance `σ`, then Theorem 2 holds with the conductivity `σθ/2`, the
Green column being the time integral of the heat kernel. -/
theorem greenEstimateLP_three_of_heatKernelBody {d : ℕ} [NeZero d] (hd3 : 3 ≤ d) (hd2 : 2 ≤ d)
    {p : unitInterval} (hpc : LatticeProb.Percolation.criticalProbability d < (p : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hT : HeatKernelBodyD d p σ) (hκ : 0 < σ * theta d p / 2) :
    GreenEstimateLP d hd2 p ⟨σ * theta d p / 2, hκ⟩ := by
  obtain ⟨C₂, hC₂, hcv⟩ : OpenHeatSmallTimeD d := heatSmallTimeD_holds
  have hθ : 0 < theta d p := Rigidity.Percolation.theta_pos_of_criticalProbability_lt d p hpc
  set θ := theta d p with hθdef
  have hd2' : d ≠ 2 := by omega
  intro δ hδ
  set δ₁ := min δ (1 / 2) with hδ₁def
  have hδ₁ : 0 < δ₁ := lt_min hδ (by norm_num)
  have hδ₁2 : δ₁ ≤ 1 / 2 := min_le_right _ _
  have hδ₁δ : δ₁ ≤ δ := min_le_left _ _
  obtain ⟨C₁, s, hC₁, hs, hTy⟩ := hT (δ₁ / 2) (by positivity)
  set β := (d : ℝ) / 2 + (1 / 2 - δ₁ / 2) with hβdef
  have hexp : -((d : ℝ) / 2) - (1 / 2 - δ₁ / 2) = -β := by rw [hβdef]; ring
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd3
  set E := HeatBoundsD.errConst d σ θ C₁ C₂ β with hEdef
  set Cf := max E (max C₁ 2) with hCf
  have hE0 : 0 < E := by
    have hb0 : (d : ℝ) / 2 < β := by rw [hβdef]; linarith
    have hg1 : 0 < Real.Gamma ((d : ℝ) / 2 - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hg2 : 0 < Real.Gamma (β - 1) := Real.Gamma_pos_of_pos (by linarith)
    have hf : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
    rw [hEdef]
    unfold HeatBoundsD.errConst
    have := Real.pi_pos
    have : 0 < θ⁻¹ := inv_pos.2 hθ
    positivity
  have hCf0 : 0 < Cf := lt_of_lt_of_le hE0 (le_max_left _ _)
  refine ⟨Cf, s, hCf0, hs, fun y => ?_⟩
  obtain ⟨T, -, -, hTtail, hTae⟩ := hTy y
  refine ⟨fun ω => max (T ω) 1, fun _ => 0, fun ω => zero_le_one.trans (le_max_right _ _),
    tail_max_one hC₁ hs hTtail (le_max_right _ _), fun h2 => absurd h2 hd2', ?_⟩
  filter_upwards [hTae] with ω hω
  intro h hy
  have hb : HeatBoundsD (uniqueInfiniteComponent h) y σ θ C₁ C₂ β (max (T ω) 1) :=
    { hd := hd3, hσ := hσ, hθ := hθ, hC₁ := hC₁, hC₂ := hC₂,
      hβ1 := by rw [hβdef]; linarith, hβ2 := by rw [hβdef]; linarith,
      hT₀ := le_max_right _ _, hy := hy,
      thm1 := fun x hx t ht hxt => by
        have := hω h hy x hx t ((le_max_right _ _).trans ht) ((le_max_left _ _).trans ht) hxt
        rwa [hexp] at this
      cv := fun x hx t ht htx =>
        hcv ω (uniqueInfiniteComponent h) (uniqueInfiniteComponent_infinite h) x hx y hy t ht htx }
  refine ⟨timeGreenD ω (uniqueInfiniteComponent h) y, hb.isGreenColumn_timeGreenD hd2,
    fun h2 => absurd h2 hd2', fun x z hz hM => ?_⟩
  simp only [hd2', ↓reduceIte, sub_zero]
  have hzeq : z.val = edzD x.val y := hz
  have hr : max (T ω) 1 ≤ ‖edzD x.val y‖ := by rw [← hzeq]; exact hM
  have hmain : |timeGreenD ω (uniqueInfiniteComponent h) y x -
      θ⁻¹ * ∫ t in Ioi (0 : ℝ), gaussianHeatD d σ t (edzD x.val y)| ≤
      HeatBoundsD.errConst d σ θ C₁ C₂ β * ‖edzD x.val y‖ ^ (2 - 2 * β) :=
    hb.abs_timeGreenD_sub_le x.2 hr
  have hcg : continuumGreen d hd2 ⟨σ * θ / 2, hκ⟩ z =
      θ⁻¹ * ∫ t in Ioi (0 : ℝ), gaussianHeatD d σ t (edzD x.val y) := by
    rw [← inv_mul_integral_gaussianHeatD_eq hd3 hd2 hσ hθ z, hzeq]
  rw [hcg]
  set r := ‖z.val‖ with hrdef
  have hrz : ‖edzD x.val y‖ = r := by rw [hrdef, hzeq]
  rw [hrz] at hmain hr
  have hr1 : 1 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  -- the exponents
  have hpow : r ^ (2 - 2 * β) ≤ 1 / (Real.rpow r (1 - δ) * r ^ (d - 2)) := by
    have hnat : (r ^ (d - 2) : ℝ) = r ^ ((d : ℝ) - 2) := by
      rw [← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [hnat, Real.rpow_eq_pow, ← Real.rpow_add hr0, one_div, ← Real.rpow_neg hr0.le]
    exact Real.rpow_le_rpow_of_exponent_le hr1 (by rw [hβdef]; linarith)
  calc |timeGreenD ω (uniqueInfiniteComponent h) y x -
        θ⁻¹ * ∫ t in Ioi (0 : ℝ), gaussianHeatD d σ t (edzD x.val y)|
      ≤ E * r ^ (2 - 2 * β) := hmain
    _ ≤ Cf * (1 / (Real.rpow r (1 - δ) * r ^ (d - 2))) :=
        mul_le_mul (le_max_left _ _) hpow (Real.rpow_nonneg hr0.le _) hCf0.le
    _ = Cf / Real.rpow r (1 - δ) * (1 / r ^ (d - 2)) := by ring

end SandpileBall
