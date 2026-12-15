/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Green.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.SymbolInverse
import RandomSandpile.Periodic.ScalarAsymptotics
import RandomSandpile.Periodic.Liouville
import RandomSandpile.Periodic.FourierIBP
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod


open SandpileBall

/-!
# The Green function of a periodic directed graph

For a connected, balanced `ℤ^d`-periodic directed multigraph `G` with zero drift, `d ≥ 2`, finite
nonempty set of types `F`, and harmonic offsets `c`, let `B = G.bMatrix c` be the positive definite
matrix of (1.2) and `p θ = θ ⬝ᵥ B *ᵥ θ` its quadratic form. Let `T θ = G.symbol θ` be the symbol
(4.1) of `-L` on waves.

Following Proposition 4.1 (Step 3) of the note on periodic digraphs, with the canonical smooth radial
cutoff `χ = scalarCutoffProfile hB`, `ρ θ = χ (p θ)` supported in the open cube `(-π, π)^d`, and
the fundamental cube `Q = (-π, π]^d`:
* `PeriodicGraph.fourierCube`: the fundamental cube `Q = (-π, π]^d`.
* `PeriodicGraph.greenCutoff`: the cutoff `ρ θ = scalarCutoff B χ θ`.
* `PeriodicGraph.greenRemainderSymbol`: the complex symbol remainder `(T θ)⁻¹ i j - ρ θ / p θ`.
* `PeriodicGraph.greenRemainder`: the Fourier remainder
  `E_{ij}(k) = (2π)^{-d} ∫_{θ ∈ Q} e^{i⟪k, θ⟫} ((T θ)⁻¹ i j - ρ θ / p θ) dθ`.
* `PeriodicGraph.greenConst`: the additive constant `c₀` such that `H₀ + c₀ = Φ + O(‖X‖^{-N})`.
* `PeriodicGraph.greenKernel`: the real kernel `G_{ij}(k) = H₀(k) + c₀ + Re(E_{ij}(k))`.
* `PeriodicGraph.green`: the Green function `G(x, y) = G_{i(x), i(y)}(k(x) - k(y))` on `ℤ^d × F`.

## Main results

* Integrability of the remainder integrand and of `θ ↦ ρ θ * (T θ * J) i j / p θ` on `Q` for
  `d ≥ 2` (Proposition 4.1, Step 3).
* First identity of Proposition 4.1(a): `-L (G(·, y)) = δ_y` for every `y ∈ ℤ^d × F`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open MeasureTheory Real Set Filter Topology Metric Complex
open scoped Matrix

variable {d : ℕ} {F A : Type*}

/-! ### Definitions (Proposition 4.1, Step 3) -/

section Definitions

variable [Fintype A] (G : PeriodicGraph d F A)

/-- The canonical smooth cutoff `ρ θ = χ (p θ)` for the Green function (Proposition 4.1, Step 3),
equal to `1` near `0` and supported inside the open cube `(-π, π)^d`. -/
noncomputable def greenCutoff (hc : G.IsConnected) (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : ℝ :=
  scalarCutoff (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) θ

/-- The complex symbol remainder `(T θ)⁻¹ i j - ρ θ / p θ` associated with the symbol (4.1)
(Proposition 4.1, Step 3). -/
noncomputable def greenRemainderSymbol [Fintype F] [DecidableEq F] (hc : G.IsConnected)
    (c : F → Fin d → ℝ) (i j : F) (θ : Fin d → ℝ) : ℂ :=
  (G.symbol θ)⁻¹ i j - ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)

/-- The Fourier remainder
`E_{ij}(k) = (2π)^{-d} ∫_{θ ∈ Q} e^{i⟪k, θ⟫} ((T θ)⁻¹ i j - ρ θ / p θ) dθ`
of the Green function (Proposition 4.1, Step 3). -/
noncomputable def greenRemainder [Fintype F] [DecidableEq F] (hc : G.IsConnected)
    (c : F → Fin d → ℝ) (i j : F) (k : Site d) : ℂ :=
  ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
    ∫ θ in fourierCube d, phase k θ * G.greenRemainderSymbol hc c i j θ

/-- The additive constant `c₀` chosen from `exists_const_scalarH0_add_sub_ellipticFundamentalSolution`
so that `H₀(X) + c₀ = Φ(X) + O(‖X‖^{-N})` for every `N` (Proposition 4.1, Steps 3–4). -/
noncomputable def greenConst (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) : ℝ :=
  (exists_const_scalarH0_add_sub_ellipticFundamentalSolution hd (G.bMatrix_posDef hc c)
    (contDiff_scalarCutoffProfile (G.bMatrix_posDef hc c))
    (hasCompactSupport_scalarCutoffProfile (G.bMatrix_posDef hc c))
    (scalarCutoffProfile_zero (G.bMatrix_posDef hc c))).choose

/-- Asymptotic specification of `greenConst`: `H₀(X) + c₀ = Φ(X) + O(‖X‖^{-N})` for every `N`
(Proposition 4.1, Step 4). -/
theorem greenConst_spec (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) :
    ∀ N : ℕ, ∃ C ≥ 0, ∀ X : Fin d → ℝ, 1 ≤ ‖X‖ →
      |scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) X +
          G.greenConst hd hc c -
          ellipticFundamentalSolution (G.bMatrix_posDef hc c) (WithLp.toLp 2 X)| ≤
        C / ‖X‖ ^ N :=
  (exists_const_scalarH0_add_sub_ellipticFundamentalSolution hd (G.bMatrix_posDef hc c)
    (contDiff_scalarCutoffProfile (G.bMatrix_posDef hc c))
    (hasCompactSupport_scalarCutoffProfile (G.bMatrix_posDef hc c))
    (scalarCutoffProfile_zero (G.bMatrix_posDef hc c))).choose_spec

/-- The translation-invariant real Green kernel
`G_{ij}(k) = H₀(k) + c₀ + Re(E_{ij}(k))` (Proposition 4.1, Step 3). -/
noncomputable def greenKernel [Fintype F] [DecidableEq F] (hd : 2 ≤ d) (hc : G.IsConnected)
    (c : F → Fin d → ℝ) (i j : F) (k : Site d) : ℝ :=
  scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) (fun l => (k l : ℝ)) +
    G.greenConst hd hc c + (G.greenRemainder hc c i j k).re

/-- The Green function `G(x, y) = G_{i(x), i(y)}(k(x) - k(y))` of `-L` on `ℤ^d × F`
(Proposition 4.1, Step 3). -/
noncomputable def green [Fintype F] [DecidableEq F] (hd : 2 ≤ d) (hc : G.IsConnected)
    (c : F → Fin d → ℝ) (x y : Site d × F) : ℝ :=
  G.greenKernel hd hc c x.2 y.2 (x.1 - y.1)

end Definitions

/-! ### Cube geometry and radial integrability -/

theorem fourierCube_subset_closedBall :
    fourierCube d ⊆ Metric.closedBall (0 : Fin d → ℝ) Real.pi := by
  intro θ hθ
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg Real.pi_pos.le]
  intro j
  have hj := hθ j (Set.mem_univ j)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨hj.1.le, hj.2⟩

theorem ball_pi_subset_fourierCube :
    Metric.ball (0 : Fin d → ℝ) Real.pi ⊆ fourierCube d := by
  intro θ hθ j _
  rw [mem_ball_zero_iff] at hθ
  have hj : |θ j| < Real.pi := (norm_le_pi_norm θ j).trans_lt hθ
  exact ⟨(abs_lt.1 hj).1, (abs_lt.1 hj).2.le⟩

theorem ae_ne_zero_volume (hd : 1 ≤ d) : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ae_iff]
  simp only [not_not]
  exact measure_singleton (0 : Fin d → ℝ)

theorem integrableOn_inv_norm_fourierCube (hd : 2 ≤ d) :
    IntegrableOn (fun θ : Fin d → ℝ => ‖θ‖⁻¹) (fourierCube d) volume :=
  (integrableOn_inv_norm_closedBall hd Real.pi).mono_set fourierCube_subset_closedBall

/-! ### Phase and symbol bounds -/

theorem norm_exp_ofReal_mul_I_sub_one_le (t : ℝ) :
    ‖Complex.exp ((t : ℂ) * I) - 1‖ ≤ |t| := by
  have hsq : ‖Complex.exp ((t : ℂ) * I) - 1‖ ^ 2 ≤ |t| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.exp_mul_I]
    have hre : (Complex.cos t + Complex.sin t * I - 1).re = Real.cos t - 1 := by
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : (Complex.cos t + Complex.sin t * I - 1).im = Real.sin t := by
      simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    rw [Complex.normSq_apply, hre, him]
    have htrig : (Real.cos t - 1) * (Real.cos t - 1) + Real.sin t * Real.sin t =
        4 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq t
      have h2 := Real.cos_two_mul' (t / 2)
      have h3 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h2
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (t / 2)| ≤ |t / 2| := Real.abs_sin_le_abs
    have hsin_sq : Real.sin (t / 2) ^ 2 ≤ (t / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (t / 2)), ← sq_abs (t / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    nlinarith
  nlinarith [norm_nonneg (Complex.exp ((t : ℂ) * I) - 1), abs_nonneg t]

theorem norm_phase_sub_one_le (k : Site d) (θ : Fin d → ℝ) :
    ‖phase k θ - 1‖ ≤ |pairing k θ| :=
  norm_exp_ofReal_mul_I_sub_one_le (pairing k θ)

theorem abs_pairing_le (k : Site d) (θ : Fin d → ℝ) :
    |pairing k θ| ≤ (∑ l : Fin d, |(k l : ℝ)|) * ‖θ‖ := by
  unfold pairing
  calc |∑ l : Fin d, (k l : ℝ) * θ l|
      ≤ ∑ l : Fin d, |(k l : ℝ) * θ l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin d, |(k l : ℝ)| * ‖θ‖ := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm θ l) (abs_nonneg _)
    _ = (∑ l : Fin d, |(k l : ℝ)|) * ‖θ‖ := (Finset.sum_mul _ _ _).symm

/-! ### Integrability (Proposition 4.1, Step 3) -/

section Integrability

variable [Fintype A] (G : PeriodicGraph d F A)

theorem continuous_greenCutoff (hc : G.IsConnected) (c : F → Fin d → ℝ) :
    Continuous (G.greenCutoff hc c) :=
  (contDiff_scalarCutoff (contDiff_scalarCutoffProfile (G.bMatrix_posDef hc c))).continuous

theorem abs_greenCutoff_le_one (hc : G.IsConnected) (c : F → Fin d → ℝ) (θ : Fin d → ℝ) :
    |G.greenCutoff hc c θ| ≤ 1 := by
  unfold greenCutoff scalarCutoff scalarCutoffProfile
  rw [abs_of_nonneg (scalarCutoffBump (G.bMatrix_posDef hc c)).nonneg]
  exact (scalarCutoffBump (G.bMatrix_posDef hc c)).le_one

theorem tsupport_greenCutoff_subset_fourierCube (hc : G.IsConnected) (c : F → Fin d → ℝ) :
    tsupport (G.greenCutoff hc c) ⊆ fourierCube d :=
  (tsupport_scalarCutoff_profile_subset_openCube (G.bMatrix_posDef hc c)).trans
    ball_pi_subset_fourierCube

theorem greenCutoff_eq_zero_of_notMem_fourierCube (hc : G.IsConnected) (c : F → Fin d → ℝ)
    {θ : Fin d → ℝ} (hθ : θ ∉ fourierCube d) : G.greenCutoff hc c θ = 0 :=
  image_eq_zero_of_notMem_tsupport fun hmem =>
    hθ (G.tsupport_greenCutoff_subset_fourierCube hc c hmem)

theorem greenCutoff_neg (hc : G.IsConnected) (c : F → Fin d → ℝ) (θ : Fin d → ℝ) :
    G.greenCutoff hc c (-θ) = G.greenCutoff hc c θ :=
  scalarCutoff_neg (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c)) θ

/-- The only point of `2π ℤ^d` in the closed cube `[-π, π]^d` is `0`, so `det T(θ) ≠ 0` on
`[-π, π]^d \ {0}` (Proposition 4.1, Steps 1 and 3). -/
theorem det_symbol_ne_zero_of_mem_closedBall_pi [Fintype F] [DecidableEq F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {θ : Fin d → ℝ} (hθ_ball : θ ∈ Metric.closedBall (0 : Fin d → ℝ) Real.pi)
    (hθ_ne : θ ≠ 0) : (G.symbol θ).det ≠ 0 := by
  refine G.det_symbol_ne_zero hc hb hd_drift fun hall => hθ_ne ?_
  funext j
  obtain ⟨n, hn⟩ := hall j
  rw [mem_closedBall_zero_iff] at hθ_ball
  have hj : |θ j| ≤ Real.pi := (norm_le_pi_norm θ j).trans hθ_ball
  have hn0 : n = 0 := by
    by_contra hne
    have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
    have h1R : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast h1
    have h2 : 2 * Real.pi ≤ |θ j| := by
      rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  simp [hn, hn0]

/-- Entrywise formula `(T θ)⁻¹ i j = (det T θ)⁻¹ * (adjugate T θ) i j`, valid everywhere. -/
theorem symbol_inv_apply [Fintype F] [DecidableEq F] (θ : Fin d → ℝ) (i j : F) :
    (G.symbol θ)⁻¹ i j = ((G.symbol θ).det)⁻¹ * (G.symbol θ).adjugate i j := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem measurable_symbol_inv_entry [Fintype F] [DecidableEq F] (i j : F) :
    Measurable fun θ : Fin d → ℝ => (G.symbol θ)⁻¹ i j := by
  simp_rw [G.symbol_inv_apply]
  have hdet : Continuous fun θ : Fin d → ℝ => (G.symbol θ).det :=
    G.continuous_symbol.matrix_det
  have hadj : Continuous fun θ : Fin d → ℝ => (G.symbol θ).adjugate i j :=
    continuous_pi_iff.1 (continuous_pi_iff.1 G.continuous_symbol.matrix_adjugate i) j
  exact hdet.measurable.inv.mul hadj.measurable

theorem continuousOn_symbol_inv_entry [Fintype F] [DecidableEq F]
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {r : ℝ} (hr : 0 < r) (i j : F) :
    ContinuousOn (fun θ : Fin d → ℝ => (G.symbol θ)⁻¹ i j)
      (Metric.closedBall 0 Real.pi \ Metric.ball 0 r) := by
  simp_rw [G.symbol_inv_apply]
  have hdet : Continuous fun θ : Fin d → ℝ => (G.symbol θ).det :=
    G.continuous_symbol.matrix_det
  have hadj : Continuous fun θ : Fin d → ℝ => (G.symbol θ).adjugate i j :=
    continuous_pi_iff.1 (continuous_pi_iff.1 G.continuous_symbol.matrix_adjugate i) j
  refine (hdet.continuousOn.inv₀ fun θ hθ => ?_).mul hadj.continuousOn
  refine G.det_symbol_ne_zero_of_mem_closedBall_pi hc hb hd_drift hθ.1 ?_
  intro h0
  apply hθ.2
  rw [h0]
  exact Metric.mem_ball_self hr

theorem measurable_greenRemainderSymbol [Fintype F] [DecidableEq F]
    (hc : G.IsConnected) (c : F → Fin d → ℝ) (i j : F) :
    Measurable (G.greenRemainderSymbol hc c i j) := by
  unfold greenRemainderSymbol
  refine (G.measurable_symbol_inv_entry i j).sub ?_
  exact Complex.continuous_ofReal.measurable.comp
    ((G.continuous_greenCutoff hc c).measurable.div (G.continuous_symbolQuadForm c).measurable)

/-- The symbol remainder `(T θ)⁻¹ i j - ρ θ / p θ` is integrable on `Q = (-π, π]^d` in dimension
`d ≥ 2` (Proposition 4.1, Step 3). -/
theorem integrableOn_greenRemainderSymbol [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) :
    IntegrableOn (G.greenRemainderSymbol hc c i j) (fourierCube d) volume := by
  obtain ⟨δ₁, hδ₁_pos, hρ1⟩ := Metric.eventually_nhds_iff.1
    (scalarCutoff_profile_eventuallyEq_one (G.bMatrix_posDef hc c))
  obtain ⟨δ₂, hδ₂_pos, C, hC_pos, hbound⟩ := G.exists_norm_symbol_inv_entry_sub_le hc hb hd_drift hh
  set r : ℝ := min (δ₁ / 2) (min δ₂ Real.pi)
  have hr_pos : 0 < r := lt_min (half_pos hδ₁_pos) (lt_min hδ₂_pos Real.pi_pos)
  have hr_lt_δ₁ : r < δ₁ := (min_le_left _ _).trans_lt (half_lt_self hδ₁_pos)
  have hr_le_δ₂ : r ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  -- Part 1: integrability near `0` on `fourierCube d ∩ closedBall 0 r`
  have hnear : IntegrableOn (G.greenRemainderSymbol hc c i j)
      (fourierCube d ∩ Metric.closedBall 0 r) volume := by
    have hdom : IntegrableOn (fun θ : Fin d → ℝ => C * ‖θ‖⁻¹)
        (fourierCube d ∩ Metric.closedBall 0 r) volume :=
      IntegrableOn.mono_set ((integrableOn_inv_norm_closedBall hd r).const_mul C)
        Set.inter_subset_right
    refine hdom.mono' (G.measurable_greenRemainderSymbol hc c i j).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume (by omega)),
      ae_restrict_mem (measurableSet_fourierCube.inter measurableSet_closedBall)]
      with θ hθ_ne hθ_mem
    have hθ_r : ‖θ‖ ≤ r := mem_closedBall_zero_iff.1 hθ_mem.2
    have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ_ne
    have hρ_eq : G.greenCutoff hc c θ = 1 :=
      hρ1 (by rw [dist_zero_right]; exact hθ_r.trans_lt hr_lt_δ₁)
    have hsym : G.greenRemainderSymbol hc c i j θ =
        (G.symbol θ)⁻¹ i j - ((G.symbolQuadForm c θ : ℝ) : ℂ)⁻¹ := by
      simp [greenRemainderSymbol, hρ_eq]
    rw [hsym, ← div_eq_mul_inv]
    exact hbound θ hθ_pos (hθ_r.trans hr_le_δ₂) i j
  -- Part 2: integrability away from `0` on `fourierCube d \ closedBall 0 r`
  have hfar : IntegrableOn (G.greenRemainderSymbol hc c i j)
      (fourierCube d \ Metric.closedBall 0 r) volume := by
    set K : Set (Fin d → ℝ) := Metric.closedBall 0 Real.pi \ Metric.ball 0 r
    have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin d → ℝ) Real.pi).diff isOpen_ball
    have hK_cont : ContinuousOn (G.greenRemainderSymbol hc c i j) K := by
      unfold greenRemainderSymbol
      refine (G.continuousOn_symbol_inv_entry hc hb hd_drift hr_pos i j).sub ?_
      refine Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      refine (G.continuous_greenCutoff hc c).continuousOn.div
        (G.continuous_symbolQuadForm c).continuousOn fun θ hθ => ?_
      have hθ_ne : θ ≠ 0 := by
        intro h0
        apply hθ.2
        rw [h0]
        exact Metric.mem_ball_self hr_pos
      exact (G.symbolQuadForm_pos hc c hθ_ne).ne'
    have hsub : fourierCube d \ Metric.closedBall 0 r ⊆ K := by
      intro θ hθ
      refine ⟨fourierCube_subset_closedBall hθ.1, fun hball => hθ.2 (Metric.ball_subset_closedBall hball)⟩
    exact (hK_cont.integrableOn_compact hK_compact).mono_set hsub
  have hunion : fourierCube d =
      (fourierCube d ∩ Metric.closedBall 0 r) ∪ (fourierCube d \ Metric.closedBall 0 r) :=
    (Set.inter_union_sdiff _ _).symm
  rw [hunion]
  exact hnear.union hfar

/-- The integrand `θ ↦ e^{i⟪k, θ⟫} ((T θ)⁻¹ i j - ρ θ / p θ)` of `greenRemainder` is integrable on
`Q = (-π, π]^d` in dimension `d ≥ 2` (Proposition 4.1, Step 3). -/
theorem integrableOn_phase_mul_greenRemainderSymbol [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) (k : Site d) :
    IntegrableOn (fun θ : Fin d → ℝ => phase k θ * G.greenRemainderSymbol hc c i j θ)
      (fourierCube d) volume := by
  have hmeas : Measurable fun θ : Fin d → ℝ => phase k θ * G.greenRemainderSymbol hc c i j θ :=
    (continuous_phase k).measurable.mul (G.measurable_greenRemainderSymbol hc c i j)
  refine Integrable.mono (G.integrableOn_greenRemainderSymbol hd hc hb hd_drift hh i j)
    hmeas.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
  rw [norm_mul, norm_phase, one_mul]

/-- `(T θ * J) i j = ∑_{tgt a = i} (1 - e^{-i⟪shift a, θ⟫})`. -/
theorem symbol_mul_allOnesMatrix_apply [Fintype F] [DecidableEq F]
    (θ : Fin d → ℝ) (i j : F) :
    (G.symbol θ * allOnesMatrix F) i j =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), (1 - phase (-G.shift a) θ) := by
  have h : (G.symbol θ * allOnesMatrix F) i j = (G.symbol θ).mulVec (fun _ => 1) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, allOnesMatrix]
  rw [h, G.symbol_mulVec_apply]
  simp

/-- `T θ * J = O(‖θ‖)` globally on `ℝ^d` (Proposition 4.1, Step 3). -/
theorem exists_norm_symbol_mul_allOnesMatrix_le [Fintype F] [DecidableEq F] :
    ∃ C ≥ 0, ∀ (θ : Fin d → ℝ) (i j : F),
      ‖(G.symbol θ * allOnesMatrix F) i j‖ ≤ C * ‖θ‖ := by
  let C : ℝ := ∑ a : A, ∑ l : Fin d, |(G.shift a l : ℝ)|
  refine ⟨C, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun θ i j => ?_⟩
  rw [G.symbol_mul_allOnesMatrix_apply]
  calc ‖∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), (1 - phase (-G.shift a) θ)‖
      ≤ ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), ‖1 - phase (-G.shift a) θ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          (∑ l : Fin d, |(G.shift a l : ℝ)|) * ‖θ‖ := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_sub_rev]
        refine (norm_phase_sub_one_le (-G.shift a) θ).trans ?_
        rw [pairing_neg, abs_neg]
        exact abs_pairing_le (G.shift a) θ
    _ ≤ ∑ a : A, (∑ l : Fin d, |(G.shift a l : ℝ)|) * ‖θ‖ :=
        Finset.sum_le_univ_sum_of_nonneg fun a =>
          mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg θ)
    _ = C * ‖θ‖ := (Finset.sum_mul _ _ _).symm

/-- `θ ↦ ρ θ * (T θ * J) i j / p θ` is integrable on `Q = (-π, π]^d` in dimension `d ≥ 2`
(Proposition 4.1, Step 3). -/
theorem integrableOn_greenCutoff_mul_symbol_allOnes_div [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) (i j : F) :
    IntegrableOn
      (fun θ : Fin d → ℝ =>
        ((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) i j /
          ((G.symbolQuadForm c θ : ℝ) : ℂ))
      (fourierCube d) volume := by
  obtain ⟨cB, hcB_pos, hcB⟩ := G.exists_symbolQuadForm_ge hc c
  obtain ⟨C, hC_nn, hTJ⟩ := G.exists_norm_symbol_mul_allOnesMatrix_le
  have hmeas : Measurable fun θ : Fin d → ℝ =>
      ((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) i j /
        ((G.symbolQuadForm c θ : ℝ) : ℂ) := by
    have hTJ_cont : Continuous fun θ : Fin d → ℝ => (G.symbol θ * allOnesMatrix F) i j := by
      simp_rw [G.symbol_mul_allOnesMatrix_apply]
      exact continuous_finsetSum _ fun a _ => continuous_const.sub (continuous_phase _)
    exact ((Complex.continuous_ofReal.comp (G.continuous_greenCutoff hc c)).measurable.mul
      hTJ_cont.measurable).div
      (Complex.continuous_ofReal.comp (G.continuous_symbolQuadForm c)).measurable
  refine ((integrableOn_inv_norm_fourierCube hd).const_mul (C / cB)).mono'
    hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume (by omega))] with θ hθ
  have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
  have hp_pos : 0 < G.symbolQuadForm c θ := G.symbolQuadForm_pos hc c hθ
  rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hp_pos]
  calc |G.greenCutoff hc c θ| * ‖(G.symbol θ * allOnesMatrix F) i j‖ / G.symbolQuadForm c θ
      ≤ (1 * (C * ‖θ‖)) / (cB * ‖θ‖ ^ 2) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) (hcB θ)
        exact mul_le_mul (G.abs_greenCutoff_le_one hc c θ) (hTJ θ i j) (norm_nonneg _) zero_le_one
    _ = (C / cB) * ‖θ‖⁻¹ := by field_simp [hcB_pos.ne', hnorm_pos.ne']

/-- The complex `H₀` integrand `(e^{i⟪k, θ⟫} - 1) * (ρ θ / p θ)` is integrable on `ℝ^d` (and hence
on `Q = (-π, π]^d`) in dimension `d ≥ 2` (Proposition 4.1, Step 3). -/
theorem integrable_phase_sub_one_mul_greenCutoff_div [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) (k : Site d) :
    Integrable (fun θ : Fin d → ℝ =>
      (phase k θ - 1) * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)) volume := by
  obtain ⟨cB, hcB_pos, hcB⟩ := G.exists_symbolQuadForm_ge hc c
  let Ck : ℝ := ∑ l : Fin d, |(k l : ℝ)|
  have hCk_nn : 0 ≤ Ck := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmeas : Measurable fun θ : Fin d → ℝ =>
      (phase k θ - 1) * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) :=
    ((continuous_phase k).sub continuous_const).measurable.mul
      (Complex.continuous_ofReal.measurable.comp
        ((G.continuous_greenCutoff hc c).measurable.div (G.continuous_symbolQuadForm c).measurable))
  have hdom : Integrable ((Metric.closedBall (0 : Fin d → ℝ) Real.pi).indicator
      fun θ : Fin d → ℝ => (Ck / cB) * ‖θ‖⁻¹) volume := by
    rw [integrable_indicator_iff measurableSet_closedBall]
    exact (integrableOn_inv_norm_closedBall hd Real.pi).const_mul (Ck / cB)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_ne_zero_volume (by omega)] with θ hθ
  by_cases hmem : θ ∈ Metric.closedBall (0 : Fin d → ℝ) Real.pi
  · rw [Set.indicator_of_mem hmem]
    have hnorm_pos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    have hp_pos : 0 < G.symbolQuadForm c θ := G.symbolQuadForm_pos hc c hθ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hp_pos]
    calc ‖phase k θ - 1‖ * (|G.greenCutoff hc c θ| / G.symbolQuadForm c θ)
        ≤ (Ck * ‖θ‖) * (1 / (cB * ‖θ‖ ^ 2)) := by
          refine mul_le_mul ((norm_phase_sub_one_le k θ).trans (abs_pairing_le k θ)) ?_
            (by positivity) (by positivity)
          exact div_le_div₀ zero_le_one (G.abs_greenCutoff_le_one hc c θ) (by positivity) (hcB θ)
      _ = (Ck / cB) * ‖θ‖⁻¹ := by field_simp [hcB_pos.ne', hnorm_pos.ne']
  · rw [Set.indicator_of_notMem hmem]
    have hnot : θ ∉ fourierCube d := fun h => hmem (fourierCube_subset_closedBall h)
    simp [G.greenCutoff_eq_zero_of_notMem_fourierCube hc c hnot]

end Integrability

/-! ### Fourier orthogonality on the fundamental cube -/

/-- One-dimensional Fourier orthogonality: `∫_{-π}^π e^{i m t} dt = 2π` if `m = 0` and `0`
otherwise. -/
theorem integral_Ioc_exp_int_mul_I (m : ℤ) :
    ∫ t in Set.Ioc (-Real.pi) Real.pi, Complex.exp (((m : ℝ) * t : ℝ) * I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · simp only [hm, ↓reduceIte]
    set a : ℂ := (m : ℂ) * I
    have ha : a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => Complex.exp (((m : ℝ) * s : ℝ) * I) / a)
          (Complex.exp (((m : ℝ) * t : ℝ) * I)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => ((m : ℝ) * s : ℝ)) (m : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (m : ℝ)
      have h2 : HasDerivAt (fun s : ℝ => (((m : ℝ) * s : ℝ) : ℂ) * I) a t := by
        simpa [a] using h1.ofReal_comp.mul_const I
      have h3 := h2.cexp.div_const a
      simpa [mul_div_cancel_right₀ _ ha] using h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (((m : ℝ) * t : ℝ) * I))
        volume (-Real.pi) Real.pi := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const).cexp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (((m : ℝ) * Real.pi : ℝ) * I) =
        Complex.exp (((m : ℝ) * (-Real.pi) : ℝ) * I) := by
      have harg : (((m : ℝ) * Real.pi : ℝ) : ℂ) * I =
          (((m : ℝ) * (-Real.pi) : ℝ) : ℂ) * I + (m : ℂ) * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]

/-- Product factorization of the phase integral over `Q = (-π, π]^d`:
`∫_{θ ∈ Q} e^{i⟪k, θ⟫} dθ = (2π)^d` if `k = 0` and `0` otherwise. -/
theorem integral_phase_fourierCube :
    ∀ {n : ℕ} (k : Site n),
      ∫ θ in fourierCube n, phase k θ = if k = 0 then ((2 * Real.pi) ^ n : ℂ) else 0
  | 0, k => by
      have hk : k = 0 := Subsingleton.elim _ _
      subst hk
      have hQ : fourierCube 0 = Set.univ := by
        ext θ
        simp [fourierCube]
      rw [hQ, Measure.restrict_univ]
      simp only [phase_zero, ↓reduceIte, pow_zero, integral_const, Measure.real,
        volume_pi, Measure.pi_univ, Fintype.prod_empty, ENNReal.toReal_one, one_smul]
  | n + 1, k => by
      let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp : MeasurePreserving e volume (volume.prod volume) :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hpre : e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n) = fourierCube (n + 1) := by
        ext θ
        simp only [Set.mem_preimage, Set.mem_prod, fourierCube, Set.mem_univ_pi, e,
          MeasurableEquiv.piFinSuccAbove_apply]
        constructor
        · rintro ⟨h0, htail⟩ j
          refine Fin.cases h0 (fun i => htail i) j
        · intro h
          exact ⟨h 0, fun i => h i.succ⟩
      let f₁ : ℝ → ℂ := fun t => Complex.exp (((k 0 : ℝ) * t : ℝ) * I)
      let f₂ : (Fin n → ℝ) → ℂ := fun θ => phase (k ∘ Fin.succ) θ
      have hphase : ∀ θ : Fin (n + 1) → ℝ, phase k θ = f₁ (e θ).1 * f₂ (e θ).2 := by
        intro θ
        have he1 : (e θ).1 = θ 0 := rfl
        have he2 : ∀ i : Fin n, (e θ).2 i = θ i.succ := fun i => rfl
        simp only [phase, pairing, f₁, f₂, he1, he2, Fin.sum_univ_succ, Function.comp_apply]
        push_cast
        rw [add_mul, Complex.exp_add]
      have hconv : ∫ θ in fourierCube (n + 1), phase k θ =
          ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n,
            f₁ p.1 * f₂ p.2 ∂(volume.prod volume) := by
        rw [← hpre]
        calc ∫ θ in e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n), phase k θ
            = ∫ θ in e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n),
                f₁ (e θ).1 * f₂ (e θ).2 :=
              setIntegral_congr_fun (hmp.measurable (measurableSet_Ioc.prod measurableSet_fourierCube))
                fun θ _ => hphase θ
          _ = ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n,
                f₁ p.1 * f₂ p.2 ∂(volume.prod volume) :=
              hmp.setIntegral_preimage_emb e.measurableEmbedding
                (fun p : ℝ × (Fin n → ℝ) => f₁ p.1 * f₂ p.2)
                (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n)
      have hprod :
          ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube n,
              f₁ p.1 * f₂ p.2 ∂(volume.prod volume) =
            (∫ t in Set.Ioc (-Real.pi) Real.pi, f₁ t) * (∫ θ in fourierCube n, f₂ θ) := by
        rw [← Measure.prod_restrict]
        exact integral_prod_mul f₁ f₂
      rw [hconv, hprod, integral_Ioc_exp_int_mul_I (k 0),
        integral_phase_fourierCube (k ∘ Fin.succ)]
      by_cases hk0 : k 0 = 0
      · by_cases hkt : k ∘ Fin.succ = 0
        · have hk : k = 0 := by
            funext j
            refine Fin.cases hk0 (fun i => congrFun hkt i) j
          simp only [hk0, hkt, ↓reduceIte]
          rw [hk]
          simp [pow_succ']
        · have hk : k ≠ 0 := fun h => hkt (by funext i; simp [h])
          simp [hk0, hkt, hk]
      · have hk : k ≠ 0 := fun h => hk0 (by simp [h])
        simp [hk0, hk]

/-- Normalized Fourier orthogonality: `(2π)^{-d} ∫_{θ ∈ Q} e^{i⟪k, θ⟫} dθ = 1_{k = 0}`
(Proposition 4.1, Step 3). -/
theorem normalized_integral_phase_fourierCube (k : Site d) :
    ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) * ∫ θ in fourierCube d, phase k θ =
      if k = 0 then 1 else 0 := by
  rw [integral_phase_fourierCube]
  split_ifs
  · have hne : ((2 * Real.pi) ^ d : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (by positivity : (0 : ℝ) < 2 * Real.pi) d).ne'
    push_cast
    exact inv_mul_cancel₀ hne
  · simp

/-! ### Complex integral form of `H₀` and first identity of Proposition 4.1(a) -/

section FirstIdentity

variable [Fintype A] (G : PeriodicGraph d F A)

/-- On lattice sites `k : Site d`, the scalar integral `H₀(k)` agrees with the complex torus
integral `(2π)^{-d} ∫_{θ ∈ Q} (e^{i⟪k, θ⟫} - 1) (ρ θ / p θ) dθ` (Proposition 4.1, Step 3). -/
theorem scalarH0_site_eq_complex_integral [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) (k : Site d) :
    (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
        (fun l => (k l : ℝ)) : ℂ) =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          (phase k θ - 1) * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) := by
  let g : (Fin d → ℝ) → ℂ := fun θ =>
    (phase k θ - 1) * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)
  have hg : Integrable g volume := G.integrable_phase_sub_one_mul_greenCutoff_div hd hc c k
  have hrestrict : ∫ θ in fourierCube d, g θ = ∫ θ : Fin d → ℝ, g θ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun θ hθ => ?_
    simp [g, G.greenCutoff_eq_zero_of_notMem_fourierCube hc c hθ]
  have hre : (∫ θ : Fin d → ℝ, g θ).re =
      ∫ θ : Fin d → ℝ,
        (Real.cos (pairing k θ) - 1) * G.greenCutoff hc c θ / G.symbolQuadForm c θ := by
    have hcomm := Complex.reCLM.integral_comp_comm hg
    change ∫ θ : Fin d → ℝ, (g θ).re = (∫ θ : Fin d → ℝ, g θ).re at hcomm
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
    have hp : (phase k θ - 1).re = Real.cos (pairing k θ) - 1 := by
      simp [phase, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    simp only [g, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hp]
    ring
  have him : (∫ θ : Fin d → ℝ, g θ).im = 0 := by
    have hcomm := Complex.imCLM.integral_comp_comm hg
    change ∫ θ : Fin d → ℝ, (g θ).im = (∫ θ : Fin d → ℝ, g θ).im at hcomm
    rw [← hcomm]
    have hodd : ∀ θ : Fin d → ℝ, (g (-θ)).im = -(g θ).im := by
      intro θ
      have hp : ∀ φ : Fin d → ℝ, (phase k φ - 1).im = Real.sin (pairing k φ) := fun φ => by
        simp [phase, Complex.exp_mul_I, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      simp only [g, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, hp,
        pairing_neg_right, Real.sin_neg, G.greenCutoff_neg,
        show G.symbolQuadForm c (-θ) = G.symbolQuadForm c θ from
          scalarQuadForm_neg (G.bMatrix c) θ]
      ring
    have hneg : ∫ θ : Fin d → ℝ, (g (-θ)).im = ∫ θ : Fin d → ℝ, (g θ).im :=
      integral_neg_eq_self (fun θ => (g θ).im) volume
    have hneg2 : ∫ θ : Fin d → ℝ, (g (-θ)).im = -(∫ θ : Fin d → ℝ, (g θ).im) := by
      simp_rw [hodd]
      exact integral_neg _
    linarith
  have hint_eq : ∫ θ in fourierCube d, g θ =
      ((∫ θ : Fin d → ℝ,
          (Real.cos (pairing k θ) - 1) * G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) := by
    rw [hrestrict]
    apply Complex.ext
    · simpa using hre
    · simpa using him
  rw [show ∫ θ in fourierCube d,
        (phase k θ - 1) * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) =
      ∫ θ in fourierCube d, g θ from rfl, hint_eq]
  rw [← Complex.ofReal_mul]
  congr 1

/-- Applying `-L` to the scalar part `z ↦ H₀(k(z) - k(y))` produces the Fourier coefficient of
`ρ θ * (T θ * J) / p θ` (Proposition 4.1, Step 3). -/
theorem neg_laplacian_scalarH0_site [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (c : F → Fin d → ℝ) (y x : Site d × F) :
    -G.laplacian (fun z : Site d × F =>
        (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
          (fun l => ((z.1 - y.1) l : ℝ)) : ℂ)) x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) := by
  let r : (Fin d → ℝ) → ℂ := fun θ => ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ)
  have hint : ∀ k : Site d, IntegrableOn (fun θ => (phase k θ - 1) * r θ) (fourierCube d) volume :=
    fun k => (G.integrable_phase_sub_one_mul_greenCutoff_div hd hc c k).integrableOn
  unfold laplacian
  rw [← Finset.sum_neg_distrib]
  simp_rw [neg_sub, G.scalarH0_site_eq_complex_integral hd hc c, ← mul_sub, ← Finset.mul_sum]
  congr 1
  have hsub : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      (∫ θ in fourierCube d, (phase (x.1 - y.1) θ - 1) * r θ) -
        (∫ θ in fourierCube d, (phase (x.1 - G.shift a - y.1) θ - 1) * r θ) =
      ∫ θ in fourierCube d,
        ((phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - G.shift a - y.1) θ - 1) * r θ) :=
    fun a _ => (integral_sub (hint _) (hint _)).symm
  have hint_diff : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      IntegrableOn (fun θ =>
        (phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - G.shift a - y.1) θ - 1) * r θ)
        (fourierCube d) volume := fun a _ => (hint _).sub (hint _)
  rw [Finset.sum_congr rfl hsub, ← integral_finsetSum _ hint_diff]
  refine setIntegral_congr_fun measurableSet_fourierCube fun θ _ => ?_
  have hterm : ∀ a : A,
      (phase (x.1 - y.1) θ - 1) * r θ - (phase (x.1 - G.shift a - y.1) θ - 1) * r θ =
        phase (x.1 - y.1) θ * (1 - phase (-G.shift a) θ) * r θ := by
    intro a
    have hshift : x.1 - G.shift a - y.1 = (x.1 - y.1) + (-G.shift a) := by abel
    rw [hshift, phase_add]
    ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← G.symbol_mul_allOnesMatrix_apply θ x.2 y.2]
  simp only [r, Complex.ofReal_div]
  ring

/-- Applying `-L` to the complex remainder `z ↦ E_{i(z), i(y)}(k(z) - k(y))` multiplies its symbol
on the left by `T θ` (Proposition 4.1, Step 3). -/
theorem neg_laplacian_greenRemainder [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (y x : Site d × F) :
    -G.laplacian (fun z : Site d × F => G.greenRemainder hc c z.2 y.2 (z.1 - y.1)) x =
      ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ) *
        ∫ θ in fourierCube d,
          phase (x.1 - y.1) θ *
            ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ := by
  have hint : ∀ i k,
      IntegrableOn (fun θ => phase k θ * G.greenRemainderSymbol hc c i y.2 θ)
        (fourierCube d) volume :=
    fun i k => G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh i y.2 k
  unfold laplacian
  rw [← Finset.sum_neg_distrib]
  simp_rw [neg_sub, greenRemainder, ← mul_sub, ← Finset.mul_sum]
  congr 1
  have hsub : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      (∫ θ in fourierCube d, phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ) -
        (∫ θ in fourierCube d,
          phase (x.1 - G.shift a - y.1) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ) =
      ∫ θ in fourierCube d,
        (phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ -
          phase (x.1 - G.shift a - y.1) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ) :=
    fun a _ => (integral_sub (hint _ _) (hint _ _)).symm
  have hint_diff : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
      IntegrableOn (fun θ =>
        phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ -
          phase (x.1 - G.shift a - y.1) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ)
        (fourierCube d) volume := fun a _ => (hint _ _).sub (hint _ _)
  rw [Finset.sum_congr rfl hsub, ← integral_finsetSum _ hint_diff]
  refine setIntegral_congr_fun measurableSet_fourierCube fun θ _ => ?_
  have hterm : ∀ a : A,
      phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ -
          phase (x.1 - G.shift a - y.1) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ =
        phase (x.1 - y.1) θ *
          (G.greenRemainderSymbol hc c x.2 y.2 θ -
            phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ) := by
    intro a
    have hshift : x.1 - G.shift a - y.1 = (x.1 - y.1) + (-G.shift a) := by abel
    rw [hshift, phase_add]
    ring
  calc ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
          (phase (x.1 - y.1) θ * G.greenRemainderSymbol hc c x.2 y.2 θ -
            phase (x.1 - G.shift a - y.1) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ)
      = ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
          phase (x.1 - y.1) θ *
            (G.greenRemainderSymbol hc c x.2 y.2 θ -
              phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ) :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = phase (x.1 - y.1) θ * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2),
          (G.greenRemainderSymbol hc c x.2 y.2 θ -
            phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) y.2 θ) :=
        (Finset.mul_sum _ _ _).symm
    _ = phase (x.1 - y.1) θ * (G.symbol θ).mulVec (fun l => G.greenRemainderSymbol hc c l y.2 θ) x.2 := by
        rw [G.symbol_mulVec_apply]
    _ = phase (x.1 - y.1) θ * ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ := rfl

/-- Integrability of the symbol-multiplied remainder integrand on `Q = (-π, π]^d`. -/
theorem integrableOn_phase_mul_sum_symbol_greenRemainderSymbol
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i j : F) (k : Site d) :
    IntegrableOn
      (fun θ : Fin d → ℝ =>
        phase k θ * ∑ l : F, G.symbol θ i l * G.greenRemainderSymbol hc c l j θ)
      (fourierCube d) volume := by
  have hint : ∀ a : A,
      IntegrableOn
        (fun θ : Fin d → ℝ =>
          phase k θ * G.greenRemainderSymbol hc c i j θ -
            phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c (G.src a) j θ)
        (fourierCube d) volume := fun a =>
    (G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh i j k).sub
      (G.integrableOn_phase_mul_greenRemainderSymbol hd hc hb hd_drift hh (G.src a) j
        (k + (-G.shift a)))
  have hsum : IntegrableOn
      (fun θ : Fin d → ℝ =>
        ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          (phase k θ * G.greenRemainderSymbol hc c i j θ -
            phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c (G.src a) j θ))
      (fourierCube d) volume :=
    integrable_finsetSum _ fun a _ => hint a
  refine hsum.congr (Eventually.of_forall fun θ => ?_)
  have hterm : ∀ a : A,
      phase k θ * G.greenRemainderSymbol hc c i j θ -
          phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c (G.src a) j θ =
        phase k θ *
          (G.greenRemainderSymbol hc c i j θ -
            phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) j θ) := fun a => by
    rw [phase_add]
    ring
  calc ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          (phase k θ * G.greenRemainderSymbol hc c i j θ -
            phase (k + (-G.shift a)) θ * G.greenRemainderSymbol hc c (G.src a) j θ)
      = ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          phase k θ *
            (G.greenRemainderSymbol hc c i j θ -
              phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) j θ) :=
        Finset.sum_congr rfl fun a _ => hterm a
    _ = phase k θ * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          (G.greenRemainderSymbol hc c i j θ -
            phase (-G.shift a) θ * G.greenRemainderSymbol hc c (G.src a) j θ) :=
        (Finset.mul_sum _ _ _).symm
    _ = phase k θ * (G.symbol θ).mulVec (fun l => G.greenRemainderSymbol hc c l j θ) i := by
        rw [G.symbol_mulVec_apply]
    _ = phase k θ * ∑ l : F, G.symbol θ i l * G.greenRemainderSymbol hc c l j θ := rfl

/-- **First identity of Proposition 4.1(a)** (pointwise form): for every `y, x ∈ ℤ^d × F`,
`-L (G(·, y)) x = δ_y(x)`. -/
theorem neg_laplacian_green [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (y x : Site d × F) :
    -G.laplacian (fun z => G.green hd hc c z y) x = if x = y then 1 else 0 := by
  let fH : Site d × F → ℂ := fun z =>
    (scalarH0 (G.bMatrix c) (scalarCutoffProfile (G.bMatrix_posDef hc c))
      (fun l => ((z.1 - y.1) l : ℝ)) : ℂ)
  let fE : Site d × F → ℂ := fun z => G.greenRemainder hc c z.2 y.2 (z.1 - y.1)
  have hcomplex : -G.laplacian (fH + fE) x = if x = y then (1 : ℂ) else 0 := by
    rw [G.laplacian_add, Pi.add_apply, neg_add]
    rw [G.neg_laplacian_scalarH0_site hd hc c y x,
      G.neg_laplacian_greenRemainder hd hc hb hd_drift hh y x, ← mul_add]
    have hint1 : IntegrableOn
        (fun θ : Fin d → ℝ =>
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)))
        (fourierCube d) volume := by
      have hmeas : Measurable fun θ : Fin d → ℝ =>
          phase (x.1 - y.1) θ *
            (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) := by
        have hTJ_cont : Continuous fun θ : Fin d → ℝ => (G.symbol θ * allOnesMatrix F) x.2 y.2 := by
          simp_rw [G.symbol_mul_allOnesMatrix_apply]
          exact continuous_finsetSum _ fun a _ => continuous_const.sub (continuous_phase _)
        exact (continuous_phase _).measurable.mul
          (((Complex.continuous_ofReal.comp (G.continuous_greenCutoff hc c)).measurable.mul
            hTJ_cont.measurable).div
            (Complex.continuous_ofReal.comp (G.continuous_symbolQuadForm c)).measurable)
      refine Integrable.mono
        (G.integrableOn_greenCutoff_mul_symbol_allOnes_div hd hc c x.2 y.2)
        hmeas.aestronglyMeasurable (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, norm_phase, one_mul]
    have hint2 := G.integrableOn_phase_mul_sum_symbol_greenRemainderSymbol hd hc hb hd_drift hh
      x.2 y.2 (x.1 - y.1)
    rw [← integral_add hint1 hint2]
    have hae : ∫ θ in fourierCube d,
          (phase (x.1 - y.1) θ *
              (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            phase (x.1 - y.1) θ *
              ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ) =
        ∫ θ in fourierCube d,
          (if x.2 = y.2 then (1 : ℂ) else 0) * phase (x.1 - y.1) θ := by
      refine setIntegral_congr_ae measurableSet_fourierCube ?_
      filter_upwards [ae_ne_zero_volume (by omega)] with θ hθ_ne hθ_mem
      have hdet : (G.symbol θ).det ≠ 0 :=
        G.det_symbol_ne_zero_of_mem_closedBall_pi hc hb hd_drift
          (fourierCube_subset_closedBall hθ_mem) hθ_ne
      have hmul_inv : G.symbol θ * (G.symbol θ)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv (G.symbol θ) (isUnit_iff_ne_zero.2 hdet)
      have hTJ : (G.symbol θ * allOnesMatrix F) x.2 y.2 = ∑ l : F, G.symbol θ x.2 l := by
        simp [Matrix.mul_apply, allOnesMatrix]
      have hcancel :
          (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
              ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ =
          if x.2 = y.2 then (1 : ℂ) else 0 := by
        have h1 :
            ((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ) =
              ∑ l : F,
                G.symbol θ x.2 l * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) := by
          rw [hTJ, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Complex.ofReal_div]
          ring
        rw [h1, ← Finset.sum_add_distrib]
        have h2 : ∑ l : F,
              (G.symbol θ x.2 l * ((G.greenCutoff hc c θ / G.symbolQuadForm c θ : ℝ) : ℂ) +
                G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ) =
            (G.symbol θ * (G.symbol θ)⁻¹) x.2 y.2 := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [greenRemainderSymbol]
          ring
        rw [h2, hmul_inv, Matrix.one_apply]
      calc phase (x.1 - y.1) θ *
              (((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
                ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
            phase (x.1 - y.1) θ *
              ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ
          = phase (x.1 - y.1) θ *
              ((((G.greenCutoff hc c θ : ℝ) : ℂ) * (G.symbol θ * allOnesMatrix F) x.2 y.2 /
                  ((G.symbolQuadForm c θ : ℝ) : ℂ)) +
                ∑ l : F, G.symbol θ x.2 l * G.greenRemainderSymbol hc c l y.2 θ) := by ring
        _ = phase (x.1 - y.1) θ * (if x.2 = y.2 then (1 : ℂ) else 0) := by rw [hcancel]
        _ = (if x.2 = y.2 then (1 : ℂ) else 0) * phase (x.1 - y.1) θ := mul_comm _ _
    rw [hae, integral_const_mul, ← mul_assoc, mul_comm ((((2 * Real.pi) ^ d)⁻¹ : ℝ) : ℂ),
      mul_assoc, normalized_integral_phase_fourierCube]
    by_cases hxy : x = y
    · subst hxy
      simp
    · simp only [hxy, ↓reduceIte]
      by_cases h2 : x.2 = y.2
      · have h1 : x.1 - y.1 ≠ 0 := by
          intro hsub
          exact hxy (Prod.ext (sub_eq_zero.1 hsub) h2)
        simp [h2, h1]
      · simp [h2]
  have hreal : (fun z : Site d × F => G.green hd hc c z y) =
      (fun z => ((fH + fE) z).re) + fun _ => G.greenConst hd hc c := by
    funext z
    simp [green, greenKernel, fH, fE, Pi.add_apply, add_comm, add_left_comm]
  rw [hreal, G.laplacian_add, Pi.add_apply, G.laplacian_const, Pi.zero_apply, add_zero]
  have hmap : G.laplacian (fun z => ((fH + fE) z).re) x = (G.laplacian (fH + fE) x).re :=
    G.laplacian_map Complex.reAddGroupHom (fH + fE) x
  rw [hmap, ← Complex.neg_re, hcomplex]
  split_ifs <;> simp

/-- **First identity of Proposition 4.1(a)** (functional form): `-L (G(·, y)) = δ_y` for every
`y ∈ ℤ^d × F`. -/
theorem neg_laplacian_green_eq_delta [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (y : Site d × F) :
    -G.laplacian (fun z => G.green hd hc c z y) = fun x => if x = y then 1 else 0 :=
  funext fun x => G.neg_laplacian_green hd hc hb hd_drift hh y x

end FirstIdentity

end PeriodicGraph

end RandomSandpile
