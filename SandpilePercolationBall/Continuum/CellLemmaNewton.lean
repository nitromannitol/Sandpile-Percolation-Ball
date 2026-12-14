import SandpilePercolationBall.Continuum.NewtonC1Weak
import SandpilePercolationBall.Continuum.NewtonSmall
import SandpilePercolationBall.Continuum.HarmonicEstimates

/-!
# Local Newtonian decomposition of functions with bounded Laplacian

Let `v` be a `C²` function on `ℝ^d`, `d ≥ 2`, and `a > 0`. On a ball `B_R(Z)` write
`τ = (a Δ v) 1_{B_R(Z)}` (`localCharge`) and `N[τ]` for its Newtonian potential, so that
`-a Δ N[τ] = τ`. Then `v + N[τ]` is harmonic on `B_R(Z)`
(`harmonicOnNhd_add_newtonPotential_localCharge`): the Laplacian of `v` on the ball is carried by
the potential, whose size is controlled by the smallness estimates for Newtonian potentials of
small charges. Two consequences:

* `abs_mollify_sub_le_of_laplacian`: if `|a Δ v| ≤ M` on `B_R(Z)` and
  `∫_{B_R(Z)} |a Δ v| ≤ ε M |B_R|`, then the mollification at scale `δ` satisfies
  `|v_δ(X) - v(X)| ≤ (4 / a) M R² ω_d(ε)` whenever `B̄_δ(X) ⊆ B_R(Z)`. Indeed a harmonic function
  equals its mollification, so only the oscillation of the potential contributes.
* `norm_fderiv_le_of_laplacian`: the interior gradient bound
  `‖Dv(X)‖ ≤ C_d (η + (4 / a) M ρ²) / ρ + (2 / a) M ρ` when `|v| ≤ η` and `|a Δ v| ≤ M` on
  `B_ρ(X)`.
-/

open MeasureTheory Set Filter Topology Metric Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-- A `C²` function satisfies `a Δ v = a Δ v` in the sense of distributions. -/
theorem isWeakLaplacianEqOn_of_contDiff {v : Space d → ℝ} (hv : ContDiff ℝ 2 v)
    (O : Set (Space d)) : IsWeakLaplacianEqOn a v (fun X => a * Δ v X) O := by
  intro φ hφ hφc _
  have h := integral_mul_laplacian_eq (μ := volume) hv
    (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) hφc
  calc ∫ X, v X * (a * Δ φ X) = a * ∫ X, v X * Δ φ X := by
        rw [← integral_const_mul]
        congr 1
        funext X
        ring
    _ = a * ∫ X, Δ v X * φ X := by rw [h]
    _ = ∫ X, a * Δ v X * φ X := by
        rw [← integral_const_mul]
        congr 1
        funext X
        ring

/-! ### The local charge -/

/-- The charge `(a Δ v) 1_{B_R(Z)}` carried by a ball. -/
noncomputable def localCharge (a : ℝ) (v : Space d → ℝ) (Z : Space d) (R : ℝ) :
    Space d → ℝ :=
  (ball Z R).indicator fun Y => a * Δ v Y

variable {v : Space d → ℝ} {Z : Space d} {R : ℝ}

theorem measurable_localCharge (hv : ContDiff ℝ 2 v) : Measurable (localCharge a v Z R) :=
  ((continuous_const.mul (continuous_laplacian hv)).measurable).indicator measurableSet_ball

theorem support_localCharge_subset : Function.support (localCharge a v Z R) ⊆ closedBall Z R :=
  (support_indicator_subset).trans ball_subset_closedBall

theorem hasCompactSupport_localCharge : HasCompactSupport (localCharge a v Z R) :=
  HasCompactSupport.intro (isCompact_closedBall Z R) fun _ hY =>
    Function.notMem_support.1 fun h => hY (support_localCharge_subset h)

theorem abs_localCharge_le {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ Y ∈ ball Z R, |a * Δ v Y| ≤ M)
    (Y : Space d) : |localCharge a v Z R Y| ≤ M := by
  by_cases hY : Y ∈ ball Z R
  · rw [localCharge, indicator_of_mem hY]
    exact hM Y hY
  · rw [localCharge, indicator_of_notMem hY, abs_zero]
    exact hM0

theorem exists_abs_localCharge_le (hv : ContDiff ℝ 2 v) :
    ∃ C, ∀ Y, |localCharge a v Z R Y| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall Z R).exists_bound_of_continuousOn
    (continuous_const.mul (continuous_laplacian hv) : Continuous fun Y => a * Δ v Y).continuousOn
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨max C 0, abs_localCharge_le hC0 fun Y hY => ?_⟩
  have := hC Y (ball_subset_closedBall hY)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem integral_abs_localCharge :
    ∫ Y, |localCharge a v Z R Y| = ∫ Y in ball Z R, |a * Δ v Y| := by
  have h : (fun Y => |localCharge a v Z R Y|) = (ball Z R).indicator fun Y => |a * Δ v Y| := by
    funext Y
    by_cases hY : Y ∈ ball Z R
    · simp [localCharge, indicator_of_mem hY]
    · simp [localCharge, indicator_of_notMem hY]
  rw [h, integral_indicator measurableSet_ball]

/-! ### The decomposition -/

/-- **Local decomposition.** For `v` of class `C²`, the function `v + N[(a Δ v) 1_{B_R(Z)}]` is
harmonic on `B_R(Z)`. -/
theorem harmonicOnNhd_add_newtonPotential_localCharge (hd : 2 ≤ d) (ha : 0 < a)
    (hv : ContDiff ℝ 2 v) (Z : Space d) (R : ℝ) :
    HarmonicOnNhd (fun X => v X + newtonPotential d a (localCharge a v Z R) X) (ball Z R) := by
  have hτ := measurable_localCharge (a := a) (Z := Z) (R := R) hv
  have hτb := exists_abs_localCharge_le (a := a) (Z := Z) (R := R) hv
  have hweak :=
    (isWeakLaplacianEqOn_of_contDiff (a := a) hv univ).isWeakHarmonicOn_add_newtonPotential hd ha
      hv.continuous.continuousOn hτ hτb hasCompactSupport_localCharge (subset_univ _)
      (ae_of_all _ fun X hX => by rw [localCharge, indicator_of_mem hX])
  exact hweak.harmonicOnNhd isOpen_ball
    (hv.continuous.add (continuous_newtonPotential hd ha hτ hτb
      hasCompactSupport_localCharge)).continuousOn

/-- The harmonic part shifted by a constant. -/
private lemma harmonicOnNhd_shift (hd : 2 ≤ d) (ha : 0 < a) (hv : ContDiff ℝ 2 v) (c : ℝ) :
    HarmonicOnNhd (fun X => v X + newtonPotential d a (localCharge a v Z R) X - c)
      (ball Z R) :=
  (harmonicOnNhd_add_newtonPotential_localCharge hd ha hv Z R).sub (harmonicOnNhd_const c)

/-- **Mollification error.** If `|a Δ v| ≤ M` on `B_R(Z)` and `∫_{B_R(Z)} |a Δ v| ≤ ε M |B_R|`
with `0 < ε ≤ 1`, then `|v_δ(X) - v(X)| ≤ (4 / a) M R² ω_d(ε)` whenever `B̄_δ(X) ⊆ B_R(Z)`. -/
theorem abs_mollify_sub_le_of_laplacian (hd : 2 ≤ d) (ha : 0 < a) (hv : ContDiff ℝ 2 v)
    {M ε δ : ℝ} {X : Space d} (hR : 0 < R) (hδ : 0 < δ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hM : ∀ Y ∈ ball Z R, |a * Δ v Y| ≤ M)
    (hmass : ∫ Y in ball Z R, |a * Δ v Y| ≤ ε * M * volume.real (ball Z R))
    (hX : closedBall X δ ⊆ ball Z R) :
    |mollify volume δ v X - v X| ≤ 4 / a * M * R ^ 2 * smallChargeModulus d ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM Z (mem_ball_self hR))
  set τ := localCharge a v Z R
  set n := newtonPotential d a τ
  have hτ : Measurable τ := measurable_localCharge hv
  have hτb := exists_abs_localCharge_le (a := a) (Z := Z) (R := R) hv
  have hn : Continuous n := continuous_newtonPotential hd ha hτ hτb hasCompactSupport_localCharge
  have hXZ : X ∈ ball Z R := hX (mem_closedBall_self hδ.le)
  set g : Space d → ℝ := fun Y => v Y + n Y - n X
  have hg : HarmonicOnNhd g (ball Z R) := harmonicOnNhd_shift hd ha hv (n X)
  have hgm : mollify volume δ g X = g X :=
    mollify_eq_of_laplacian_eq_zero isOpen_ball hδ hX hg.contDiffOn
      fun Y hY => HarmonicOnNhd.laplacian_eq_zero hg hY
  have hosc : ∀ Y ∈ ball Z R, |n Y - n X| ≤ 4 / a * M * R ^ 2 * smallChargeModulus d ε :=
    fun Y hY => osc_newtonPotential_le hd ha hτ (abs_localCharge_le hM0 hM)
      support_localCharge_subset hR hε hε₁ (by rw [integral_abs_localCharge]; exact hmass) hY hXZ
  have key := abs_mollify_sub_mollify_le (μ := volume) hδ hv.continuous.locallyIntegrable
    ((hv.continuous.add hn).sub continuous_const).locallyIntegrable (x := X)
    (g := g) (ε := 4 / a * M * R ^ 2 * smallChargeModulus d ε) fun t ht => by
      have hmem : X - t ∈ ball Z R := hX (by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact mem_closedBall_zero_iff.1 ht)
      have := hosc (X - t) hmem
      calc |v (X - t) - g (X - t)| = |n (X - t) - n X| := by
            rw [abs_sub_comm]
            congr 1
            simp only [g]
            ring
        _ ≤ _ := this
  rw [hgm] at key
  simpa [g] using key

/-- **Interior gradient bound.** If `|v| ≤ η` and `|a Δ v| ≤ M` on `B_ρ(X)`, then
`‖Dv(X)‖ ≤ C_d (η + (4 / a) M ρ²) / ρ + (2 / a) M ρ`, with `C_d = harmonicDerivConst d 1`. -/
theorem norm_fderiv_le_of_laplacian (hd : 2 ≤ d) (ha : 0 < a) (hv : ContDiff ℝ 2 v)
    {M η ρ : ℝ} {X : Space d} (hρ : 0 < ρ) (hM : ∀ Y ∈ ball X ρ, |a * Δ v Y| ≤ M)
    (hη : ∀ Y ∈ ball X ρ, |v Y| ≤ η) :
    ‖fderiv ℝ v X‖ ≤ harmonicDerivConst d 1 * (η + 4 / a * M * ρ ^ 2) / ρ + 2 / a * M * ρ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM X (mem_ball_self hρ))
  set τ := localCharge a v X ρ
  set n := newtonPotential d a τ
  have hτ : Measurable τ := measurable_localCharge hv
  have hτb := exists_abs_localCharge_le (a := a) (Z := X) (R := ρ) hv
  have hτM := abs_localCharge_le (a := a) hM0 hM
  have hmass : ∫ Y, |τ Y| ≤ 1 * M * volume.real (ball X ρ) := by
    rw [integral_abs_localCharge, one_mul, mul_comm M, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on
      ((continuous_const.mul (continuous_laplacian hv)).abs.continuousOn.integrableOn_compact
        (isCompact_closedBall X ρ) |>.mono_set ball_subset_closedBall)
      (integrableOn_const (measure_ball_lt_top).ne) measurableSet_ball hM
  set g : Space d → ℝ := fun Y => v Y + n Y - n X
  have hg : HarmonicOnNhd g (ball X ρ) := harmonicOnNhd_shift hd ha hv (n X)
  have hgB : ∀ Y ∈ ball X ρ, |g Y| ≤ η + 4 / a * M * ρ ^ 2 := by
    intro Y hY
    have h1 := osc_newtonPotential_le hd ha hτ hτM support_localCharge_subset hρ one_pos le_rfl
      hmass hY (mem_ball_self hρ)
    rw [show smallChargeModulus d 1 = 1 by
      unfold smallChargeModulus; split_ifs <;> simp, mul_one] at h1
    calc |g Y| = |v Y + (n Y - n X)| := by simp only [g]; ring_nf
      _ ≤ |v Y| + |n Y - n X| := abs_add_le _ _
      _ ≤ η + 4 / a * M * ρ ^ 2 := add_le_add (hη Y hY) h1
  have hgD := HarmonicOnNhd.norm_fderiv_le hρ hg hgB
  rw [finrank_euclideanSpace_fin] at hgD
  have hnD : ‖fderiv ℝ n X‖ ≤ 2 / a * M * ρ := by
    have := norm_fderiv_newtonPotential_le hd ha hτ hτM support_localCharge_subset hρ one_pos
      hmass X
    rwa [Real.one_rpow, mul_one] at this
  have hvd : DifferentiableAt ℝ v X := hv.differentiable (by norm_num) X
  have hnd : DifferentiableAt ℝ n X :=
    (hasFDerivAt_newtonPotential hd ha hτ hτb hasCompactSupport_localCharge X).differentiableAt
  have hfg : fderiv ℝ g X = fderiv ℝ v X + fderiv ℝ n X := by
    simp only [g]
    rw [fderiv_sub_const, fderiv_fun_add hvd hnd]
  have hv_eq : fderiv ℝ v X = fderiv ℝ g X - fderiv ℝ n X := by rw [hfg]; abel
  rw [hv_eq]
  exact (norm_sub_le _ _).trans (add_le_add hgD hnD)

end SandpileBall
