import SandpilePercolationBall.Continuum.DipoleHessianDeriv
import SandpilePercolationBall.Continuum.LaplacianCalculus
import SandpilePercolationBall.Continuum.HarmonicEstimatesTaylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Taylor expansions of the fundamental solution away from its pole

Write `Γ(r) = fundamentalSolution d a r` for the radial fundamental solution of `-a Δ` in `ℝ^d`,
`d ≥ 2`, and `κ = 1 / (d ω_d a)`. This file collects the first two derivatives of `Γ(|·|)` and
first-order Taylor expansions, with a quantitative remainder, of `w ↦ Γ(|X - w|)` and of the dipole
potential `W ↦ κ ⟪ξ, W - X⟫ / |W - X|^d` around a point `W₀ ≠ X`.

## Main statements

* `harmonicOnNhd_fundamentalSolution_norm_sub`: `w ↦ Γ(|X - w|)` is harmonic on `ℝ^d ∖ {X}`.
* `fderiv_fundamentalSolution_norm_apply`, `neg_fderiv_fderiv_fundamentalSolution_norm_apply`:
  for `X ≠ 0`, `∇Γ(X) · u = -κ ⟪X, u⟫ / |X|^d` and
  `-D²Γ(X)[u, v] = κ (⟪u, v⟫ - d ⟪u, n⟫ ⟪v, n⟫) / |X|^d` with `n = X / |X|`.
* `exists_abs_fundamentalSolution_norm_sub_sub_le`: for `|W - W₀| ≤ |X - W₀| / 4`,
  `|Γ(|X - W|) - Γ(|X - W₀|) - κ ⟪X - W₀, W - W₀⟫ / |X - W₀|^d| ≤ K |W - W₀|² / |X - W₀|^d`.
* `exists_abs_dipole_sub_sub_le`: the corresponding expansion of the dipole potential, with
  remainder `K |ξ| |W - W₀|² / |X - W₀|^{d+1}`.

In both expansions the constant `K` only depends on `d` and `a`.

## Proof

Harmonicity follows from the explicit second derivative of `w ↦ Γ(|X - w|)`
(`fderiv_fderiv_fundamentalSolution_norm_sub_apply`), whose trace vanishes. Let `R = |X - W₀|`.
On the ball of radius `R / 2` around `W₀`, the oscillation of `w ↦ Γ(|X - w|)` is at most
`2^{d-2} R^{2-d} / (d ω_d a)` by the Lipschitz bound for `Γ` on `[R / 2, ∞)`. The first expansion
is then the Taylor estimate for harmonic functions (`HarmonicOnNhd.abs_sub_taylorPoly_le`). The
dipole potential is `-∂_ξ` of `w ↦ Γ(|X - w|)`; its expansion is Taylor's theorem, the third
derivatives of `w ↦ Γ(|X - w|)` being bounded on the segment `[W₀, W]` by the interior derivative
estimates (`HarmonicOnNhd.norm_iteratedFDeriv_le`) on balls of radius `R / 4`.
-/

open Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-- `w ↦ Γ(|X - w|)` is harmonic away from `X`. -/
theorem harmonicOnNhd_fundamentalSolution_norm_sub (hd : 2 ≤ d) (X : Space d) :
    HarmonicOnNhd (fun w => fundamentalSolution d a ‖X - w‖) {X}ᶜ := by
  refine harmonicOnNhd_of_laplacian_eq_zero isOpen_compl_singleton (fun w hw => ?_)
    fun w hw => ?_
  · have hw' : X - w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
    have hY : ContDiffAt ℝ 2 (fun w : Space d => X - w) w := contDiffAt_const.sub contDiffAt_id
    exact ((contDiffAt_fundamentalSolution (norm_ne_zero_iff.mpr hw')).comp w
      ((contDiffAt_norm ℝ hw').comp w hY)).contDiffWithinAt
  · have hw' : w ≠ X := hw
    set b := EuclideanSpace.basisFun (Fin d) ℝ
    have hN : ‖X - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw'.symm)
    have hsum : ∑ i, ⟪X - w, b i⟫_ℝ * ⟪X - w, b i⟫_ℝ = ‖X - w‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (X - w) (b i)]
    rw [laplacian_eq_sum_fderiv_fderiv b]
    simp only [fderiv_fderiv_fundamentalSolution_norm_sub_apply hd X hw', b.inner_eq_one]
    set κ := (d * unitBallVolume d * a)⁻¹
    have hterm : ∀ i, κ * (d * ⟪X - w, b i⟫_ℝ * ⟪X - w, b i⟫_ℝ / ‖X - w‖ ^ (d + 2) -
        1 / ‖X - w‖ ^ d) = κ * d / ‖X - w‖ ^ (d + 2) * (⟪X - w, b i⟫_ℝ * ⟪X - w, b i⟫_ℝ) -
        κ / ‖X - w‖ ^ d := fun i => by ring
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [pow_add]
    field_simp
    ring

/-! ### Derivatives of `Γ(|·|)` -/

/-- `Γ(|·|)` read as `w ↦ Γ(|0 - w|)`, a function of the pole with `X = 0`. -/
private theorem fundamentalSolution_norm_eq_zero_sub :
    (fun Y : Space d => fundamentalSolution d a ‖Y‖) =
      fun w => fundamentalSolution d a ‖(0 : Space d) - w‖ := by
  funext w
  rw [zero_sub, norm_neg]

/-- The gradient of `Γ(|·|)`: `∇Γ(X) · u = -κ ⟪X, u⟫ / |X|^d`. -/
theorem fderiv_fundamentalSolution_norm_apply (hd : 2 ≤ d) {X : Space d} (hX : X ≠ 0)
    (u : Space d) :
    fderiv ℝ (fun Y : Space d => fundamentalSolution d a ‖Y‖) X u =
      -((d * unitBallVolume d * a)⁻¹ * (⟪X, u⟫_ℝ / ‖X‖ ^ d)) := by
  rw [fundamentalSolution_norm_eq_zero_sub, fderiv_fundamentalSolution_norm_sub_apply hd 0 hX u,
    zero_sub, inner_neg_left, norm_neg]
  ring

/-- The Hessian of `Γ(|·|)`: `-D²Γ(X)[u, v] = (⟪u, v⟫ - d ⟪u, n⟫ ⟪v, n⟫) / (d ω_d a |X|^d)` with
`n = X / |X|`, in every dimension `d ≥ 2` (including the logarithmic kernel of `d = 2`). -/
theorem neg_fderiv_fderiv_fundamentalSolution_norm_apply (hd : 2 ≤ d) {X : Space d}
    (hX : X ≠ 0) (u v : Space d) :
    -fderiv ℝ (fderiv ℝ fun Y : Space d => fundamentalSolution d a ‖Y‖) X u v =
      (⟪u, v⟫_ℝ - d * ⟪u, ‖X‖⁻¹ • X⟫_ℝ * ⟪v, ‖X‖⁻¹ • X⟫_ℝ) /
        (d * unitBallVolume d * a * ‖X‖ ^ d) := by
  have hN : ‖X‖ ≠ 0 := norm_ne_zero_iff.mpr hX
  rw [fundamentalSolution_norm_eq_zero_sub,
    fderiv_fderiv_fundamentalSolution_norm_sub_apply hd 0 hX u v, zero_sub, inner_neg_left,
    inner_neg_left, norm_neg, real_inner_smul_right, real_inner_smul_right, real_inner_comm X u,
    real_inner_comm X v, div_mul_eq_div_div_swap, div_eq_inv_mul _ (_ * _ * a), ← mul_neg]
  congr 1
  rw [pow_add]
  field_simp
  ring

/-! ### The oscillation of `Γ(|X - ·|)` near a point away from the pole -/

/-- On the ball of radius `|X - W₀| / 2` around `W₀ ≠ X`, the function `w ↦ Γ(|X - w|)` differs
from its value at `W₀` by at most `2^{d-2} |X - W₀|^{2-d} / (d ω_d a)`. -/
private theorem abs_fundamentalSolution_norm_sub_sub_le_of_mem_ball (hd : 2 ≤ d) (ha : 0 < a)
    {X W₀ W : Space d} (hW₀ : W₀ ≠ X) (hW : W ∈ ball W₀ (‖X - W₀‖ / 2)) :
    |fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a ‖X - W₀‖| ≤
      2 ^ (d - 2) / (d * unitBallVolume d * a) * ‖X - W₀‖ ^ 2 / ‖X - W₀‖ ^ d := by
  set R := ‖X - W₀‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hW₀.symm)
  rw [mem_ball, dist_eq_norm] at hW
  have h1 : |‖X - W‖ - R| ≤ ‖W - W₀‖ := by
    have h := abs_norm_sub_norm_le (X - W) (X - W₀)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev W₀ W] at h
  have hm : R / 2 ≤ ‖X - W‖ := by
    have := (abs_le.mp h1).1
    linarith
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : 0 < (d : ℝ) * unitBallVolume d * a := by positivity
  have hD : 0 < (d : ℝ) * unitBallVolume d * a * (R / 2) ^ (d - 1) := by positivity
  calc _ ≤ |‖X - W‖ - R| / (d * unitBallVolume d * a * (R / 2) ^ (d - 1)) :=
        abs_fundamentalSolution_sub_le hd ha (by positivity) hm (by linarith)
    _ ≤ (R / 2) / (d * unitBallVolume d * a * (R / 2) ^ (d - 1)) :=
        div_le_div_of_nonneg_right (by linarith) hD.le
    _ = _ := by
        obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
        rw [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel, div_pow]
        field_simp
        ring

/-- The function `w ↦ Γ(|X - w|) - Γ(|X - W₀|)` is harmonic on the ball of radius `|X - W₀| / 2`
around `W₀ ≠ X`. -/
private theorem harmonicOnNhd_fundamentalSolution_norm_sub_sub (hd : 2 ≤ d) {X W₀ : Space d}
    (hW₀ : W₀ ≠ X) :
    HarmonicOnNhd (fun w => fundamentalSolution d a ‖X - w‖ - fundamentalSolution d a ‖X - W₀‖)
      (ball W₀ (‖X - W₀‖ / 2)) := by
  have hR : 0 < ‖X - W₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hW₀.symm)
  intro w hw
  have hwX : w ∈ ({X}ᶜ : Set (Space d)) := by
    rintro rfl
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  exact ((harmonicOnNhd_fundamentalSolution_norm_sub hd X) w hwX).sub (harmonicAt_const _)

/-! ### First-order Taylor expansions -/

/-- First-order Taylor expansion of `w ↦ Γ(|X - w|)` at `W₀`, away from the pole. -/
theorem exists_abs_fundamentalSolution_norm_sub_sub_le (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X W₀ W : Space d, W₀ ≠ X → ‖W - W₀‖ ≤ ‖X - W₀‖ / 4 →
      |fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a ‖X - W₀‖ -
          (d * unitBallVolume d * a)⁻¹ * (⟪X - W₀, W - W₀⟫_ℝ / ‖X - W₀‖ ^ d)| ≤
        K * ‖W - W₀‖ ^ 2 / ‖X - W₀‖ ^ d := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set A : ℝ := 2 ^ (d - 2) / (d * unitBallVolume d * a)
  have hA : 0 ≤ A := by positivity
  refine ⟨4 * harmonicTaylorConst d 1 * A,
    mul_nonneg (mul_nonneg (by norm_num) (harmonicTaylorConst_nonneg d 1)) hA,
    fun X W₀ W hW₀ hW => ?_⟩
  set R := ‖X - W₀‖ with hRdef
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hW₀.symm)
  set g : Space d → ℝ := fun w => fundamentalSolution d a ‖X - w‖ - fundamentalSolution d a R
  have hg : HarmonicOnNhd g (ball W₀ (R / 2)) :=
    harmonicOnNhd_fundamentalSolution_norm_sub_sub hd hW₀
  have hB : ∀ y ∈ ball W₀ (R / 2), |g y| ≤ A * R ^ 2 / R ^ d := fun y hy =>
    abs_fundamentalSolution_norm_sub_sub_le_of_mem_ball hd ha hW₀ hy
  have h := HarmonicOnNhd.abs_sub_taylorPoly_le (by positivity) hg hB 1 (X := W)
    (by linarith)
  have hT : taylorPoly g W₀ 1 W =
      (d * unitBallVolume d * a)⁻¹ * (⟪X - W₀, W - W₀⟫_ℝ / R ^ d) := by
    simp [taylorPoly, Finset.sum_range_succ, g, hRdef, fderiv_sub_const,
      fderiv_fundamentalSolution_norm_sub_apply hd X hW₀]
  rw [hT, finrank_euclideanSpace_fin] at h
  refine h.trans_eq ?_
  have hR' : R ≠ 0 := hR.ne'
  rw [div_pow, div_pow]
  field_simp
  ring

/-- First-order Taylor expansion of the dipole potential `W ↦ κ ⟪ξ, W - X⟫ / |W - X|^d` at `W₀`. -/
theorem exists_abs_dipole_sub_sub_le (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X W₀ W ξ : Space d, W₀ ≠ X → ‖W - W₀‖ ≤ ‖X - W₀‖ / 4 →
      |(d * unitBallVolume d * a)⁻¹ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪ξ, W₀ - X⟫_ℝ / ‖W₀ - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪ξ, W - W₀⟫_ℝ / ‖X - W₀‖ ^ d -
            d * ⟪ξ, X - W₀⟫_ℝ * ⟪X - W₀, W - W₀⟫_ℝ / ‖X - W₀‖ ^ (d + 2))| ≤
        K * ‖ξ‖ * ‖W - W₀‖ ^ 2 / ‖X - W₀‖ ^ (d + 1) := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set A : ℝ := 2 ^ (d - 2) / (d * unitBallVolume d * a)
  have hA : 0 ≤ A := by positivity
  refine ⟨64 * harmonicDerivConst d 3 * A,
    mul_nonneg (mul_nonneg (by norm_num) (harmonicDerivConst_nonneg d 3)) hA,
    fun X W₀ W ξ hW₀ hW => ?_⟩
  set R := ‖X - W₀‖ with hRdef
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hW₀.symm)
  have hWX : W ≠ X := by
    rintro rfl
    linarith
  set κ := (d * unitBallVolume d * a)⁻¹
  set f : Space d → ℝ := fun w => fundamentalSolution d a ‖X - w‖
  set g : Space d → ℝ := fun w => f w - fundamentalSolution d a R
  set U := ball W₀ (R / 2)
  have hg : HarmonicOnNhd g U := harmonicOnNhd_fundamentalSolution_norm_sub_sub hd hW₀
  have hB : ∀ y ∈ U, |g y| ≤ A * R ^ 2 / R ^ d := fun y hy =>
    abs_fundamentalSolution_norm_sub_sub_le_of_mem_ball hd ha hW₀ hy
  have hfg : fderiv ℝ g = fderiv ℝ f := funext fun w => fderiv_sub_const _
  -- The directional derivative `Ψ = ∂_ξ g = ∂_ξ f`, and its Taylor expansion.
  set Ψ : Space d → ℝ := fun w => fderiv ℝ g w ξ
  have hΨ : ContDiffOn ℝ 2 Ψ U :=
    ((HarmonicOnNhd.contDiffOn_enat (n := 3) hg).fderiv_of_isOpen isOpen_ball
      (by norm_num)).clm_apply contDiffOn_const
  have hseg : segment ℝ W₀ W ⊆ closedBall W₀ (R / 4) :=
    (convex_closedBall W₀ (R / 4)).segment_subset (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall, dist_eq_norm])
  have hsegU : segment ℝ W₀ W ⊆ U := hseg.trans (closedBall_subset_ball (by linarith))
  have hC : ∀ y ∈ segment ℝ W₀ W, ‖iteratedFDeriv ℝ (1 + 1) Ψ y‖ ≤
      ‖ξ‖ * (harmonicDerivConst d 3 * (A * R ^ 2 / R ^ d) / (R / 4) ^ 3) := by
    intro y hy
    have hy' : dist y W₀ ≤ R / 4 := hseg hy
    have hball : ball y (R / 4) ⊆ U := ball_subset_ball' (by linarith)
    have hgy : ContDiffAt ℝ 3 g y := HarmonicAt.contDiffAt (n := 3) (hg y (hsegU hy))
    refine (norm_iteratedFDeriv_clm_apply_const (hgy.fderiv_right (m := 2) (by norm_num))
      (by norm_num)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ξ)
    have h3 := HarmonicOnNhd.norm_iteratedFDeriv_le (by positivity) (hg.mono hball)
      (fun z hz => hB z (hball hz)) 3
    rwa [finrank_euclideanSpace_fin] at h3
  have h := abs_sub_taylorPoly_le (j := 1) isOpen_ball hΨ hsegU hC
  -- Identification of the terms.
  have hΨW : Ψ W = κ * (⟪X - W, ξ⟫_ℝ / ‖X - W‖ ^ d) := by
    simp only [Ψ, hfg, f, fderiv_fundamentalSolution_norm_sub_apply hd X hWX, κ]
  have hΨW₀ : Ψ W₀ = κ * (⟪X - W₀, ξ⟫_ℝ / R ^ d) := by
    simp only [Ψ, hfg, f, fderiv_fundamentalSolution_norm_sub_apply hd X hW₀, κ, R]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) W₀ :=
    ((HarmonicAt.contDiffAt (n := 3) (hg W₀ (mem_ball_self (by positivity)))).fderiv_right
      (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hT : taylorPoly Ψ W₀ 1 W = Ψ W₀ +
      κ * (d * ⟪X - W₀, W - W₀⟫_ℝ * ⟪X - W₀, ξ⟫_ℝ / R ^ (d + 2) - ⟪W - W₀, ξ⟫_ℝ / R ^ d) := by
    simp only [taylorPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply]
    rw [fderiv_fderiv_apply_eq hdiff, hfg,
      fderiv_fderiv_fundamentalSolution_norm_sub_apply hd X hW₀]
  have hEq : κ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d) - κ * (⟪ξ, W₀ - X⟫_ℝ / ‖W₀ - X‖ ^ d) -
      κ * (⟪ξ, W - W₀⟫_ℝ / R ^ d - d * ⟪ξ, X - W₀⟫_ℝ * ⟪X - W₀, W - W₀⟫_ℝ / R ^ (d + 2)) =
      -(Ψ W - taylorPoly Ψ W₀ 1 W) := by
    rw [hT, hΨW, hΨW₀, ← neg_sub X W, ← neg_sub X W₀, inner_neg_right, inner_neg_right,
      norm_neg, norm_neg, ← hRdef, real_inner_comm ξ (X - W), real_inner_comm ξ (X - W₀),
      real_inner_comm ξ (W - W₀)]
    ring
  rw [hEq, abs_neg]
  refine h.trans_eq ?_
  have hR' : R ≠ 0 := hR.ne'
  rw [Nat.factorial_one, Nat.cast_one, div_one, div_pow, pow_succ]
  field_simp
  ring

end SandpileBall
