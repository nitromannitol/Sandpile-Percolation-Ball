import SandpilePercolationBall.Continuum.VisibleKernel
import SandpilePercolationBall.Green.MixedKernelGamma
import SandpilePercolationBall.LinearAlgebra.JetsTraceFree

/-!
# Second-order expansion of `Γ(|X - ·|)` in the pole, and its Hessian matrix

Write `Γ(r) = fundamentalSolution d a r` for the radial fundamental solution of `-a Δ` in `ℝ^d`,
`d ≥ 2`, `κ = 1 / (d ω_d a)`, and `Y = X - z`. The Hessian of `w ↦ Γ(|X - w|)` at `w = z` is
the matrix `κ (d Y Yᵀ / |Y|^{d+2} - I / |Y|^d)` (`poleHessian`): its bilinear form is the Hessian
term `dipoleDerivKernel`, it is symmetric and trace-free, and its operator norm is at most
`κ (d + 1) / |Y|^d`. In particular, rescaled by any `t ≥ κ (d + 1) / |Y|^d`, it lies in the
trace-free unit ball.

## Main statements

* `inner_toEuclideanLin_poleHessian`: `⟪u, H v⟫ = dipoleDerivKernel d a z u v X`.
* `inv_smul_poleHessian_mem_traceFreeUnitBall`: `t⁻¹ H ∈ traceFreeUnitBall d` for
  `t ≥ κ (d + 1) / |Y|^d`, `t > 0`.
* `exists_abs_fundamentalSolution_norm_sub_sub_sub_le`: for `|W - z| ≤ |X - z| / 4`,
  `Γ(|X - W|) = Γ(|X - z|) + h · ∇_z Γ + (h ⊗ h) : D_z² Γ / 2 + O(|h|³ / |X - z|^{d+1})`,
  `h = W - z`.
* `exists_abs_dipoleKernel_sub_sub_le`: the dipole field with moment `A` and pole `W` is the one
  with pole `z` plus the Hessian term along `W - z`, up to `O(|A| |W - z|² / |X - z|^{d+1})`.

## Proof

The second-order expansion is the Taylor estimate for harmonic functions
(`HarmonicOnNhd.abs_sub_taylorPoly_le`, order `2`) applied to `w ↦ Γ(|X - w|) - Γ(|X - z|)` on the
ball of radius `|X - z| / 2` around `z`, where its oscillation is at most
`2^{d-2} |X - z|^{2-d} / (d ω_d a)`; its first two Taylor terms are `dipoleKernel` and
`dipoleDerivKernel / 2`. The dipole expansion is `exists_abs_dipole_sub_sub_le` rewritten.
-/

open Metric InnerProductSpace Matrix WithLp

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The Hessian matrix in the pole -/

/-- The Hessian matrix `κ (d Y Yᵀ / |Y|^{d+2} - I / |Y|^d)`, `Y = X - z`, `κ = 1 / (d ω_d a)`, of
`w ↦ Γ(|X - w|)` at `w = z`. -/
noncomputable def poleHessian (d : ℕ) (a : ℝ) (z X : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  ((d * unitBallVolume d * a)⁻¹ * d / ‖X - z‖ ^ (d + 2)) •
      vecMulVec (ofLp (X - z)) (ofLp (X - z)) -
    ((d * unitBallVolume d * a)⁻¹ / ‖X - z‖ ^ d) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- `poleHessian` is a symmetric matrix. -/
theorem poleHessian_isSymm (z X : Space d) : (poleHessian d a z X).IsSymm := by
  unfold poleHessian IsSymm
  simp only [transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]

/-- `poleHessian` is trace-free: `κ (d |Y|² / |Y|^{d+2} - d / |Y|^d) = 0` (both terms vanish
when `Y = 0`). -/
theorem poleHessian_trace (z X : Space d) : (poleHessian d a z X).trace = 0 := by
  have hY : ofLp (X - z) ⬝ᵥ ofLp (X - z) = ‖X - z‖ ^ 2 := by
    rw [← real_inner_eq_ofLp_dotProduct, real_inner_self_eq_norm_sq]
  simp only [poleHessian, trace_sub, trace_smul, trace_vecMulVec, trace_one, Fintype.card_fin,
    hY, smul_eq_mul]
  rcases eq_or_ne ‖X - z‖ 0 with h0 | h0
  · rw [h0]
    rcases d with _ | d <;> simp
  · rw [pow_add]
    field_simp
    ring

/-- `poleHessian` acts as `v ↦ κ (d ⟪Y, v⟫ Y / |Y|^{d+2} - v / |Y|^d)`, `Y = X - z`. -/
theorem toEuclideanLin_poleHessian (z X v : Space d) :
    (poleHessian d a z X).toEuclideanLin v =
      ((d * unitBallVolume d * a)⁻¹ * d / ‖X - z‖ ^ (d + 2) * ⟪X - z, v⟫_ℝ) • (X - z) -
        ((d * unitBallVolume d * a)⁻¹ / ‖X - z‖ ^ d) • v := by
  simp only [poleHessian, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_vecMulVec, toEuclideanLin_one_apply, smul_smul]

/-- The bilinear form of `poleHessian` is the Hessian term `dipoleDerivKernel`. -/
theorem inner_toEuclideanLin_poleHessian (z X u v : Space d) :
    ⟪u, (poleHessian d a z X).toEuclideanLin v⟫_ℝ = dipoleDerivKernel d a z u v X := by
  rw [toEuclideanLin_poleHessian, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    dipoleDerivKernel, real_inner_comm v (X - z)]
  ring

/-- The operator norm of `poleHessian` is at most `κ (d + 1) / |X - z|^d`. -/
theorem norm_toEuclideanLin_poleHessian_le (ha : 0 < a) (z X v : Space d) :
    ‖(poleHessian d a z X).toEuclideanLin v‖ ≤
      (d * unitBallVolume d * a)⁻¹ * (d + 1) / ‖X - z‖ ^ d * ‖v‖ := by
  rw [toEuclideanLin_poleHessian]
  set κ := (d * unitBallVolume d * a)⁻¹
  have hκ : 0 ≤ κ := by
    have := unitBallVolume_pos d
    positivity
  set N := ‖X - z‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hc1 : 0 ≤ κ * d / N ^ (d + 2) := by positivity
  have hc2 : 0 ≤ κ / N ^ d := by positivity
  have hcN : κ * d / N ^ (d + 2) * N ^ 2 ≤ κ * d / N ^ d := by
    rcases eq_or_lt_of_le hN0 with h0 | hpos
    · rw [← h0, zero_pow two_ne_zero, mul_zero]
      positivity
    · rw [pow_add]
      field_simp
      rfl
  have hi : |⟪X - z, v⟫_ℝ| ≤ N * ‖v‖ := abs_real_inner_le_norm _ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc1,
    abs_of_nonneg hc2]
  calc κ * d / N ^ (d + 2) * |⟪X - z, v⟫_ℝ| * N + κ / N ^ d * ‖v‖
      ≤ κ * d / N ^ (d + 2) * (N * ‖v‖) * N + κ / N ^ d * ‖v‖ := by gcongr
    _ = κ * d / N ^ (d + 2) * N ^ 2 * ‖v‖ + κ / N ^ d * ‖v‖ := by ring
    _ ≤ κ * d / N ^ d * ‖v‖ + κ / N ^ d * ‖v‖ := by gcongr
    _ = κ * (d + 1) / N ^ d * ‖v‖ := by ring

/-- Rescaled by any `t > 0` above its operator-norm bound, `poleHessian` lies in the trace-free
unit ball. -/
theorem inv_smul_poleHessian_mem_traceFreeUnitBall (ha : 0 < a) {z X : Space d} {t : ℝ}
    (ht : 0 < t) (hHt : (d * unitBallVolume d * a)⁻¹ * (d + 1) / ‖X - z‖ ^ d ≤ t) :
    t⁻¹ • poleHessian d a z X ∈ traceFreeUnitBall d := by
  refine ⟨(poleHessian_isSymm z X).smul _, by rw [trace_smul, poleHessian_trace, smul_zero],
    fun v => ?_⟩
  rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have h := norm_toEuclideanLin_poleHessian_le ha z X v
  calc t⁻¹ * ‖(poleHessian d a z X).toEuclideanLin v‖
      ≤ t⁻¹ * ((d * unitBallVolume d * a)⁻¹ * (d + 1) / ‖X - z‖ ^ d * ‖v‖) := by gcongr
    _ ≤ t⁻¹ * (t * ‖v‖) := by gcongr
    _ = ‖v‖ := by field_simp

/-! ### The oscillation of `Γ(|X - ·|)` near a point away from the pole -/

/-- On the ball of radius `|X - z| / 2` around `z ≠ X`, the function `w ↦ Γ(|X - w|)` differs
from its value at `z` by at most `2^{d-2} |X - z|^{2-d} / (d ω_d a)`. -/
private theorem abs_fundamentalSolution_norm_sub_sub_le_of_mem_half_ball (hd : 2 ≤ d)
    (ha : 0 < a) {X z W : Space d} (hz : z ≠ X) (hW : W ∈ ball z (‖X - z‖ / 2)) :
    |fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a ‖X - z‖| ≤
      2 ^ (d - 2) / (d * unitBallVolume d * a) * ‖X - z‖ ^ 2 / ‖X - z‖ ^ d := by
  set R := ‖X - z‖
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  rw [mem_ball, dist_eq_norm] at hW
  have h1 : |‖X - W‖ - R| ≤ ‖W - z‖ := by
    have h := abs_norm_sub_norm_le (X - W) (X - z)
    rwa [sub_sub_sub_cancel_left, norm_sub_rev z W] at h
  have hm : R / 2 ≤ ‖X - W‖ := by
    have := (abs_le.mp h1).1
    linarith
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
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

/-- The function `w ↦ Γ(|X - w|) - Γ(|X - z|)` is harmonic on the ball of radius `|X - z| / 2`
around `z ≠ X`. -/
private theorem harmonicOnNhd_fundamentalSolution_norm_sub_sub_half_ball (hd : 2 ≤ d)
    {X z : Space d} (hz : z ≠ X) :
    HarmonicOnNhd (fun w => fundamentalSolution d a ‖X - w‖ - fundamentalSolution d a ‖X - z‖)
      (ball z (‖X - z‖ / 2)) := by
  have hR : 0 < ‖X - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  intro w hw
  have hwX : w ∈ ({X}ᶜ : Set (Space d)) := by
    rintro rfl
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  exact ((harmonicOnNhd_fundamentalSolution_norm_sub hd X) w hwX).sub (harmonicAt_const _)

/-! ### Expansions in the pole -/

/-- Second-order Taylor expansion of `w ↦ Γ(|X - w|)` at `z`, away from the pole. -/
theorem exists_abs_fundamentalSolution_norm_sub_sub_sub_le (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X z W : Space d, z ≠ X → ‖W - z‖ ≤ ‖X - z‖ / 4 →
      |fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a ‖X - z‖ -
          dipoleKernel d a z (W - z) X - dipoleDerivKernel d a z (W - z) (W - z) X / 2| ≤
        K * ‖W - z‖ ^ 3 / ‖X - z‖ ^ (d + 1) := by
  have hω := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set A : ℝ := 2 ^ (d - 2) / (d * unitBallVolume d * a)
  have hA : 0 ≤ A := by positivity
  refine ⟨8 * harmonicTaylorConst d 2 * A,
    mul_nonneg (mul_nonneg (by norm_num) (harmonicTaylorConst_nonneg d 2)) hA,
    fun X z W hz hW => ?_⟩
  set R := ‖X - z‖ with hRdef
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  set g : Space d → ℝ := fun w => fundamentalSolution d a ‖X - w‖ - fundamentalSolution d a R
  have hg : HarmonicOnNhd g (ball z (R / 2)) :=
    harmonicOnNhd_fundamentalSolution_norm_sub_sub_half_ball hd hz
  have hB : ∀ y ∈ ball z (R / 2), |g y| ≤ A * R ^ 2 / R ^ d := fun y hy =>
    abs_fundamentalSolution_norm_sub_sub_le_of_mem_half_ball hd ha hz hy
  have h := HarmonicOnNhd.abs_sub_taylorPoly_le (by positivity) hg hB 2 (X := W)
    (by linarith)
  have hfg : fderiv ℝ g = fderiv ℝ fun w => fundamentalSolution d a ‖X - w‖ :=
    funext fun w => fderiv_sub_const _
  have hT : taylorPoly g z 2 W = dipoleKernel d a z (W - z) X +
      dipoleDerivKernel d a z (W - z) (W - z) X / 2 := by
    rw [dipoleKernel_eq_fderiv hd hz.symm, dipoleDerivKernel_eq_fderiv_fderiv hd hz.symm, ← hfg]
    simp only [taylorPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]
    simp [g, hRdef]
    ring
  have hEq : fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a R -
      dipoleKernel d a z (W - z) X - dipoleDerivKernel d a z (W - z) (W - z) X / 2 =
      g W - taylorPoly g z 2 W := by
    rw [hT]
    ring
  rw [hEq]
  rw [finrank_euclideanSpace_fin] at h
  refine h.trans_eq ?_
  have hR' : R ≠ 0 := hR.ne'
  rw [div_pow, div_pow]
  field_simp
  ring

/-- First-order expansion of the dipole field in its pole. -/
theorem exists_abs_dipoleKernel_sub_sub_le (hd : 2 ≤ d) (ha : 0 < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ X z W A : Space d, z ≠ X → ‖W - z‖ ≤ ‖X - z‖ / 4 →
      |dipoleKernel d a W A X - dipoleKernel d a z A X - dipoleDerivKernel d a z A (W - z) X| ≤
        K * ‖A‖ * ‖W - z‖ ^ 2 / ‖X - z‖ ^ (d + 1) := by
  obtain ⟨K, hK, hKb⟩ := exists_abs_dipole_sub_sub_le (a := a) hd ha
  refine ⟨K, hK, fun X z W A hz hW => ?_⟩
  have e₁ : W - X = -(X - W) := (neg_sub X W).symm
  have e₂ : z - X = -(X - z) := (neg_sub X z).symm
  have hEq : dipoleKernel d a W A X - dipoleKernel d a z A X -
      dipoleDerivKernel d a z A (W - z) X =
      -((d * unitBallVolume d * a)⁻¹ * (⟪A, W - X⟫_ℝ / ‖W - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪A, z - X⟫_ℝ / ‖z - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪A, W - z⟫_ℝ / ‖X - z‖ ^ d -
            d * ⟪A, X - z⟫_ℝ * ⟪X - z, W - z⟫_ℝ / ‖X - z‖ ^ (d + 2))) := by
    rw [e₁, e₂, inner_neg_right, inner_neg_right, norm_neg, norm_neg,
      real_inner_comm (W - z) (X - z), dipoleKernel, dipoleKernel, dipoleDerivKernel]
    ring
  rw [hEq, abs_neg]
  exact hKb X z W A hz hW

end SandpileBall
