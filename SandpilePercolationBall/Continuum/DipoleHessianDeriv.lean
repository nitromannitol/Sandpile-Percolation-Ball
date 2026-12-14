import SandpilePercolationBall.Continuum.DipoleHessian
import SandpilePercolationBall.Continuum.NewtonRadial

/-!
# The dipole-plus-Hessian kernel as derivatives of the fundamental solution

For a fixed point `X ∈ ℝ^d` consider `w ↦ Γ(|X - w|)` as a function of the pole `w`
(`fundamentalSolution d a`). Write `Y = X - w`, `r = |Y|` and `κ = 1 / (d ω_d a)`. For `d ≥ 2`
and `w ≠ X`:

* `hasFDerivAt_fundamentalSolution_norm_sub`, `fderiv_fundamentalSolution_norm_sub_apply`: the
  derivative in the direction `v` is `κ ⟪Y, v⟫ / r^d`;
* `fderiv_fderiv_fundamentalSolution_norm_sub_apply`: the second derivative in the directions
  `v, u` is `κ (d ⟪Y, v⟫ ⟪Y, u⟫ / r^{d+2} - ⟪v, u⟫ / r^d)`;
* `dipoleHessianKernel_eq_fderiv`: for a trace-free matrix `B` and `X ≠ z`,
  `dipoleHessianKernel d a z A B X` equals
  `A · ∇_z Γ(|X - z|) + ∑_{i,j} B_{ij} ∂_{z_i} ∂_{z_j} Γ(|X - z|)`.

This identifies the closed form `dipoleHessianKernel` with the dipole and Hessian derivatives of
the fundamental solution in the pole.
-/

open Set Filter Topology InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-- The derivative of `w ↦ |X - w|` away from `X` is `v ↦ -⟪X - w, v⟫ / |X - w|`. -/
theorem hasFDerivAt_norm_sub (X : Space d) {w : Space d} (hw : w ≠ X) :
    HasFDerivAt (fun w => ‖X - w‖) (-(‖X - w‖⁻¹ • innerSL ℝ (X - w))) w := by
  have hY : HasFDerivAt (fun w : Space d => X - w) (-ContinuousLinearMap.id ℝ (Space d)) w :=
    (hasFDerivAt_id w).const_sub X
  have hN : ‖X - w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm)
  convert hY.norm_sq.sqrt (pow_ne_zero 2 hN) using 1
  · funext v
    simp [Real.sqrt_sq (norm_nonneg _)]
  · refine ContinuousLinearMap.ext fun v => ?_
    simp [Real.sqrt_sq (norm_nonneg _)]
    field_simp
    ring

/-- The derivative of `w ↦ Γ(|X - w|)` with respect to the pole: `v ↦ κ ⟪X - w, v⟫ / |X - w|^d`
with `κ = 1 / (d ω_d a)`. -/
theorem hasFDerivAt_fundamentalSolution_norm_sub (hd : 2 ≤ d) (X : Space d) {w : Space d}
    (hw : w ≠ X) :
    HasFDerivAt (fun w => fundamentalSolution d a ‖X - w‖)
      (((d * unitBallVolume d * a)⁻¹ * (‖X - w‖ ^ d)⁻¹) • innerSL ℝ (X - w)) w := by
  have hN : 0 < ‖X - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  refine ((hasDerivAt_fundamentalSolution (a := a) hd hN).comp_hasFDerivAt w
    (hasFDerivAt_norm_sub X hw)).congr_fderiv ?_
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [Nat.add_sub_cancel]
  simp [innerSL_apply_apply ℝ, -map_sub]
  field_simp
  ring

/-- The derivative of `w ↦ Γ(|X - w|)` in the direction `v`: `κ ⟪X - w, v⟫ / |X - w|^d`. -/
theorem fderiv_fundamentalSolution_norm_sub_apply (hd : 2 ≤ d) (X : Space d) {w : Space d}
    (hw : w ≠ X) (v : Space d) :
    fderiv ℝ (fun w => fundamentalSolution d a ‖X - w‖) w v =
      (d * unitBallVolume d * a)⁻¹ * (⟪X - w, v⟫_ℝ / ‖X - w‖ ^ d) := by
  rw [(hasFDerivAt_fundamentalSolution_norm_sub hd X hw).fderiv]
  simp [innerSL_apply_apply ℝ, -map_sub]
  ring

/-- The second derivative of `w ↦ Γ(|X - w|)` with respect to the pole:
`(v, u) ↦ κ (d ⟪Y, v⟫ ⟪Y, u⟫ / |Y|^{d+2} - ⟪v, u⟫ / |Y|^d)` with `Y = X - w`. -/
theorem fderiv_fderiv_fundamentalSolution_norm_sub_apply (hd : 2 ≤ d) (X : Space d)
    {w : Space d} (hw : w ≠ X) (v u : Space d) :
    fderiv ℝ (fderiv ℝ fun w => fundamentalSolution d a ‖X - w‖) w v u =
      (d * unitBallVolume d * a)⁻¹ *
        (d * ⟪X - w, v⟫_ℝ * ⟪X - w, u⟫_ℝ / ‖X - w‖ ^ (d + 2) - ⟪v, u⟫_ℝ / ‖X - w‖ ^ d) := by
  set κ := (d * unitBallVolume d * a)⁻¹
  have hN : 0 < ‖X - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.symm)
  -- The first derivative near `w`.
  have hev : (fderiv ℝ fun w => fundamentalSolution d a ‖X - w‖) =ᶠ[𝓝 w]
      fun w' => (κ * (‖X - w'‖ ^ d)⁻¹) • innerSL ℝ (X - w') := by
    filter_upwards [isOpen_ne.mem_nhds hw] with w' hw'
    exact (hasFDerivAt_fundamentalSolution_norm_sub hd X hw').fderiv
  -- Its derivative.
  have hY : HasFDerivAt (fun w : Space d => X - w) (-ContinuousLinearMap.id ℝ (Space d)) w :=
    (hasFDerivAt_id w).const_sub X
  have hI : HasFDerivAt (fun w' : Space d => innerSL ℝ (X - w'))
      ((innerSL ℝ).comp (-ContinuousLinearMap.id ℝ (Space d))) w :=
    (innerSL ℝ).hasFDerivAt.comp w hY
  have hg : HasDerivAt (fun r : ℝ => κ * (r ^ d)⁻¹)
      (κ * (-(d * ‖X - w‖ ^ (d - 1)) / (‖X - w‖ ^ d) ^ 2)) ‖X - w‖ := by
    have h := ((hasDerivAt_pow d ‖X - w‖).inv (pow_ne_zero d hN.ne')).const_mul κ
    simpa using h
  have hs := (hg.comp_hasFDerivAt w (hasFDerivAt_norm_sub X hw)).smul hI
  have hs' : HasFDerivAt (fun w' => (κ * (‖X - w'‖ ^ d)⁻¹) • innerSL ℝ (X - w')) _ w := hs
  rw [hev.fderiv_eq, hs'.fderiv]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp [innerSL_apply_apply ℝ, -map_sub]
  field_simp
  ring

/-- **Identification of the kernel.** For a trace-free matrix `B` and `X ≠ z`,
`dipoleHessianKernel d a z A B X = A · ∇_z Γ(|X - z|) + ∑_{i,j} B_{ij} ∂_{z_i} ∂_{z_j} Γ(|X - z|)`,
the derivatives being taken with respect to the pole. -/
theorem dipoleHessianKernel_eq_fderiv (hd : 2 ≤ d) {z X : Space d} (hX : X ≠ z) (A : Space d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.trace = 0) :
    dipoleHessianKernel d a z A B X =
      fderiv ℝ (fun w => fundamentalSolution d a ‖X - w‖) z A +
        ∑ i, ∑ j, B i j * fderiv ℝ (fderiv ℝ fun w => fundamentalSolution d a ‖X - w‖) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hz : z ≠ X := hX.symm
  rw [dipoleHessianKernel]
  simp only [fderiv_fundamentalSolution_norm_sub_apply hd X hz,
    fderiv_fderiv_fundamentalSolution_norm_sub_apply hd X hz, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, PiLp.single_apply]
  generalize X - z = Y
  generalize (d * unitBallVolume d * a)⁻¹ = κ
  have hQ : ⟪Y, B.toEuclideanLin Y⟫_ℝ = ∑ i, ∑ j, B i j * Y i * Y j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsplit : ∀ i j, B i j * (κ * (d * Y i * Y j / ‖Y‖ ^ (d + 2) -
      (if j = i then 1 else 0) / ‖Y‖ ^ d)) =
      κ * d / ‖Y‖ ^ (d + 2) * (B i j * Y i * Y j) -
        κ / ‖Y‖ ^ d * (if j = i then B i j else 0) := by
    intro i j
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [show ∑ i, B i i = B.trace from rfl, hB, hQ, real_inner_comm A]
  ring

end SandpileBall
