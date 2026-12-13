import SandpilePercolationBall.Continuum.Weyl
import SandpilePercolationBall.LocalDensity.Statement

/-!
# Regularity of weak solutions of `-κ Δ W = lam`

Let `O ⊆ ℝ^d` be open and let `W` be continuous on `O` with `-κ Δ W = lam` on `O` in the sense of
distributions (`IsWeakPoissonSolution κ lam W O`), where `κ ≠ 0`. Since `Δ ‖X‖² = 2d`, the function
`W + lam / (2 d κ) ‖X‖²` is weakly harmonic on `O`, hence harmonic by Weyl's lemma. Consequently
`W` is smooth on `O` and, when `d ≥ 1`, `κ Δ W = -lam` pointwise on `O`.
-/

open MeasureTheory Laplacian InnerProductSpace Set Filter Topology

namespace SandpileBall

variable {d : ℕ} {κ lam : ℝ} {W : Space d → ℝ} {O : Set (Space d)}

/-- `Δ ‖X‖² = 2d` in `ℝ^d`. -/
theorem laplacian_norm_sq_space (X : Space d) :
    Δ (fun Y : Space d => ‖Y‖ ^ 2) X = 2 * d := by
  rw [laplacian_norm_sq, finrank_euclideanSpace_fin]

/-- A weak solution of `-κ Δ W = lam` plus `lam / (2 d κ) ‖X‖²` is weakly harmonic. -/
theorem IsWeakPoissonSolution.isWeakHarmonicOn_add_sq (hκ : κ ≠ 0) (hW : ContinuousOn W O)
    (h : IsWeakPoissonSolution κ lam W O) :
    IsWeakHarmonicOn (fun X => W X + lam / (2 * d * κ) * ‖X‖ ^ 2) O := by
  intro φ hφ hφc hφO
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hΔc : Continuous (Δ φ) := continuous_laplacian hφ2
  have hΔcs : HasCompactSupport (Δ φ) := hasCompactSupport_laplacian hφc
  have hint1 : Integrable fun X => W X * Δ φ X :=
    integrable_mul_of_continuousOn hW hΔc hΔcs ((tsupport_laplacian_subset φ).trans hφO)
  have hint2 : Integrable fun X : Space d => lam / (2 * d * κ) * ‖X‖ ^ 2 * Δ φ X :=
    ((continuous_const.mul (continuous_norm.pow 2)).mul hΔc).integrable_of_hasCompactSupport
      hΔcs.mul_left
  have hWΔ : κ * ∫ X, W X * Δ φ X = -lam * ∫ X, φ X := by
    rw [← integral_const_mul, ← h φ hφ hφc hφO]
    congr 1
    funext X
    ring
  have hGreen : ∫ X, ‖X‖ ^ 2 * Δ φ X = 2 * d * ∫ X, φ X := by
    rw [integral_mul_laplacian_eq (contDiff_norm_sq ℝ) hφ2 hφc, ← integral_const_mul]
    simp_rw [laplacian_norm_sq_space]
  have hassoc : ∀ X : Space d, lam / (2 * d * κ) * ‖X‖ ^ 2 * Δ φ X =
      lam / (2 * d * κ) * (‖X‖ ^ 2 * Δ φ X) := fun X => mul_assoc _ _ _
  simp_rw [add_mul]
  rw [integral_add hint1 hint2]
  simp_rw [hassoc]
  rw [integral_const_mul, hGreen]
  rcases eq_or_ne d 0 with hd | hd
  · -- in dimension zero every Laplacian vanishes
    subst hd
    have hΔ0 : ∀ X, Δ φ X = 0 := fun X => by
      rw [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin 0) ℝ)]
      simp
    simp [hΔ0]
  · have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
    set I := ∫ X, W X * Δ φ X
    set J := ∫ X, φ X
    have hcoef : lam / (2 * d * κ) * (2 * d * J) = lam * J / κ := by
      field_simp
    rw [hcoef, ← mul_div_cancel_left₀ I hκ, hWΔ]
    ring

/-- **Regularity of weak solutions of `-κ Δ W = lam`.** If `κ ≠ 0` and `W` is continuous on the
open set `O` and solves `-κ Δ W = lam` weakly on `O`, then `W + lam / (2 d κ) ‖X‖²` is harmonic
on `O`. -/
theorem IsWeakPoissonSolution.harmonicOnNhd_add_sq (hκ : κ ≠ 0) (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakPoissonSolution κ lam W O) :
    HarmonicOnNhd (fun X => W X + lam / (2 * d * κ) * ‖X‖ ^ 2) O :=
  (h.isWeakHarmonicOn_add_sq hκ hW).harmonicOnNhd hO
    (hW.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn)

/-- A continuous weak solution of `-κ Δ W = lam` with `κ ≠ 0` is smooth on `O`. -/
theorem IsWeakPoissonSolution.contDiffOn_infty (hκ : κ ≠ 0) (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakPoissonSolution κ lam W O) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) W O := by
  have hV := (h.isWeakHarmonicOn_add_sq hκ hW).contDiffOn hO
    (hW.add (continuous_const.mul (continuous_norm.pow 2)).continuousOn) (n := ⊤)
  have hq : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : Space d => lam / (2 * d * κ) * ‖X‖ ^ 2) O :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffOn
  simpa using hV.sub hq

/-- A continuous weak solution of `-κ Δ W = lam` with `κ ≠ 0` is `C²` on `O`. -/
theorem IsWeakPoissonSolution.contDiffOn (hκ : κ ≠ 0) (hO : IsOpen O) (hW : ContinuousOn W O)
    (h : IsWeakPoissonSolution κ lam W O) : ContDiffOn ℝ 2 W O :=
  (h.contDiffOn_infty hκ hO hW).of_le (by simp)

/-- A continuous weak solution of `-κ Δ W = lam` with `κ ≠ 0` solves `κ Δ W = -lam` pointwise on
`O`, in dimension `d ≥ 1`. -/
theorem IsWeakPoissonSolution.laplacian_eq (hd : d ≠ 0) (hκ : κ ≠ 0) (hO : IsOpen O)
    (hW : ContinuousOn W O) (h : IsWeakPoissonSolution κ lam W O) {X : Space d} (hX : X ∈ O) :
    κ * Δ W X = -lam := by
  set c := lam / (2 * d * κ) with hc
  have hV := h.harmonicOnNhd_add_sq hκ hO hW X hX
  have hq : ContDiffAt ℝ 2 (fun Y : Space d => c * ‖Y‖ ^ 2) X :=
    (contDiff_const.mul (contDiff_norm_sq ℝ)).contDiffAt
  have hWV : W = (fun Y => W Y + c * ‖Y‖ ^ 2) - fun Y => c * ‖Y‖ ^ 2 := by
    funext Y
    simp
  have hΔq : Δ (fun Y : Space d => c * ‖Y‖ ^ 2) X = c * (2 * d) := by
    have hsmul : (fun Y : Space d => c * ‖Y‖ ^ 2) = c • fun Y => ‖Y‖ ^ 2 := by
      funext Y
      simp
    rw [hsmul, laplacian_smul c (contDiff_norm_sq ℝ).contDiffAt, smul_eq_mul,
      laplacian_norm_sq_space]
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  rw [hWV, hV.1.laplacian_sub hq, hV.2.eq_of_nhds, hΔq, Pi.zero_apply, hc]
  field_simp
  ring

end SandpileBall
