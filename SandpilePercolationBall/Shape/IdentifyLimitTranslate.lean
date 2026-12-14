import SandpilePercolationBall.LocalDensity.Statement

/-!
# Translation of weak solutions

The local density theorem is stated in absolute coordinates `x / R`, while the rescaled odometer
is written in coordinates `(x - o) / R` centered at the source. When `o / R` converges to `X₀`,
the two are related by a translation by `X₀`. This file records that weak solutions of
`-κ ΔW = lam` are translation invariant.

* `IsWeakPoissonSolution.comp_add_right`: if `-κ ΔW = lam` weakly on `O`, then
  `X ↦ W (X + v)` solves the same equation on `O - v`.
-/

open MeasureTheory Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {κ lam : ℝ}

/-- **Translation of weak solutions.** If `-κ ΔW = lam` weakly on `O`, then `X ↦ W (X + v)`
solves `-κ ΔW = lam` weakly on the translate `{X | X + v ∈ O}`. -/
theorem IsWeakPoissonSolution.comp_add_right {W : Space d → ℝ} {O : Set (Space d)}
    (hW : IsWeakPoissonSolution κ lam W O) (v : Space d) :
    IsWeakPoissonSolution κ lam (fun X => W (X + v)) ((· + v) ⁻¹' O) := by
  intro φ hφ hφc hφO
  set ψ : Space d → ℝ := φ ∘ Homeomorph.subRight v
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := hφ.comp (contDiff_id.sub contDiff_const)
  have hψO : tsupport ψ ⊆ O := by
    rw [tsupport_comp_eq_preimage]
    intro Y hY
    simpa using hφO hY
  have hΔ : ∀ X, Δ ψ (X + v) = Δ φ X := fun X => by
    have hψv : (fun Z => ψ (Z + v)) = φ := funext fun Z => by simp [ψ]
    have h := congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis (fun Z => ψ (Z + v))) X
    simp only [iteratedFDeriv_comp_add_right] at h
    rw [← hψv, h, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis ψ]
  calc ∫ X, W (X + v) * (κ * Δ φ X)
      = ∫ X, (fun Y => W Y * (κ * Δ ψ Y)) (X + v) := by simp only [hΔ]
    _ = ∫ Y, W Y * (κ * Δ ψ Y) :=
      integral_add_right_eq_self (μ := volume) (fun Y => W Y * (κ * Δ ψ Y)) v
    _ = -lam * ∫ Y, ψ Y := hW ψ hψ (hφc.comp_homeomorph _) hψO
    _ = -lam * ∫ X, φ X := by
      simp only [ψ, Function.comp_def, Homeomorph.subRight_apply, integral_sub_right_eq_self]

end SandpileBall
