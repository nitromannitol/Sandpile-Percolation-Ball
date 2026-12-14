import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.Shape.Environment

/-!
# Symmetry of the normalized Green function under the Green function input

Under the Green function input `HasGreenInput d a ω` (a normalized Green function exists, and
every normalized Green function satisfies the bound `(dg)` beyond thresholds that are
polylogarithmic in boxes), every normalized Green function is symmetric on the infinite cluster,
in dimension `d ≥ 2`. In a good environment `hω : IsGoodEnvironment d p κ lam ω`, the input is
`hω.green`.

## Main statements

* `IsNormalizedGreenFunction.symm_of_hasGreenInput`: `g(x, y) = g(y, x)` on the infinite
  cluster under the Green function input.
-/

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}

/-- **Symmetry under the Green function input.** In dimension `d ≥ 2`, if the Green function
input holds for `ω`, every Green function of the infinite cluster normalized at infinity by `Γ`
is symmetric on the infinite cluster. -/
theorem IsNormalizedGreenFunction.symm_of_hasGreenInput (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) (hgreen : HasGreenInput d a ω) {x y : Site d}
    (hx : x ∈ infiniteCluster ω) (hy : y ∈ infiniteCluster ω) : g x y = g y x := by
  obtain ⟨C, C₁, -, -, T, -, hpoly, -, hall⟩ := hgreen
  refine hg.symm_of_hasGreenAsymptotics (C₁ := C₁) hd (hall g hg)
    ((hpoly 1).mono fun l hl z hz => ?_) hx hy
  exact hl z fun i => by rw [Real.rpow_one]; exact hz i

end SandpileBall
