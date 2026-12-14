import LatticeProb.External.GreenQuantitative

/-!
# Theorem 2 of Dario and Gu at a named conductivity, in the vendored encoding

The vendored statement of Theorem 2 of Dario and Gu,
`LatticeProb.External.SupercriticalBondGreenQuantitative`, hides the conductivity of the
homogenized Green function behind an existential, and bounds every Green column without asserting
that one exists. `GreenEstimateLP d hd p κ` is the estimate for the named conductivity `κ`,
together with the existence of the Green column. Its objects are those of the vendored
formalizations: the bond law `latticeBondLaw d p`, the unique infinite open component, Green
columns (`IsGreenColumn`) and the continuum Green function `continuumGreen d hd κ` of conductivity
`κ`. The planar statement and the statement for `d ≥ 3` are merged: the random constant `K` only
enters when `d = 2`.
-/

namespace SandpileBall

open MeasureTheory

open LatticeProb.Percolation in
/-- Theorem 2 of Dario and Gu for the conductivity `κ`, in the encoding of the vendored
formalizations: for every `δ > 0` there are `C, s > 0` such that every pole `y` has a random scale
`M ≥ 0` and a random constant `K` (used only when `d = 2`), both with tail `C exp(-R^s / C)`, and
almost surely, if `y` lies in the unique infinite open component, a Green column `g` with pole `y`
exists, satisfies `|g(x) - ḡ(x - y) - K| → 0` at infinity when `d = 2`, and
`|g(x) - ḡ(x - y) - K| ≤ C |x - y|^{-(1-δ)}` (`d = 2`), respectively
`|g(x) - ḡ(x - y)| ≤ C |x - y|^{-(1-δ)} |x - y|^{-(d-2)}` (`d ≥ 3`), for `x ≠ y` with
`|x - y| ≥ M`. Here `ḡ = continuumGreen d hd κ`. -/
def GreenEstimateLP (d : ℕ) (hd : 2 ≤ d) (p : unitInterval) (κ : {a : ℝ // 0 < a}) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ y : Vertex d,
    ∃ M K : Configuration d → ℝ, (∀ ω, 0 ≤ M ω) ∧
      (∀ R : ℝ, 0 ≤ R →
        latticeBondLaw d p {ω | R ≤ M ω} ≤ ENNReal.ofReal (C * Real.exp (-Real.rpow R s / C))) ∧
      (d = 2 → ∀ R : ℝ, 0 ≤ R →
        latticeBondLaw d p {ω | R ≤ |K ω|} ≤
          ENNReal.ofReal (C * Real.exp (-Real.rpow R s / C))) ∧
      ∀ᵐ ω ∂latticeBondLaw d p, ∀ h : HasUniqueInfiniteOpenComponent ω,
        ∀ hy : y ∈ (uniqueInfiniteComponent h).supp,
        ∃ g : uniqueInfiniteComponent h → ℝ,
          IsGreenColumn d hd (uniqueInfiniteComponent h) ⟨y, hy⟩ g ∧
          (d = 2 → ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x : uniqueInfiniteComponent h,
            ∀ z : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0},
              z.val = latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y →
              R ≤ ‖latticeEuclideanEmbedding x.val‖ →
              |g x - continuumGreen d hd κ z - K ω| ≤ ε) ∧
          ∀ x : uniqueInfiniteComponent h, ∀ z : {v : EuclideanSpace ℝ (Fin d) // v ≠ 0},
            z.val = latticeEuclideanEmbedding x.val - latticeEuclideanEmbedding y →
            M ω ≤ ‖z.val‖ →
            |g x - continuumGreen d hd κ z - (if d = 2 then K ω else 0)| ≤
              C / Real.rpow ‖z.val‖ (1 - δ) *
                (if d = 2 then 1 else 1 / ‖z.val‖ ^ (d - 2))

end SandpileBall
