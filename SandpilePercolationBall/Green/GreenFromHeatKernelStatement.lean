import LatticeProb.External.GreenQuantitative

/-!
# Theorem 2 of Dario and Gu at a given conductivity

The statement `LatticeProb.External.SupercriticalBondGreenQuantitative` of Theorem 2 of Dario and
Gu does not name the conductivity of the homogenized Green function and does not assert that a
Green column exists. `GreenEstimateLP d hd p κ` is the estimate for the conductivity `κ` together
with the existence of the Green column. The random constant `K` is only used when `d = 2`.
-/

namespace SandpileBall

open MeasureTheory

open LatticeProb.Percolation in
/-- Theorem 2 of Dario and Gu for the conductivity `κ`, in the setting of `LatticeProb`: for every
`δ > 0` each source `y` has a random minimal scale `M` and a constant `K`, with stretched
exponential tails, such that almost surely, if `y` lies in the infinite cluster, there is a Green
column `g` with source `y` satisfying the following for `|x - y| ≥ M`. When `d = 2`,
`|g(x) - ḡ(x - y) - K| ≤ C |x - y|^{-(1-δ)}` and the left side tends to `0` at infinity. When
`d ≥ 3`, `|g(x) - ḡ(x - y)| ≤ C |x - y|^{-(d-2)-(1-δ)}`. Here `ḡ = continuumGreen d hd κ`. -/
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
