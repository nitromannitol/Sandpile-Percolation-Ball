/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Tests.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Transport
import RandomSandpile.Periodic.Coordinates
import Mathlib.Topology.Instances.Matrix


open SandpileBall

/-!
# The two conditions characterizing the limit

For a positive definite matrix `B`, a constant `K` and a set `Γ` of real symmetric `d × d`
matrices, these are the two conditions of Theorem 1.1(c) of the note on periodic digraphs:

* (i) `0 ≤ f ≤ K`, `∫ f = 1`, `f` vanishes outside a bounded set, `u = Φ - Φ * f` on
  `ℝ^d \ {0}`, `u ≥ 0`, and `u` vanishes outside a bounded set (`IsLimitPotential`);
* (ii) at every `X ≠ 0`, every quadratic polynomial touching `u` from below at `X` has Hessian in
  `Γ`, and if `u(X) > 0`, every quadratic polynomial touching `u` from above at `X` has Hessian
  outside the interior of `Γ` (`SatisfiesQuadraticTests`).

Here `Φ = ellipticFundamentalSolution hB` is the fundamental solution (1.4) of `-B : D²`, and
`Φ * f = ellipticNewtonPotential hB f`. A quadratic polynomial is written `Q_S(X) + v · X + a` with
`S` symmetric (`quadPolyOn`), so that its Hessian is `S`. The interior of `Γ` is its interior in the
space of symmetric matrices (`symInterior`); in the space of all matrices a set of symmetric
matrices has empty interior when `d ≥ 2`.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology
open scoped Matrix

variable {d : ℕ}

/-- The quadratic polynomial `X ↦ Q_S(X) + v · X + a = ½ Xᵀ S X + v · X + a` on `ℝ^d`. -/
noncomputable def quadPolyOn (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ)
    (X : Space d) : ℝ :=
  PeriodicGraph.quadForm S (WithLp.ofLp X) + v ⬝ᵥ WithLp.ofLp X + a

/-- Sum of two quadratic polynomials on `ℝ^d`. -/
theorem quadPolyOn_add (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (v₁ v₂ : Fin d → ℝ) (c₁ c₂ : ℝ)
    (Y : Space d) :
    quadPolyOn S₁ v₁ c₁ Y + quadPolyOn S₂ v₂ c₂ Y =
      quadPolyOn (S₁ + S₂) (v₁ + v₂) (c₁ + c₂) Y := by
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.add_mulVec, dotProduct_add, add_dotProduct]
  ring

/-- `P` touches `u` from below at `X`: `P X = u X`, and `P ≤ u` in a neighborhood of `X`. -/
def TouchesBelow (P u : Space d → ℝ) (X : Space d) : Prop :=
  P X = u X ∧ ∀ᶠ Y in 𝓝 X, P Y ≤ u Y

/-- `P` touches `u` from above at `X`: `P X = u X`, and `u ≤ P` in a neighborhood of `X`. -/
def TouchesAbove (P u : Space d → ℝ) (X : Space d) : Prop :=
  P X = u X ∧ ∀ᶠ Y in 𝓝 X, u Y ≤ P Y

/-- The interior of a set `Γ` of matrices in the space of real symmetric matrices. -/
def symInterior (Γ : Set (Matrix (Fin d) (Fin d) ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  Subtype.val '' interior {T : {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} | T.1 ∈ Γ}

/-- **Condition (i) of Theorem 1.1(c).** `f` is measurable, `0 ≤ f ≤ K`, `∫ f = 1`, and `f`
vanishes outside a bounded set; on `ℝ^d \ {0}`, `u = Φ - Φ * f` and `u ≥ 0`; and `u` vanishes
outside a bounded set. -/
def IsLimitPotential {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (K : ℝ)
    (u f : Space d → ℝ) : Prop :=
  Measurable f ∧ (∀ X, 0 ≤ f X ∧ f X ≤ K) ∧ ∫ X, f X = 1 ∧
    (∃ ρ, ∀ X : Space d, ρ < ‖X‖ → f X = 0) ∧
    (∀ X, X ≠ 0 → u X = ellipticFundamentalSolution hB X - ellipticNewtonPotential hB f X) ∧
    (∀ X, X ≠ 0 → 0 ≤ u X) ∧ ∃ ρ, ∀ X : Space d, ρ < ‖X‖ → u X = 0

/-- **Condition (ii) of Theorem 1.1(c), the quadratic tests.** At every `X ≠ 0`, a quadratic
polynomial with symmetric Hessian `S` that touches `u` from below at `X` has `S ∈ Γ`, and if
`u X > 0`, one that touches `u` from above at `X` has `S` outside the interior of `Γ`. -/
def SatisfiesQuadraticTests (Γ : Set (Matrix (Fin d) (Fin d) ℝ)) (u : Space d → ℝ) : Prop :=
  ∀ X : Space d, X ≠ 0 → ∀ (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ), S.IsSymm →
    (TouchesBelow (quadPolyOn S v a) u X → S ∈ Γ) ∧
    (0 < u X → TouchesAbove (quadPolyOn S v a) u X → S ∉ symInterior Γ)

end RandomSandpile
