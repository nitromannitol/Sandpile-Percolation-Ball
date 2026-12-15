/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Statement.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Gamma
import RandomSandpile.Periodic.Tests
import Mathlib.Topology.MetricSpace.HausdorffDistance


open SandpileBall

/-!
# The Pegden–Smart theorem on periodic digraphs: statements

Pegden and Smart (2013) proved that the sandpile formed by `n` grains at the origin of `ℤ^d`,
rescaled by `n^{1/d}`, converges to the unique solution of an obstacle problem. Their argument
extends to connected `ℤ^d`-periodic digraphs whose in-degrees equal their out-degrees and whose
displacements sum to zero over a period. The note *The Pegden–Smart scaling limit of the sandpile
on periodic digraphs* writes out that extension in the detail needed for this formalization; it
claims no originality. Theorems, lemmas and equations are numbered as in the note.

Let `G` be a `ℤ^d`-periodic digraph with types `F`, let `c` be a harmonic offset, so that
`h (k, i) = k + c_i` satisfies `L h = 0`, let `B = bMatrix c` as in (1.2), `K = ∑ i, K_i` and
`Γ = Γ_G` as in (1.3). For the source `o = (0, i₀)`, let `u_n` be the odometer function of `n δ_o`,
`η_n` the stable configuration, and `R = n^{1/d}`. As in (1.5),
`f_n(X) = ∑_j η_n(⌊R X⌉, j)` and `U_n(X, i) = R^{-2} u_n(⌊R X⌉, i)`, where `⌊X⌉` is the lattice
point closest to `X`, ties rounded down.

* `PeriodicSandpileStatement G i₀`: Theorem 1.1 (confinement; weak-* convergence of `f_n` and
  uniform convergence of `U_n(·, i)` off a neighborhood of `0`; Hausdorff convergence of the
  rescaled toppled set and of the rescaled support of `η_n`; the limit is the only pair satisfying
  conditions (i) and (ii)).
* `PeriodicSandpileAEStatement G`: Theorem 1.2 (a pair satisfying (i) and (ii) is twice
  differentiable almost everywhere, its Hessian lies in `∂Γ` where it is positive, and the pair is
  the only one satisfying (i) and the almost-everywhere condition).

Both also state that a harmonic offset exists (Lemma 2.2), that `B` is positive definite for every
harmonic offset (Lemma 2.3(a)), and the first that `n δ_o` stabilizes (Proposition 3.2), so that
none of their hypotheses is vacuous.

Hypotheses (H1)–(H3) and `d ≥ 2` are hypotheses of the theorems that prove these statements.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Asymptotics
open scoped Matrix

variable {d : ℕ}

/-- The lattice point `⌊X⌉` closest to `X`, ties rounded down: coordinate `l` is
`⌈X l - 1/2⌉`. -/
noncomputable def nearestSite (X : Space d) : Site d := fun l => ⌈X l - 1 / 2⌉

/-- The scale `R = n^{1/d}`. -/
noncomputable def rootScale (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)

/-- The rescaled heights `f_n(X) = ∑_j η(⌊R X⌉, j)` of (1.5). -/
noncomputable def rescaledHeights {F : Type*} [Fintype F] (η : Site d × F → ℤ) (R : ℝ)
    (X : Space d) : ℝ :=
  ∑ j, (η (nearestSite (R • X), j) : ℝ)

/-- The rescaled odometer `U_n(X, i) = R^{-2} u(⌊R X⌉, i)` of (1.5). -/
noncomputable def rescaledOdometer {F : Type*} (u : Site d × F → ℕ) (R : ℝ) (i : F)
    (X : Space d) : ℝ :=
  (u (nearestSite (R • X), i) : ℝ) / R ^ 2

/-- The rescaled position `k(x) / R` of a vertex. -/
noncomputable def rescaledCell {F : Type*} (R : ℝ) (x : Site d × F) : Space d :=
  R⁻¹ • toEuclidean x.1

/-- The boundary of a set of matrices in the space of real symmetric matrices. -/
def symBoundary (Γ : Set (Matrix (Fin d) (Fin d) ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ) :=
  {S | S.IsSymm ∧ S ∈ closure Γ} \ symInterior Γ

/-- `U` is twice differentiable at `X` with Hessian `S`: `S` is symmetric and some quadratic
polynomial with Hessian `S` agrees with `U` up to `o(|Y - X|²)` (PS13, Section 2.1). -/
def IsTwiceDifferentiableAt (U : Space d → ℝ) (X : Space d) (S : Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  S.IsSymm ∧ ∃ (v : Fin d → ℝ) (a : ℝ),
    (fun Y => U Y - quadPolyOn S v a Y) =o[𝓝 X] fun Y => ‖Y - X‖ ^ 2

namespace PeriodicGraph

variable {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A]

/-- **Theorem 1.1 of the note (Pegden and Smart, on periodic digraphs)**, for the source `(0, i₀)`,
with the existence of a harmonic offset (Lemma 2.2), of the odometers (Proposition 3.2) and the
positive definiteness of `B` (Lemma 2.3(a)). -/
def PeriodicSandpileStatement (G : PeriodicGraph d F A) (i₀ : F) : Prop :=
  -- a harmonic offset exists (Lemma 2.2), and `n δ_o` stabilizes (Proposition 3.2)
  (∃ c : F → Fin d → ℝ, G.IsHarmonicOffset c) ∧
  (∀ n : ℕ, ∃ u : Site d × F → ℕ, G.IsOdometer (0, i₀) n u) ∧
  -- for every harmonic offset, `B` is positive definite (Lemma 2.3(a)), and
  ∀ c : F → Fin d → ℝ, G.IsHarmonicOffset c → (G.bMatrix c).PosDef ∧
  ∀ hB : (G.bMatrix c).PosDef,
  ∀ u : ℕ → Site d × F → ℕ, (∀ n, G.IsOdometer (0, i₀) n (u n)) →
    -- confinement: `u_n` and `η_n` vanish where `|k(x)| > C n^{1/d}`
    (∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
      u n x = 0 ∧ G.heights (0, i₀) n (u n) x = 0) ∧
    ∃ f U : Space d → ℝ,
      -- (a) `f_n → f` weakly-* in `L^∞`, and `U_n(·, i) → U` uniformly on `{|X| ≥ ε}`
      (∀ φ : Space d → ℝ, Integrable φ →
        Tendsto (fun n => ∫ X, rescaledHeights (G.heights (0, i₀) n (u n)) (rootScale d n) X *
          φ X) atTop (𝓝 (∫ X, f X * φ X))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i : F,
        TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i X) U atTop
          {X | ε ≤ ‖X‖}) ∧
      -- (b) Hausdorff convergence of the rescaled toppled set and support of `η_n`
      Tendsto (fun n => Metric.hausdorffEDist
          (rescaledCell (rootScale d n) '' {x | 0 < u n x}) (closure {X | X ≠ 0 ∧ 0 < U X}))
        atTop (𝓝 0) ∧
      Tendsto (fun n => Metric.hausdorffEDist
          (rescaledCell (rootScale d n) '' {x | 0 < G.heights (0, i₀) n (u n) x})
          (closure {X | X ≠ 0 ∧ 0 < U X}))
        atTop (𝓝 0) ∧
      -- (c) `(U, f)` is the only pair satisfying conditions (i) and (ii)
      IsLimitPotential hB (G.totalThreshold : ℝ) U f ∧ SatisfiesQuadraticTests (G.gammaSet c) U ∧
      ∀ U' f' : Space d → ℝ, IsLimitPotential hB (G.totalThreshold : ℝ) U' f' →
        SatisfiesQuadraticTests (G.gammaSet c) U' →
        (∀ X, X ≠ 0 → U' X = U X) ∧ f' =ᵐ[volume] f

/-- **Theorem 1.2 of the note.** A harmonic offset exists and `B` is positive
definite; a pair `(U, f)` satisfying conditions (i) and (ii) is twice differentiable almost
everywhere, its Hessian lies in `∂Γ` at every `X ≠ 0` where it is twice differentiable and
positive, and it is the only pair satisfying (i) and this condition almost everywhere on
`{X ≠ 0 : U X > 0}`. -/
def PeriodicSandpileAEStatement (G : PeriodicGraph d F A) : Prop :=
  (∃ c : F → Fin d → ℝ, G.IsHarmonicOffset c) ∧
  ∀ c : F → Fin d → ℝ, G.IsHarmonicOffset c → (G.bMatrix c).PosDef ∧
  ∀ hB : (G.bMatrix c).PosDef,
  ∀ U f : Space d → ℝ, IsLimitPotential hB (G.totalThreshold : ℝ) U f →
    SatisfiesQuadraticTests (G.gammaSet c) U →
    (∀ᵐ X ∂volume, ∃ S, IsTwiceDifferentiableAt U X S) ∧
    (∀ X, X ≠ 0 → 0 < U X → ∀ S, IsTwiceDifferentiableAt U X S →
      S ∈ symBoundary (G.gammaSet c)) ∧
    ∀ U' f' : Space d → ℝ, IsLimitPotential hB (G.totalThreshold : ℝ) U' f' →
      (∀ᵐ X ∂volume, X ≠ 0 → 0 < U' X →
        ∃ S, IsTwiceDifferentiableAt U' X S ∧ S ∈ symBoundary (G.gammaSet c)) →
      (∀ X, X ≠ 0 → U' X = U X) ∧ f' =ᵐ[volume] f

end PeriodicGraph

end RandomSandpile
