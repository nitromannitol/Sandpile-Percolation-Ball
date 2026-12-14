import SandpilePercolationBall.LocalDensity.ListCatchDefs

/-!
# The ingredients of the catching of violations

Section 7 of the source (S2–S4 of the blueprint). The catching of violations of Proposition
`test` by list events (`ListCatch`) is assembled from the following statements about the list
events of `ListCatchDefs.lean`.

* **Majorants** (S1, S3, S4(b)–(c); `ListMajorantsProperty`). For the data of the lists there is a
  constant `C` such that for every `c_* > 0` and all large `n`, every configuration `ω₀` of the
  list event of an admissible label carries majorants of the list: constant terms at most `2q`,
  coefficients summing to at most `J`, and the hypotheses of (finiteF) with the constants `C`,
  `c_* / 2`, `γ`, `δ` for every nonconstant term. This uses the majorants `p_z` of the test
  events, the invariance of the local data under the reveal (the bits lie in the annuli, far from
  the centres), the lower bound from (protect) and the cut identity, the signal from `(simul)`,
  and the tangent estimate at the bits with the slope `R ∇P_t(o / R)`.
* **Measurability** (S4(b); `ListGoodNullMeasurable`): the list events are null measurable.
* **The tangent estimate** (LE7; `TangentEventually`): almost surely, for all large `n`, the
  tangent solution satisfies `|D_e H - R ∇P_t(e / R) · ξ_e| ≤ C R^{1-γ}` across every bond `e` of
  the cluster at interior margin `δ`, where `ξ_e` is the drop of a coordinate lift.
* **Ergodic counts** (S2(a); `ListErgodicCount`): for `m` and then `s₀` large, almost surely for
  all large `n`, the sites of `Q_{c R}(0)` failing `E_m` or marked number at most `ε R^d`.
* **Lifts on completions** (`LiftsUniqueOnOverwrite`): almost surely, coordinate lifts exist and
  are unique up to constants on every finite modification of the configuration.

## Main definitions

* `ListMajorantsProperty`, `ListGoodNullMeasurable`, `TangentEventually`, `ListErgodicCount`,
  `LiftsUniqueOnOverwrite`.
-/

open MeasureTheory Filter Topology Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **Majorants on the list events** (S1, S3, S4(b)–(c)). For valid data there is a constant `C`
such that for every `c_* > 0` and every `c₁`, for all large `n`, every configuration `ω₀` of the
list event of an admissible label carries majorants of the list, with constant terms at most
`2q`, coefficients summing to at most `J = listJ d m`, and the hypotheses of (finiteF) with the
constants `C`, `c_* / 2`, `γ`, `δ` at scale `D` for every nonconstant term. -/
def ListMajorantsProperty (p : unitInterval) (Γ : ListEnv d) : Prop :=
  ∀ Θ : ListData d, Θ.IsValid Γ → ∃ Cst : ℝ, ∀ cstar : ℝ, 0 < cstar → ∀ c₁ : ℝ,
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ ℓ ∈ listLabels Γ Θ cstar c₁ n, ∀ ω₀ ∈ listGood Γ Θ ℓ n,
      ∃ M : ListMajorant d,
        IsListMajorant p Γ.a Γ.Reg Γ.B chosenLift Θ.X₀ Θ.ρ Θ.P Θ.t Cst (cstar / 2) Θ.γ Θ.δ
          (listD Θ n) ℓ.o (listRevealSet Θ n ℓ) (scale d n) ℓ.Z (listSlope Θ ℓ)
          (listSlope Θ ℓ ℓ.z₀) (listTangentSlope Γ Θ n ℓ.o) Θ.q (listJ d Θ.m)
          (listGood Γ Θ ℓ n) M ω₀

/-- **Measurability of the list events** (S4(b)): for valid data, the list event of every label at
every scale is null measurable. -/
def ListGoodNullMeasurable (p : unitInterval) (Γ : ListEnv d) : Prop :=
  ∀ Θ : ListData d, Θ.IsValid Γ → ∀ (ℓ : ListLabel d) (n : ℕ),
    NullMeasurableSet (listGood Γ Θ ℓ n) (percolation d p)

/-- **The tangent estimate, almost surely for all large scales** (LE7). For the data `X₀`,
`ρ > 0`, `P` harmonic quadratic and `t`, there is `γ > 0` such that for every margin `δ > 0` there
is `C` with: almost surely, for every coordinate lift `Φ` and all large `n`, with `R = n^{1/d}`,
across every bond `e` with both endpoints in the infinite cluster and initial site in
`B_{R (ρ - δ)}(R X₀)`, `|D_e H - ⟨R ∇P_t(e / R), Φ(e) - Φ(e + e_i)⟩| ≤ C R^{1-γ}`, where `H` is the
tangent solution and `P_t` the paraboloid with diffusivity `κ`. -/
def TangentEventually (d : ℕ) (p : unitInterval) (κ : ℝ) : Prop :=
  ∀ (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ), 0 < ρ → IsHarmonicQuadratic P →
    ∃ γ : ℝ, 0 < γ ∧ ∀ δ : ℝ, 0 < δ → ∃ Ctan : ℝ, 0 ≤ Ctan ∧ ∀ᵐ ω ∂percolation d p,
      ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ → ∀ᶠ n : ℕ in atTop,
        ∀ e : Bond d, e.1 ∈ infiniteCluster ω → e.1 + unitVec e.2 ∈ infiniteCluster ω →
          dist (toEuclidean e.1) (scale d n • X₀) ≤ scale d n * (ρ - δ) →
          |bondDiff (tangentSolution ω X₀ ρ P t (scale d n)) e -
            ⟪scale d n • gradient (paraboloid κ X₀ ρ P t) ((scale d n)⁻¹ • toEuclidean e.1),
              Φ e.1 - Φ (e.1 + unitVec e.2)⟫| ≤ Ctan * scale d n ^ (1 - γ)

open Classical in
/-- **Ergodic counts of the bad centres** (S2(a)). For every `c` and `ε > 0`, for all large `m`,
then all large `s₀`, almost surely for all large `n` the sites of `Q_{⌈c R⌉}(0)` at which the
event `E_m` fails or which are marked number at most `ε R^d`. -/
def ListErgodicCount (p : unitInterval) (Γ : ListEnv d) : Prop :=
  ∀ c ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∃ s₁ : ℕ, ∀ s₀, s₁ ≤ s₀ →
    ∀ᵐ ω ∂percolation d p, ∀ᶠ n : ℕ in atTop,
      (((siteCubeAt 0 ⌈c * scale d n⌉₊).filter fun z => shiftConfig z ω ∉ Γ.E m ∨
        IsMarkedSite (listProtectSetup Γ m) (liftMoment Γ.coord) s₀ ω z).card : ℝ) ≤
          ε * scale d n ^ d

/-- **Lifts on all finite modifications**: almost surely, on every configuration obtained by
overwriting finitely many bonds, coordinate lifts exist and are unique up to constants. -/
def LiftsUniqueOnOverwrite (d : ℕ) (p : unitInterval) : Prop :=
  ∀ᵐ ω ∂percolation d p, ∀ (S : Finset (Bond d)) (x : S → Bool),
    CoordinateLiftsUnique (overwrite ω S x) ∧
      ∃ Φ : Site d → Space d, IsCoordinateLift (overwrite ω S x) 0 Φ

end SandpileBall
