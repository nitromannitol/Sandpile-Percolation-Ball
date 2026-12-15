import SandpilePercolationBall.Percolation.Reveal
import SandpilePercolationBall.LocalDensity.Props
import SandpilePercolationBall.LocalDensity.MassMomentCut
import SandpilePercolationBall.LocalDensity.Protect
import SandpilePercolationBall.Green.Flip

/-!
# Estimates used in the proof of Proposition 3.6

This file states, as propositions, estimates which the proof of Proposition 3.6 takes as
hypotheses.

* `CancelFiniteInput`: cancellation for a sum of neutral charges `f_z` tested against
  `H + b_z · Φ`, as in Step 4 of Section 8.9. Here `H` solves `-Δ H = t` in a ball and `Φ` are
  harmonic coordinates. The bonds of `revealBits` are random and all other bonds are fixed. Under
  the hypotheses `FiniteFData`, for large `D`, the conditional expectation of `e^{2πi F}`,
  `F = ∑_z ⟨f_z, H + b_z · Φ⟩`, has modulus at most `exp(-D^{0.1})`.
* `ProtectFailureInput`: probability bounds for the exceptional patterns of `IsMarkedSite`, under
  which the probability that a point is marked tends to zero.
* `RegularityInput`: events of high probability on which the harmonic coordinates have
  polylogarithmic drops and the bonds leaving a cube are joined by open paths nearby.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### The bonds which remain random -/

/-- The mesh `⌈D^{0.04}⌉` of the bonds which may remain random. -/
noncomputable def revealMesh (D : ℕ) : ℕ := ⌈(D : ℝ) ^ (0.04 : ℝ)⌉₊

open Classical in
/-- The bonds `(x, e₁)` with `x` a point of `A' ∩ ⌈D^{0.04}⌉ ℤ^d`. -/
noncomputable def revealCandidates (A' : Finset (Site d)) (D : ℕ) : Finset (Bond d) :=
  (A'.filter fun x => ∀ i, (revealMesh D : ℤ) ∣ x i) ×ˢ
    (Finset.univ.filter fun i : Fin d => (i : ℕ) = 0)

/-- The bonds of `revealCandidates` which remain random: their endpoints are joined by an open
path of at most `B` bonds, none of them in `revealCandidates`, and an endpoint lies in the infinite
cluster. -/
noncomputable def revealBits (A' : Finset (Site d)) (D B : ℕ) (ω : Config d) : Finset (Bond d) :=
  retainedBondsInCluster (revealCandidates A' D) B ω

/-- The sum `F = ∑_{z ∈ Z} ⟨f_z, H + b_z · Φ⟩` on the configuration `ω`, with the charges `f_z`
summed over the finite set `Q`, `H` the solution `tangentSolution` of `ω` and `Φ = Ψ ω` the
harmonic coordinates of `ω` chosen by `Ψ`. -/
noncomputable def finiteFPhase (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t R : ℝ) (Z Q : Finset (Site d)) (f : Site d → Site d → ℤ)
    (b : Site d → Space d) (ω : Config d) : ℝ :=
  ∑ z ∈ Z, ∑ x ∈ Q, (f z x : ℝ) * (tangentSolution ω X₀ ρ P t R x + ⟪b z, Ψ ω x⟫)

/-! ### The hypotheses of the cancellation estimate -/

/-- The data of `CancelFiniteInput`: the scale `D`, the center `o'`, the set `A'` of bonds which
may remain random, the radius `R`, the centers `Z` with their charges `f z` and vectors `b z`, the
reference vector `b₀`, the vector `h` approximating the drops of `H`, and the size `W` of the
large drop. -/
structure FiniteFSetup (d : ℕ) where
  /-- The scale. -/
  D : ℕ
  /-- The center of the large cube. -/
  o' : Site d
  /-- The set carrying the random bonds. -/
  A' : Finset (Site d)
  /-- The radius of the ball of `H`. -/
  R : ℝ
  /-- The centers. -/
  Z : Finset (Site d)
  /-- The charge at each center. -/
  f : Site d → Site d → ℤ
  /-- The vector at each center. -/
  b : Site d → Space d
  /-- The reference vector. -/
  b₀ : Space d
  /-- The vector approximating the drops of `H`. -/
  h : Space d
  /-- The size of the large drop. -/
  W : ℝ

namespace FiniteFSetup

variable (S : FiniteFSetup d)

/-- The cube `Q_{D²}(o')` carrying the charges. -/
noncomputable def cube : Finset (Site d) := siteCubeAt S.o' (S.D ^ 2)

/-- The random bonds, for paths of at most `B` bonds. -/
noncomputable def bits (B : ℕ) (ω : Config d) : Finset (Bond d) := revealBits S.A' S.D B ω

/-- The factor `P_D = (log D)^C`. -/
noncomputable def polylog (C : ℝ) : ℝ := Real.log S.D ^ C

/-- The cube `Q_{D^{0.84}}(x)` around the bond with a large drop. -/
def signalCube (x : Site d) : Set (Site d) := latticeCube x ⌈(S.D : ℝ) ^ (0.84 : ℝ)⌉₊

end FiniteFSetup

/-- **The hypotheses of the cancellation estimate** on the reference configuration `ω₀`, with the
regularity events `Reg`, path length `B`, conductivity `a`, the choice `Ψ` of harmonic
coordinates, the data `X₀, ρ, P, t` of the solution `H` and the constants `C`, `c`, `γ`, `δ`.
They ask for:

* regularity at scale `D` about `o'`, and uniqueness of the harmonic coordinates up to constants
  for every configuration agreeing with `ω₀` off the random bonds;
* neutral charges `f_z` with polylogarithmically controlled norm and vectors `b_z` near `b₀`;
* comparisons between `log D`, `log R` and `log W`;
* `|D_e H - ⟨h, ξ_e⟩| ≤ C R^{1-γ}` at every random bond `e`, where `ξ_e` is the drop of the
  harmonic coordinates, and `|b₀ + h|` of order `R`;
* a bond `e₀` with `|D_{e₀} u| ≥ W / P_D` for the potential `u` of `∑_z f_z`, with no charges
  near it and drops at most `P_D W` near it and on the random bonds;
* `D^{100 d} ≤ T W ≤ exp((log D)^{1.9})` with `T = |b₀ + h|`. -/
structure FiniteFData (p : unitInterval) (a : ℝ) (Reg : ℕ → Site d → Set (Config d)) (B : ℕ)
    (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t C c γ δ : ℝ) (S : FiniteFSetup d) (ω₀ : Config d) : Prop where
  subset_cube : ∀ x ∈ S.A', x ∈ latticeCube S.o' (S.D ^ 2)
  regular : ω₀ ∈ Reg S.D S.o'
  unique : ∀ x : S.bits B ω₀ → Bool, CoordinateLiftsUnique (overwrite ω₀ (S.bits B ω₀) x)
  lift : ∀ x : S.bits B ω₀ → Bool,
    IsCoordinateLift (overwrite ω₀ (S.bits B ω₀) x) 0 (Ψ (overwrite ω₀ (S.bits B ω₀) x))
  support : ∀ z ∈ S.Z, ∀ x, S.f z x ≠ 0 → x ∈ latticeCube S.o' (S.D ^ 2)
  support_cluster : ∀ z ∈ S.Z, ∀ x, S.f z x ≠ 0 → x ∈ infiniteCluster ω₀
  neutral : ∀ z ∈ S.Z, ∑ x ∈ S.cube, S.f z x = 0
  norm_le : ∑ z ∈ S.Z, ∑ x ∈ S.cube, |(S.f z x : ℝ)| ≤ (S.D : ℝ) ^ C
  slope_le : ∀ z ∈ S.Z, ‖S.b z - S.b₀‖ ≤ (S.D : ℝ) ^ C
  margin : dist (toEuclidean S.o') (S.R • X₀) ≤ S.R * (ρ - δ)
  log_D_le : Real.log S.D ≤ Real.log S.R ^ (0.7 : ℝ)
  log_R_le : Real.log S.R ≤ Real.log S.D ^ (1.8 : ℝ)
  abs_log_W_le : |Real.log S.W| ≤ Real.log S.R ^ (0.9 : ℝ)
  tangent : ∀ e ∈ S.bits B ω₀,
    |bondDiff (tangentSolution ω₀ X₀ ρ P t S.R) e -
      ⟪S.h, Ψ ω₀ e.1 - Ψ ω₀ (e.1 + unitVec e.2)⟫| ≤ C * S.R ^ (1 - γ)
  norm_h_le : ‖S.h‖ ≤ C * S.R
  le_norm_add : c * S.R ≤ ‖S.b₀ + S.h‖
  norm_add_le : ‖S.b₀ + S.h‖ ≤ C * S.R
  signal : ∃ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω₀ g ∧
    ∃ e₀ : Bond d, ω₀ e₀ = true ∧ e₀.1 ∈ infiniteCluster ω₀ ∧
      S.signalCube e₀.1 ⊆ (S.A' : Set (Site d)) ∧
      (∀ x ∈ S.signalCube e₀.1, ∀ z ∈ S.Z, S.f z x = 0) ∧ 0 < S.W ∧
      S.W / S.polylog C ≤ |bondDiff ((infiniteCluster ω₀).indicator fun x =>
        ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e₀| ∧
      (∀ e : Bond d, ω₀ e = true →
        (e.1 ∈ S.signalCube e₀.1 ∨ e.1 + unitVec e.2 ∈ S.signalCube e₀.1) →
        |bondDiff ((infiniteCluster ω₀).indicator fun x =>
          ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e| ≤ S.polylog C * S.W) ∧
      ∀ e ∈ S.bits B ω₀, |bondDiff ((infiniteCluster ω₀).indicator fun x =>
          ∑ z ∈ S.Z, ∑ y ∈ S.cube, g x y * S.f z y) e| ≤ S.polylog C * S.W
  band_lower : (S.D : ℝ) ^ (100 * d) ≤ ‖S.b₀ + S.h‖ * S.W
  band_upper : ‖S.b₀ + S.h‖ * S.W ≤ Real.exp (Real.log S.D ^ (1.9 : ℝ))

/-- **The cancellation estimate**, a form of the bound of Step 4 of Section 8.9. Fix the data
`X₀, ρ > 0, P` harmonic quadratic and `t` of the solution `H`, and constants `C` and
`c, γ, δ > 0`. For all large `D`, every choice `Ψ` of harmonic coordinates and every `ω₀`
satisfying `FiniteFData`, the conditional expectation of `e^{2πi F}` given the fixed bonds, an
average over all assignments of the random bonds, has modulus at most `exp(-D^{0.1})`. -/
def CancelFiniteInput (d : ℕ) (p : unitInterval) (a : ℝ) (Reg : ℕ → Site d → Set (Config d))
    (B : ℕ) : Prop :=
  ∀ (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ), 0 < ρ → IsHarmonicQuadratic P →
    ∀ C c γ δ : ℝ, 0 < c → 0 < γ → 0 < δ → ∃ D₀ : ℕ, ∀ S : FiniteFSetup d, D₀ ≤ S.D →
      ∀ (Ψ : Config d → Site d → Space d) (ω₀ : Config d),
        FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀ →
        ‖condChar p ω₀ (S.bits B ω₀)
            (finiteFPhase Ψ X₀ ρ P t S.R S.Z S.cube S.f S.b)‖ ≤
          Real.exp (-(S.D : ℝ) ^ (0.1 : ℝ))

/-! ### The exceptional patterns -/

/-- The point `q e₁` on the first coordinate axis. -/
def axisPoint (q : ℤ) : Site d := fun i => if (i : ℕ) = 0 then q else 0

/-- **Bounds for the probability of an exceptional pattern**, with the integers `A, K` and events
`E` of `RowProperty`, for the pairing `∑_x f(x) Φ_i(x)`. For patterns on the first axis with
spacing `K m`, there are constants `C` and `c > 0` such that, for `s₀` large, the pattern of size
`s₀` at `0` is exceptional with probability at most `exp(C s₀ - c s₀^{1.404})`, and the pattern of
size `2^j s₀`, `j ≥ 1`, with probability at most `exp(-c (2^j s₀)^{1.3})`. -/
def ProtectFailureInput (d : ℕ) (p : unitInterval) (A K : ℕ) (E : ℕ → Set (Config d))
    (i : Fin d) : Prop :=
  ∀ P : ProtectSetup d, P.e = axisPoint 1 → P.A = A → P.b₀ = K * P.m → P.E = E P.m →
    ∃ C c : ℝ, 0 < c ∧
      (∀ᶠ s₀ : ℕ in atTop,
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω 0 0} ≤
          ENNReal.ofReal (Real.exp (C * s₀ - c * (s₀ : ℝ) ^ (1.404 : ℝ)))) ∧
      ∀ᶠ s₀ : ℕ in atTop, ∀ j, 1 ≤ j →
        percolation d p {ω | IsExceptionalPattern P (liftMoment i) s₀ ω j 0} ≤
          ENNReal.ofReal (Real.exp (-(c * ((2 ^ j * s₀ : ℕ) : ℝ) ^ (1.3 : ℝ))))

/-! ### Regularity -/

/-- The points at sup distance between `r - w` and `r + w` from `z`. -/
def cutBand (z : Site d) (r w : ℕ) : Set (Site d) :=
  {x | x ∈ latticeCube z (r + w) ∧ ∃ i, (r : ℤ) - w ≤ |x i - z i|}

/-- **Regularity at scale `D`**: measurable events `Reg D o'` failing with probability at most
`exp(-(log D)^8)` for all large `D`, uniformly in `o'`, on which, for large `D`, for every
`z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, with the band of sup radii `r ± ⌊D / 8⌋` about `z`:

* the harmonic coordinates have drops at most `C (log D)^k` across the open bonds of `V` starting
  in the band;
* the bonds leaving `V ∩ Q_r(z)` start at vertices joined to a common vertex of `V` by open paths
  inside the band. -/
structure RegularityInput (d : ℕ) (p : unitInterval) (Reg : ℕ → Site d → Set (Config d)) :
    Prop where
  measurableSet : ∀ D o', MeasurableSet (Reg D o')
  measureReal_compl_le : ∀ᶠ D : ℕ in atTop, ∀ o',
    (percolation d p).real (Reg D o')ᶜ ≤ Real.exp (-Real.log D ^ 8)
  lift_drop : ∃ (C : ℝ) (k : ℕ), ∀ᶠ D : ℕ in atTop, ∀ (o' : Site d) (ω : Config d),
    ω ∈ Reg D o' → ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
      ∀ z ∈ latticeCube o' (D ^ 2), ∀ r : ℕ, D ≤ r → r ≤ 2 * D → ∀ x y : Site d,
        OpenAdj ω x y → x ∈ infiniteCluster ω → x ∈ cutBand z r (D / 8) →
          ‖Φ x - Φ y‖ ≤ C * Real.log D ^ k
  band : ∀ᶠ D : ℕ in atTop, ∀ (o' : Site d) (ω : Config d), ω ∈ Reg D o' →
    ∀ z ∈ latticeCube o' (D ^ 2), ∀ r : ℕ, D ≤ r → r ≤ 2 * D →
      ∃ x₀ ∈ infiniteCluster ω, x₀ ∈ cutBand z r (D / 8) ∧
        ∀ e ∈ cutEdges ω (cubeSites ω z r), (openGraphIn ω (cutBand z r (D / 8))).Reachable x₀ e.1

end SandpileBall
