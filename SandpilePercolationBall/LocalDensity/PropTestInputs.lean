import SandpilePercolationBall.Percolation.Reveal
import SandpilePercolationBall.LocalDensity.Props
import SandpilePercolationBall.LocalDensity.MassMomentCut
import SandpilePercolationBall.LocalDensity.Protect
import SandpilePercolationBall.Green.Flip

/-!
# The inputs of Proposition `test`

Section 7 of the source proves Proposition `test` from estimates proved elsewhere. This file
states those not yet available.

* **(cancel) in its (finiteF) form** (Section 5). Take a large integer `D`, a centre `o'` and a
  set `A' ⊆ Q_{D²}(o')`. The candidate bits are the horizontal bonds `(x, e₁)` at the mesh points
  `x ∈ A' ∩ ⌈D^{0.04}⌉ ℤ^d` (`revealCandidates`). All other bonds are revealed; a candidate is
  retained if it has a revealed open bypass of length at most `B`; the retained candidates with an
  endpoint in the infinite cluster `V` stay unrevealed (`revealBits`), all other bits are revealed.
  Given a regular reference completion `ω₀` and the hypotheses of (finiteF) (`FiniteFData`), the
  conditional characteristic function of
  `F = ∑_z ⟨f_z, H + b_z · Φ⟩` (`finiteFPhase`) has modulus at most `exp(-D^{0.1})`
  (`CancelFiniteInput`). Here `Φ` is a coordinate lift of the completion (unique up to constants;
  the poles are neutral and supported in `V`, so `F` does not depend on the choice) and `H` the
  Dirichlet solution of `L H = t` on the cluster sites of `B_{R ρ}(R X₀)` with exterior values
  `R² P(x / R)`, both computed on each completion.
* **(protect)** (Section 6). The estimate (protect) itself and the stationary marking are
  `protect_coordinateLift` and `IsMarkedSite` (files `LocalDensity/Protect*`); what remains open
  there are the failure bounds for exceptional patterns, the hypotheses of
  `tendsto_percolation_isMarkedSite_liftMoment` (`ProtectFailureInput`).
* **Regularity** (Sections 2 and 5). Measurable events `Reg D o'` of regularity at scale `D`
  about `o'`, failing with probability at most `exp(-(log D)^8)`, on which, for every
  `z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, coordinate lifts have polylogarithmic drops on the open
  bonds of `V` in the band of sup radii `r ± D / 8` about `z`, and the cut edges of `V ∩ Q_r(z)`
  are joined by open paths inside that band (`RegularityInput`).

## Main definitions

* `revealMesh`, `revealCandidates`, `revealBits`: the reveal of Section 5.
* `finiteFPhase`: the phase `F` of (finiteF).
* `FiniteFSetup`, `FiniteFData`: the data and the hypotheses of (finiteF).
* `CancelFiniteInput`: the estimate (cancel) for (finiteF).
* `axisPoint`, `ProtectFailureInput`: the failure bounds of (protect).
* `cutBand`, `RegularityInput`: the regularity input.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### The reveal of Section 5 -/

/-- The mesh `⌈D^{0.04}⌉` of the candidate bits. -/
noncomputable def revealMesh (D : ℕ) : ℕ := ⌈(D : ℝ) ^ (0.04 : ℝ)⌉₊

open Classical in
/-- The candidate bits for `A'` at scale `D`: the horizontal bonds `(x, e₁)` at the mesh points
`x ∈ A' ∩ ⌈D^{0.04}⌉ ℤ^d`. -/
noncomputable def revealCandidates (A' : Finset (Site d)) (D : ℕ) : Finset (Bond d) :=
  (A'.filter fun x => ∀ i, (revealMesh D : ℤ) ∣ x i) ×ˢ
    (Finset.univ.filter fun i : Fin d => (i : ℕ) = 0)

/-- The unrevealed bits: the candidates having a revealed open bypass of length at most `B` and an
endpoint in the infinite cluster. -/
noncomputable def revealBits (A' : Finset (Site d)) (D B : ℕ) (ω : Config d) : Finset (Bond d) :=
  retainedBondsInCluster (revealCandidates A' D) B ω

/-- The phase `F = ∑_{z ∈ Z} ⟨f_z, H + b_z · Φ⟩` of (finiteF) on the configuration `ω`, with the
poles `f_z` summed over the finite set `Q`, `H` the tangent solution of `ω` and `Φ = Ψ ω` the
coordinate lift of `ω` given by the selection `Ψ`. -/
noncomputable def finiteFPhase (Ψ : Config d → Site d → Space d) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t R : ℝ) (Z Q : Finset (Site d)) (f : Site d → Site d → ℤ)
    (b : Site d → Space d) (ω : Config d) : ℝ :=
  ∑ z ∈ Z, ∑ x ∈ Q, (f z x : ℝ) * (tangentSolution ω X₀ ρ P t R x + ⟪b z, Ψ ω x⟫)

/-! ### The hypotheses of (finiteF) -/

/-- The data of (finiteF): the scale `D`, the centre `o'`, the set `A'` of the reveal, the radius
`R`, the centres `Z` with their poles `f z` and slopes `b z`, the reference slope `b₀`, the
tangent slope `h` and the level `W` of the signal. -/
structure FiniteFSetup (d : ℕ) where
  /-- The scale. -/
  D : ℕ
  /-- The ambient centre. -/
  o' : Site d
  /-- The set of the reveal. -/
  A' : Finset (Site d)
  /-- The radius of the ball of `H`. -/
  R : ℝ
  /-- The centres. -/
  Z : Finset (Site d)
  /-- The pole at each centre. -/
  f : Site d → Site d → ℤ
  /-- The slope at each centre. -/
  b : Site d → Space d
  /-- The reference slope. -/
  b₀ : Space d
  /-- The tangent slope. -/
  h : Space d
  /-- The level of the signal. -/
  W : ℝ

namespace FiniteFSetup

variable (S : FiniteFSetup d)

/-- The cube `Q_{D²}(o')` carrying the poles. -/
noncomputable def cube : Finset (Site d) := siteCubeAt S.o' (S.D ^ 2)

/-- The unrevealed bits of the setup with bypass length `B`. -/
noncomputable def bits (B : ℕ) (ω : Config d) : Finset (Bond d) := revealBits S.A' S.D B ω

/-- The threshold `P_D = (log D)^C`. -/
noncomputable def polylog (C : ℝ) : ℝ := Real.log S.D ^ C

/-- The cube `Q_{D^{0.84}}(x)` of the signal. -/
def signalCube (x : Site d) : Set (Site d) := latticeCube x ⌈(S.D : ℝ) ^ (0.84 : ℝ)⌉₊

end FiniteFSetup

/-- **The hypotheses of (finiteF)** for the setup `S`, on the reference completion `ω₀`, with the
regularity events `Reg`, the bypass length `B`, the Green conductivity `a`, the selection `Ψ` of
coordinate lifts, the data `X₀, ρ, P, t` of the tangent solution and the constants `C`, `c`, `γ`,
`δ`:

* `A' ⊆ Q_{D²}(o')`, the reference is regular at scale `D` about `o'`, and on every completion of
  the reveal coordinate lifts are unique up to constants on `V` and `Ψ` selects one;
* the poles `f_z` are neutral and supported in `V ∩ Q_{D²}(o')`, `∑_z ‖f_z‖_1 ≤ D^C`,
  `|b_z - b₀| ≤ D^C`;
* `o'` lies at scaled interior margin `δ` in the ball of `H`;
* `log D ≤ (log R)^{0.7}`, `log R ≤ (log D)^{1.8}`, `|log W| ≤ (log R)^{0.9}` (the relations
  `log D = o(log R)`, `log R = o((log D)^{1.9})`, `|log W| = o(log R)` at explicit rates);
* on the reference, `|D_e H - ⟨h, ξ_e⟩| ≤ C R^{1-γ}` at every unrevealed bit `e`, where `ξ_e` is
  the drop of the coordinate lift, and `|h| ≤ C R`, `c R ≤ |b₀ + h| ≤ C R`;
* (signal) for the total pole `f = ∑_z f_z` on the reference: for a normalized Green function `g`
  and `u = 1_V G f`, an open bond `e₀` of `V` at `x_*` with `Q_{D^{0.84}}(x_*) ⊆ A'` free of
  poles, `W > 0`, `|D_{e₀} u| ≥ W / P_D`, `|D_e u| ≤ P_D W` on the open bonds meeting
  `Q_{D^{0.84}}(x_*)` and at all unrevealed bits, `P_D = (log D)^C`;
* (band) with `T = |b₀ + h|`: `D^{100 d} ≤ T W ≤ exp((log D)^{1.9})`. -/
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

/-- **The estimate (cancel) for (finiteF)** (Section 5), for the percolation parameter `p`, the
Green conductivity `a`, the regularity events `Reg` and the bypass length `B`. Fix the data
`X₀, ρ > 0, P` harmonic quadratic and `t` of the tangent solution, and constants `C` and
`c, γ, δ > 0`. For all large `D`, for every selection `Ψ` of coordinate lifts and every reference
completion `ω₀` satisfying the hypotheses of (finiteF), the conditional characteristic function
of `F = ∑_z ⟨f_z, H + b_z · Φ⟩` given the reveal, an average over all assignments of the
unrevealed bits, has modulus at most `exp(-D^{0.1})`. -/
def CancelFiniteInput (d : ℕ) (p : unitInterval) (a : ℝ) (Reg : ℕ → Site d → Set (Config d))
    (B : ℕ) : Prop :=
  ∀ (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ), 0 < ρ → IsHarmonicQuadratic P →
    ∀ C c γ δ : ℝ, 0 < c → 0 < γ → 0 < δ → ∃ D₀ : ℕ, ∀ S : FiniteFSetup d, D₀ ≤ S.D →
      ∀ (Ψ : Config d → Site d → Space d) (ω₀ : Config d),
        FiniteFData p a Reg B Ψ X₀ ρ P t C c γ δ S ω₀ →
        ‖condChar p ω₀ (S.bits B ω₀)
            (finiteFPhase Ψ X₀ ρ P t S.R S.Z S.cube S.f S.b)‖ ≤
          Real.exp (-(S.D : ℝ) ^ (0.1 : ℝ))

/-! ### The estimate (protect) -/

/-- The site `q e₁` on the first coordinate axis. -/
def axisPoint (q : ℤ) : Site d := fun i => if (i : ℕ) = 0 then q else 0

/-- **The failure bounds of (protect)** (Section 6), for Proposition `row` with the integers
`A, K` and the events `E`, and the coordinate `i` of the moment `β(f) = ∑_x f(x) Φ_i(x)`. For
every protect setup with axis `e₁`, spacing `K m`, local lattice index `A` and event `E_m`, there
are constants `C` and `c > 0` such that, for `s₀` large, the pattern of size `s₀` with left
endpoint `0` is exceptional with probability at most `exp(C s₀ - c s₀^{1.404})`, and the pattern of
size `2^j s₀`, `j ≥ 1`, with probability at most `exp(-c (2^j s₀)^{1.3})`. These are the
hypotheses of `tendsto_percolation_isMarkedSite_liftMoment`. -/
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

/-- The band of the sites at sup distance between `r - w` and `r + w` from `z`. -/
def cutBand (z : Site d) (r w : ℕ) : Set (Site d) :=
  {x | x ∈ latticeCube z (r + w) ∧ ∃ i, (r : ℤ) - w ≤ |x i - z i|}

/-- **Regularity at scale `D`** (Sections 2 and 5): measurable events `Reg D o'` failing with
probability at most `exp(-(log D)^8)` for all large `D`, uniformly in `o'`, on which, for large
`D`, for every `z ∈ Q_{D²}(o')` and `D ≤ r ≤ 2 D`, with the band of sup radii `r ± ⌊D / 8⌋`
about `z`:

* every coordinate lift has drops at most `C (log D)^k` across the open bonds of `V` starting in
  the band;
* the initial sites of the cut edges of `V ∩ Q_r(z)` (sites of `V` at sup distance `r` from `z`)
  are joined to a common site of `V` by open paths inside the band.

These are the only properties of regularity used in Section 7 (the cut identity at radius `r`
about a copy, S3(d)); the events `Reg` are also those of the regularity hypothesis of (cancel). -/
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
