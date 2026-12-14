import Mathlib

/-!
# The sandpile on the supercritical percolation cluster: comparator challenge

Mathlib-only comparator challenge for Theorem 1.1 of *The sandpile on the supercritical percolation
cluster* (Ahmed Bou-Rabee). The library's statement is `SandpileBall.sandpile_limit_ball` in
`SandpilePercolationBall/Main/Theorem.lean`; its only hypotheses are the regime `2 ≤ d`,
`p_c(d) < p < 1`.

**The result.** Let `d ≥ 2` and `p_c(d) < p < 1`, and let `V` be the infinite cluster of Bernoulli
bond percolation of parameter `p` on `ℤ^d`. The homogenized diffusivity `κ` of the walk on `V`
exists and is unique, and there is a deterministic `ρ > 0` such that, almost surely, the sandpile
started from `n` grains at `o ∈ V`, with odometer function `u_n`, satisfies, as `n → ∞` with
`R = n^{1/d}` and `X_x = (x - o) / R`: the rescaled stabilization converges weakly to
`ρ 1_{B_b} dX`; the rescaled toppled vertices and the rescaled vertices with grains converge in
Hausdorff distance to the closed ball `B̄_b`, `b = (ω_d ρ)^{-1/d}`; every `x ∈ V` with
`|X_x| < b - ε` eventually topples; `R^{-2} u_n` converges to the profile `U` locally uniformly
off the origin and diverges along every sequence with `X_x → 0`; and
`R^{-2} u_n(x) - R^{d-2} g_R(x, o) → (U - Γ)(X_x)` uniformly on `V`. The assertions hold
simultaneously for all sources with `|o| ≤ C R`, for each `C`.

This file imports only `Mathlib`: no repository module. Its vocabulary, between the markers
`VOCABULARY-BEGIN` and `VOCABULARY-END`, copies the definitions of the library that the statement
uses, with the same bodies; `SolutionBasic.lean` holds the same text. The sole intentional `sorry`
is the proof of the final theorem.
-/

open MeasureTheory ProbabilityTheory Filter Topology BoundedContinuousFunction

namespace SandpileBallAudit
namespace Ball

-- VOCABULARY-BEGIN
/-! ## The lattice (`SandpilePercolationBall/Lattice/Basic.lean`) -/

/-- A site of the lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A nearest-neighbour bond of `ℤ^d`. The pair `(x, i)` is the bond joining `x` and `x + eᵢ`. -/
abbrev Bond (d : ℕ) := Site d × Fin d

/-- Euclidean space `ℝ^d`, in which the scaled sites live. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Lattice

variable {d : ℕ}

/-- The unit vector `eᵢ` of `ℤ^d`. -/
def unitVec (i : Fin d) : Site d := Pi.single i 1

/-- The point of `ℝ^d` with the same coordinates as a site. -/
noncomputable def toEuclidean (x : Site d) : Space d := WithLp.toLp 2 (fun i => (x i : ℝ))

lemma unitVec_ne_zero (i : Fin d) : unitVec i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unitVec] at this

lemma add_unitVec_ne_self (x : Site d) (i : Fin d) : x + unitVec i ≠ x := by
  intro h
  exact unitVec_ne_zero i (by simpa using h)

end Lattice

/-! ## Bond percolation (`SandpilePercolationBall/Percolation/Basic.lean`) -/

section Percolation

variable {d : ℕ}

/-- A bond configuration on `ℤ^d`; the bond `b` is open when `ω b = true`. -/
abbrev Config (d : ℕ) := Bond d → Bool

/-- Two sites are adjacent in `ω` when they are joined by an open bond. -/
def OpenAdj (ω : Config d) (x y : Site d) : Prop :=
  ∃ i : Fin d, (y = x + unitVec i ∧ ω (x, i) = true) ∨ (x = y + unitVec i ∧ ω (y, i) = true)

lemma OpenAdj.symm {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) : OpenAdj ω y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩

lemma OpenAdj.ne {ω : Config d} {x y : Site d} (h : OpenAdj ω x y) : x ≠ y := by
  obtain ⟨i, (⟨rfl, -⟩ | ⟨rfl, -⟩)⟩ := h
  · exact fun h => add_unitVec_ne_self x i h.symm
  · exact add_unitVec_ne_self y i

/-- The graph on `ℤ^d` whose edges are the open bonds. -/
def openGraph (ω : Config d) : SimpleGraph (Site d) where
  Adj := OpenAdj ω
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

/-- `1` if the bond is open and `0` otherwise. -/
def bondIndicator (ω : Config d) (b : Bond d) : ℕ := if ω b then 1 else 0

/-- The number of open bonds at `x`. -/
def degree (ω : Config d) (x : Site d) : ℕ :=
  ∑ i : Fin d, (bondIndicator ω (x, i) + bondIndicator ω (x - unitVec i, i))

/-- The graph Laplacian of the open bonds, `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`. -/
def laplacian {G : Type*} [AddCommGroup G] (ω : Config d) (h : Site d → G) (x : Site d) : G :=
  ∑ i : Fin d,
    ((if ω (x, i) then h x - h (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0))

/-- The open cluster of `x`: all sites joined to `x` by a path of open bonds. -/
def cluster (ω : Config d) (x : Site d) : Set (Site d) := {y | (openGraph ω).Reachable x y}

/-- The sites whose open cluster is infinite. -/
def infiniteCluster (ω : Config d) : Set (Site d) := {x | (cluster ω x).Infinite}

/-- Bond percolation with parameter `p` on `ℤ^d`: the bonds are independent and each is open
with probability `p`. -/
noncomputable def percolation (d : ℕ) (p : unitInterval) : Measure (Config d) :=
  Measure.infinitePi (fun _ : Bond d => bernoulliMeasure true false p)

/-- The percolation probability `θ(p) = ℙ_p(0 ∈ infiniteCluster)`. -/
noncomputable def percolationProbability (d : ℕ) (p : unitInterval) : ℝ :=
  (percolation d p).real {ω | (0 : Site d) ∈ infiniteCluster ω}

/-- The critical probability `p_c(d) = sup {p : θ(p) = 0}` of bond percolation on `ℤ^d`. -/
noncomputable def criticalProbability (d : ℕ) : ℝ :=
  sSup {q : ℝ | ∃ hq : q ∈ unitInterval, percolationProbability d ⟨q, hq⟩ = 0}

end Percolation

/-! ## The sandpile (`SandpilePercolationBall/Sandpile/Basic.lean`) -/

section Sandpile

variable {d : ℕ}

/-- The point mass `n δ_o`, as an integer-valued function. -/
def pointMass (o : Site d) (n : ℕ) : Site d → ℤ := fun x => if x = o then (n : ℤ) else 0

/-- The sandpile obtained from `η` by toppling `x` once. -/
def fire (ω : Config d) (x : Site d) (η : Site d → ℤ) : Site d → ℤ :=
  η - laplacian ω (fun y => if y = x then (1 : ℤ) else 0)

/-- A toppling at `x` is legal in `η` when `x` lies in the infinite cluster and carries at least
its degree in grains. -/
def CanFire (ω : Config d) (η : Site d → ℤ) (x : Site d) : Prop :=
  x ∈ infiniteCluster ω ∧ (degree ω x : ℤ) ≤ η x

/-- The sites of `xs` may be toppled in order starting from `η`, each toppling being legal in the
sandpile produced by the previous ones. -/
def IsLegalSequence (ω : Config d) : (Site d → ℤ) → List (Site d) → Prop
  | _, [] => True
  | η, x :: xs => CanFire ω η x ∧ IsLegalSequence ω (fire ω x η) xs

/-- The number of topplings at each site in a list of topplings. -/
def firingCount (xs : List (Site d)) (x : Site d) : ℕ := xs.count x

/-- A sandpile is stable on the infinite cluster when every site there carries fewer grains than
its degree. -/
def IsStable (ω : Config d) (η : Site d → ℤ) : Prop :=
  ∀ x ∈ infiniteCluster ω, η x < degree ω x

/-- `u` is the odometer function of the sandpile started from `n` grains at `o`: it counts the
topplings of a sequence of legal topplings that ends with the sandpile `n δ_o - laplacian ω u`,
which is stable on the infinite cluster. -/
def IsOdometer (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Prop :=
  ∃ xs : List (Site d), IsLegalSequence ω (pointMass o n) xs ∧
    IsStable ω (pointMass o n - laplacian ω (fun x => (firingCount xs x : ℤ))) ∧
    u = firingCount xs

/-- The stabilization `n δ_o - laplacian ω u` of the sandpile with odometer function `u`. -/
def heights (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Site d → ℤ :=
  pointMass o n - laplacian ω (fun x => (u x : ℤ))

end Sandpile

/-! ## The walk on the cluster (`SandpilePercolationBall/Walk/Diffusivity.lean`) -/

section Walk

variable {d : ℕ}

/-- One step of the lazy walk, `P f = f - L f / (2d)`. -/
noncomputable def lazyStep (ω : Config d) (f : Site d → ℂ) : Site d → ℂ :=
  fun x => f x - (1 / (2 * d : ℂ)) * laplacian ω f x

/-- The heat semigroup `exp (-t L) f` of the walk with unit rate along each open bond. -/
noncomputable def heatSemigroup (ω : Config d) (t : ℝ) (f : Site d → ℂ) (x : Site d) : ℂ :=
  ∑' k : ℕ, ((Real.exp (-(2 * d * t)) * (2 * d * t) ^ k / k.factorial : ℝ) : ℂ) *
    (lazyStep ω)^[k] f x

/-- The plane wave `x ↦ exp(i ⟪ξ, x⟫ / √t)` on the lattice. -/
noncomputable def scaledPlaneWave (ξ : Space d) (t : ℝ) (x : Site d) : ℂ :=
  Complex.exp (Complex.I * ((inner ℝ ξ (toEuclidean x) / Real.sqrt t : ℝ) : ℂ))

/-- `κ Δ` is the homogenized generator of the walk with rate one along each open bond:
`κ > 0`, and for almost every configuration with the origin in the infinite cluster the walk
from the origin satisfies `E₀[exp(i ⟪ξ, X_t⟫ / √t)] → exp(-κ |ξ|²)` for every `ξ`. -/
def IsHomogenizedDiffusivity (d : ℕ) (p : unitInterval) (κ : ℝ) : Prop :=
  0 < κ ∧
    ∀ᵐ ω ∂(percolation d p), (0 : Site d) ∈ infiniteCluster ω →
      ∀ ξ : Space d,
        Tendsto (fun t : ℝ => heatSemigroup ω t (scaledPlaneWave ξ t) 0) atTop
          (𝓝 (Complex.exp (-(κ * ‖ξ‖ ^ 2 : ℝ))))

end Walk

/-! ## The limiting profile (`SandpilePercolationBall/Continuum/Profile.lean`) -/

/-- The volume `ω_d` of the unit Euclidean ball of `ℝ^d`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Space d) 1)).toReal

/-- The radial fundamental solution `Γ` of `-a Δ` in `ℝ^d`, as a function of the radius. -/
noncomputable def fundamentalSolution (d : ℕ) (a r : ℝ) : ℝ :=
  if d = 2 then -Real.log r / (2 * Real.pi * a)
  else r ^ ((2 : ℝ) - d) / (d * (d - 2) * unitBallVolume d * a)

/-- The radius `b = (ω_d ρ)^{-1/d}` of the ball of volume `1/ρ`. -/
noncomputable def ballRadius (d : ℕ) (ρ : ℝ) : ℝ :=
  (unitBallVolume d * ρ) ^ (-(1 : ℝ) / d)

/-- The limiting odometer profile `U`. -/
noncomputable def odometerProfile (d : ℕ) (a ρ : ℝ) (X : Space d) : ℝ :=
  if ‖X‖ < ballRadius d ρ then
    fundamentalSolution d a ‖X‖ - fundamentalSolution d a (ballRadius d ρ) +
      ρ / (2 * d * a) * (‖X‖ ^ 2 - ballRadius d ρ ^ 2)
  else 0

/-- The continuous extension of `U - Γ` to the whole space, including the origin. -/
noncomputable def poleProfile (d : ℕ) (a ρ : ℝ) (X : Space d) : ℝ :=
  if ‖X‖ < ballRadius d ρ then
    -fundamentalSolution d a (ballRadius d ρ) + ρ / (2 * d * a) * (‖X‖ ^ 2 - ballRadius d ρ ^ 2)
  else -fundamentalSolution d a ‖X‖

/-! ## Notation of the theorem (`SandpilePercolationBall/Main/Statement.lean`) -/

section Statement

variable {d : ℕ}

/-- The homogenized conductivity `a = θ κ`. -/
noncomputable def homogenizedConductivity (d : ℕ) (p : unitInterval) (κ : ℝ) : ℝ :=
  percolationProbability d p * κ

/-- The length scale `R = n^{1/d}` of the sandpile with `n` grains. -/
noncomputable def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)

/-- The scaled position `X_x = (x - o) / R` of a site. -/
noncomputable def scaledPosition (d : ℕ) (o : Site d) (n : ℕ) (x : Site d) : Space d :=
  (scale d n)⁻¹ • (toEuclidean x - toEuclidean o)

/-- `g` is the Green function of the infinite cluster normalized at infinity by `Γ`. -/
def IsNormalizedGreenFunction (d : ℕ) (a : ℝ) (ω : Config d) (g : Site d → Site d → ℝ) :
    Prop :=
  ∀ y ∈ infiniteCluster ω,
    (∀ x ∈ infiniteCluster ω, laplacian ω (fun z => g z y) x = if x = y then 1 else 0) ∧
      Tendsto (fun x : infiniteCluster ω =>
          g x y - fundamentalSolution d a (dist (toEuclidean (x : Site d)) (toEuclidean y)))
        cofinite (𝓝 0)

/-- The Green function at scale `R`: `g_R = g + 1_{d=2} (log R) / (2π a)`. -/
noncomputable def shiftedGreen (d : ℕ) (a R : ℝ) (g : Site d → Site d → ℝ) (x y : Site d) : ℝ :=
  g x y + if d = 2 then Real.log R / (2 * Real.pi * a) else 0

end Statement
-- VOCABULARY-END

/-- **Theorem 1.1.** The single-source sandpile on the supercritical percolation cluster
converges to a Euclidean ball. -/
theorem sandpile_limit_ball (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    -- the homogenized diffusivity `κ` exists and is unique
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ (∀ κ' : ℝ, IsHomogenizedDiffusivity d p κ' → κ' = κ) ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          -- the rescaled heights converge weakly to `ρ 1_{B_b} dX`
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          -- the fired set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- the occupied set converges to the closed ball in Hausdorff distance
          Tendsto (fun n : ℕ => Metric.hausdorffEDist
              (scaledPosition d (o n) n ''
                {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
              (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
          -- every cluster site at scaled distance less than `b - ε` eventually fires
          (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
            ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
          -- `R⁻² u_n → U` locally uniformly off the origin on cluster sites
          (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
              |(u n x : ℝ) / scale d n ^ 2 -
                odometerProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) ∧
          -- the scaled counts diverge along every sequence with `X_x → 0`
          (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
            Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
            Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
          -- `R⁻² u_n - R^{d-2} g_R(·, o) → U - Γ` uniformly on the cluster, pole included
          (∀ g : Site d → Site d → ℝ,
            IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
            ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
              |(u n x : ℝ) / scale d n ^ 2 -
                  scale d n ^ ((d : ℝ) - 2) *
                    shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
                poleProfile d (homogenizedConductivity d p κ) ρ
                  (scaledPosition d (o n) n x)| < ε) := by
  sorry

end Ball
end SandpileBallAudit
