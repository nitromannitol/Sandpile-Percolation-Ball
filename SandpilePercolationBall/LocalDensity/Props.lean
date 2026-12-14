import SandpilePercolationBall.LocalDensity.TaylorPoint
import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.Lifts.LiftCoordinate
import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.Continuum.LatticeCompactnessCount
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The three propositions behind the local density theorem

Section 3 of the source derives the local density theorem from three statements about the
percolation measure. This file states them as propositions:

* `RowProperty d p A K E` is Proposition `row`. Almost surely, a neutral integer pole on the
  infinite cluster `V` annihilates the second coordinate of a coordinate lift exactly when it is
  compactly representable. Moreover, on a row of centres at spacing at least `K m` where the
  stationary events `E m` hold, a compactly representable pole supported on the union of the
  sets `S_z = V ∩ Q_{m+1}(z)` splits into pieces `L w_z` with `w_z` supported in `Q_{A m}(z)`.
* `MedianLimit d p lam` is the claim (median) of Section 3.2. Along a deterministic sequence of
  radii `m_j`, the potential `v_{D_m}(r)` of a Haar distributed phase `r` on `𝒯(S_m)` is
  `lam τ_{D_m} + o(m²)` uniformly, in annealed probability.
* `PropTest d p κ A` is Proposition `test` of Section 3.3. Almost surely, for large `n`, there are
  no `α R^d` centres whose actual phases `r_z` fail the test `B_z(η)`, while the Haar probability
  of `B_z(η / 2)` is small and the slopes `b_z` satisfy the bounds (testbounds).

It also defines the objects of Section 3.3 that enter Proposition `test`: the cluster sites of a
Euclidean ball with any centre (`clusterBallAt`), the Dirichlet solution with given forcing and
exterior values (`dirichletSolution`), the tangent solution `H` (`tangentSolution`), the torsion
`T_z` on `B_{C_A m}(z)` with `C_A = 4 d (A + 2)` (`localTorsion`), the paraboloid `P_t`
(`paraboloid`), the phase `r_z` (`testPhase`) and the slope `a_z` (`testSlope`).

Coordinate lifts appear through the predicate `IsCoordinateLift`, quantified over all lifts.
Two lifts differ by a constant almost surely, so this loses nothing.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Cluster sites in a Euclidean ball with any centre -/

theorem finite_setOf_dist_toEuclidean_lt (c : Space d) (r : ℝ) :
    {x : Site d | dist (toEuclidean x) c < r}.Finite := by
  refine (finite_setOf_dist_toEuclidean_le 0 (r + ‖c‖)).subset fun x hx => ?_
  have hx : dist (toEuclidean x) c < r := hx
  have h := dist_triangle (toEuclidean x) c 0
  simp only [dist_zero_right] at h
  rw [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
  linarith

/-- The sites of the infinite cluster at Euclidean distance less than `r` from the point `c`. -/
noncomputable def clusterBallAt (ω : Config d) (c : Space d) (r : ℝ) : Finset (Site d) :=
  ((finite_setOf_dist_toEuclidean_lt c r).inter_of_left (infiniteCluster ω)).toFinset

theorem mem_clusterBallAt {ω : Config d} {c : Space d} {r : ℝ} {x : Site d} :
    x ∈ clusterBallAt ω c r ↔ dist (toEuclidean x) c < r ∧ x ∈ infiniteCluster ω := by
  rw [clusterBallAt, Set.Finite.mem_toFinset]
  rfl

theorem clusterBallAt_subset (ω : Config d) (c : Space d) (r : ℝ) :
    (clusterBallAt ω c r : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hx => (mem_clusterBallAt.1 hx).2

/-! ### Dirichlet solutions -/

/-- The solution of `L u = f` on `D` with `u = g` off `D`: the exterior data `g` plus the
killed potential of `f - L g`. -/
noncomputable def dirichletSolution (ω : Config d) (D : Finset (Site d)) (f g : Site d → ℝ) :
    Site d → ℝ :=
  g + killedPotential ω D (f - laplacian ω g)

variable {ω : Config d} {D : Finset (Site d)}

theorem dirichletSolution_of_notMem (f g : Site d → ℝ) {x : Site d} (hx : x ∉ D) :
    dirichletSolution ω D f g x = g x := by
  simp [dirichletSolution, killedPotential_eq_zero_of_notMem _ hx]

theorem laplacian_dirichletSolution (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    (f g : Site d → ℝ) {x : Site d} (hx : x ∈ D) :
    laplacian ω (dirichletSolution ω D f g) x = f x := by
  change laplacian ω (fun y => g y + killedPotential ω D (f - laplacian ω g) y) x = f x
  rw [laplacian_add_apply, laplacian_killedPotential hD _ hx]
  simp

/-- **Characterization of the Dirichlet solution.** A function equal to `g` off `D` whose
Laplacian is `f` on `D` is the Dirichlet solution. -/
theorem eq_dirichletSolution (hD : (D : Set (Site d)) ⊆ infiniteCluster ω)
    {f g u : Site d → ℝ} (hu : ∀ x, x ∉ D → u x = g x) (hL : ∀ x ∈ D, laplacian ω u x = f x) :
    u = dirichletSolution ω D f g := by
  have h := eq_killedPotential hD (f := f - laplacian ω g) (u := u - g)
    (fun x hx => by simp [hu x hx])
    (fun x hx => by
      change laplacian ω (fun y => u y - g y) x = f x - laplacian ω g x
      rw [laplacian_sub_apply, hL x hx])
  rw [dirichletSolution, ← h]
  abel

/-! ### The objects of Section 3.3 -/

/-- The tangent solution `H`: on the cluster sites of `B_{R ρ}(R X₀)` it solves `L H = t`, and off
them it equals `R² P(x / R)`. -/
noncomputable def tangentSolution (ω : Config d) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t R : ℝ) : Site d → ℝ :=
  dirichletSolution ω (clusterBallAt ω (R • X₀) (R * ρ)) (fun _ => t)
    fun x => R ^ 2 * P (R⁻¹ • toEuclidean x)

/-- The radius factor `C_A = 4 d (A + 2)` of the torsion `T_z`. -/
def torsionRadius (d A : ℕ) : ℕ := 4 * d * (A + 2)

/-- The torsion `T_z` of the cluster sites of `B_{C_A m}(z)`. -/
noncomputable def localTorsion (ω : Config d) (A m : ℕ) (z : Site d) : Site d → ℝ :=
  torsion ω (clusterBall ω z (torsionRadius d A * m))

/-- The paraboloid `P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`. -/
noncomputable def paraboloid (κ : ℝ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ)
    (X : Space d) : ℝ :=
  P X + t * (ρ ^ 2 - ‖X - X₀‖ ^ 2) / (2 * d * κ)

/-- The slope `a_z = R ∇P_t(z / R) + b`. -/
noncomputable def testSlope (κ : ℝ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t R : ℝ)
    (z : Site d) (b : Space d) : Space d :=
  R • gradient (paraboloid κ X₀ ρ P t) (R⁻¹ • toEuclidean z) + b

/-- The phase `r_z = {-H - b · Φ + t T_z}` on `S_z = V ∩ Q_{m+1}(z)`. -/
noncomputable def testPhase (ω : Config d) (H : Site d → ℝ) (Φ : Site d → Space d) (t : ℝ)
    (A m : ℕ) (z : Site d) (b : Space d) : cubeSites ω z (m + 1) → UnitAddCircle :=
  fun x => ((-H x - inner ℝ b (Φ x) + t * localTorsion ω A m z x : ℝ) : UnitAddCircle)

/-! ### The propositions -/

/-- **Proposition `row`.** `A` and `K` are the integers and `E m` the events of the proposition;
the event `E_m(z)` at a centre `z` is `shiftConfig z ω ∈ E m`. The field `rep` says that almost
surely a neutral integer pole on `V` annihilates the second coordinate of a coordinate lift if and
only if it is compactly representable. The field `split` says that almost surely, on every row of
centres at spacing at least `K m` where the events `E_m(z)` hold, a compactly representable
integer pole supported on the union of the sets `S_z` restricts on each `S_z` to `L w_z` with
`w_z` supported in `Q_{A m}(z)`. By `rep`, compact representability is the same as neutrality
and annihilation of the second coordinate, which is how the source states the splitting. -/
structure RowProperty (d : ℕ) (p : unitInterval) (A K : ℕ) (E : ℕ → Set (Config d)) : Prop where
  lt : 4 * (A + 4) < K
  measurableSet : ∀ m, MeasurableSet (E m)
  tendsto : Tendsto (fun m => percolation d p (E m)) atTop (𝓝 1)
  rep : ∀ᵐ ω ∂percolation d p, ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
    ∀ i : Fin d, (i : ℕ) = 1 → ∀ S : Finset (Site d), (S : Set (Site d)) ⊆ infiniteCluster ω →
      ∀ f : S → ℤ, ∑ x, f x = 0 → (∑ x, (f x : ℝ) * Φ x i = 0 ↔ f ∈ compactLattice ω S)
  split : ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (Z : Finset (Site d)), IsRow Z (K * m) →
    (∀ z ∈ Z, shiftConfig z ω ∈ E m) →
    ∀ f : Z.biUnion (fun z => cubeSites ω z (m + 1)) → ℤ,
      f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)) →
      ∀ z (hz : z ∈ Z), (fun x : cubeSites ω z (m + 1) => f ⟨x, Finset.mem_biUnion.2 ⟨z, hz, x.2⟩⟩)
        ∈ localLattice ω z m A

/-- **The claim (median).** Along a strictly increasing sequence of radii `m_j`, the potential
`v_{D_m}(r)` of the phase `r`, Haar distributed on `𝒯(S_m)` with `S_m = V ∩ Q_{m+1}(0)`, is within
`η m²` of `lam τ_{D_m}` on `D_m = V ∩ B_m(0)` with annealed probability tending to one, for every
`η > 0`. -/
def MedianLimit (d : ℕ) (p : unitInterval) (lam : ℝ) : Prop :=
  ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ η : ℝ, 0 < η →
    Tendsto (fun j => annealedProb (d := d) p (fun ω => cubeSites ω 0 (ms j + 1))
      (fun ω => testEvent ω 0 (ms j) lam η)) atTop (𝓝 0)

/-- **Proposition `test`.** Fix the data of Section 3.3: a centre `X₀`, a radius `ρ > 0`, a
harmonic quadratic `P`, the numbers `t` and `lam`, and `α, ζ, η, C > 0`. For all small `q > 0`,
then all large integers `m`, then every `c_* > 0`, almost surely the following holds for every
coordinate lift `Φ` and all large `n`, with `R = n^{1/d}`. There is no set `Z` of at least `α R^d`
cluster sites `z`, with `B_{C_A m}(z) ⊆ B_{R ρ}(R X₀)`, carrying slopes `b_z` such that the Haar
probability of `B_z(η / 2)` on the local group `𝒯_z` is at most `q`, `b_z ∈ ζ m ℤ^d`,
`|b_z| ≤ C R`, `|b_z - b_y| ≤ C (|z - y| + m)` on `Z`, `|a_z| ≥ c_* R`, and the actual phase
`r_z` lies in `B_z(η)`. -/
def PropTest (d : ℕ) (p : unitInterval) (κ : ℝ) (A : ℕ) : Prop :=
  ∀ (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ), 0 < ρ → IsHarmonicQuadratic P →
  ∀ (t lam α ζ η C : ℝ), 0 < α → 0 < ζ → 0 < η → 0 < C →
  ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    ∀ cstar : ℝ, 0 < cstar → ∀ᵐ ω ∂percolation d p,
      ∀ Φ : Site d → Space d, IsCoordinateLift ω 0 Φ →
      ∀ᶠ n : ℕ in atTop, ¬ ∃ (Z : Finset (Site d)) (b : Site d → Space d),
        α * scale d n ^ d ≤ Z.card ∧ ∀ z ∈ Z,
          z ∈ infiniteCluster ω ∧
          dist (toEuclidean z) (scale d n • X₀) + torsionRadius d A * m ≤ scale d n * ρ ∧
          localHaar ω z m A (testEvent ω z m lam (η / 2)) ≤ ENNReal.ofReal q ∧
          (∃ k : Site d, b z = (ζ * m) • toEuclidean k) ∧
          ‖b z‖ ≤ C * scale d n ∧
          (∀ y ∈ Z, ‖b z - b y‖ ≤ C * (dist (toEuclidean z) (toEuclidean y) + m)) ∧
          cstar * scale d n ≤ ‖testSlope κ X₀ ρ P t (scale d n) z (b z)‖ ∧
          testPhase ω (tangentSolution ω X₀ ρ P t (scale d n)) Φ t A m z (b z) ∈
            testEvent ω z m lam η

end SandpileBall
