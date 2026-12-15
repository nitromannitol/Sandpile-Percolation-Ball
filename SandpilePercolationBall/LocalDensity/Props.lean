import SandpilePercolationBall.LocalDensity.TaylorPoint
import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.Lifts.LiftCoordinate
import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.Continuum.LatticeCompactnessCount
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The propositions behind the local density theorem

The local density theorem, Theorem 3.3, is deduced from the following statements.

* `RowProperty d p A K E`: a form of Propositions 3.4 and 3.5.
* `MedianLimit d p lam`: a form of (5.3) in Proposition 5.4.
* `PropTest d p κ A`: a form of Proposition 3.6 along the radii `R = n^{1/d}`.

The file also defines the objects of Section 3.4 which enter Proposition 3.6: the vertices of `V`
in a Euclidean ball (`clusterBallAt`), Dirichlet problems (`dirichletSolution`), the solution `H`
(`tangentSolution`), the torsion function on `B_{C_A m}(z)` with `C_A = 4 d (A + 2)`
(`localTorsion`), the polynomial `P_t` (`paraboloid`), the function `r_z` (`testPhase`) and the
vector `R ∇P_t(z / R) + b` (`testSlope`).
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### Vertices of the cluster in a Euclidean ball -/

theorem finite_setOf_dist_toEuclidean_lt (c : Space d) (r : ℝ) :
    {x : Site d | dist (toEuclidean x) c < r}.Finite := by
  refine (finite_setOf_dist_toEuclidean_le 0 (r + ‖c‖)).subset fun x hx => ?_
  have hx : dist (toEuclidean x) c < r := hx
  have h := dist_triangle (toEuclidean x) c 0
  simp only [dist_zero_right] at h
  rw [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
  linarith

/-- The vertices of the infinite cluster at Euclidean distance less than `r` from the point `c`. -/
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

/-- The solution of `-Δ u = f` on `D` with `u = g` off `D`: the function `g` plus the potential,
with zero values off `D`, of `f + Δ g`. -/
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

/-- **Characterization of the Dirichlet solution.** A function equal to `g` off `D` with
`-Δ u = f` on `D` is the Dirichlet solution. -/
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

/-! ### The objects of Section 3.4 -/

/-- The function `H`: on the vertices of `V` in `B_{R ρ}(R X₀)` it solves `-Δ H = t`, and off them
it equals `R² P(x / R)`. -/
noncomputable def tangentSolution (ω : Config d) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ)
    (t R : ℝ) : Site d → ℝ :=
  dirichletSolution ω (clusterBallAt ω (R • X₀) (R * ρ)) (fun _ => t)
    fun x => R ^ 2 * P (R⁻¹ • toEuclidean x)

/-- The radius factor `C_A = 4 d (A + 2)` of the torsion function. -/
def torsionRadius (d A : ℕ) : ℕ := 4 * d * (A + 2)

/-- The torsion function of the vertices of `V` in `B_{C_A m}(z)`. -/
noncomputable def localTorsion (ω : Config d) (A m : ℕ) (z : Site d) : Site d → ℝ :=
  torsion ω (clusterBall ω z (torsionRadius d A * m))

/-- The polynomial `P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`. -/
noncomputable def paraboloid (κ : ℝ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t : ℝ)
    (X : Space d) : ℝ :=
  P X + t * (ρ ^ 2 - ‖X - X₀‖ ^ 2) / (2 * d * κ)

/-- The vector `R ∇P_t(z / R) + b`. -/
noncomputable def testSlope (κ : ℝ) (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t R : ℝ)
    (z : Site d) (b : Space d) : Space d :=
  R • gradient (paraboloid κ X₀ ρ P t) (R⁻¹ • toEuclidean z) + b

/-- The function `r_z = {-H - b · Φ + t τ}` on `S_z = V ∩ Q_{m+1}(z)`, with `τ` the torsion
function `localTorsion`. It is `r_z(b)` of Section 3.4 with the harmonic coordinates `Φ` in
place of `Ψ`. -/
noncomputable def testPhase (ω : Config d) (H : Site d → ℝ) (Φ : Site d → Space d) (t : ℝ)
    (A m : ℕ) (z : Site d) (b : Space d) : cubeSites ω z (m + 1) → UnitAddCircle :=
  fun x => ((-H x - inner ℝ b (Φ x) + t * localTorsion ω A m z x : ℝ) : UnitAddCircle)

/-! ### The propositions -/

/-- **A form of Propositions 3.4 and 3.5.** `A` and `K` are the integers and `E m` the events of
Proposition 3.5, and `E_m(z)` is `shiftConfig z ω ∈ E m`. The field `rep` says that almost surely
a neutral integer charge `f` on `V` has a compact potential if and only if `⟨f, Φ_2⟩ = 0`. The
field `split` says that almost surely, on every row with mutual distances at least `K m` where the
events `E_m(z)` hold, an integer charge with a compact potential supported in the union of the sets
`S_z` restricts on each `S_z` to `-Δ w_z` with `w_z` supported in `Q_{A m}(z)`. -/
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

/-- **A form of (5.3).** Along a strictly increasing sequence of radii `m_j`, the function
`v_{D_m}(r)`, where `r` has the Haar law on `L(S_m)^⊥` and `S_m = V ∩ Q_{m+1}(0)`, is within
`η m²` of `lam τ_{D_m}` on `D_m = V ∩ B_m(0)` with probability, over the bonds and `r`, tending to
one, for every `η > 0`. -/
def MedianLimit (d : ℕ) (p : unitInterval) (lam : ℝ) : Prop :=
  ∃ ms : ℕ → ℕ, StrictMono ms ∧ ∀ η : ℝ, 0 < η →
    Tendsto (fun j => annealedProb (d := d) p (fun ω => cubeSites ω 0 (ms j + 1))
      (fun ω => testEvent ω 0 (ms j) lam η)) atTop (𝓝 0)

/-- **A form of Proposition 3.6.** Fix a center `X₀`, a radius `ρ > 0`, a harmonic quadratic `P`,
numbers `t` and `lam`, and `α, ζ, η, C > 0`. For all small `q > 0`, then all large integers `m`,
then every `c_* > 0`, almost surely the following holds for all harmonic coordinates `Φ` and all
large `n`, with `R = n^{1/d}`. There is no set `Z` of at least `α R^d` vertices `z` of `V`, with
`B_{C_A m}(z) ⊆ B_{R ρ}(R X₀)`, and vectors `b_z` satisfying (3.4): the Haar measure of
`B_z(η / 2)` is at most `q`, `b_z ∈ ζ m ℤ^d`, `|b_z| ≤ C R`, `|b_z - b_y| ≤ C (|z - y| + m)` on
`Z`, `|R ∇P_t(z / R) + b_z| ≥ c_* R`, and `r_z` lies in `B_z(η)`. -/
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
