import Mathlib

/-!
# The sandpile on `ℤ^d`: comparator challenge

Theorem 1.2 of the paper along subsequences, `SandpileBall.sandpileZdStatement` in
`SandpilePercolationBall/Zd/Theorem.lean`, and Theorem 1.2, `SandpileBall.sandpileZdWholeStatement`
in `SandpilePercolationBall/Zd/WholeSequence.lean`, restated in a file that imports only Mathlib.
The definitions that the statements use are copied from the library, with the same bodies, between
the markers `VOCABULARY-BEGIN` and `VOCABULARY-END`; `SolutionBasic.lean` holds the same text. The
proofs of the two theorems are the two intentional `sorry`s.
-/

open Filter Topology

namespace SandpileBallAudit
namespace Zd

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

/-- Minus the graph Laplacian of the open bonds, `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`. -/
def laplacian {G : Type*} [AddCommGroup G] (ω : Config d) (h : Site d → G) (x : Site d) : G :=
  ∑ i : Fin d,
    ((if ω (x, i) then h x - h (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0))

/-- The open cluster of `x`: all sites joined to `x` by a path of open bonds. -/
def cluster (ω : Config d) (x : Site d) : Set (Site d) := {y | (openGraph ω).Reachable x y}

/-- The sites whose open cluster is infinite. -/
def infiniteCluster (ω : Config d) : Set (Site d) := {x | (cluster ω x).Infinite}

end Percolation

/-! ## The full lattice (`SandpilePercolationBall/Walk/FullLattice.lean`) -/

/-- The configuration in which every bond is open. -/
def allOpen (d : ℕ) : Config d := fun _ => true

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

/-! ## Notation of the theorem (`SandpilePercolationBall/Main/Statement.lean`) -/

section Statement

variable {d : ℕ}

/-- The length scale `R = n^{1/d}` of the sandpile with `n` grains. -/
noncomputable def scale (d n : ℕ) : ℝ := (n : ℝ) ^ ((1 : ℝ) / d)

/-- The scaled position `X_x = (x - o) / R` of a site. -/
noncomputable def scaledPosition (d : ℕ) (o : Site d) (n : ℕ) (x : Site d) : Space d :=
  (scale d n)⁻¹ • (toEuclidean x - toEuclidean o)

end Statement

/-! ## Limits and poles on `ℤ^d` (`SandpilePercolationBall/Zd/Statement.lean`) -/

/-- At the rescaled lattice points, `R⁻² u_{N k}` converges to `U` uniformly on every compact set
that avoids the origin. For `U` continuous off the origin, this is locally uniform convergence off
the origin; without continuity it says nothing about `U` away from those points. -/
def IsOdometerLimitZd (d : ℕ) (u : ℕ → Site d → ℕ) (N : ℕ → ℕ) (U : Space d → ℝ) : Prop :=
  ∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, ∀ x : Site d, scaledPosition d 0 (N k) x ∈ K →
      |(u (N k) x : ℝ) / scale d (N k) ^ 2 - U (scaledPosition d 0 (N k) x)| < ε

/-- Near the point `r s e_i`, `U` is `(2d-1) t_+² / 2` in the depth `t = r - s X_i`. -/
def HasFlatPole (d : ℕ) (U : Space d → ℝ) (r ε : ℝ) (i : Fin d) (s : ℝ) : Prop :=
  ∀ X : Space d, |r - s * X i| < ε → (∀ j, j ≠ i → |X j| < ε) →
    U X = (2 * d - 1) * max (r - s * X i) 0 ^ 2 / 2
-- VOCABULARY-END

/-- **Theorem 1.2, along subsequences.** Every subsequence of the rescaled odometer functions of the
sandpile on `ℤ^d` has a further subsequence converging locally uniformly off the origin, and every
such limit has flat boundary at the `2d` poles and is therefore not a Euclidean ball. -/
theorem sandpile_zd (d : ℕ) (hd : 2 ≤ d) :
    -- the sandpile started from `n` grains at the origin stabilizes
    (∀ n : ℕ, ∃ u : Site d → ℕ, IsOdometer (allOpen d) 0 n u) ∧
    ∀ u : ℕ → Site d → ℕ, (∀ n, IsOdometer (allOpen d) 0 n (u n)) →
      -- every subsequence has a further subsequence along which the odometers converge
      (∀ ψ : ℕ → ℕ, StrictMono ψ →
        ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ U : Space d → ℝ, ContinuousOn U {0}ᶜ ∧
          IsOdometerLimitZd d u (ψ ∘ ψ') U) ∧
      -- along every such subsequence
      (∀ N : ℕ → ℕ, StrictMono N → ∀ U : Space d → ℝ, ContinuousOn U {0}ᶜ →
        IsOdometerLimitZd d u N U →
        ∃ r : ℝ, 0 < r ∧ IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) ''
            closure {X | 0 < U X}) r ∧
          -- the rescaled toppled vertices and vertices with grains converge to `K`
          Tendsto (fun k => Metric.hausdorffEDist
              (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (closure {X | 0 < U X}))
            atTop (𝓝 0) ∧
          Tendsto (fun k => Metric.hausdorffEDist
              (scaledPosition d 0 (N k) '' {x | 0 < heights (allOpen d) 0 (N k) (u (N k)) x})
              (closure {X | 0 < U X}))
            atTop (𝓝 0) ∧
          -- flat boundary at the `2d` poles
          (∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d, HasFlatPole d U r ε i 1 ∧ HasFlatPole d U r ε i (-1)) ∧
          -- so the limit shape is not a Euclidean ball
          ∀ (c : Space d) (b : ℝ), closure {X | 0 < U X} ≠ Metric.closedBall c b) ∧
      -- no subsequence of the rescaled toppled sets converges to a closed Euclidean ball
      ∀ N : ℕ → ℕ, StrictMono N → ∀ (c : Space d) (b : ℝ),
        ¬ Tendsto (fun k => Metric.hausdorffEDist
            (scaledPosition d 0 (N k) '' {x | 0 < u (N k) x}) (Metric.closedBall c b))
          atTop (𝓝 0) := by
  sorry

/-- **Theorem 1.2.** The rescaled odometer functions of the sandpile on `ℤ^d` converge, uniformly on
`{|X| ≥ ε}` for every `ε > 0`, to a function continuous off the origin, whose limit shape has flat
boundary at the `2d` poles and is therefore not a Euclidean ball. -/
theorem sandpile_zd_whole (d : ℕ) (hd : 2 ≤ d) :
    -- the sandpile started from `n` grains at the origin stabilizes
    (∀ n : ℕ, ∃ u : Site d → ℕ, IsOdometer (allOpen d) 0 n u) ∧
    ∀ u : ℕ → Site d → ℕ, (∀ n, IsOdometer (allOpen d) 0 n (u n)) →
      ∃ U : Space d → ℝ, ContinuousOn U {0}ᶜ ∧
        -- the rescaled odometers converge to `U`, uniformly on `{|X| ≥ ε}`
        (∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x : Site d,
          ε ≤ ‖scaledPosition d 0 n x‖ →
            |(u n x : ℝ) / scale d n ^ 2 - U (scaledPosition d 0 n x)| < δ) ∧
        ∃ r : ℝ, 0 < r ∧ IsGreatest ((fun X : Space d => X ⟨0, by omega⟩) ''
            closure {X | 0 < U X}) r ∧
          -- the rescaled toppled vertices and vertices with grains converge to `K`
          Tendsto (fun n => Metric.hausdorffEDist
              (scaledPosition d 0 n '' {x | 0 < u n x}) (closure {X | 0 < U X}))
            atTop (𝓝 0) ∧
          Tendsto (fun n => Metric.hausdorffEDist
              (scaledPosition d 0 n '' {x | 0 < heights (allOpen d) 0 n (u n) x})
              (closure {X | 0 < U X}))
            atTop (𝓝 0) ∧
          -- flat boundary at the `2d` poles
          (∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin d, HasFlatPole d U r ε i 1 ∧ HasFlatPole d U r ε i (-1)) ∧
          -- so the limit shape is not a Euclidean ball
          ∀ (c : Space d) (b : ℝ), closure {X | 0 < U X} ≠ Metric.closedBall c b := by
  sorry

end Zd
end SandpileBallAudit
