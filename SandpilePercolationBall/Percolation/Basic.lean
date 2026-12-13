import SandpilePercolationBall.Lattice.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Bond percolation on `ℤ^d`

A configuration assigns to each bond the value `true` (open) or `false` (closed). Bond
percolation with parameter `p` is the product of Bernoulli measures giving mass `p` to `true`.

## Main definitions

* `Config d`: bond configurations.
* `openGraph ω`: the graph on `ℤ^d` whose edges are the open bonds of `ω`.
* `degree ω x`: the number of open bonds at `x`.
* `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`, the sum over open bonds at `x`.
* `cluster ω x`, `infiniteCluster ω`: the open cluster of `x` and the set of sites whose open
  cluster is infinite.
* `percolation d p`: the law of bond percolation.
* `percolationProbability d p = ℙ_p(0 ∈ infiniteCluster)` and `criticalProbability d`.
-/

open MeasureTheory ProbabilityTheory

namespace SandpileBall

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

/-- The graph Laplacian of the open bonds, `laplacian ω h x = ∑_{y ∼ x} (h x - h y)`.
Each open bond at `x` contributes once: the bond `(x, i)` joins `x` to `x + eᵢ`, and the bond
`(x - eᵢ, i)` joins `x` to `x - eᵢ`. -/
def laplacian {G : Type*} [AddCommGroup G] (ω : Config d) (h : Site d → G) (x : Site d) : G :=
  ∑ i : Fin d,
    ((if ω (x, i) then h x - h (x + unitVec i) else 0) +
      (if ω (x - unitVec i, i) then h x - h (x - unitVec i) else 0))

/-- The open cluster of `x`: all sites joined to `x` by a path of open bonds. -/
def cluster (ω : Config d) (x : Site d) : Set (Site d) := {y | (openGraph ω).Reachable x y}

/-- The sites whose open cluster is infinite. Almost surely in the supercritical regime there is
exactly one infinite cluster, so this is *the* infinite cluster. -/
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

end SandpileBall
