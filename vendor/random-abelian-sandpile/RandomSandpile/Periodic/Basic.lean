/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Basic.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import SandpilePercolationBall.Lattice.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected


open SandpileBall

/-!
# Periodic directed graphs and their sandpiles

A `ℤ^d`-periodic directed multigraph has vertices `ℤ^d × F` for a finite set `F` of types, and a
finite set `A` of arrow labels: the label `a` gives the arrows `(k, src a) → (k + shift a, tgt a)`
for every `k ∈ ℤ^d`. Repeated arrows and loops are allowed.

The class of graphs considered is given by three hypotheses: the graph is connected when directions
are forgotten (`IsConnected`), at each type the numbers of incoming and outgoing arrows agree
(`IsBalanced`), and the shifts sum to zero (`HasZeroDrift`).

A vertex of type `i` topples when it has at least `D_i` grains, the number of arrows leaving it,
and sends one grain along each of them; a loop returns its grain. The odometer function counts the
topplings of a legal sequence that ends in a stable configuration. The operator used for the
heights is the incoming Laplacian `L q (x) = ∑_{y → x} (q y - q x)`.
-/

namespace RandomSandpile

/-- A `ℤ^d`-periodic directed multigraph with types `F` and arrow labels `A`: the label `a` gives
the arrows `(k, src a) → (k + shift a, tgt a)` for every `k ∈ ℤ^d`. -/
structure PeriodicGraph (d : ℕ) (F A : Type*) where
  /-- The type at which the arrows with this label start. -/
  src : A → F
  /-- The type at which the arrows with this label end. -/
  tgt : A → F
  /-- The displacement of the arrows with this label. -/
  shift : A → Site d

namespace PeriodicGraph

variable {d : ℕ} {F A : Type*} [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

/-- The number `D_i` of arrows leaving a vertex of type `i`. -/
def outDeg (i : F) : ℕ := (Finset.univ.filter fun a => G.src a = i).card

/-- The number of arrows entering a vertex of type `i`. -/
def inDeg (i : F) : ℕ := (Finset.univ.filter fun a => G.tgt a = i).card

/-- The incoming Laplacian `L q (x) = ∑_{y → x} (q y - q x)`, each arrow counted once. -/
def laplacian {M : Type*} [AddCommGroup M] (q : Site d × F → M) (x : Site d × F) : M :=
  ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = x.2), (q (x.1 - G.shift a, G.src a) - q x)

/-- The graph on `ℤ^d × F` obtained by forgetting the directions of the arrows (and the loops). -/
def undirected : SimpleGraph (Site d × F) :=
  SimpleGraph.fromRel fun x y => ∃ a, G.src a = x.2 ∧ G.tgt a = y.2 ∧ y.1 = x.1 + G.shift a

/-- The graph is connected when directions are forgotten. -/
def IsConnected : Prop := G.undirected.Connected

/-- At each type the numbers of incoming and outgoing arrows agree. -/
def IsBalanced : Prop := ∀ i, G.inDeg i = G.outDeg i

/-- The shifts of the arrow labels sum to zero. -/
def HasZeroDrift : Prop := ∑ a, G.shift a = 0

/-- The number of arrows from `x` to `y`. -/
def arrowCount (x y : Site d × F) : ℕ :=
  (Finset.univ.filter fun a => G.src a = x.2 ∧ G.tgt a = y.2 ∧ y.1 = x.1 + G.shift a).card

/-- Toppling `x`: it loses `D_i` grains, and each arrow leaving it carries one grain to its end. -/
def fire (x : Site d × F) (η : Site d × F → ℤ) : Site d × F → ℤ :=
  fun y => η y - (if y = x then (G.outDeg x.2 : ℤ) else 0) + G.arrowCount x y

/-- A vertex can topple when it has at least as many grains as arrows leaving it. -/
def CanFire (η : Site d × F → ℤ) (x : Site d × F) : Prop := (G.outDeg x.2 : ℤ) ≤ η x

/-- A legal sequence of topplings from the configuration `η`. -/
def IsLegalSequence (G : PeriodicGraph d F A) : (Site d × F → ℤ) → List (Site d × F) → Prop
  | _, [] => True
  | η, x :: xs => G.CanFire η x ∧ G.IsLegalSequence (G.fire x η) xs

/-- A configuration is stable when no vertex can topple. -/
def IsStable (η : Site d × F → ℤ) : Prop := ∀ x, η x < G.outDeg x.2

omit [Fintype A] in
/-- `n` grains at the source `o`. -/
def pointMass (o : Site d × F) (n : ℕ) : Site d × F → ℤ :=
  fun x => if x = o then (n : ℤ) else 0

/-- The configuration after the topplings of the list `xs` from `η`. -/
def fireList (G : PeriodicGraph d F A) : List (Site d × F) → (Site d × F → ℤ) → Site d × F → ℤ
  | [], η => η
  | x :: xs, η => G.fireList xs (G.fire x η)

/-- `u` is the odometer function of `n` grains at `o`: it counts the topplings of a legal
sequence that ends in a stable configuration. -/
def IsOdometer (o : Site d × F) (n : ℕ) (u : Site d × F → ℕ) : Prop :=
  ∃ xs : List (Site d × F), G.IsLegalSequence (pointMass o n) xs ∧
    G.IsStable (G.fireList xs (pointMass o n)) ∧ u = fun x => xs.count x

/-- The final heights `η_n = n δ_o + L u` of an odometer function `u`. -/
def heights (o : Site d × F) (n : ℕ) (u : Site d × F → ℕ) :
    Site d × F → ℤ :=
  pointMass o n + G.laplacian (fun x => (u x : ℤ))

end PeriodicGraph

end RandomSandpile
