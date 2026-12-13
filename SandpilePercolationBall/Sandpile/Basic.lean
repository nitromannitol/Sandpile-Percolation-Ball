import SandpilePercolationBall.Percolation.Basic

/-!
# The Abelian sandpile on the infinite cluster

Grains sit on the sites of the infinite cluster `V = infiniteCluster ω`. A site `x ∈ V` carrying
at least `degree ω x` grains may *fire*: it sends one grain along each open bond at `x`. Firing
`x` changes a configuration `η` into `η - laplacian ω (indicator of x)`.

A finite list of sites is a *legal firing sequence* from `η` when each firing is legal in the
configuration produced by the earlier ones. If the final configuration is stable on `V`, the
number of times each site fires is an *odometer* of `η`.

## Main definitions

* `fire ω x η`: the configuration after firing `x`.
* `IsLegalSequence ω η xs`: every firing of `xs` is legal in turn.
* `firingCount xs x`: the number of times `x` occurs in `xs`.
* `IsOdometer ω o n u`: `u` counts the firings of a legal sequence that starts from `n` grains at
  `o` and ends with a configuration that is stable on `V`.
* `heights ω o n u = n δ_o - laplacian ω u`: the final heights.
-/

namespace SandpileBall

variable {d : ℕ}

/-- The point mass `n δ_o`, as an integer-valued function. -/
def pointMass (o : Site d) (n : ℕ) : Site d → ℤ := fun x => if x = o then (n : ℤ) else 0

/-- The configuration obtained from `η` by firing `x` once. -/
def fire (ω : Config d) (x : Site d) (η : Site d → ℤ) : Site d → ℤ :=
  η - laplacian ω (fun y => if y = x then (1 : ℤ) else 0)

/-- A firing at `x` is legal in `η` when `x` lies in the infinite cluster and carries at least
its degree in grains. -/
def CanFire (ω : Config d) (η : Site d → ℤ) (x : Site d) : Prop :=
  x ∈ infiniteCluster ω ∧ (degree ω x : ℤ) ≤ η x

/-- `IsLegalSequence ω η xs` holds when the sites of `xs` may be fired in order starting
from `η`, each firing being legal in the configuration produced by the previous ones. -/
def IsLegalSequence (ω : Config d) : (Site d → ℤ) → List (Site d) → Prop
  | _, [] => True
  | η, x :: xs => CanFire ω η x ∧ IsLegalSequence ω (fire ω x η) xs

/-- The number of firings at each site in a list of firings. -/
def firingCount (xs : List (Site d)) (x : Site d) : ℕ := xs.count x

/-- A configuration is stable on the infinite cluster when every site there carries fewer
grains than its degree. -/
def IsStable (ω : Config d) (η : Site d → ℤ) : Prop :=
  ∀ x ∈ infiniteCluster ω, η x < degree ω x

/-- `u` is an odometer of the sandpile started from `n` grains at `o`: it counts the firings
of a legal firing sequence whose final configuration `n δ_o - laplacian ω u` is stable on the
infinite cluster. -/
def IsOdometer (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Prop :=
  ∃ xs : List (Site d), IsLegalSequence ω (pointMass o n) xs ∧
    IsStable ω (pointMass o n - laplacian ω (fun x => (firingCount xs x : ℤ))) ∧
    u = firingCount xs

/-- The final heights `s = n δ_o - laplacian ω u` of the sandpile with odometer `u`. -/
def heights (ω : Config d) (o : Site d) (n : ℕ) (u : Site d → ℕ) : Site d → ℤ :=
  pointMass o n - laplacian ω (fun x => (u x : ℤ))

end SandpileBall
