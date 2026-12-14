import SandpilePercolationBall.LocalDensity.AssemblyMeasurable
import SandpilePercolationBall.LocalDensity.Props

/-!
# Measurability of the Dirichlet solutions

For a finite set `D` of sites, the Dirichlet solution `u = dirichletSolution ω D f g`, equal to
`g` off `D` with `L u = f` on `D`, is `g` plus the killed potential of `f - L g` on `D`. The
killed potential is defined by a choice among the functions vanishing off `D` whose Laplacian is
a given function on `D`; this property only reads the Laplacian at the sites of `D`, hence only
the states of the bonds `bondsAt D` at these sites. So `u` only depends on these finitely many
bonds, and `ω ↦ u(x)` is measurable.

The cluster sites `clusterBallAt ω c r` of the Euclidean ball of radius `r` about a point `c` take
countably many values on measurable events. Hence the tangent solution `H`, the Dirichlet
solution on the cluster sites of `B_{R ρ}(R X₀)`, is also measurable in `ω`.

## Main statements

* `dirichletSolution_congr_config`: locality of the Dirichlet solution in the configuration.
* `measurable_dirichletSolution`: measurability of the Dirichlet solution on a fixed set.
* `measurableSet_clusterBallAt_eq`: the event `{clusterBallAt ω c r = D}` is measurable.
* `measurable_tangentSolution`: measurability of the tangent solution.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

open Classical in
/-- A function defined by a choice among the functions with a given property only depends on
the property. -/
private theorem dite_choose_congr_of_iff {P Q : (Site d → ℝ) → Prop} (h : ∀ u, P u ↔ Q u) :
    (if hP : ∃ u, P u then hP.choose else 0) = if hQ : ∃ u, Q u then hQ.choose else 0 := by
  obtain rfl : P = Q := funext fun u => propext (h u)
  rfl

/-- **Locality of the Dirichlet solution.** It only depends on the bonds at the sites of `D`. -/
theorem dirichletSolution_congr_config {ω ω' : Config d} {D : Finset (Site d)}
    (hω : ∀ b ∈ bondsAt D, ω b = ω' b) (f g : Site d → ℝ) :
    dirichletSolution ω D f g = dirichletSolution ω' D f g := by
  have hL : ∀ u : Site d → ℝ, ∀ x ∈ D, laplacian ω u x = laplacian ω' u x :=
    fun u x hx => laplacian_congr_config u (eq_and_eq_of_forall_bondsAt hω hx)
  unfold dirichletSolution
  congr 1
  exact dite_choose_congr_of_iff fun u => and_congr_right fun _ => forall₂_congr fun x hx => by
    rw [Pi.sub_apply, Pi.sub_apply, hL u x hx, hL g x hx]

/-- **Measurability of the Dirichlet solution** on a fixed finite set `D`. -/
theorem measurable_dirichletSolution (D : Finset (Site d)) (f g : Site d → ℝ) (x : Site d) :
    Measurable fun ω : Config d => dirichletSolution ω D f g x :=
  measurable_of_dependsOn (S := bondsAt D) fun _ _ h => by
    rw [dirichletSolution_congr_config h]

/-- For a fixed finite set `D`, the event that the cluster sites of the Euclidean ball of radius
`r` about `c` form the set `D` is measurable. -/
theorem measurableSet_clusterBallAt_eq (c : Space d) (r : ℝ) (D : Finset (Site d)) :
    MeasurableSet {ω : Config d | clusterBallAt ω c r = D} := by
  simp only [Finset.ext_iff, mem_clusterBallAt]
  exact Measurable.setOf (Measurable.forall fun x =>
    (measurable_const.and (measurable_mem_infiniteCluster x)).iff measurable_const)

/-- **Measurability of the tangent solution** `H` at a fixed site. -/
theorem measurable_tangentSolution (X₀ : Space d) (ρ : ℝ) (P : Space d → ℝ) (t R : ℝ)
    (x : Site d) : Measurable fun ω : Config d => tangentSolution ω X₀ ρ P t R x :=
  measurable_apply_of_measurableSet_fiber (key := fun ω => clusterBallAt ω (R • X₀) (R * ρ))
    (F := fun D ω => dirichletSolution ω D (fun _ => t)
      (fun y => R ^ 2 * P (R⁻¹ • toEuclidean y)) x)
    (measurableSet_clusterBallAt_eq _ _) fun D => measurable_dirichletSolution D _ _ x

end SandpileBall
