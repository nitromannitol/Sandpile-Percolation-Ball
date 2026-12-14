import SandpilePercolationBall.Percolation.FiniteEnergy

/-!
# Local events with disjoint supports

Under bond percolation, events that depend on pairwise disjoint sets of bonds are independent:
the probability that finitely many of them occur simultaneously is the product of their
probabilities. This file records this product formula together with the bond sets
`bondsNear z r` used to express that an event is determined by the bonds near a site `z`. Two
such sets are disjoint when their centres are further apart than twice the radius, in some
coordinate.

## Main definitions

* `bondsNear z r`: the bonds whose base point lies within sup-distance `r` of the site `z`.

## Main statements

* `disjoint_bondsNear`: bond sets near sites at distance more than `2 r` are disjoint.
* `dependsOn_biInter`: a finite intersection of events depending on the sets `S i` depends on
  the union of these sets.
* `measure_biInter_eq_prod_of_dependsOn`: the product formula for finitely many measurable
  events depending on pairwise disjoint sets of bonds.
-/

open MeasureTheory ProbabilityTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Bonds near a site -/

/-- The bonds whose base point lies within sup-distance `r` of the site `z`. -/
def bondsNear (z : Site d) (r : ℝ) : Set (Bond d) := {b | ∀ i, |(b.1 i : ℝ) - z i| ≤ r}

theorem mem_bondsNear {z : Site d} {r : ℝ} {b : Bond d} :
    b ∈ bondsNear z r ↔ ∀ i, |(b.1 i : ℝ) - z i| ≤ r := Iff.rfl

theorem bondsNear_mono {z : Site d} {r r' : ℝ} (h : r ≤ r') : bondsNear z r ⊆ bondsNear z r' :=
  fun _ hb i => (hb i).trans h

/-- Bond sets near two sites are disjoint when some coordinate of the two sites differs by more
than twice the radius. -/
theorem disjoint_bondsNear {z z' : Site d} {r : ℝ} {i : Fin d}
    (h : 2 * r < |(z i : ℝ) - z' i|) : Disjoint (bondsNear z r) (bondsNear z' r) := by
  refine Set.disjoint_left.2 fun b hb hb' => ?_
  have h₁ := hb i
  have h₂ := hb' i
  have h₃ := abs_sub_le (z i : ℝ) (b.1 i) (z' i)
  rw [abs_sub_comm] at h₁
  linarith

/-! ### Products of probabilities -/

/-- A finite intersection of events, the `i`-th of which depends on the bonds of `S i`, depends
on the bonds of the union of the sets `S i`. -/
theorem dependsOn_biInter {ι : Type*} (I : Finset ι) {E : ι → Set (Config d)}
    {S : ι → Set (Bond d)} (hES : ∀ i ∈ I, DependsOn (· ∈ E i) (S i)) :
    DependsOn (· ∈ ⋂ i ∈ I, E i) (⋃ i ∈ I, S i) := by
  intro ω ω' h
  refine propext ?_
  simp only [Set.mem_iInter]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hω : ∀ b ∈ S i, ω b = ω' b := fun b hb => h b (Set.mem_biUnion hi hb)
  exact (hES i hi hω).to_iff

/-- **Product formula.** Under bond percolation, the probability that finitely many measurable
events depending on pairwise disjoint sets of bonds all occur is the product of their
probabilities. -/
theorem measure_biInter_eq_prod_of_dependsOn (p : unitInterval) {ι : Type*} (I : Finset ι)
    {E : ι → Set (Config d)} {S : ι → Set (Bond d)} (hE : ∀ i ∈ I, MeasurableSet (E i))
    (hES : ∀ i ∈ I, DependsOn (· ∈ E i) (S i)) (hS : (I : Set ι).PairwiseDisjoint S) :
    percolation d p (⋂ i ∈ I, E i) = ∏ i ∈ I, percolation d p (E i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    have hE' : ∀ i ∈ I, MeasurableSet (E i) := fun i hi => hE i (Finset.mem_insert_of_mem hi)
    have hES' : ∀ i ∈ I, DependsOn (· ∈ E i) (S i) :=
      fun i hi => hES i (Finset.mem_insert_of_mem hi)
    have hS' : (I : Set ι).PairwiseDisjoint S :=
      hS.subset (by simp only [Finset.coe_insert]; exact Set.subset_insert a I)
    have hdisj : Disjoint (S a) (⋃ i ∈ I, S i) := by
      refine Set.disjoint_iUnion₂_right.2 fun i hi => ?_
      refine hS (Finset.mem_coe.2 (Finset.mem_insert_self a I))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hi)) ?_
      rintro rfl
      exact ha hi
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      measure_inter_eq_mul_of_dependsOn p (hE a (Finset.mem_insert_self a I))
        (Finset.measurableSet_biInter I hE') (hES a (Finset.mem_insert_self a I))
        (dependsOn_biInter I hES') hdisj, ih hE' hES' hS']

end SandpileBall
