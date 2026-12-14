import SandpilePercolationBall.LocalDensity.MajorantMeasurable
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.LocalDensity.Anchor

/-!
# Joint measurability of the phase potential in the configuration and the phase

Let `D` be a finite set of sites. The phase potential `v_D(r) = phasePotential ω D r` is a
measurable function of the pair `(ω, r)` of a bond configuration and a phase. The proof follows
the one for a fixed configuration (`measurable_phasePotential`), the configuration now being a
variable:

* The Laplacian `L h (x)` at a site `x` reads the bonds `(x, i)` and `(x - eᵢ, i)` at `x`, each
  through a measurable event, so `(ω, a) ↦ L_ω (F a) (x)` is measurable for every measurable
  family `F`.
* The degree `degree ω y`, the adjacency `OpenAdj ω y` and the degrees `degreeIn ω E y` only
  read the bonds at `y`. Hence, for a fixed integer function `s`, stability and burnability of
  `s` on `D` are determined by the finitely many bonds at the sites of `D`, and form a measurable
  event.
* On the measurable event `D ⊆ C∞`, the integer part `k = v_D(r) - fracRep ∘ r` on `D` is
  characterized through the Laplacian of `fracRep ∘ r + k` (`phasePotential_eq_fracRep_add_iff`),
  which gives a measurable condition for each of the countably many candidates `k`. Off this
  event, `v_D(r) = fracRep ∘ r`.

Finally, the cluster ball `clusterBall ω z R` takes countably many values, on measurable events
(`measurableSet_clusterBall_eq`), so the phase potential of the cluster ball is also a measurable
function of `(ω, r)`.

## Main statements

* `measurable_laplacian_prod`: joint measurability of the Laplacian.
* `measurableSet_isStableOn_and_isBurnable`: stability and burnability of a fixed integer
  function on a finite set form a measurable event.
* `measurable_phasePotential_uncurry`: joint measurability of the phase potential.
* `measurable_phasePotential_clusterBall`: joint measurability of the phase potential of the
  cluster ball.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-- **Joint measurability of the Laplacian.** For a measurable family `F` of functions, the
Laplacian `L_ω (F a) (x)` is a measurable function of the pair `(ω, a)`. -/
theorem measurable_laplacian_prod {X G : Type*} [MeasurableSpace X] [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSub₂ G] {F : X → Site d → G}
    (hF : ∀ y, Measurable fun a => F a y) (x : Site d) :
    Measurable fun a : Config d × X => laplacian a.1 (F a.2) x := by
  have hb : ∀ b : Bond d, MeasurableSet {a : Config d × X | a.1 b = true} := fun b => by
    change MeasurableSet ((fun a : Config d × X => a.1 b) ⁻¹' {true})
    exact ((measurable_pi_apply b).comp measurable_fst) (measurableSet_singleton true)
  unfold laplacian
  refine Finset.measurable_sum _ fun i _ => Measurable.add ?_ ?_
  · exact Measurable.ite (hb _) (((hF x).sub (hF _)).comp measurable_snd) measurable_const
  · exact Measurable.ite (hb _) (((hF x).sub (hF _)).comp measurable_snd) measurable_const

/-! ### Stability and burnability only read the bonds at the sites of `D` -/

section Locality

variable {ω ω' : Config d} {y : Site d}

/-- The degree at `y` only depends on the bonds at `y`. -/
private theorem degree_eq_of_forall_bond_eq
    (h : ∀ i : Fin d, ω (y, i) = ω' (y, i) ∧ ω (y - unitVec i, i) = ω' (y - unitVec i, i)) :
    degree ω y = degree ω' y := by
  unfold degree bondIndicator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(h i).1, (h i).2]

/-- The open neighbours of `y` only depend on the bonds at `y`: the bond joining `y` to
`y + eᵢ` is `(y, i)`, and the one joining `y` to `y - eᵢ` is `(y - eᵢ, i)`. -/
private theorem openAdj_iff_of_forall_bond_eq {z : Site d}
    (h : ∀ i : Fin d, ω (y, i) = ω' (y, i) ∧ ω (y - unitVec i, i) = ω' (y - unitVec i, i)) :
    OpenAdj ω y z ↔ OpenAdj ω' y z := by
  unfold OpenAdj
  refine exists_congr fun i => or_congr (and_congr_right fun _ => by rw [(h i).1])
    (and_congr_right fun hz => ?_)
  rw [eq_sub_of_add_eq hz.symm, (h i).2]

/-- The number of open neighbours of `y` in `E` only depends on the bonds at `y`. -/
private theorem degreeIn_eq_of_forall_bond_eq {E : Finset (Site d)}
    (h : ∀ i : Fin d, ω (y, i) = ω' (y, i) ∧ ω (y - unitVec i, i) = ω' (y - unitVec i, i)) :
    degreeIn ω E y = degreeIn ω' E y := by
  classical
  rw [degreeIn_eq_card_filter, degreeIn_eq_card_filter,
    Finset.filter_congr fun z _ => openAdj_iff_of_forall_bond_eq (z := z) h]

end Locality

/-- Stability and burnability of a fixed integer function on a finite set `D` only depend on the
bonds at the sites of `D`, hence define a measurable event. -/
theorem measurableSet_isStableOn_and_isBurnable (D : Finset (Site d)) (s : Site d → ℤ) :
    MeasurableSet {ω : Config d | IsStableOn ω s D ∧ IsBurnable ω s D} := by
  refine measurableSet_of_local (S := ⋃ y ∈ (D : Set (Site d)),
      Set.range (fun i : Fin d => (y, i)) ∪ Set.range (fun i : Fin d => (y - unitVec i, i)))
    (D.finite_toSet.biUnion fun y _ => (Set.finite_range _).union (Set.finite_range _))
    fun ω ω' hωω' => ?_
  have h : ∀ y ∈ D, ∀ i : Fin d,
      ω (y, i) = ω' (y, i) ∧ ω (y - unitVec i, i) = ω' (y - unitVec i, i) := fun y hy i =>
    ⟨hωω' _ (Set.mem_biUnion hy (Or.inl ⟨i, rfl⟩)),
      hωω' _ (Set.mem_biUnion hy (Or.inr ⟨i, rfl⟩))⟩
  simp only [Set.mem_ofPred_eq]
  refine and_congr (forall₂_congr fun y hy => by
    rw [degree_eq_of_forall_bond_eq (h y hy)]) ?_
  refine forall_congr' fun E => forall_congr' fun _ => forall_congr' fun hED => ?_
  exact exists_congr fun y => and_congr_right fun hy => by
    rw [degreeIn_eq_of_forall_bond_eq (h y (hED hy))]

/-- **Joint measurability of the phase potential.** For a finite set `D` and a site `x`, the
phase potential `v_D(r)(x)` with respect to `ω` is a measurable function of the pair `(ω, r)`. -/
theorem measurable_phasePotential_uncurry (D : Finset (Site d)) (x : Site d) :
    Measurable fun q : Config d × (Site d → UnitAddCircle) => phasePotential q.1 D q.2 x := by
  have hfr : ∀ y, Measurable fun q : Config d × (Site d → UnitAddCircle) => fracRep (q.2 y) :=
    fun y => measurable_fracRep.comp ((measurable_pi_apply y).comp measurable_snd)
  have hball : ∀ {P : Site d → Config d × (Site d → UnitAddCircle) → Prop},
      (∀ y, Measurable (P y)) → Measurable fun q => ∀ y ∈ D, P y q := fun hP =>
    Measurable.forall fun y => measurable_const.imp (hP y)
  -- The event `D ⊆ C∞`.
  have hC : Measurable fun q : Config d × (Site d → UnitAddCircle) =>
      (D : Set (Site d)) ⊆ infiniteCluster q.1 :=
    (Measurable.forall fun y => measurable_const.imp (measurable_mem_infiniteCluster y)).comp
      measurable_fst
  -- The event `L r = 0` on `D`.
  have hL : Measurable fun q : Config d × (Site d → UnitAddCircle) =>
      ∀ y ∈ D, laplacian q.1 q.2 y = 0 :=
    hball fun y => (measurable_laplacian_prod (F := fun r => r) measurable_pi_apply y).eq_const 0
  -- For each integer function `k` on `D`, the event `v_D(r) = fracRep ∘ r + k` on `D ⊆ C∞`.
  have hfib : ∀ k : D → ℤ, MeasurableSet {q : Config d × (Site d → UnitAddCircle) |
      (D : Set (Site d)) ⊆ infiniteCluster q.1 ∧
        ∀ y ∈ D, phasePotential q.1 D q.2 y = fracRep (q.2 y) + extendByZero D k y} := by
    intro k
    have hset : {q : Config d × (Site d → UnitAddCircle) |
        (D : Set (Site d)) ⊆ infiniteCluster q.1 ∧
          ∀ y ∈ D, phasePotential q.1 D q.2 y = fracRep (q.2 y) + extendByZero D k y} =
        {q | (D : Set (Site d)) ⊆ infiniteCluster q.1 ∧
          (((∀ y ∈ D, laplacian q.1 q.2 y = 0) ∧ ∃ σ : D → ℤ,
            (IsStableOn q.1 (extendByZero D σ) D ∧ IsBurnable q.1 (extendByZero D σ) D) ∧
              ∀ y ∈ D, laplacian q.1 (fun y' => fracRep (q.2 y') + extendByZero D k y') y =
                extendByZero D σ y) ∨
            (¬(∀ y ∈ D, laplacian q.1 q.2 y = 0) ∧ k = 0))} := by
      ext q
      simp only [Set.mem_ofPred_eq, and_assoc]
      exact and_congr_right fun hq => phasePotential_eq_fracRep_add_iff hq q.2 k
    rw [hset]
    have hFk : ∀ y', Measurable fun r : Site d → UnitAddCircle =>
        fracRep (r y') + (extendByZero D k y' : ℝ) := fun y' =>
      (measurable_fracRep.comp (measurable_pi_apply y')).fun_add measurable_const
    have hσ : ∀ σ : D → ℤ, Measurable fun q : Config d × (Site d → UnitAddCircle) =>
        (IsStableOn q.1 (extendByZero D σ) D ∧ IsBurnable q.1 (extendByZero D σ) D) ∧
          ∀ y ∈ D, laplacian q.1 (fun y' => fracRep (q.2 y') + extendByZero D k y') y =
            extendByZero D σ y := fun σ => by
      refine Measurable.and ?_ (hball fun y => ?_)
      · exact (measurableSet_setOfPred.1
          (measurableSet_isStableOn_and_isBurnable D (extendByZero D σ))).comp measurable_fst
      · exact (measurable_laplacian_prod hFk y).eq_const _
    exact Measurable.setOf (hC.and ((hL.and (Measurable.exists hσ)).or
      (hL.not.and measurable_const)))
  -- On the event of `k`, the phase potential is `fracRep ∘ r + k` everywhere.
  have heq : ∀ (k : D → ℤ) (q : Config d × (Site d → UnitAddCircle)),
      (∀ y ∈ D, phasePotential q.1 D q.2 y = fracRep (q.2 y) + extendByZero D k y) →
        phasePotential q.1 D q.2 x = fracRep (q.2 x) + extendByZero D k x := fun k q h => by
    by_cases hx : x ∈ D
    · exact h x hx
    · rw [phasePotential_of_notMem hx, extendByZero_of_notMem k hx, Int.cast_zero, add_zero]
  intro U hU
  have hpre : (fun q : Config d × (Site d → UnitAddCircle) => phasePotential q.1 D q.2 x) ⁻¹' U =
      ({q | ¬(D : Set (Site d)) ⊆ infiniteCluster q.1} ∩ (fun q => fracRep (q.2 x)) ⁻¹' U) ∪
        ⋃ k : D → ℤ, {q | (D : Set (Site d)) ⊆ infiniteCluster q.1 ∧
          ∀ y ∈ D, phasePotential q.1 D q.2 y = fracRep (q.2 y) + extendByZero D k y} ∩
            (fun q => fracRep (q.2 x) + extendByZero D k x) ⁻¹' U := by
    ext q
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
      Set.mem_ofPred_eq]
    by_cases hq : (D : Set (Site d)) ⊆ infiniteCluster q.1
    · constructor
      · intro hqU
        choose k hk using fun y : D => exists_int_phasePotential_sub_fracRep q.1 D q.2 y
        have hk' : ∀ y ∈ D, phasePotential q.1 D q.2 y = fracRep (q.2 y) + extendByZero D k y :=
          fun y hy => by rw [extendByZero_of_mem k hy, ← hk ⟨y, hy⟩, add_sub_cancel]
        exact Or.inr ⟨k, ⟨hq, hk'⟩, by rwa [← heq k q hk']⟩
      · rintro (⟨hn, -⟩ | ⟨k, ⟨-, hk⟩, hqU⟩)
        · exact absurd hq hn
        · rwa [heq k q hk]
    · simp only [phasePotential_of_not fun h => hq h.1]
      constructor
      · exact fun h => Or.inl ⟨hq, h⟩
      · rintro (⟨-, h⟩ | ⟨k, ⟨h, -⟩, -⟩)
        · exact h
        · exact absurd h hq
  rw [hpre]
  exact ((hC.not.setOf).inter (hfr x hU)).union
    (MeasurableSet.iUnion fun k => (hfib k).inter (((hfr x).add measurable_const) hU))

/-- **Joint measurability of the phase potential of the cluster ball.** For a site `z`, a radius
`R` and a site `x`, the phase potential `v_D(r)(x)` of the cluster ball `D = D_R(z)` with
respect to `ω` is a measurable function of the pair `(ω, r)`. -/
theorem measurable_phasePotential_clusterBall (z : Site d) (R : ℝ) (x : Site d) :
    Measurable fun q : Config d × (Site d → UnitAddCircle) =>
      phasePotential q.1 (clusterBall q.1 z R) q.2 x :=
  measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → UnitAddCircle) => clusterBall q.1 z R)
    (F := fun D q => phasePotential q.1 D q.2 x)
    (fun D => measurable_fst (measurableSet_clusterBall_eq z R D))
    fun D => measurable_phasePotential_uncurry D x

end SandpileBall
