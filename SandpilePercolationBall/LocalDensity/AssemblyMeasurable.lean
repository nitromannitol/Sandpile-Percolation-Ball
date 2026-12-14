import SandpilePercolationBall.LocalDensity.Anchor
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas
import SandpilePercolationBall.LocalDensity.MajorantMeasurable

/-!
# Measurability of the torsion function and of the local Haar probabilities of test events

The Laplacian `L = laplacian ω` at a site `x` only reads the states of the bonds `(x, i)` and
`(x - eᵢ, i)` at `x`; so do the degree `degree ω x`, the adjacency `OpenAdj ω x`, and the
degrees `degreeIn ω E x`. Consequently, for a finite set `D` of sites:

* the torsion function `τ_D = torsion ω D` only depends on the states of the finitely many bonds
  `bondsAt D` at the sites of `D`, so `ω ↦ τ_D(x)` is measurable;
* the phase potential `v_D(r) = phasePotential ω D r` only depends on these bonds and on whether
  `D` lies in the infinite cluster, since its defining properties (the Laplacian on `D`,
  stability and burnability on `D`) only read these bonds.

Splitting the configurations according to their states on `bondsAt D` and to the measurable event
`D ⊆ C∞`, the map `(ω, r) ↦ v_D(r)(x)` is jointly measurable. The cluster ball
`D_m(z) = clusterBall ω z m` takes countably many values on measurable events, so the same holds
with `D = D_m(z)`. Hence the test events `B_z(η)` are the sections of a measurable set of pairs
`(ω, r)`, and `ω ↦ localHaar ω z m A (B_z(η))` is measurable.

## Main definitions

* `bondsAt D`: the bonds `(x, i)` and `(x - eᵢ, i)` at the sites `x` of `D`.

## Main statements

* `torsion_congr_config`, `phasePotential_congr_config`: locality in the configuration.
* `measurable_uncurry_of_local`: joint measurability of a family of measurable functions which
  depends on the configuration through finitely many bonds and a measurable event.
* `measurable_torsion`, `measurable_torsion_clusterBall`: measurability of the torsion function.
* `measurable_phasePotential_prod`: joint measurability of the phase potential.
* `measurable_localHaar_testEvent`: measurability of the local Haar probability of the test
  events.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Locality in the configuration -/

section Locality

variable {ω ω' : Config d}

/-- The degree at `x` only depends on the bonds at `x`. -/
theorem degree_congr_config {x : Site d}
    (hω : ∀ i : Fin d, ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    degree ω x = degree ω' x := by
  unfold degree bondIndicator
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hω i).1, (hω i).2]

/-- The open neighbours of `x` only depend on the bonds at `x`. -/
theorem openAdj_congr_config {x y : Site d}
    (hω : ∀ i : Fin d, ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    OpenAdj ω x y ↔ OpenAdj ω' x y := by
  unfold OpenAdj
  refine exists_congr fun i => or_congr (and_congr_right fun _ => by rw [(hω i).1])
    (and_congr_right fun h => ?_)
  rw [eq_sub_of_add_eq h.symm, (hω i).2]

/-- The number of open neighbours of `x` in `E` only depends on the bonds at `x`. -/
theorem degreeIn_congr_config {E : Finset (Site d)} {x : Site d}
    (hω : ∀ i : Fin d, ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    degreeIn ω E x = degreeIn ω' E x := by
  classical
  rw [degreeIn_eq_card_filter, degreeIn_eq_card_filter,
    Finset.filter_congr fun y _ => openAdj_congr_config (y := y) hω]

/-- Stability on `F` only depends on the bonds at the sites of `F`. -/
theorem isStableOn_congr_config {F : Set (Site d)} {s : Site d → ℤ}
    (hω : ∀ x ∈ F, ∀ i : Fin d,
      ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    IsStableOn ω s F ↔ IsStableOn ω' s F :=
  forall₂_congr fun x hx => by rw [degree_congr_config (hω x hx)]

/-- Burnability on `F` only depends on the bonds at the sites of `F`. -/
theorem isBurnable_congr_config {F : Set (Site d)} {s : Site d → ℤ}
    (hω : ∀ x ∈ F, ∀ i : Fin d,
      ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    IsBurnable ω s F ↔ IsBurnable ω' s F := by
  refine forall_congr' fun E => forall_congr' fun _ => forall_congr' fun hEF => ?_
  exact exists_congr fun x => and_congr_right fun hx => by
    rw [degreeIn_congr_config (hω x (hEF hx))]

/-- The bonds `(x, i)` and `(x - eᵢ, i)` at the sites `x` of `D`. -/
def bondsAt (D : Finset (Site d)) : Finset (Bond d) :=
  D ×ˢ Finset.univ ∪ (D ×ˢ Finset.univ).image fun b => (b.1 - unitVec b.2, b.2)

/-- Two configurations which agree on `bondsAt D` agree on the bonds at each site of `D`. -/
theorem eq_and_eq_of_forall_bondsAt {D : Finset (Site d)} (hω : ∀ b ∈ bondsAt D, ω b = ω' b)
    {x : Site d} (hx : x ∈ D) (i : Fin d) :
    ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i) :=
  ⟨hω _ (Finset.mem_union_left _ (Finset.mem_product.2 ⟨hx, Finset.mem_univ i⟩)),
    hω _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨(x, i), Finset.mem_product.2 ⟨hx, Finset.mem_univ i⟩, rfl⟩))⟩

open Classical in
/-- A function defined by a choice among the functions with a given property only depends on
the property. -/
private theorem dite_choose_congr {P Q : (Site d → ℝ) → Prop} (h : ∀ f, P f ↔ Q f) :
    (if hP : ∃ f, P f then hP.choose else 0) = if hQ : ∃ f, Q f then hQ.choose else 0 := by
  obtain rfl : P = Q := funext fun f => propext (h f)
  rfl

/-- **Locality of the torsion function.** The torsion function of `D` only depends on the bonds
at the sites of `D`. -/
theorem torsion_congr_config {D : Finset (Site d)} (hω : ∀ b ∈ bondsAt D, ω b = ω' b) :
    torsion ω D = torsion ω' D :=
  dite_choose_congr fun f => and_congr_right fun _ => forall₂_congr fun x hx => by
    rw [laplacian_congr_config f (eq_and_eq_of_forall_bondsAt hω hx)]

/-- **Locality of the phase potential.** The phase potential of `D` only depends on the bonds at
the sites of `D` and on whether `D` lies in the infinite cluster. -/
theorem phasePotential_congr_config {D : Finset (Site d)} (hω : ∀ b ∈ bondsAt D, ω b = ω' b)
    (hC : (D : Set (Site d)) ⊆ infiniteCluster ω ↔ (D : Set (Site d)) ⊆ infiniteCluster ω')
    (r : Site d → UnitAddCircle) : phasePotential ω D r = phasePotential ω' D r := by
  have hagree : ∀ x ∈ (D : Set (Site d)), ∀ i : Fin d,
      ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i) :=
    fun x hx => eq_and_eq_of_forall_bondsAt hω hx
  have hL : ∀ (f : Site d → ℝ), ∀ x ∈ D, laplacian ω f x = laplacian ω' f x :=
    fun f x hx => laplacian_congr_config f (hagree x hx)
  have hLr : (∀ x ∈ D, laplacian ω r x = 0) ↔ ∀ x ∈ D, laplacian ω' r x = 0 :=
    forall₂_congr fun x hx => by rw [laplacian_congr_config r (hagree x hx)]
  by_cases h : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ x ∈ D, laplacian ω r x = 0
  · obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential (hC.1 h.1) (hLr.1 h.2)
    refine (phasePotential_eq_of h.1 (fun x _ => coe_phasePotential ω' D r x)
      (fun x hx => phasePotential_of_notMem hx) (fun x hx => ?_)
      ((isStableOn_congr_config hagree).2 hst) ((isBurnable_congr_config hagree).2 hb)).symm
    rw [hL _ x hx, hs x hx]
  · have h' : ¬((D : Set (Site d)) ⊆ infiniteCluster ω' ∧ ∀ x ∈ D, laplacian ω' r x = 0) :=
      fun h' => h ⟨hC.2 h'.1, hLr.2 h'.2⟩
    rw [phasePotential_of_not h, phasePotential_of_not h']

end Locality

/-! ### Joint measurability of local families -/

/-- Let `g ω` be, for each configuration `ω`, a measurable function on `X`. Assume that `g ω`
only depends on the states of the bonds of a finite set `S` and on whether `ω` lies in a
measurable set `P`. Then `(ω, a) ↦ g ω a` is measurable. -/
theorem measurable_uncurry_of_local {X β : Type*} [MeasurableSpace X] [MeasurableSpace β]
    (S : Finset (Bond d)) {P : Set (Config d)} (hP : MeasurableSet P) {g : Config d → X → β}
    (hg : ∀ ω, Measurable (g ω))
    (hgS : ∀ ω ω', (∀ b ∈ S, ω b = ω' b) → (ω ∈ P ↔ ω' ∈ P) → g ω = g ω') :
    Measurable fun q : Config d × X => g q.1 q.2 := by
  let key : Config d → Prop × (S → Bool) := fun ω => (ω ∈ P, fun b => ω b)
  have hkey : Measurable key :=
    ((measurableSet_setOfPred (p := (· ∈ P))).1 hP).prodMk
      (Measurable.of_eval fun b : S => measurable_pi_apply (b : Bond d))
  let rep : Prop × (S → Bool) → Config d := fun i => Classical.epsilon fun ω => key ω = i
  have hrep : ∀ ω, g ω = g (rep (key ω)) := fun ω => by
    have h : key (rep (key ω)) = key ω :=
      Classical.epsilon_spec (p := fun ω' => key ω' = key ω) ⟨ω, rfl⟩
    simp only [key, Prod.mk.injEq] at h
    exact hgS ω _ (fun b hb => (congrFun h.2 ⟨b, hb⟩).symm) (by rw [h.1])
  have hfun : (fun q : Config d × X => g q.1 q.2) = fun q => g (rep (key q.1)) q.2 :=
    funext fun q => by rw [← hrep]
  rw [hfun]
  exact measurable_apply_of_measurableSet_fiber (key := fun q : Config d × X => key q.1)
    (F := fun i q => g (rep i) q.2) (fun i => measurable_fst (hkey (measurableSet_singleton i)))
    fun i => (hg _).comp measurable_snd

/-! ### The torsion function -/

/-- **Measurability of the torsion function.** -/
theorem measurable_torsion (F : Finset (Site d)) (x : Site d) :
    Measurable fun ω : Config d => torsion ω F x :=
  measurable_of_dependsOn (S := bondsAt F) fun _ _ h => by rw [torsion_congr_config h]

/-- The torsion function of the cluster ball `D_r(z)` is measurable. -/
theorem measurable_torsion_clusterBall (z : Site d) (r : ℝ) (x : Site d) :
    Measurable fun ω : Config d => torsion ω (clusterBall ω z r) x :=
  measurable_apply_of_measurableSet_fiber (key := fun ω => clusterBall ω z r)
    (F := fun D ω => torsion ω D x) (measurableSet_clusterBall_eq z r)
    fun D => measurable_torsion D x

/-! ### The phase potential -/

/-- The event that a finite set `D` lies in the infinite cluster is measurable. -/
theorem measurableSet_subset_infiniteCluster (D : Finset (Site d)) :
    MeasurableSet {ω : Config d | (D : Set (Site d)) ⊆ infiniteCluster ω} :=
  measurableSet_setOfPred.2 (Measurable.forall fun y =>
    measurable_const.imp (measurable_mem_infiniteCluster y))

/-- **Joint measurability of the phase potential.** For a finite set `D` and a measurable family
of phases `ρ`, the phase potential `v_D(ρ a)(x)` with respect to `ω` is a measurable function
of `(ω, a)`. -/
theorem measurable_phasePotential_prod {X : Type*} [MeasurableSpace X]
    {ρ : X → Site d → UnitAddCircle} (hρ : ∀ y, Measurable fun a => ρ a y) (D : Finset (Site d))
    (x : Site d) : Measurable fun q : Config d × X => phasePotential q.1 D (ρ q.2) x :=
  measurable_uncurry_of_local (g := fun ω a => phasePotential ω D (ρ a) x) (bondsAt D)
    (measurableSet_subset_infiniteCluster D) (fun _ => measurable_phasePotential hρ D x)
    fun _ _ hω hC => funext fun a => by rw [phasePotential_congr_config hω hC]

/-! ### The test events -/

/-- The test events, as a set of pairs `(ω, r)` of a configuration and a phase on `T`. -/
private theorem measurableSet_testEvent_prod (T : Finset (Site d)) (z : Site d) (m : ℕ)
    (lam η : ℝ) :
    MeasurableSet {q : Config d × (T → UnitAddCircle) | ∃ x ∈ clusterBall q.1 z m,
      η * (m : ℝ) ^ 2 < |phasePotential q.1 (clusterBall q.1 z m) (extendPhase q.2) x -
        lam * torsion q.1 (clusterBall q.1 z m) x|} := by
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (T → UnitAddCircle) => clusterBall q.1 z m)
    (F := fun D q => ∃ x ∈ D, η * (m : ℝ) ^ 2 <
      |phasePotential q.1 D (extendPhase q.2) x - lam * torsion q.1 D x|)
    (fun D => measurable_fst (measurableSet_clusterBall_eq z m D)) fun D => ?_)
  refine Measurable.exists fun x => measurable_const.and (measurableSet_setOfPred.1 ?_)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_phasePotential_prod measurable_extendPhase_apply D x).sub
      (((measurable_torsion D x).comp measurable_fst).const_mul lam)))

/-- **Measurability of the local Haar probability of the test events.** -/
theorem measurable_localHaar_testEvent (z : Site d) (m A : ℕ) (lam η : ℝ) :
    Measurable fun ω : Config d => localHaar ω z m A (testEvent ω z m lam η) :=
  measurable_localHaar z m A fun T => measurableSet_testEvent_prod T z m lam η

end SandpileBall
