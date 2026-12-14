import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.Percolation.Density
import Mathlib.Data.Finsupp.Encodable

/-!
# Measurability of the lattices of representable charges

For a finite set `S` of sites, the lattice `LL(S) = compactLattice ω S` of compactly representable
integer charges on `S` depends on the bond configuration `ω`. This file proves that this
dependence is measurable, so that the Haar probabilities of phases on its annihilator are random
variables and the annealed probabilities `annealedProb` are integrals of measurable functions.

* **Rational witnesses.** The equations `L w = f` have integer coefficients. Composing a real
  witness with an additive retraction `ℝ → ℚ` (a `ℚ`-linear left inverse of `ℚ → ℝ`) gives a
  rational witness with no larger support. Hence `f ∈ LL(S)` if and only if `f` is represented by
  a finitely supported rational function, and the event `{ω | f ∈ LL(S)}` is a countable union,
  over the rational witnesses `w`, of the events "`w` is supported in the infinite cluster and
  `L w = f`". Each of these is a countable intersection of events determined by finitely many
  bonds or of the measurable events `{x ∈ C∞}`.
* **Countably many lattices.** Every subgroup of `ℤ^S` is finitely generated, so there are
  countably many of them, and `LL(S) = Λ` is the countable conjunction over `f ∈ ℤ^S` of
  `f ∈ LL(S) ↔ f ∈ Λ`. A function of `ω` and of `LL(S)` which is measurable in `ω` for each fixed
  lattice is therefore measurable.

The same holds for the lattices `representableLattice ω S P` of charges represented by witnesses
supported in a fixed set `P`, and for sets `S ω` depending measurably on `ω` with countably many
values, such as `S_z = cubeSites ω z (m + 1)`. The latter covers the local lattices
`localLattice ω z m A`, whose type of charges depends on `ω`: their measurability is stated on
each event `{ω | S_z = T}` for a fixed finite set `T`, where they are lattices of charges on `T`.

## Main statements

* `mem_representableLattice_iff_exists_rat`: rational witnesses suffice.
* `measurableSet_mem_representableLattice`, `measurableSet_mem_compactLattice`,
  `measurableSet_mem_localLattice`: membership of a fixed charge is a measurable event.
* `countable_addSubgroup_of_isNoetherian`: a countable Noetherian group has countably many
  subgroups; in particular `ℤ^S` does.
* `measurableSet_compactLattice_eq`: the event `{ω | LL(S) = Λ}` is measurable.
* `measurable_haar_compactLattice`: `ω ↦ haarAnnihilator (LL(S)) B` is measurable for every set
  `B` of phases.
* `measurable_haar_compactLattice_preimage`, `measurable_haar_compactLattice_dep`,
  `measurable_localHaar`: the same for events `B ω` depending measurably on `ω` (and for sets
  `S ω` depending on `ω`); this is the measurability of the integrand of `annealedProb`.
* `annealedProb_union_le`, `annealedProb_le_add_of_forall_mem`: subadditivity, and comparison of
  annealed probabilities which are ordered outside an event of small probability.
-/

open MeasureTheory
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Rational witnesses -/

section Rational

/-- There is an additive map `ℝ → ℚ` which is the identity on `ℚ`: a `ℚ`-linear left inverse of
the inclusion `ℚ → ℝ`. -/
theorem exists_addMonoidHom_real_rat : ∃ π : ℝ →+ ℚ, ∀ q : ℚ, π q = q := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  exact ⟨g.toAddMonoidHom, fun q => LinearMap.congr_fun hg q⟩

variable {ω : Config d} {S : Finset (Site d)} {P : Set (Site d)}

/-- **Rational witnesses.** An integer charge `f` on `S` is represented by a finitely supported
real function on `V ∩ P` if and only if it is represented by a finitely supported rational one. -/
theorem mem_representableLattice_iff_exists_rat {f : S → ℤ} :
    f ∈ representableLattice ω S P ↔ ∃ w : Site d →₀ ℚ,
      (∀ x ∈ w.support, x ∈ P ∧ x ∈ infiniteCluster ω) ∧
      ∀ x, laplacian ω (fun y => (w y : ℝ)) x = (extendByZero S f x : ℝ) := by
  constructor
  · rintro ⟨w, hwf, hwP, hw⟩
    obtain ⟨π, hπ⟩ := exists_addMonoidHom_real_rat
    have hsupp : Function.support (fun y => π (w y)) ⊆ Function.support w :=
      Function.support_comp_subset (map_zero π) w
    refine ⟨Finsupp.ofSupportFinite _ (hwf.subset hsupp), fun x hx => hwP (hsupp ?_),
      fun x => ?_⟩
    · simpa [Finsupp.ofSupportFinite_coe] using hx
    · have h₁ := map_laplacian (Rat.castHom ℝ).toAddMonoidHom ω (fun y => π (w y)) x
      have h₂ : π (extendByZero S f x : ℝ) = extendByZero S f x := by
        simpa using hπ (extendByZero S f x)
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Rat.coe_castHom] at h₁
      simp only [Finsupp.ofSupportFinite_coe]
      rw [← h₁, ← map_laplacian π ω w x, hw x, h₂, Rat.cast_intCast]
  · rintro ⟨w, hwP, hw⟩
    refine ⟨fun y => (w y : ℝ), w.support.finite_toSet.subset fun y hy => ?_,
      fun y hy => hwP y ?_, hw⟩ <;>
    simpa using hy

end Rational

/-! ### Measurability of membership -/

section Membership

/-- The Laplacian of a fixed function at a site `x` only depends on the bonds at `x`. -/
theorem laplacian_congr_config {G : Type*} [AddCommGroup G] {ω ω' : Config d} (h : Site d → G)
    {x : Site d}
    (hω : ∀ i : Fin d, ω (x, i) = ω' (x, i) ∧ ω (x - unitVec i, i) = ω' (x - unitVec i, i)) :
    laplacian ω h x = laplacian ω' h x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hω i).1, (hω i).2]

/-- For a fixed real function `h`, a site `x` and a value `c`, the event `L h (x) = c` is
measurable. -/
theorem measurable_laplacian_eq (h : Site d → ℝ) (x : Site d) (c : ℝ) :
    Measurable fun ω : Config d => laplacian ω h x = c := by
  refine measurableSet_setOfPred.1 (measurableSet_of_local
    ((Set.finite_range fun i : Fin d => (x, i)).union
      (Set.finite_range fun i : Fin d => (x - unitVec i, i))) fun ω ω' hωω' => ?_)
  simp only [Set.mem_ofPred_eq]
  rw [laplacian_congr_config h fun i =>
    ⟨hωω' _ (Or.inl ⟨i, rfl⟩), hωω' _ (Or.inr ⟨i, rfl⟩)⟩]

/-- The predicate `x ∈ C∞(ω)` is measurable in `ω`. -/
theorem measurable_mem_infiniteCluster (x : Site d) :
    Measurable fun ω : Config d => x ∈ infiniteCluster ω :=
  measurableSet_setOfPred.1 (measurableSet_mem_infiniteCluster x)

/-- Membership of a fixed integer charge in `representableLattice ω S P` is a measurable event. -/
theorem measurableSet_mem_representableLattice (S : Finset (Site d)) (P : Set (Site d))
    (f : S → ℤ) : MeasurableSet {ω : Config d | f ∈ representableLattice ω S P} := by
  simp only [mem_representableLattice_iff_exists_rat]
  refine Measurable.setOf (Measurable.exists fun w => Measurable.and ?_ ?_)
  · exact Measurable.forall fun x => Measurable.forall fun _ =>
      measurable_const.and (measurable_mem_infiniteCluster x)
  · exact Measurable.forall fun x => measurable_laplacian_eq _ x _

/-- **Measurability of `LL(S)`.** Membership of a fixed integer charge in the lattice
`compactLattice ω S` of compactly representable charges is a measurable event. -/
theorem measurableSet_mem_compactLattice (S : Finset (Site d)) (f : S → ℤ) :
    MeasurableSet {ω : Config d | f ∈ compactLattice ω S} :=
  measurableSet_mem_representableLattice S Set.univ f

/-- The event that the sites of the infinite cluster in the cube `Q_n(z)` form a given finite
set is measurable. -/
theorem measurableSet_cubeSites_eq (z : Site d) (n : ℕ) (T : Finset (Site d)) :
    MeasurableSet {ω : Config d | cubeSites ω z n = T} := by
  simp only [Finset.ext_iff, mem_cubeSites]
  exact Measurable.setOf (Measurable.forall fun x =>
    (measurable_const.and (measurable_mem_infiniteCluster x)).iff measurable_const)

/-- Transport of a charge along an equality of finite sets does not affect membership in the
lattice of representable charges. -/
theorem mem_representableLattice_congr {ω : Config d} {P : Set (Site d)}
    {U T : Finset (Site d)} (h : U = T) (f : T → ℤ) :
    (fun x : U => f ⟨x, h ▸ x.2⟩) ∈ representableLattice ω U P ↔
      f ∈ representableLattice ω T P := by
  subst h
  rfl

/-- **Measurability of the local lattice.** Fix a finite set `T`. The event that
`S_z = cubeSites ω z (m + 1)` equals `T` and that a fixed charge `f` on `T`, read as a charge on
`S_z`, lies in `localLattice ω z m A`, is measurable. -/
theorem measurableSet_mem_localLattice (z : Site d) (m A : ℕ) (T : Finset (Site d))
    (f : T → ℤ) :
    MeasurableSet {ω : Config d | ∃ h : cubeSites ω z (m + 1) = T,
      (fun x : cubeSites ω z (m + 1) => f ⟨x, h ▸ x.2⟩) ∈ localLattice ω z m A} := by
  have heq : {ω : Config d | ∃ h : cubeSites ω z (m + 1) = T,
      (fun x : cubeSites ω z (m + 1) => f ⟨x, h ▸ x.2⟩) ∈ localLattice ω z m A} =
      {ω | cubeSites ω z (m + 1) = T} ∩
        {ω | f ∈ representableLattice ω T (latticeCube z (A * m))} := by
    ext ω
    exact ⟨fun ⟨h, hf⟩ => ⟨h, (mem_representableLattice_congr h f).1 hf⟩,
      fun ⟨h, hf⟩ => ⟨h, (mem_representableLattice_congr h f).2 hf⟩⟩
  rw [heq]
  exact (measurableSet_cubeSites_eq z (m + 1) T).inter
    (measurableSet_mem_representableLattice T _ f)

end Membership

/-! ### Countably many lattices -/

section Countable

/-- A countable Noetherian abelian group has countably many subgroups: each of them is generated
by a finite set. In particular this applies to `ℤ^S` for a finite set `S`. -/
instance countable_addSubgroup_of_isNoetherian (M : Type*) [AddCommGroup M] [Countable M]
    [IsNoetherian ℤ M] : Countable (AddSubgroup M) := by
  have hsurj : Function.Surjective fun F : Finset M => Submodule.span ℤ (F : Set M) :=
    fun N => IsNoetherian.noetherian N
  have := hsurj.countable
  exact AddSubgroup.toIntSubmodule.injective.countable

/-- If `key` has countably many values and measurable fibres, and `F i` is measurable for each
value `i`, then `a ↦ F (key a) a` is measurable. -/
theorem measurable_apply_of_measurableSet_fiber {α ι β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [Countable ι] {key : α → ι} (hkey : ∀ i, MeasurableSet {a | key a = i})
    {F : ι → α → β} (hF : ∀ i, Measurable (F i)) : Measurable fun a => F (key a) a := by
  let _ : MeasurableSpace ι := ⊤
  have hkey' : Measurable key := measurable_to_countable' fun i => hkey i
  exact (measurable_from_prod_countable_left (f := fun q : α × ι => F q.2 q.1) hF).comp
    (measurable_id.prodMk hkey')

/-- The event that `representableLattice ω S P` is a given subgroup `Λ` is measurable. -/
theorem measurableSet_representableLattice_eq (S : Finset (Site d)) (P : Set (Site d))
    (Λ : AddSubgroup (S → ℤ)) :
    MeasurableSet {ω : Config d | representableLattice ω S P = Λ} := by
  simp only [SetLike.ext_iff]
  exact Measurable.setOf (Measurable.forall fun f =>
    (measurableSet_setOfPred.1 (measurableSet_mem_representableLattice S P f)).iff
      measurable_const)

/-- The event that `LL(S) = compactLattice ω S` is a given subgroup `Λ` is measurable. -/
theorem measurableSet_compactLattice_eq (S : Finset (Site d)) (Λ : AddSubgroup (S → ℤ)) :
    MeasurableSet {ω : Config d | compactLattice ω S = Λ} :=
  measurableSet_representableLattice_eq S Set.univ Λ

/-- A function of `ω` and of the lattice `representableLattice ω S P`, measurable in `ω` for each
fixed lattice, is measurable. -/
theorem measurable_comp_representableLattice (S : Finset (Site d)) (P : Set (Site d))
    {β : Type*} [MeasurableSpace β] {F : AddSubgroup (S → ℤ) → Config d → β}
    (hF : ∀ Λ, Measurable (F Λ)) : Measurable fun ω => F (representableLattice ω S P) ω :=
  measurable_apply_of_measurableSet_fiber (measurableSet_representableLattice_eq S P) hF

end Countable

/-! ### Measurability of the Haar probabilities of phases -/

section Haar

/-- For a set `B` of phases on `S`, the Haar probability of `B` on the annihilator of
`representableLattice ω S P` is measurable in `ω`. -/
theorem measurable_haar_representableLattice (S : Finset (Site d)) (P : Set (Site d))
    (B : Set (S → UnitAddCircle)) :
    Measurable fun ω : Config d => haarAnnihilator (representableLattice ω S P) B :=
  measurable_comp_representableLattice (F := fun Λ _ => haarAnnihilator Λ B) S P
    fun _ => measurable_const

/-- **Measurability of the Haar law of phases.** For a set `B` of phases on `S`, the Haar
probability of `B` on the annihilator of `LL(S) = compactLattice ω S` is measurable in `ω`. No
measurability of `B` is needed, since `LL(S)` takes countably many values. -/
theorem measurable_haar_compactLattice (S : Finset (Site d)) (B : Set (S → UnitAddCircle)) :
    Measurable fun ω : Config d => haarAnnihilator (compactLattice ω S) B :=
  measurable_haar_representableLattice S Set.univ B

/-- For a measurable set `E` of pairs `(ω, r)` of a configuration and a phase on `S`, the Haar
probability of the section `{r | (ω, r) ∈ E}` on the annihilator of
`representableLattice ω S P` is measurable in `ω`. -/
theorem measurable_haar_representableLattice_preimage (S : Finset (Site d)) (P : Set (Site d))
    {E : Set (Config d × (S → UnitAddCircle))} (hE : MeasurableSet E) :
    Measurable fun ω => haarAnnihilator (representableLattice ω S P) (Prod.mk ω ⁻¹' E) :=
  measurable_comp_representableLattice S P fun _ => measurable_measure_prodMk_left hE

/-- For a measurable set `E` of pairs `(ω, r)` of a configuration and a phase on `S`, the Haar
probability of the section `{r | (ω, r) ∈ E}` on the annihilator of `LL(S)` is measurable
in `ω`. -/
theorem measurable_haar_compactLattice_preimage (S : Finset (Site d))
    {E : Set (Config d × (S → UnitAddCircle))} (hE : MeasurableSet E) :
    Measurable fun ω => haarAnnihilator (compactLattice ω S) (Prod.mk ω ⁻¹' E) :=
  measurable_haar_representableLattice_preimage S Set.univ hE

/-- **Random sets of sites.** Let `S ω` be a finite set of sites depending measurably on `ω`
(each event `{S ω = T}` is measurable), and let `E T` be, for each finite set `T`, a measurable
set of pairs `(ω, r)` of a configuration and a phase on `T`. Then the Haar probability of the
section of `E (S ω)` at `ω` on the annihilator of `representableLattice ω (S ω) P` is measurable
in `ω`. -/
theorem measurable_haar_representableLattice_dep {S : Config d → Finset (Site d)}
    (hS : ∀ T, MeasurableSet {ω | S ω = T}) (P : Set (Site d))
    {E : (T : Finset (Site d)) → Set (Config d × (T → UnitAddCircle))}
    (hE : ∀ T, MeasurableSet (E T)) :
    Measurable fun ω =>
      haarAnnihilator (representableLattice ω (S ω) P) (Prod.mk ω ⁻¹' E (S ω)) :=
  measurable_apply_of_measurableSet_fiber (F := fun T ω =>
      haarAnnihilator (representableLattice ω T P) (Prod.mk ω ⁻¹' E T)) hS
    fun T => measurable_haar_representableLattice_preimage T P (hE T)

/-- **Measurability of the annealed integrand.** Let `S ω` be a finite set of sites depending
measurably on `ω`, and let `E T` be, for each finite set `T`, a measurable set of pairs `(ω, r)`
of a configuration and a phase on `T`. Then `ω ↦ haarAnnihilator (LL(S ω)) (B ω)` is
measurable, where `B ω = {r | (ω, r) ∈ E (S ω)}`. This is the integrand of
`annealedProb p S B`. -/
theorem measurable_haar_compactLattice_dep {S : Config d → Finset (Site d)}
    (hS : ∀ T, MeasurableSet {ω | S ω = T})
    {E : (T : Finset (Site d)) → Set (Config d × (T → UnitAddCircle))}
    (hE : ∀ T, MeasurableSet (E T)) :
    Measurable fun ω => haarAnnihilator (compactLattice ω (S ω)) (Prod.mk ω ⁻¹' E (S ω)) :=
  measurable_haar_representableLattice_dep hS Set.univ hE

/-- The annealed integrand on `S_z = cubeSites ω z n` is measurable, for events given by a
measurable set `E T` of pairs `(ω, r)` for each finite set `T`. -/
theorem measurable_haar_compactLattice_cubeSites (z : Site d) (n : ℕ)
    {E : (T : Finset (Site d)) → Set (Config d × (T → UnitAddCircle))}
    (hE : ∀ T, MeasurableSet (E T)) :
    Measurable fun ω => haarAnnihilator (compactLattice ω (cubeSites ω z n))
      (Prod.mk ω ⁻¹' E (cubeSites ω z n)) :=
  measurable_haar_compactLattice_dep (measurableSet_cubeSites_eq z n) hE

/-- **Measurability of the local Haar law.** For events given by a measurable set `E T` of pairs
`(ω, r)` for each finite set `T`, the local Haar probability `localHaar ω z m A` of the section of
`E S_z` at `ω` is measurable in `ω`, where `S_z = cubeSites ω z (m + 1)`. -/
theorem measurable_localHaar (z : Site d) (m A : ℕ)
    {E : (T : Finset (Site d)) → Set (Config d × (T → UnitAddCircle))}
    (hE : ∀ T, MeasurableSet (E T)) :
    Measurable fun ω => localHaar ω z m A (Prod.mk ω ⁻¹' E (cubeSites ω z (m + 1))) :=
  measurable_haar_representableLattice_dep (measurableSet_cubeSites_eq z (m + 1)) _ hE

end Haar

/-! ### Annealed probabilities -/

section Annealed

variable {p : unitInterval} {S : Config d → Finset (Site d)}

/-- **Subadditivity of annealed probabilities**, when the integrand of one of the two events is
measurable. -/
theorem annealedProb_union_le {B B' : (ω : Config d) → Set (S ω → UnitAddCircle)}
    (hB' : Measurable fun ω => haarAnnihilator (compactLattice ω (S ω)) (B' ω)) :
    annealedProb p S (fun ω => B ω ∪ B' ω) ≤ annealedProb p S B + annealedProb p S B' := by
  unfold annealedProb
  rw [← lintegral_add_right _ hB']
  exact lintegral_mono fun ω => measure_union_le _ _

/-- If the Haar probabilities of two events are ordered on a measurable event `G`, then their
annealed probabilities are ordered up to the probability of the complement of `G`. No
measurability of the integrands is needed. -/
theorem annealedProb_le_add_of_forall_mem {B B' : (ω : Config d) → Set (S ω → UnitAddCircle)}
    {G : Set (Config d)} (hG : MeasurableSet G)
    (h : ∀ ω ∈ G, haarAnnihilator (compactLattice ω (S ω)) (B ω) ≤
      haarAnnihilator (compactLattice ω (S ω)) (B' ω)) :
    annealedProb p S B ≤ annealedProb p S B' + percolation d p Gᶜ := by
  unfold annealedProb
  rw [← lintegral_indicator_one hG.compl,
    ← lintegral_add_right _ (measurable_one.indicator hG.compl)]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ G
  · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hω), add_zero]
    exact h ω hω
  · rw [Set.indicator_of_mem (Set.mem_compl hω), Pi.one_apply]
    exact prob_le_one.trans le_add_self

end Annealed

end SandpileBall
