import SandpilePercolationBall.Probability.TorusHaar
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Haar laws of annihilators of lattices that split along a partition

Let `S = ⋃_{z ∈ Z} T_z` be a finite union of pairwise disjoint finite sets, and let `Λ ⊆ ℤ^S`
and `Λ_z ⊆ ℤ^{T_z}` be subgroups such that an integer vector `f` on `S` lies in `Λ` exactly when
each restriction `f|_{T_z}` lies in `Λ_z`. Then the Haar probability measure of the annihilator
`Λ^⊥ ⊆ 𝕋^S`, pushed forward by the restriction map `r ↦ (r|_{T_z})_{z ∈ Z}`, is the product of
the Haar probability measures of the annihilators `Λ_z^⊥ ⊆ 𝕋^{T_z}`.

The proof compares Fourier coefficients. Gluing the pieces back is a map
`𝕋^{T_z}, z ∈ Z ⟶ 𝕋^S`, and the character `e(⟨f, ·⟩)` of `𝕋^S` composed with it is the product of
the characters `e(⟨f|_{T_z}, ·⟩)` of the factors. Integrating against the product measure, the
Fourier coefficient at `f` of the glued product measure is `∏_z 1[f|_{T_z} ∈ Λ_z] = 1[f ∈ Λ]`,
which is the Fourier coefficient of the Haar measure of `Λ^⊥`.

## Main definitions

* `restrictPieces r z = r|_{T_z}`: the restrictions of a function on `⋃_{z ∈ Z} T_z`.
* `gluePieces y`: the function on `⋃_{z ∈ Z} T_z` obtained by summing the extensions by zero of
  the functions `y z` on `T_z`; on pairwise disjoint pieces it inverts `restrictPieces`.
* `piecesEquiv`: on pairwise disjoint pieces, the restriction as a measurable equivalence
  `𝕋^S ≃ ∏_{z ∈ Z} 𝕋^{T_z}`.

## Main statements

* `mFourier_gluePieces`: characters factor along the pieces.
* `map_gluePieces_pi_haarAnnihilator`, `map_restrictPieces_haarAnnihilator`: the product
  structure of the Haar law.
* `haarAnnihilator_setOf_forall_restrictPieces_mem`: the same statement on product events.
-/

open MeasureTheory UnitAddTorus

namespace SandpileBall

variable {X I : Type*} {Z : Finset I} {T : I → Finset X}

/-! ### Restriction to the pieces and gluing -/

section Pieces

/-- On pairwise disjoint pieces, a point lies in at most one piece. -/
theorem eq_of_mem_piece (hT : (Z : Set I).PairwiseDisjoint T) {z z' : Z} {x : X} (hx : x ∈ T z)
    (hx' : x ∈ T z') : z = z' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hT z.2 z'.2 fun h => hne (Subtype.ext h)) hx hx'

variable [DecidableEq X]

theorem mem_biUnion_of_mem_piece (z : Z) (x : T z) : (x : X) ∈ Z.biUnion T :=
  Finset.mem_biUnion.2 ⟨z, z.2, x.2⟩

/-- The restrictions `(r|_{T_z})_{z ∈ Z}` of a function `r` on `⋃_{z ∈ Z} T_z`. -/
def restrictPieces {α : Type*} (r : Z.biUnion T → α) (z : Z) : T z → α :=
  fun x => r ⟨x, mem_biUnion_of_mem_piece z x⟩

/-- Gluing functions `y z` on the pieces `T_z` into a function on `⋃_{z ∈ Z} T_z`: the sum of
their extensions by zero. -/
def gluePieces {α : Type*} [AddCommMonoid α] (y : (z : Z) → T z → α) (s : Z.biUnion T) : α :=
  ∑ z : Z, if h : (s : X) ∈ T z then y z ⟨s, h⟩ else 0

variable {α : Type*} [AddCommMonoid α]

/-- On pairwise disjoint pieces, the glued function agrees with `y z` on `T_z`. -/
theorem gluePieces_apply_of_mem (hT : (Z : Set I).PairwiseDisjoint T) (y : (z : Z) → T z → α)
    {z : Z} (s : Z.biUnion T) (hs : (s : X) ∈ T z) : gluePieces y s = y z ⟨s, hs⟩ := by
  rw [gluePieces, Finset.sum_eq_single z (fun z' _ hz' => ?_)
    (fun h => absurd (Finset.mem_univ z) h)]
  · simp only [hs, ↓reduceDIte]
  · have hs' : (s : X) ∉ T z' := fun h => hz' (eq_of_mem_piece hT h hs)
    simp only [hs', ↓reduceDIte]

/-- On pairwise disjoint pieces, restricting the glued function recovers the pieces. -/
theorem restrictPieces_gluePieces (hT : (Z : Set I).PairwiseDisjoint T)
    (y : (z : Z) → T z → α) : restrictPieces (gluePieces y) = y := by
  funext z x
  exact gluePieces_apply_of_mem hT y _ x.2

/-- On pairwise disjoint pieces, gluing the restrictions recovers the function. -/
theorem gluePieces_restrictPieces (hT : (Z : Set I).PairwiseDisjoint T) (r : Z.biUnion T → α) :
    gluePieces (restrictPieces r) = r := by
  funext s
  obtain ⟨z, hz, hs⟩ := Finset.mem_biUnion.1 s.2
  exact gluePieces_apply_of_mem hT _ s (z := ⟨z, hz⟩) hs

end Pieces

/-! ### Measurability and characters -/

section Torus

variable [DecidableEq X]

theorem measurable_restrictPieces :
    Measurable (restrictPieces : (Z.biUnion T → UnitAddCircle) → (z : Z) → T z → UnitAddCircle) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

theorem continuous_gluePieces :
    Continuous (gluePieces : ((z : Z) → T z → UnitAddCircle) → Z.biUnion T → UnitAddCircle) := by
  refine continuous_pi fun s => continuous_finsetSum _ fun z _ => ?_
  by_cases hs : (s : X) ∈ T z
  · simp only [hs, ↓reduceDIte]
    exact (continuous_apply _).comp (continuous_apply z)
  · simp only [hs, ↓reduceDIte]
    exact continuous_const

theorem measurable_gluePieces :
    Measurable (gluePieces : ((z : Z) → T z → UnitAddCircle) → Z.biUnion T → UnitAddCircle) :=
  continuous_gluePieces.measurable

/-- On pairwise disjoint pieces, the restriction `𝕋^S → ∏_{z ∈ Z} 𝕋^{T_z}` as a measurable
equivalence, with inverse the gluing map. -/
noncomputable def piecesEquiv (hT : (Z : Set I).PairwiseDisjoint T) :
    (Z.biUnion T → UnitAddCircle) ≃ᵐ ((z : Z) → T z → UnitAddCircle) where
  toFun := restrictPieces
  invFun := gluePieces
  left_inv := gluePieces_restrictPieces hT
  right_inv := restrictPieces_gluePieces hT
  measurable_toFun := measurable_restrictPieces
  measurable_invFun := measurable_gluePieces

@[simp]
theorem coe_piecesEquiv (hT : (Z : Set I).PairwiseDisjoint T) :
    (piecesEquiv hT : (Z.biUnion T → UnitAddCircle) → (z : Z) → T z → UnitAddCircle) =
      restrictPieces :=
  rfl

/-- **Characters factor along the pieces.** The character `e(⟨f, ·⟩)` of `𝕋^S`, evaluated at the
glued function, is the product over `z ∈ Z` of the characters `e(⟨f|_{T_z}, ·⟩)` of `𝕋^{T_z}`. -/
theorem mFourier_gluePieces (f : Z.biUnion T → ℤ) (y : (z : Z) → T z → UnitAddCircle) :
    mFourier f (gluePieces y) = ∏ z : Z, mFourier (restrictPieces f z) (y z) := by
  have hsum : ∑ s, f s • gluePieces y s = ∑ z : Z, ∑ x, restrictPieces f z x • y z x := by
    simp only [gluePieces, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => (Fintype.sum_of_injective
      (fun x : T z => (⟨x, mem_biUnion_of_mem_piece z x⟩ : Z.biUnion T))
      (fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)) _ _ (fun s hs => ?_)
      (fun x => ?_)).symm
    · have hs' : (s : X) ∉ T z := fun h => hs ⟨⟨s, h⟩, rfl⟩
      simp only [hs', ↓reduceDIte, smul_zero]
    · simp only [Finset.coe_mem, ↓reduceDIte]
      rfl
  rw [mFourier_apply_eq_toCircle, hsum, coe_toCircle_sum]
  exact Finset.prod_congr rfl fun z _ => (mFourier_apply_eq_toCircle _ _).symm

end Torus

/-! ### The product structure of the Haar law -/

section Product

variable [DecidableEq X] {Λ : AddSubgroup (Z.biUnion T → ℤ)} {Λ' : (z : Z) → AddSubgroup (T z → ℤ)}

/-- **Gluing independent Haar phases.** If `f ∈ Λ` exactly when `f|_{T_z} ∈ Λ_z` for every
`z ∈ Z`, then gluing independent phases, Haar distributed on the annihilators `Λ_z^⊥`, gives a
Haar distributed phase on `Λ^⊥`. -/
theorem map_gluePieces_pi_haarAnnihilator (hΛ : ∀ f, f ∈ Λ ↔ ∀ z, restrictPieces f z ∈ Λ' z) :
    (Measure.pi fun z => haarAnnihilator (Λ' z)).map gluePieces = haarAnnihilator Λ := by
  classical
  refine eq_haarAnnihilator_of_integral_mFourier fun f => ?_
  rw [integral_map measurable_gluePieces.aemeasurable
    (mFourier f).continuous.aestronglyMeasurable]
  simp only [mFourier_gluePieces]
  rw [integral_fintype_prod_eq_prod (fun (z : Z) (y : T z → UnitAddCircle) =>
    mFourier (restrictPieces f z) y)]
  simp only [integral_mFourier_haarAnnihilator, Finset.prod_boole, Finset.mem_univ,
    forall_const, hΛ f]

/-- **Product structure of the Haar law.** Let `S = ⋃_{z ∈ Z} T_z` with pairwise disjoint
pieces, and suppose `f ∈ Λ` exactly when `f|_{T_z} ∈ Λ_z` for every `z ∈ Z`. If `r` is Haar
distributed on `Λ^⊥ ⊆ 𝕋^S`, then its restrictions `r|_{T_z}` are independent, and `r|_{T_z}` is
Haar distributed on `Λ_z^⊥`. -/
theorem map_restrictPieces_haarAnnihilator (hT : (Z : Set I).PairwiseDisjoint T)
    (hΛ : ∀ f, f ∈ Λ ↔ ∀ z, restrictPieces f z ∈ Λ' z) :
    (haarAnnihilator Λ).map restrictPieces = Measure.pi fun z => haarAnnihilator (Λ' z) := by
  rw [← map_gluePieces_pi_haarAnnihilator hΛ,
    Measure.map_map measurable_restrictPieces measurable_gluePieces]
  have hid : (restrictPieces ∘ gluePieces : ((z : Z) → T z → UnitAddCircle) → _) = id :=
    funext (restrictPieces_gluePieces hT)
  rw [hid, Measure.map_id]

/-- **Product structure of the Haar law, on product events.** Under the hypotheses of
`map_restrictPieces_haarAnnihilator`, the Haar probability on `Λ^⊥` that `r|_{T_z} ∈ B_z` for
every `z ∈ Z` is the product of the Haar probabilities of the events `B_z` on `Λ_z^⊥`. -/
theorem haarAnnihilator_setOf_forall_restrictPieces_mem (hT : (Z : Set I).PairwiseDisjoint T)
    (hΛ : ∀ f, f ∈ Λ ↔ ∀ z, restrictPieces f z ∈ Λ' z)
    (B : (z : Z) → Set (T z → UnitAddCircle)) :
    haarAnnihilator Λ {r | ∀ z, restrictPieces r z ∈ B z} =
      ∏ z, haarAnnihilator (Λ' z) (B z) := by
  have hset : {r | ∀ z, restrictPieces r z ∈ B z} = piecesEquiv hT ⁻¹' Set.univ.pi B := by
    ext r
    simp [coe_piecesEquiv]
  rw [hset, ← MeasurableEquiv.map_apply, coe_piecesEquiv,
    map_restrictPieces_haarAnnihilator hT hΛ, Measure.pi_pi]

end Product

end SandpileBall
