import SandpilePercolationBall.LocalDensity.RowProductLattice
import SandpilePercolationBall.LocalDensity.InterfacePairing

/-!
# The Haar law of phases on a good row is a product

Fix a configuration `ω`, a finite set `Z` of centres and an integer `m`, put
`S_z = V ∩ Q_{m+1}(z)` and `S = ⋃_{z ∈ Z} S_z`, and assume that the sets `S_z` are pairwise
disjoint and that the row splits (the conclusion of Proposition `row`). Let `r` be Haar
distributed on the annihilator `𝒯(S)` of `LL(S)`. Then:

* the restrictions `r|_{S_z}`, `z ∈ Z`, are independent, and `r|_{S_z}` is Haar distributed on
  the local group `𝒯_z`, the annihilator of the local lattice of `z`;
* the local group `𝒯_z` is `𝒯(S_z)`, so the marginal on `S_z` is also the restriction of the Haar
  law on `𝒯(S)` to `S_z`; this part does not use disjointness;
* the product structure persists after shifting each restriction `r|_{S_z}` by the reduction
  modulo one of a real function harmonic on `V ∩ Q_{A m}(z)`, since each local Haar law is
  invariant under such shifts (`map_add_coe_localHaar`).

## Main statements

* `map_restrictPieces_haarAnnihilator_compactLattice`,
  `haarAnnihilator_compactLattice_setOf_forall_mem`: the product structure.
* `map_restrictPiece_haarAnnihilator_compactLattice`,
  `localHaar_eq_haarAnnihilator_compactLattice`: the marginals.
* `map_restrictPieces_add_haarAnnihilator_compactLattice`,
  `haarAnnihilator_compactLattice_setOf_forall_add_mem`: the product structure after harmonic
  shifts.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {Z : Finset (Site d)} {m A : ℕ}

/-- **Product structure of the Haar law of phases on a row.** Let the sets `S_z = V ∩ Q_{m+1}(z)`,
`z ∈ Z`, be pairwise disjoint and let the row split. If `r` is Haar distributed on the
annihilator of `LL(S)`, `S = ⋃_{z ∈ Z} S_z`, then the restrictions `r|_{S_z}` are independent and
`r|_{S_z}` is Haar distributed on the local group `𝒯_z`. -/
theorem map_restrictPieces_haarAnnihilator_compactLattice
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) :
    (haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))).map
        restrictPieces = Measure.pi fun z : Z => localHaar ω z m A :=
  map_restrictPieces_haarAnnihilator hT (mem_compactLattice_biUnion_iff hT hsplit)

/-- **Product structure of the Haar law of phases on a row, on product events.** Under the
hypotheses of `map_restrictPieces_haarAnnihilator_compactLattice`, the probability that
`r|_{S_z} ∈ B_z` for every `z ∈ Z` is the product of the local Haar probabilities of the events
`B_z`. -/
theorem haarAnnihilator_compactLattice_setOf_forall_mem
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) (B : (z : Z) → Set (cubeSites ω z (m + 1) → UnitAddCircle)) :
    haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))
        {r | ∀ z, restrictPieces r z ∈ B z} = ∏ z : Z, localHaar ω z m A (B z) :=
  haarAnnihilator_setOf_forall_restrictPieces_mem hT (mem_compactLattice_biUnion_iff hT hsplit) B

/-- **The marginals on a row.** For every centre `z` of a row that splits, the restriction to
`S_z` of a phase Haar distributed on the annihilator of `LL(S)` is Haar distributed on the local
group `𝒯_z`. -/
theorem map_restrictPiece_haarAnnihilator_compactLattice (hsplit : RowSplits ω Z m A) (z : Z) :
    (haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))).map
        (fun r => restrictPieces r z) = localHaar ω z m A := by
  rw [localHaar, ← compactLattice_cubeSites_eq_localLattice hsplit z]
  exact map_restrict_haarAnnihilator_compactLattice
    (Finset.subset_biUnion_of_mem (fun z => cubeSites ω z (m + 1)) z.2)

/-- For every centre `z` of a row that splits, the local group `𝒯_z` is the annihilator `𝒯(S_z)`
of `LL(S_z)`, so the two Haar laws agree. -/
theorem localHaar_eq_haarAnnihilator_compactLattice (hsplit : RowSplits ω Z m A) (z : Z) :
    localHaar ω z m A = haarAnnihilator (compactLattice ω (cubeSites ω z (m + 1))) := by
  rw [localHaar, compactLattice_cubeSites_eq_localLattice hsplit z]

/-! ### Harmonic shifts -/

/-- The local Haar probability of an event is unchanged when the event is translated by the
reduction modulo one of a real function harmonic on `V ∩ Q_{A m}(z)`. -/
theorem localHaar_preimage_add_coe {z : Site d} {u : Site d → ℝ}
    (hu : ∀ x ∈ latticeCube z (A * m), x ∈ infiniteCluster ω → laplacian ω u x = 0)
    (B : Set (cubeSites ω z (m + 1) → UnitAddCircle)) :
    localHaar ω z m A ((· + fun s : cubeSites ω z (m + 1) => (u s : UnitAddCircle)) ⁻¹' B) =
      localHaar ω z m A B := by
  calc localHaar ω z m A ((· + fun s : cubeSites ω z (m + 1) => (u s : UnitAddCircle)) ⁻¹' B)
      = (localHaar ω z m A).map (· + fun s : cubeSites ω z (m + 1) => (u s : UnitAddCircle))
          B :=
        ((MeasurableEquiv.addRight fun s : cubeSites ω z (m + 1) =>
          (u s : UnitAddCircle)).map_apply B).symm
    _ = localHaar ω z m A B := by rw [map_add_coe_localHaar hu]

/-- **Product structure after harmonic shifts.** Under the hypotheses of
`map_restrictPieces_haarAnnihilator_compactLattice`, let `u_z` be a real function harmonic on
`V ∩ Q_{A m}(z)` for each `z ∈ Z`. If `r` is Haar distributed on the annihilator of `LL(S)`, then
the shifted restrictions `r|_{S_z} + u_z` (modulo one) are independent, and each is Haar
distributed on the local group `𝒯_z`. -/
theorem map_restrictPieces_add_haarAnnihilator_compactLattice
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) {u : Z → Site d → ℝ}
    (hu : ∀ z : Z, ∀ x ∈ latticeCube (z : Site d) (A * m), x ∈ infiniteCluster ω →
      laplacian ω (u z) x = 0) :
    (haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))).map
        (fun r z => restrictPieces r z +
          fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle)) =
      Measure.pi fun z : Z => localHaar ω z m A := by
  have hmeas (z : Z) : Measurable
      (· + fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle)) :=
    (continuous_id.add continuous_const).measurable
  have hg : Measurable fun (y : (z : Z) → cubeSites ω z (m + 1) → UnitAddCircle) z =>
      y z + fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle) :=
    Measurable.of_eval fun z => (hmeas z).comp (measurable_pi_apply z)
  refine (Measure.map_map hg measurable_restrictPieces).symm.trans ?_
  rw [map_restrictPieces_haarAnnihilator_compactLattice hT hsplit,
    Measure.pi_map_pi fun z => (hmeas z).aemeasurable]
  congr 1
  funext z
  exact map_add_coe_localHaar (hu z)

/-- **Product structure after harmonic shifts, on product events.** Under the hypotheses of
`map_restrictPieces_add_haarAnnihilator_compactLattice`, the probability that
`r|_{S_z} + u_z ∈ B_z` (modulo one) for every `z ∈ Z` is the product of the local Haar
probabilities of the events `B_z`. -/
theorem haarAnnihilator_compactLattice_setOf_forall_add_mem
    (hT : (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1))
    (hsplit : RowSplits ω Z m A) {u : Z → Site d → ℝ}
    (hu : ∀ z : Z, ∀ x ∈ latticeCube (z : Site d) (A * m), x ∈ infiniteCluster ω →
      laplacian ω (u z) x = 0)
    (B : (z : Z) → Set (cubeSites ω z (m + 1) → UnitAddCircle)) :
    haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))
        {r | ∀ z, restrictPieces r z +
          (fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle)) ∈ B z} =
      ∏ z : Z, localHaar ω z m A (B z) :=
  (haarAnnihilator_compactLattice_setOf_forall_mem hT hsplit fun z =>
    (· + fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle)) ⁻¹' B z).trans
      (Finset.prod_congr rfl fun z _ => localHaar_preimage_add_coe (hu z) (B z))

end SandpileBall
