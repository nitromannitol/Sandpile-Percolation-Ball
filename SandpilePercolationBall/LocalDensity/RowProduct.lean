import SandpilePercolationBall.LocalDensity.RowProductHaar
import SandpilePercolationBall.LocalDensity.Props

/-!
# Product structure of the phase laws on a good row

Source, Section 3.1: "On a row as in Proposition `row` the law in the limit is a product
conditionally on the graph. Each marginal is invariant under every shift harmonic on
`V ∩ Q_{Am}(z)`, by pairing with `L w_z`. It can be computed locally by using just the witnesses
supported in `Q_{Am}(z)`."

Let `A`, `K` and the events `E_m` be as in Proposition `row` (`RowProperty d p A K E`). Almost
surely, for every `m ≥ 1` and every finite row `Z` of centres at spacing at least `K m` such that
`E_m(z)` holds at every `z ∈ Z`, with `S_z = V ∩ Q_{m+1}(z)` and `S = ⋃_{z ∈ Z} S_z`:

* the sets `S_z` are pairwise disjoint (this only needs `K m > 2 (m + 1)`);
* a phase `r` Haar distributed on the annihilator of `LL(S)` has independent restrictions
  `r|_{S_z}`, and `r|_{S_z}` is Haar distributed on the local group `𝒯_z`;
* the same holds after shifting each `r|_{S_z}` by the reduction modulo one of a real function
  harmonic on `V ∩ Q_{A m}(z)`.

Moreover, almost surely, on the event `E_m(z)` (a row with one centre) the local lattice of `z`
is `LL(S_z)`, so the local Haar law `localHaar ω z m A` is the Haar law of the annihilator of
`LL(S_z)`.

For a fixed configuration these follow from the deterministic statements on rows that split
(`RowSplits`) with pairwise disjoint sets `S_z`: `mem_compactLattice_biUnion_iff`,
`map_restrictPieces_haarAnnihilator_compactLattice`, `compactLattice_cubeSites_eq_localLattice`
and `map_restrictPieces_add_haarAnnihilator_compactLattice`. The invariance of each local Haar law
under harmonic shifts is `map_add_coe_localHaar`.

## Main statements

* `RowProperty.ae_rowSplits`: rows of good centres split.
* `RowProperty.pairwiseDisjoint_cubeSites`: the sets `S_z` on a row are pairwise disjoint.
* `RowProperty.ae_localLattice_eq_compactLattice`, `RowProperty.ae_localHaar_eq_haarAnnihilator`:
  the local group on `E_m(z)`.
* `RowProperty.ae_map_restrictPieces_haarAnnihilator`,
  `RowProperty.ae_haarAnnihilator_setOf_forall_add_mem`: the product structure on good rows.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}

namespace RowProperty

/-- Almost surely, every row of centres at spacing at least `K m` at which the events `E_m(z)`
hold splits. -/
theorem ae_rowSplits (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (Z : Finset (Site d)), IsRow Z (K * m) →
      (∀ z ∈ Z, shiftConfig z ω ∈ E m) → RowSplits ω Z m A := by
  filter_upwards [h.split] with ω hω m Z hZ hE f hf z
  exact hω m Z hZ hE f hf z z.2

/-- On a row of centres at spacing at least `K m` with `m ≥ 1`, the sets `S_z = V ∩ Q_{m+1}(z)`
are pairwise disjoint. -/
theorem pairwiseDisjoint_cubeSites (h : RowProperty d p A K E) {ω : Config d}
    {Z : Finset (Site d)} {m : ℕ} (hZ : IsRow Z (K * m)) (hm : 1 ≤ m) :
    (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1) := by
  refine hZ.pairwiseDisjoint_cubeSites ?_
  have hK : 17 ≤ K := by have := h.lt; omega
  calc 2 * (m + 1) < 17 * m := by omega
    _ ≤ K * m := Nat.mul_le_mul_right m hK

/-- **The local group on `E_m(z)`.** Almost surely, whenever `E_m(z)` holds, the local lattice of
`z` is `LL(S_z)`: a charge on `S_z = V ∩ Q_{m+1}(z)` is compactly representable exactly when it is
represented by a witness supported in `V ∩ Q_{A m}(z)`. -/
theorem ae_localLattice_eq_compactLattice (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (z : Site d), shiftConfig z ω ∈ E m →
      localLattice ω z m A = compactLattice ω (cubeSites ω z (m + 1)) := by
  filter_upwards [h.ae_rowSplits] with ω hω m z hz
  have hsplit : RowSplits ω {z} m A :=
    hω m {z} (isRow_singleton z (K * m)) fun y hy => Finset.mem_singleton.1 hy ▸ hz
  exact (compactLattice_cubeSites_eq_localLattice hsplit ⟨z, Finset.mem_singleton_self z⟩).symm

/-- Almost surely, whenever `E_m(z)` holds, the local Haar law of `z` is the Haar law of the
annihilator of `LL(S_z)`. -/
theorem ae_localHaar_eq_haarAnnihilator (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (z : Site d), shiftConfig z ω ∈ E m →
      localHaar ω z m A = haarAnnihilator (compactLattice ω (cubeSites ω z (m + 1))) := by
  filter_upwards [h.ae_localLattice_eq_compactLattice] with ω hω m z hz
  rw [localHaar, hω m z hz]

/-- **Product structure on a good row.** Almost surely, for every `m ≥ 1` and every row `Z` of
centres at spacing at least `K m` at which the events `E_m(z)` hold, if `r` is Haar distributed on
the annihilator of `LL(S)`, `S = ⋃_{z ∈ Z} S_z`, then the restrictions `r|_{S_z}` are independent
and `r|_{S_z}` is Haar distributed on the local group `𝒯_z`. -/
theorem ae_map_restrictPieces_haarAnnihilator (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ m : ℕ, 1 ≤ m → ∀ Z : Finset (Site d), IsRow Z (K * m) →
      (∀ z ∈ Z, shiftConfig z ω ∈ E m) →
      (haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))).map
        restrictPieces = Measure.pi fun z : Z => localHaar ω z m A := by
  filter_upwards [h.ae_rowSplits] with ω hω m hm Z hZ hE
  exact map_restrictPieces_haarAnnihilator_compactLattice (h.pairwiseDisjoint_cubeSites hZ hm)
    (hω m Z hZ hE)

/-- **Product structure on a good row, after harmonic shifts.** Almost surely, for every `m ≥ 1`
and every row `Z` of centres at spacing at least `K m` at which the events `E_m(z)` hold, and for
real functions `u_z` harmonic on `V ∩ Q_{A m}(z)`, the Haar probability on the annihilator of
`LL(S)` that `r|_{S_z} + u_z ∈ B_z` (modulo one) for every `z ∈ Z` is the product over `z ∈ Z` of
the local Haar probabilities of the events `B_z`. -/
theorem ae_haarAnnihilator_setOf_forall_add_mem (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ m : ℕ, 1 ≤ m → ∀ Z : Finset (Site d), IsRow Z (K * m) →
      (∀ z ∈ Z, shiftConfig z ω ∈ E m) → ∀ u : Z → Site d → ℝ,
      (∀ z : Z, ∀ x ∈ latticeCube (z : Site d) (A * m), x ∈ infiniteCluster ω →
        laplacian ω (u z) x = 0) →
      ∀ B : (z : Z) → Set (cubeSites ω z (m + 1) → UnitAddCircle),
      haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))
          {r | ∀ z, restrictPieces r z +
            (fun s : cubeSites ω z (m + 1) => (u z s : UnitAddCircle)) ∈ B z} =
        ∏ z : Z, localHaar ω z m A (B z) := by
  filter_upwards [h.ae_rowSplits] with ω hω m hm Z hZ hE u hu B
  exact haarAnnihilator_compactLattice_setOf_forall_add_mem (h.pairwiseDisjoint_cubeSites hZ hm)
    (hω m Z hZ hE) hu B

end RowProperty

end SandpileBall
