import SandpilePercolationBall.LocalDensity.RowProductHaar
import SandpilePercolationBall.LocalDensity.Props

/-!
# The Haar laws on a row are a product

Let `A`, `K` and the events `E_m` be as in Proposition 3.5 (`RowProperty`). This file proves a
form of Lemma 5.2. Almost surely, for every `m ≥ 1` and every row `Z` with mutual distances at
least `K m` on which the events `E_m(z)` hold, the sets `S_z = V ∩ Q_{m+1}(z)` are disjoint; if
`r` has the Haar law on `L(S)^⊥`, `S = ⋃_{z ∈ Z} S_z`, then the restrictions `r|_{S_z}` are
independent with the Haar laws on `L_z^⊥`; and this persists after adding to each `r|_{S_z}` the
class of a real function harmonic on `V ∩ Q_{A m}(z)`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {p : unitInterval} {A K : ℕ} {E : ℕ → Set (Config d)}

namespace RowProperty

/-- Almost surely, every row with mutual distances at least `K m` at which the events `E_m(z)`
hold satisfies `RowSplits`. -/
theorem ae_rowSplits (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (Z : Finset (Site d)), IsRow Z (K * m) →
      (∀ z ∈ Z, shiftConfig z ω ∈ E m) → RowSplits ω Z m A := by
  filter_upwards [h.split] with ω hω m Z hZ hE f hf z
  exact hω m Z hZ hE f hf z z.2

/-- On a row with mutual distances at least `K m`, `m ≥ 1`, the sets `S_z = V ∩ Q_{m+1}(z)` are
pairwise disjoint. -/
theorem pairwiseDisjoint_cubeSites (h : RowProperty d p A K E) {ω : Config d}
    {Z : Finset (Site d)} {m : ℕ} (hZ : IsRow Z (K * m)) (hm : 1 ≤ m) :
    (Z : Set (Site d)).PairwiseDisjoint fun z => cubeSites ω z (m + 1) := by
  refine hZ.pairwiseDisjoint_cubeSites ?_
  have hK : 17 ≤ K := by have := h.lt; omega
  calc 2 * (m + 1) < 17 * m := by omega
    _ ≤ K * m := Nat.mul_le_mul_right m hK

/-- **The lattice `L_z` on `E_m(z)`.** Almost surely, whenever `E_m(z)` holds, `L_z` is `L(S_z)`: a
charge on `S_z = V ∩ Q_{m+1}(z)` has a compact potential exactly when it has one supported in
`V ∩ Q_{A m}(z)`. -/
theorem ae_localLattice_eq_compactLattice (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (z : Site d), shiftConfig z ω ∈ E m →
      localLattice ω z m A = compactLattice ω (cubeSites ω z (m + 1)) := by
  filter_upwards [h.ae_rowSplits] with ω hω m z hz
  have hsplit : RowSplits ω {z} m A :=
    hω m {z} (isRow_singleton z (K * m)) fun y hy => Finset.mem_singleton.1 hy ▸ hz
  exact (compactLattice_cubeSites_eq_localLattice hsplit ⟨z, Finset.mem_singleton_self z⟩).symm

/-- Almost surely, whenever `E_m(z)` holds, the Haar law `localHaar ω z m A` on `L_z^⊥` is the
Haar law on `L(S_z)^⊥`. -/
theorem ae_localHaar_eq_haarAnnihilator (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ (m : ℕ) (z : Site d), shiftConfig z ω ∈ E m →
      localHaar ω z m A = haarAnnihilator (compactLattice ω (cubeSites ω z (m + 1))) := by
  filter_upwards [h.ae_localLattice_eq_compactLattice] with ω hω m z hz
  rw [localHaar, hω m z hz]

/-- **Product structure on a row.** Almost surely, for every `m ≥ 1` and every row `Z` with mutual
distances at least `K m` at which the events `E_m(z)` hold, if `r` has the Haar law on `L(S)^⊥`,
`S = ⋃_{z ∈ Z} S_z`, then the restrictions `r|_{S_z}` are independent and `r|_{S_z}` has the Haar
law on `L_z^⊥`. -/
theorem ae_map_restrictPieces_haarAnnihilator (h : RowProperty d p A K E) :
    ∀ᵐ ω ∂percolation d p, ∀ m : ℕ, 1 ≤ m → ∀ Z : Finset (Site d), IsRow Z (K * m) →
      (∀ z ∈ Z, shiftConfig z ω ∈ E m) →
      (haarAnnihilator (compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))).map
        restrictPieces = Measure.pi fun z : Z => localHaar ω z m A := by
  filter_upwards [h.ae_rowSplits] with ω hω m hm Z hZ hE
  exact map_restrictPieces_haarAnnihilator_compactLattice (h.pairwiseDisjoint_cubeSites hZ hm)
    (hω m Z hZ hE)

/-- **Product structure on a row, after harmonic shifts.** Almost surely, for every `m ≥ 1` and
every row `Z` with mutual distances at least `K m` at which the events `E_m(z)` hold, and for real
functions `u_z` harmonic on `V ∩ Q_{A m}(z)`, the Haar probability on `L(S)^⊥` that
`r|_{S_z} + {u_z} ∈ B_z` for every `z ∈ Z` is the product over `z ∈ Z` of the Haar probabilities
of `B_z` on `L_z^⊥`. -/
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
