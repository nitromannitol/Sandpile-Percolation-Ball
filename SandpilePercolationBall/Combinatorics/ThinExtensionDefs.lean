import SandpilePercolationBall.Combinatorics.Components
import SandpilePercolationBall.Combinatorics.FilledThickening

/-!
# The perimeter bound at a root

Tiles of side `l` are indexed by `ℤ^d` (`tileIndex`). Let `w` be a real function vanishing
outside a finite set `S` of sites of the infinite cluster `V`, and let `A` be a set of *allowed*
tiles containing every tile where `L w ≠ 0`. The marked tiles are the tiles of the nonzero values
of `w` together with the allowed tiles; `markedComponent l w S A τ` is the component of `τ` among
them under sup-distance adjacency of range two. For a component `C`, write `F` for its filled
thickening and `N = #(∂F)` for the number of outgoing oriented edges of `F`.

The perimeter bound (perim) of the source says that with probability tending to one as `n → ∞`,
simultaneously for all such components with `N ≥ n` which come within sup distance `C_* N` of a
given root `ρ`,

* `N ≤ C₁ b₀`, when all `b₀` allowed tiles of the component lie within sup distance five of the
  boundary (`PerimLineOne`);
* `N ≤ C₂ j M^(d-1)`, when the allowed tiles are exactly the tiles of index cubes of radius
  `M ≥ 1` about centres on a row with gaps at least three between the cubes, and `j` of these
  cubes belong to the component (`PerimLineTwo`).

`PerimAt ω l ρ n C₁ C₂ C_*` is the conjunction of the two lines for the configuration `ω`.

"Within sup distance five of the boundary" is measured from the base point `b.1` of a boundary
bond `b = (b.1, i)` joining `b.1` and `b.1 + eᵢ`. A row with gaps at least three is a set `Y` of
centres agreeing in all coordinates but the first, any two distinct ones differing by at least
`2M + 3` in some coordinate (this is `IsRow Y (2 * M + 3)` of the local density interface).

## Main definitions

* `nonzeroTiles l w S`: the tiles of the nonzero values of `w` on `S`.
* `markedComponent l w S A τ`: the component of `τ` among the marked tiles.
* `cubeTiles Y M`: the tiles of the index cubes of radius `M` about the points of `Y`.
* `PerimLineOne`, `PerimLineTwo`, `PerimAt`: the two lines of (perim) at a root.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The component of the tile `τ` among the marked tiles of `w` and `A` (the tiles of the nonzero
values of `w` on `S`, and the allowed tiles `A`), under sup-distance adjacency of range two. -/
noncomputable def markedComponent (l : ℕ) (w : Site d → ℝ) (S A : Finset (Site d))
    (τ : Site d) : Finset (Site d) :=
  componentFor (supAdj 2) (markedTiles l w S A) τ

/-! ### Nonzero tiles -/

section NonzeroTiles

variable {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)}

open scoped Classical in
/-- The tiles of side `l` containing a site of `S` at which `w` does not vanish. -/
noncomputable def nonzeroTiles (l : ℕ) (w : Site d → ℝ) (S : Finset (Site d)) :
    Finset (Site d) :=
  {y ∈ S | w y ≠ 0}.image (tileIndex l)

theorem mem_nonzeroTiles {τ : Site d} :
    τ ∈ nonzeroTiles l w S ↔ ∃ y ∈ S, w y ≠ 0 ∧ tileIndex l y = τ := by
  classical
  simp only [nonzeroTiles, mem_image, mem_filter, and_assoc]

theorem nonzeroTiles_subset_markedTiles (A : Finset (Site d)) :
    nonzeroTiles l w S ⊆ markedTiles l w S A :=
  fun _ h => mem_markedTiles.2 (.inl (mem_nonzeroTiles.1 h))

theorem mem_nonzeroTiles_or_of_mem_markedTiles {A : Finset (Site d)} {τ : Site d}
    (h : τ ∈ markedTiles l w S A) : τ ∈ nonzeroTiles l w S ∨ τ ∈ A :=
  (mem_markedTiles.1 h).imp_left mem_nonzeroTiles.2

end NonzeroTiles

/-- The tiles of the index cubes of sup radius `M` about the points of `Y`. -/
def cubeTiles (Y : Finset (Site d)) (M : ℕ) : Finset (Site d) :=
  Y.biUnion fun y => boxFinsetAt y M

theorem mem_cubeTiles {Y : Finset (Site d)} {M : ℕ} {τ : Site d} :
    τ ∈ cubeTiles Y M ↔ ∃ y ∈ Y, ∀ i, |τ i - y i| ≤ M := by
  simp only [cubeTiles, mem_biUnion, mem_boxFinsetAt]

/-- **First line of (perim) at the root `ρ`**, with threshold `n` and constants `C₁`, `C_*`.
Let `w` vanish outside a finite set `S` of sites of the infinite cluster, and let the allowed
tiles `A` contain every tile where `L w ≠ 0`. Consider a component `C` of the marked tiles, with
filled thickening `F` and `N = #(∂F)`. If `N ≥ n`, some tile of `C` lies within sup distance
`C_* N` of `ρ`, and every allowed tile of `C` lies within sup distance five of the base point of
a bond of `∂F`, then `N ≤ C₁ b₀`, where `b₀` is the number of allowed tiles of `C`. -/
def PerimLineOne (ω : Config d) (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ Cstar : ℝ) : Prop :=
  ∀ (w : Site d → ℝ) (S A : Finset (Site d)) (τ : Site d),
    (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ x ∉ S, w x = 0) →
    (∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A) →
    n ≤ #(edgeBoundary (filledThickening (markedComponent l w S A τ))) →
    (∃ c ∈ markedComponent l w S A τ, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤
      Cstar * #(edgeBoundary (filledThickening (markedComponent l w S A τ)))) →
    (∀ a ∈ markedComponent l w S A τ, a ∈ A →
      ∃ b ∈ edgeBoundary (filledThickening (markedComponent l w S A τ)),
        ∀ i, |a i - b.1 i| ≤ 5) →
    (#(edgeBoundary (filledThickening (markedComponent l w S A τ))) : ℝ) ≤
      C₁ * #{a ∈ markedComponent l w S A τ | a ∈ A}

/-- **Second line of (perim) at the root `ρ`**, with threshold `n` and constants `C₂`, `C_*`.
Let `Y` be the centres of index cubes of radius `M ≥ 1` on a row (all centres agree in every
coordinate but the first) with gaps at least three between the cubes (distinct centres differ by
at least `2M + 3` in some coordinate). Let `w` vanish outside a finite set `S` of sites of the
infinite cluster, with `L w ≠ 0` only on tiles of the cubes, and let the allowed tiles be all
tiles of the cubes. Consider a component `C` of the marked tiles, with filled thickening `F` and
`N = #(∂F)`. If `N ≥ n` and some tile of `C` lies within sup distance `C_* N` of `ρ`, then
`N ≤ C₂ j M^(d-1)`, where `j` is the number of cubes whose centre lies in `C`. -/
def PerimLineTwo (ω : Config d) (l : ℕ) (ρ : Site d) (n : ℕ) (C₂ Cstar : ℝ) : Prop :=
  ∀ (w : Site d → ℝ) (S Y : Finset (Site d)) (M : ℕ) (τ : Site d),
    (S : Set (Site d)) ⊆ infiniteCluster ω → (∀ x ∉ S, w x = 0) → 1 ≤ M →
    (∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i) →
    (∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' → ∃ i, ((2 * M + 3 : ℕ) : ℤ) ≤ |y i - y' i|) →
    (∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ cubeTiles Y M) →
    n ≤ #(edgeBoundary (filledThickening (markedComponent l w S (cubeTiles Y M) τ))) →
    (∃ c ∈ markedComponent l w S (cubeTiles Y M) τ, ∀ i, ((|c i - ρ i| : ℤ) : ℝ) ≤
      Cstar * #(edgeBoundary (filledThickening (markedComponent l w S (cubeTiles Y M) τ)))) →
    (#(edgeBoundary (filledThickening (markedComponent l w S (cubeTiles Y M) τ))) : ℝ) ≤
      C₂ * #{y ∈ Y | y ∈ markedComponent l w S (cubeTiles Y M) τ} * (M : ℝ) ^ (d - 1)

/-- **The perimeter bound (perim) at the root `ρ`** for the configuration `ω`: both lines, with
threshold `n`, constants `C₁, C₂` and range factor `C_*`. -/
structure PerimAt (ω : Config d) (l : ℕ) (ρ : Site d) (n : ℕ) (C₁ C₂ Cstar : ℝ) : Prop where
  lineOne : PerimLineOne ω l ρ n C₁ Cstar
  lineTwo : PerimLineTwo ω l ρ n C₂ Cstar

end SandpileBall
