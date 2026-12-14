import SandpilePercolationBall.LocalDensity.Recurrent
import SandpilePercolationBall.Percolation.Laplacian
import SandpilePercolationBall.Lattice.Animals

/-!
# Restricting a finitely supported function to a component of its marked tiles

Partition `ℤ^d` into tiles of side `l ≥ 1`: the tile with index `τ ∈ ℤ^d` is the box
`l • τ + [0, l)^d`, and `tileIndex l x` is the index of the tile containing the site `x`
(`tileIndex_eq_iff`). The endpoints of an open bond differ by at most one in each coordinate, so
their tile indices are at sup distance at most one (`abs_tileIndex_sub_le_one_of_openAdj`).

Let `w` be a function on sites vanishing outside a finite set `S`, and let `A` be a set of
*allowed* tiles containing every tile at which `laplacian ω w` does not vanish. The *marked*
tiles (`markedTiles`) are the tiles containing a site where `w ≠ 0`, together with the allowed
tiles. Join two marked tiles when their indices are at sup distance at most two, and let `C` be
a component (`componentFor`).

Restricting `w` to the tiles of `C`, `w_C = w · 1_{tiles of C}` (`tileRestrict`), gives exactly
the corresponding part of the Laplacian: `L w_C = (L w) · 1_{tiles of C}`. Indeed, no site sees
nonzero values of `w` in tiles of two different components, since tiles adjacent to a common
tile are at sup distance at most two. At a site `x` whose tile is not in `C` but which has an
open neighbour in a tile of `C`, the values of `w` seen from `x` all lie in tiles of `C`, so
`L w_C x = L w x`; and `L w x = 0`, since otherwise the tile of `x` would be allowed, hence marked
and joined to `C`.

Consequently every component on which `w_C` does not vanish contains an allowed tile: otherwise
`L w_C` vanishes identically, and a function vanishing outside a finite set of sites of the
infinite cluster with vanishing Laplacian there is zero, by the maximum principle.

The hypothesis that the tiles where `L w ≠ 0` are allowed cannot be dropped: for `d = 1`,
`l = 1`, `A = ∅` and `w` the indicator of a site `y` with an open bond to `y + 1`, the only
component is `{y}`, while `L w_C (y + 1) = -1`.

## Main definitions

* `tileIndex l x`: the index of the tile of side `l` containing `x`.
* `tileRestrict l C f`: the restriction of `f` to the tiles with indices in `C`, extended by zero.
* `componentFor r M a`: the component of `a` in a finite set `M` for a relation `r`.
* `markedTiles l w S A`: the tiles of the nonzero values of `w` together with the allowed tiles.

## Main statements

* `laplacian_tileRestrict`: `L w_C = (L w) · 1_{tiles of C}` for every set `C` of tile indices
  that no marked index outside `C` sees within sup distance two.
* `tileRestrict_eq_zero`: the restriction vanishes if moreover `C` contains no tile where
  `L w ≠ 0`.
* `laplacian_tileRestrict_componentFor`, `exists_mem_allowed_of_tileRestrict_ne_zero`: the same
  statements for a component of the marked tiles.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Tiles -/

section Tiles

/-- The index of the tile of side `l` containing the site `x`. For `l ≥ 1` the tile with index
`τ` is the box `l • τ + [0, l)^d`; see `tileIndex_eq_iff`. -/
def tileIndex (l : ℕ) (x : Site d) : Site d := fun i => x i / (l : ℤ)

@[simp]
theorem tileIndex_apply (l : ℕ) (x : Site d) (i : Fin d) : tileIndex l x i = x i / (l : ℤ) :=
  rfl

/-- For `l ≥ 1`, the tile with index `τ` is the box `l • τ + [0, l)^d`. -/
theorem tileIndex_eq_iff {l : ℕ} (hl : 0 < l) {x τ : Site d} :
    tileIndex l x = τ ↔ ∀ i, (l : ℤ) * τ i ≤ x i ∧ x i < (l : ℤ) * τ i + l := by
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [tileIndex_apply]
  constructor
  · intro h
    have h₁ := (Int.le_ediv_iff_mul_le hl').1 h.ge
    have h₂ := (Int.ediv_lt_iff_lt_mul hl').1 (h.le.trans_lt (lt_add_one (τ i)))
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    have h₃ : τ i ≤ x i / l := (Int.le_ediv_iff_mul_le hl').2 (by linarith)
    have h₄ : x i / l < τ i + 1 := (Int.ediv_lt_iff_lt_mul hl').2 (by linarith)
    exact le_antisymm (Int.lt_add_one_iff.1 h₄) h₃

/-- Integers at distance at most one have quotients by `l` at distance at most one. -/
theorem abs_ediv_sub_ediv_le_one (l : ℕ) {a b : ℤ} (h : |a - b| ≤ 1) :
    |a / (l : ℤ) - b / (l : ℤ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  have key : ∀ a b : ℤ, b ≤ a → a ≤ b + 1 → b / (l : ℤ) ≤ a / l ∧ a / (l : ℤ) ≤ b / l + 1 := by
    intro a b h₁ h₂
    refine ⟨Int.ediv_le_ediv hl' h₁, ?_⟩
    calc a / (l : ℤ) ≤ (b + 1 * l) / l := Int.ediv_le_ediv hl' (by omega)
      _ = b / l + 1 := Int.add_mul_ediv_right b 1 hl'.ne'
  rw [abs_le] at h ⊢
  rcases le_total b a with hab | hab
  · obtain ⟨h₁, h₂⟩ := key a b hab (by linarith)
    constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := key b a hab (by linarith)
    constructor <;> linarith

/-- The endpoints of an open bond lie in tiles whose indices are at sup distance at most one. -/
theorem abs_tileIndex_sub_le_one_of_openAdj {ω : Config d} {x y : Site d} (h : OpenAdj ω x y)
    (l : ℕ) (i : Fin d) : |tileIndex l x i - tileIndex l y i| ≤ 1 :=
  abs_ediv_sub_ediv_le_one l (abs_sub_le_one_of_openAdj h i)

/-- The restriction of `f` to the tiles of side `l` with indices in `C`, extended by zero. -/
noncomputable def tileRestrict {G : Type*} [Zero G] (l : ℕ) (C : Set (Site d))
    (f : Site d → G) : Site d → G :=
  (tileIndex l ⁻¹' C).indicator f

variable {G : Type*} [Zero G] {l : ℕ} {C : Set (Site d)} {f : Site d → G} {x : Site d}

theorem tileRestrict_of_mem (h : tileIndex l x ∈ C) : tileRestrict l C f x = f x :=
  Set.indicator_of_mem (s := tileIndex l ⁻¹' C) h f

theorem tileRestrict_of_notMem (h : tileIndex l x ∉ C) : tileRestrict l C f x = 0 :=
  Set.indicator_of_notMem (s := tileIndex l ⁻¹' C) h f

theorem tileRestrict_apply [Decidable (tileIndex l x ∈ C)] :
    tileRestrict l C f x = if tileIndex l x ∈ C then f x else 0 := by
  split_ifs with h
  exacts [tileRestrict_of_mem h, tileRestrict_of_notMem h]

end Tiles

/-! ### Restriction to a separated set of tiles -/

section Restriction

variable {G : Type*} [AddCommGroup G] {ω : Config d} {l : ℕ} {w : Site d → G}
  {M C : Set (Site d)}

/-- If no index of `M` outside `C` is at sup distance at most two from `C`, every index of `M`
within sup distance two of an index of `C` lies in `C`. -/
private theorem mem_of_abs_sub_le_two (hC : ∀ a ∈ C, ∀ b ∈ M, supAdj 2 a b → b ∈ C)
    {a b : Site d} (ha : a ∈ C) (hb : b ∈ M) (hab : ∀ i, |a i - b i| ≤ 2) : b ∈ C := by
  by_cases h : a = b
  · exact h ▸ ha
  · exact hC a ha b hb ⟨h, fun i => by exact_mod_cast hab i⟩

/-- **Restriction to separated tiles.** Let `M` be a set of tile indices containing the tiles of
the nonzero values of `w` and the tiles where `laplacian ω w` does not vanish, and let `C` be a
set of tile indices such that no index of `M` outside `C` is at sup distance at most two from an
index of `C` (for instance a component of `M` for `supAdj 2`). Then the Laplacian of the
restriction of `w` to the tiles of `C` is the restriction of the Laplacian of `w`. -/
theorem laplacian_tileRestrict_apply (hC : ∀ a ∈ C, ∀ b ∈ M, supAdj 2 a b → b ∈ C)
    (hw : ∀ x, w x ≠ 0 → tileIndex l x ∈ M)
    (hL : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ M) (x : Site d) :
    laplacian ω (tileRestrict l C w) x = tileRestrict l C (laplacian ω w) x := by
  have hnb : ∀ y, OpenAdj ω x y → ∀ i, |tileIndex l x i - tileIndex l y i| ≤ 1 :=
    fun y hy i => abs_tileIndex_sub_le_one_of_openAdj hy l i
  -- At a site whose tile is within sup distance two of a tile of `C`, the restriction is `w`.
  have hagree : ∀ a ∈ C, ∀ y, (∀ i, |a i - tileIndex l y i| ≤ 2) →
      tileRestrict l C w y = w y := by
    intro a ha y hy
    by_cases hyC : tileIndex l y ∈ C
    · exact tileRestrict_of_mem hyC
    · rw [tileRestrict_of_notMem hyC]
      by_contra hne
      exact hyC (mem_of_abs_sub_le_two hC ha (hw y (Ne.symm hne)) hy)
  by_cases hx : tileIndex l x ∈ C
  · rw [tileRestrict_of_mem hx]
    exact laplacian_congr (tileRestrict_of_mem hx) fun y hy =>
      hagree _ hx y fun i => (hnb y hy i).trans (by norm_num)
  · rw [tileRestrict_of_notMem hx]
    by_cases hy₀ : ∃ y₀, OpenAdj ω x y₀ ∧ tileIndex l y₀ ∈ C
    · -- `x` sees the tile of `C` of its neighbour `y₀`; every value seen from `x` lies in `C`.
      obtain ⟨y₀, hxy₀, hy₀C⟩ := hy₀
      have hx₀ : ∀ i, |tileIndex l y₀ i - tileIndex l x i| ≤ 1 := fun i => by
        rw [abs_sub_comm]
        exact hnb y₀ hxy₀ i
      have hnear : ∀ y, OpenAdj ω x y → ∀ i, |tileIndex l y₀ i - tileIndex l y i| ≤ 2 := by
        intro y hy i
        calc |tileIndex l y₀ i - tileIndex l y i|
            ≤ |tileIndex l y₀ i - tileIndex l x i| + |tileIndex l x i - tileIndex l y i| :=
              abs_sub_le _ _ _
          _ ≤ 1 + 1 := add_le_add (hx₀ i) (hnb y hy i)
          _ = 2 := by norm_num
      have hx₂ : ∀ i, |tileIndex l y₀ i - tileIndex l x i| ≤ 2 := fun i =>
        (hx₀ i).trans (by norm_num)
      rw [laplacian_congr (hagree _ hy₀C x hx₂) fun y hy => hagree _ hy₀C y (hnear y hy)]
      by_contra hne
      exact hx (mem_of_abs_sub_le_two hC hy₀C (hL x hne) hx₂)
    · -- `x` sees no tile of `C`, so the restriction vanishes at `x` and its neighbours.
      push Not at hy₀
      rw [laplacian_congr (g := fun _ => (0 : G)) (tileRestrict_of_notMem hx)
        fun y hy => tileRestrict_of_notMem (hy₀ y hy), laplacian_const]

/-- **Restriction to separated tiles**, as an identity of functions. -/
theorem laplacian_tileRestrict (hC : ∀ a ∈ C, ∀ b ∈ M, supAdj 2 a b → b ∈ C)
    (hw : ∀ x, w x ≠ 0 → tileIndex l x ∈ M)
    (hL : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ M) :
    laplacian ω (tileRestrict l C w) = tileRestrict l C (laplacian ω w) :=
  funext (laplacian_tileRestrict_apply hC hw hL)

end Restriction

section MaximumPrinciple

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {ω : Config d}
  {l : ℕ} {w : Site d → G} {M C : Set (Site d)} {S : Finset (Site d)}

/-- **The maximum principle for separated tiles.** In the setting of `laplacian_tileRestrict`,
suppose that `w` vanishes outside a finite set `S` of sites of the infinite cluster and that `C`
contains no tile where `laplacian ω w` does not vanish. Then the restriction of `w` to the tiles
of `C` vanishes: its Laplacian vanishes identically. -/
theorem tileRestrict_eq_zero (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω)
    (hS : ∀ x ∉ S, w x = 0) (hC : ∀ a ∈ C, ∀ b ∈ M, supAdj 2 a b → b ∈ C)
    (hw : ∀ x, w x ≠ 0 → tileIndex l x ∈ M)
    (hL : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ M)
    (hCL : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∉ C) : tileRestrict l C w = 0 := by
  refine eq_zero_of_laplacian_eq_zero hSV (fun x hx => ?_) fun x _ => ?_
  · by_cases h : tileIndex l x ∈ C
    · rw [tileRestrict_of_mem h, hS x hx]
    · exact tileRestrict_of_notMem h
  · rw [laplacian_tileRestrict_apply hC hw hL]
    by_cases h : tileIndex l x ∈ C
    · rw [tileRestrict_of_mem h]
      by_contra hne
      exact hCL x hne h
    · exact tileRestrict_of_notMem h

end MaximumPrinciple

/-! ### Components of a finite set -/

section Component

variable {α : Type*} {r : α → α → Prop} {M : Finset α} {a b c : α}

open scoped Classical in
/-- The component of `a` in a finite set `M` for the relation `r`: the elements of `M` joined to
`a` by a finite chain of `r`-steps whose points all lie in `M`. -/
noncomputable def componentFor (r : α → α → Prop) (M : Finset α) (a : α) : Finset α :=
  {b ∈ M | Relation.ReflTransGen (fun u v => u ∈ M ∧ v ∈ M ∧ r u v) a b}

theorem mem_componentFor :
    b ∈ componentFor r M a ↔
      b ∈ M ∧ Relation.ReflTransGen (fun u v => u ∈ M ∧ v ∈ M ∧ r u v) a b := by
  classical
  rw [componentFor, mem_filter]

theorem componentFor_subset : componentFor r M a ⊆ M := fun _ hb => (mem_componentFor.1 hb).1

theorem self_mem_componentFor (ha : a ∈ M) : a ∈ componentFor r M a :=
  mem_componentFor.2 ⟨ha, .refl⟩

/-- A component is closed in `M`: an element of `M` related to an element of the component lies
in the component. -/
theorem mem_componentFor_of_rel (hb : b ∈ componentFor r M a) (hc : c ∈ M) (hbc : r b c) :
    c ∈ componentFor r M a := by
  obtain ⟨hbM, hab⟩ := mem_componentFor.1 hb
  exact mem_componentFor.2 ⟨hc, hab.tail ⟨hbM, hc, hbc⟩⟩

/-- For a symmetric relation, a component is connected. -/
theorem isConnectedFor_componentFor (hr : ∀ u v, r u v → r v u) :
    IsConnectedFor r (componentFor r M a) := by
  set R := fun u v => u ∈ componentFor r M a ∧ v ∈ componentFor r M a ∧ r u v
  -- Every chain inside `M` from `a` stays inside the component.
  have hlift : ∀ b, Relation.ReflTransGen (fun u v => u ∈ M ∧ v ∈ M ∧ r u v) a b →
      Relation.ReflTransGen R a b := by
    intro b hab
    induction hab with
    | refl => exact .refl
    | @tail u v hau huv ih =>
      exact ih.tail ⟨mem_componentFor.2 ⟨huv.1, hau⟩, mem_componentFor.2 ⟨huv.2.1, hau.tail huv⟩,
        huv.2.2⟩
  have hR : ∀ u v, R u v → R v u := fun u v h => ⟨h.2.1, h.1, hr u v h.2.2⟩
  intro b hb c hc
  have h₁ : Relation.ReflTransGen R b a :=
    Relation.ReflTransGen.mono (fun u v h => hR v u h) _ _
      (Relation.ReflTransGen.swap _ _ (hlift b (mem_componentFor.1 hb).2))
  exact h₁.trans (hlift c (mem_componentFor.1 hc).2)

end Component

/-! ### Components of the marked tiles -/

section Marked

open scoped Classical in
/-- The marked tiles of side `l`: the tiles containing a site of `S` at which `w` does not
vanish, together with the allowed tiles `A`. When `w` vanishes outside `S`, these are the tiles
of the nonzero values of `w` and the allowed tiles. -/
noncomputable def markedTiles {G : Type*} [Zero G] (l : ℕ) (w : Site d → G)
    (S A : Finset (Site d)) : Finset (Site d) :=
  {x ∈ S | w x ≠ 0}.image (tileIndex l) ∪ A

variable {G : Type*} [AddCommGroup G] {ω : Config d} {l : ℕ} {w : Site d → G}
  {S A : Finset (Site d)}

theorem mem_markedTiles {τ : Site d} :
    τ ∈ markedTiles l w S A ↔ (∃ x ∈ S, w x ≠ 0 ∧ tileIndex l x = τ) ∨ τ ∈ A := by
  classical
  simp only [markedTiles, mem_union, mem_image, mem_filter, and_assoc]

theorem subset_markedTiles : A ⊆ markedTiles l w S A := fun _ h => mem_markedTiles.2 (.inr h)

/-- The tile of a nonzero value of `w` is marked. -/
theorem tileIndex_mem_markedTiles (hS : ∀ x ∉ S, w x = 0) {x : Site d} (hx : w x ≠ 0) :
    tileIndex l x ∈ markedTiles l w S A :=
  mem_markedTiles.2 (.inl ⟨x, by_contra fun h => hx (hS x h), hx, rfl⟩)

/-- **Restriction to a component of the marked tiles.** Let `w` vanish outside the finite set
`S`, and let the allowed tiles `A` contain every tile where `laplacian ω w` does not vanish. For
every component `C` of the marked tiles under `supAdj 2`, the Laplacian of the restriction of
`w` to the tiles of `C` is the restriction of the Laplacian of `w` to the tiles of `C`. -/
theorem laplacian_tileRestrict_componentFor (hS : ∀ x ∉ S, w x = 0)
    (hA : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A) (τ : Site d) :
    laplacian ω (tileRestrict l ↑(componentFor (supAdj 2) (markedTiles l w S A) τ) w) =
      tileRestrict l ↑(componentFor (supAdj 2) (markedTiles l w S A) τ) (laplacian ω w) :=
  laplacian_tileRestrict (M := ↑(markedTiles l w S A))
    (fun _ ha _ hb hab => mem_componentFor_of_rel ha hb hab)
    (fun _ hx => tileIndex_mem_markedTiles hS hx) fun _ hx => subset_markedTiles (hA _ hx)

end Marked

section MarkedMaximumPrinciple

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {ω : Config d}
  {l : ℕ} {w : Site d → G} {S A : Finset (Site d)}

/-- **Every nonzero component meets the allowed tiles.** Let `w` vanish outside a finite set `S`
of sites of the infinite cluster, and let the allowed tiles `A` contain every tile where
`laplacian ω w` does not vanish. If the restriction of `w` to the tiles of a component `C` of
the marked tiles under `supAdj 2` does not vanish, then `C` contains an allowed tile. -/
theorem exists_mem_allowed_of_tileRestrict_ne_zero
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ x ∉ S, w x = 0)
    (hA : ∀ x, laplacian ω w x ≠ 0 → tileIndex l x ∈ A) {τ : Site d}
    (h : tileRestrict l ↑(componentFor (supAdj 2) (markedTiles l w S A) τ) w ≠ 0) :
    ∃ σ ∈ componentFor (supAdj 2) (markedTiles l w S A) τ, σ ∈ A := by
  by_contra hne
  push Not at hne
  exact h (tileRestrict_eq_zero (M := ↑(markedTiles l w S A)) hSV hS
    (fun _ ha _ hb hab => mem_componentFor_of_rel ha hb hab)
    (fun _ hx => tileIndex_mem_markedTiles hS hx) (fun _ hx => subset_markedTiles (hA _ hx))
    fun x hx hxC => hne _ hxC (hA x hx))

end MarkedMaximumPrinciple

end SandpileBall
