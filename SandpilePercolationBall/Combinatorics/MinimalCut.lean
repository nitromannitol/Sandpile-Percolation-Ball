import SandpilePercolationBall.Combinatorics.Isoperimetry
import Mathlib.Data.ZMod.Basic

/-!
# Minimal cuts in `ℤ^d` are plaquette connected

A bond of `ℤ^d` is dual to a `(d-1)`-dimensional unit cell, its plaquette. Two plaquettes share
a `(d-2)`-dimensional face exactly when the two bonds are distinct and lie on a common unit
square. We call such bonds *plaquette adjacent* (`SandpileBall.PlaquetteAdj`).

## Main statements

* `SandpileBall.isConnectedFor_plaquetteAdj_edgeBoundary`: if a finite set `F ⊆ ℤ^d` and its
  complement are both connected for nearest-neighbour adjacency, then the edge boundary of `F`
  is connected for plaquette adjacency.
* `SandpileBall.card_le_mul_plaquetteConst_pow`: a family of plaquette-connected sets of `N`
  bonds, each containing a bond whose lower endpoint lies in a finite set `Z` of sites, has at
  most `#Z * plaquetteConst d ^ N` members, where `plaquetteConst d = d * 5^(2d)`.
* `SandpileBall.card_plaquetteAnimals_le`: for `Z` the box `[-R, R]^d`, the bound
  `(2R+1)^d * plaquetteConst d ^ N`.
* `SandpileBall.card_image_edgeBoundary_le`: the same bound for the number of edge boundaries of
  size `N` of connected sets with connected complement.

## Proof of the connectivity

Fix a bond `b₀` of the boundary `∂F` and let `C` be the set of bonds of `∂F` joined to `b₀` by a
chain of plaquette-adjacent bonds of `∂F`. Going around a unit square, membership in `F` changes
an even number of times, so each unit square carries an even number of bonds of `∂F`. These
bonds are pairwise plaquette adjacent, so they all lie in `C` or all lie outside `C`; hence `C`
also meets every unit square in an even number of bonds.

Such a set of bonds is the set of jumps of a parity function on sites. Let `σ(x) ∈ ZMod 2` be
the parity of the number of bonds of `C` in direction `e_{i₀}` on the ray from `x` in direction
`e_{i₀}`. Then `σ(x) + σ(x + e_{i₀})` is the indicator of the bond `(x, i₀)` in `C`, and summing
the square relations along the ray shows the same for every other direction
(`SandpileBall.rayParity_add_rayParity`).

Since `F` is connected and no bond inside `F` lies in `C`, `σ` is constant on `F`; likewise on
the complement. The bond `b₀ ∈ C` shows that the two constants differ, so every bond of `∂F` is
a jump of `σ`, that is, lies in `C`.

## Counting

The bond `(x, i)` is coded by the site `2x + eᵢ`, twice its midpoint. The code is injective and
maps plaquette-adjacent bonds to sites at sup-distance at most `2`, so the count reduces to the
count of lattice animals in `SandpilePercolationBall.Lattice.Animals`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

private theorem unitVec_apply_eq (i k : Fin d) : unitVec i k = if k = i then 1 else 0 :=
  Pi.single_apply i 1 k

private theorem unitVec_apply_self (i : Fin d) : unitVec i i = 1 := by
  simp [unitVec_apply_eq]

private theorem unitVec_apply_of_ne' {i k : Fin d} (h : k ≠ i) : unitVec i k = 0 := by
  simp [unitVec_apply_eq, h]

private theorem unitVec_apply_nonneg_le_one (i k : Fin d) :
    0 ≤ unitVec i k ∧ unitVec i k ≤ 1 := by
  rw [unitVec_apply_eq]
  split_ifs <;> simp

/-! ### Adjacency of sites and of bonds -/

section Adjacency

/-- Nearest-neighbour adjacency on `ℤ^d`: two sites are adjacent if they differ by a unit
vector. -/
def LatticeAdj (x y : Site d) : Prop := ∃ i : Fin d, y = x + unitVec i ∨ x = y + unitVec i

theorem LatticeAdj.symm {x y : Site d} (h : LatticeAdj x y) : LatticeAdj y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi.symm⟩

/-- A possibly infinite set `S` is connected for the relation `r` if any two of its points are
joined by a finite chain of `r`-steps whose points all lie in `S`. For a finite set this is
`SandpileBall.IsConnectedFor`; see `SandpileBall.isConnectedOn_coe`. -/
def IsConnectedOn {α : Type*} (r : α → α → Prop) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ r a b) x y

theorem isConnectedOn_coe {α : Type*} {r : α → α → Prop} {A : Finset α} :
    IsConnectedOn r (A : Set α) ↔ IsConnectedFor r A :=
  Iff.rfl

/-- The four bonds of the unit square with lowest corner `x`, spanned by `eᵢ` and `eⱼ`. -/
def squareBonds (x : Site d) (i j : Fin d) : Finset (Bond d) :=
  {(x, i), (x + unitVec i, j), (x + unitVec j, i), (x, j)}

theorem mem_squareBonds {x : Site d} {i j : Fin d} {b : Bond d} :
    b ∈ squareBonds x i j ↔
      b = (x, i) ∨ b = (x + unitVec i, j) ∨ b = (x + unitVec j, i) ∨ b = (x, j) := by
  simp [squareBonds]

/-- **Plaquette adjacency.** Two bonds are plaquette adjacent if they are distinct and lie on a
common unit square. Equivalently, their dual plaquettes (the `(d-1)`-dimensional unit cells
crossed by the bonds) share a `(d-2)`-dimensional face: two parallel bonds are opposite sides
of a unit square, and two perpendicular bonds share an endpoint. -/
def PlaquetteAdj (b b' : Bond d) : Prop :=
  b ≠ b' ∧ ∃ x : Site d, ∃ i j : Fin d, i ≠ j ∧ b ∈ squareBonds x i j ∧ b' ∈ squareBonds x i j

theorem PlaquetteAdj.symm {b b' : Bond d} (h : PlaquetteAdj b b') : PlaquetteAdj b' b := by
  obtain ⟨hne, x, i, j, hij, hb, hb'⟩ := h
  exact ⟨hne.symm, x, i, j, hij, hb', hb⟩

end Adjacency

/-! ### Parities of sets of bonds -/

section Parity

/-- The indicator of a set of bonds, with values in `ZMod 2`. -/
def bondParity (C : Finset (Bond d)) (b : Bond d) : ZMod 2 := if b ∈ C then 1 else 0

theorem bondParity_of_mem {C : Finset (Bond d)} {b : Bond d} (h : b ∈ C) :
    bondParity C b = 1 := by
  simp [bondParity, h]

theorem bondParity_of_notMem {C : Finset (Bond d)} {b : Bond d} (h : b ∉ C) :
    bondParity C b = 0 := by
  simp [bondParity, h]

/-- A set of bonds is even on squares if every unit square carries an even number of its
bonds. In cohomological terms, the set is a cocycle of the cubical complex of `ℤ^d` with
coefficients in `ZMod 2`. -/
def IsEvenOnSquares (C : Finset (Bond d)) : Prop :=
  ∀ (x : Site d) (i j : Fin d), i ≠ j →
    bondParity C (x, i) + bondParity C (x + unitVec i, j) + bondParity C (x + unitVec j, i) +
      bondParity C (x, j) = 0

/-- The bonds of `C` in direction `eᵢ` that lie on the ray from `x` in direction `eᵢ`. -/
def rayBonds (C : Finset (Bond d)) (i : Fin d) (x : Site d) : Finset (Bond d) :=
  {b ∈ C | b.2 = i ∧ (∀ k, k ≠ i → b.1 k = x k) ∧ x i ≤ b.1 i}

/-- The parity of the number of bonds of `C` in direction `eᵢ` on the ray from `x` in direction
`eᵢ`. -/
def rayParity (C : Finset (Bond d)) (i : Fin d) (x : Site d) : ZMod 2 := #(rayBonds C i x)

theorem rayBonds_eq_union (C : Finset (Bond d)) (i : Fin d) (x : Site d) :
    rayBonds C i x = {b ∈ C | b = (x, i)} ∪ rayBonds C i (x + unitVec i) := by
  have h₁ : ∀ k, k ≠ i → (x + unitVec i) k = x k := fun k hk => by
    simp [unitVec_apply_of_ne' hk]
  have h₂ : (x + unitVec i) i = x i + 1 := by simp [unitVec_apply_self]
  ext ⟨y, j⟩
  simp only [rayBonds, mem_union, mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨hC, rfl, hk, hle⟩
    rcases hle.eq_or_lt with h | h
    · refine Or.inl ⟨hC, funext fun k => ?_, rfl⟩
      by_cases hki : k = j
      · rw [hki, h]
      · exact hk k hki
    · exact Or.inr ⟨hC, rfl, fun k hki => by rw [h₁ k hki]; exact hk k hki, by omega⟩
  · rintro (⟨hC, rfl, rfl⟩ | ⟨hC, rfl, hk, hle⟩)
    · exact ⟨hC, rfl, fun _ _ => rfl, le_rfl⟩
    · exact ⟨hC, rfl, fun k hki => by rw [hk k hki, h₁ k hki], by omega⟩

theorem disjoint_rayBonds (C : Finset (Bond d)) (i : Fin d) (x : Site d) :
    Disjoint {b ∈ C | b = (x, i)} (rayBonds C i (x + unitVec i)) := by
  rw [disjoint_left]
  rintro b hb hb'
  rw [mem_filter] at hb
  rw [rayBonds, mem_filter, hb.2] at hb'
  have h₂ : (x + unitVec i) i = x i + 1 := by simp [unitVec_apply_self]
  have := hb'.2.2.2
  simp only at this
  omega

/-- Moving the base point of the ray one step forward removes the bond `(x, i)`. -/
theorem rayParity_eq (C : Finset (Bond d)) (i : Fin d) (x : Site d) :
    rayParity C i x = bondParity C (x, i) + rayParity C i (x + unitVec i) := by
  rw [rayParity, rayBonds_eq_union, card_union_of_disjoint (disjoint_rayBonds C i x),
    filter_eq', Nat.cast_add, rayParity, bondParity]
  split_ifs <;> simp

/-- The ray from a point beyond all bonds of `C` carries no bond of `C`. -/
theorem rayParity_eq_zero {C : Finset (Bond d)} {i : Fin d} {x : Site d}
    (h : ∀ b ∈ C, b.1 i < x i) : rayParity C i x = 0 := by
  rw [rayParity, rayBonds, filter_eq_empty_iff.2 fun b hb hb' => ?_, card_empty, Nat.cast_zero]
  exact absurd hb'.2.2 (not_le.2 (h b hb))

private theorem zmod_two_aux (a b c e f h : ZMod 2) (h₁ : a + b = c) (h₂ : e + c + f + h = 0) :
    e + a + (f + b) = h := by
  revert a b c e f h
  decide

/-- **Potential of a cocycle.** If `C` is even on squares, then for every direction `i₀` the
ray parity `σ = rayParity C i₀` satisfies `σ x + σ (x + eⱼ) = 1` exactly when the bond `(x, j)`
lies in `C`. -/
theorem rayParity_add_rayParity {C : Finset (Bond d)} (hC : IsEvenOnSquares C) (i : Fin d)
    (x : Site d) (j : Fin d) :
    rayParity C i x + rayParity C i (x + unitVec j) = bondParity C (x, j) := by
  rcases eq_or_ne j i with rfl | hji
  · rw [rayParity_eq C j x, add_assoc]
    generalize bondParity C (x, j) = a
    generalize rayParity C j (x + unitVec j) = b
    revert a b
    decide
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ b ∈ C, b.1 i ≤ M :=
    ⟨∑ b ∈ C, |b.1 i|, fun b hb =>
      (le_abs_self _).trans (single_le_sum (f := fun b : Bond d => |b.1 i|)
        (fun _ _ => abs_nonneg _) hb)⟩
  have hj_i : ∀ y : Site d, (y + unitVec j) i = y i := fun y => by
    simp [unitVec_apply_of_ne' hji.symm]
  have hi_i : ∀ y : Site d, (y + unitVec i) i = y i + 1 := fun y => by
    simp [unitVec_apply_self]
  suffices key : ∀ n : ℕ, ∀ y : Site d, M < y i + n →
      rayParity C i y + rayParity C i (y + unitVec j) = bondParity C (y, j) from
    key (M - x i + 1).toNat x (by omega)
  intro n
  induction n with
  | zero =>
    intro y hy
    rw [Nat.cast_zero, add_zero] at hy
    have hlt : ∀ b ∈ C, b.1 i < y i := fun b hb => (hM b hb).trans_lt hy
    rw [rayParity_eq_zero hlt, rayParity_eq_zero fun b hb => (hj_i y).symm ▸ hlt b hb,
      bondParity_of_notMem fun h => (hlt _ h).ne rfl, add_zero]
  | succ n ih =>
    intro y hy
    have h := ih (y + unitVec i) (by rw [hi_i]; push_cast at hy; omega)
    rw [add_right_comm y (unitVec i) (unitVec j)] at h
    rw [rayParity_eq C i y, rayParity_eq C i (y + unitVec j)]
    exact zmod_two_aux _ _ _ _ _ _ h (hC y i j hji.symm)

end Parity

/-! ### The edge boundary and its plaquette components -/

section Components

variable {F : Finset (Site d)}

/-- The parity of the boundary bond `(x, i)` is the sum of the parities of membership of its
endpoints. -/
theorem bondParity_edgeBoundary (F : Finset (Site d)) (x : Site d) (i : Fin d) :
    bondParity (edgeBoundary F) (x, i) =
      (if x ∈ F then 1 else 0) + (if x + unitVec i ∈ F then 1 else 0) := by
  by_cases h₁ : x ∈ F <;> by_cases h₂ : x + unitVec i ∈ F <;>
    simp [bondParity, mem_edgeBoundary, h₁, h₂, show (1 : ZMod 2) + 1 = 0 by decide]

/-- Every unit square carries an even number of bonds of an edge boundary. -/
theorem isEvenOnSquares_edgeBoundary (F : Finset (Site d)) :
    IsEvenOnSquares (edgeBoundary F) := by
  intro x i j _
  simp only [bondParity_edgeBoundary, add_right_comm x (unitVec j) (unitVec i)]
  generalize (if x ∈ F then (1 : ZMod 2) else 0) = p
  generalize (if x + unitVec i ∈ F then (1 : ZMod 2) else 0) = q
  generalize (if x + unitVec j ∈ F then (1 : ZMod 2) else 0) = r
  generalize (if x + unitVec i + unitVec j ∈ F then (1 : ZMod 2) else 0) = s
  revert p q r s
  decide

/-- The plaquette component of `b₀` in a set `E` of bonds: the bonds of `E` joined to `b₀` by a
chain of plaquette-adjacent bonds of `E`. -/
noncomputable def plaquetteComponent (E : Finset (Bond d)) (b₀ : Bond d) : Finset (Bond d) :=
  open scoped Classical in
  {b ∈ E | Relation.ReflTransGen (fun a b => a ∈ E ∧ b ∈ E ∧ PlaquetteAdj a b) b₀ b}

theorem mem_plaquetteComponent {E : Finset (Bond d)} {b₀ b : Bond d} :
    b ∈ plaquetteComponent E b₀ ↔
      b ∈ E ∧ Relation.ReflTransGen (fun a b => a ∈ E ∧ b ∈ E ∧ PlaquetteAdj a b) b₀ b := by
  classical
  rw [plaquetteComponent, mem_filter]

/-- A plaquette component of a set that is even on squares is even on squares: the bonds of
the set on a unit square are pairwise plaquette adjacent, so they all lie in the component or
all lie outside it. -/
theorem IsEvenOnSquares.plaquetteComponent {E : Finset (Bond d)} (hE : IsEvenOnSquares E)
    (b₀ : Bond d) : IsEvenOnSquares (plaquetteComponent E b₀) := by
  intro x i j hij
  have hmem : ∀ b, b = (x, i) ∨ b = (x + unitVec i, j) ∨ b = (x + unitVec j, i) ∨ b = (x, j) →
      b ∈ squareBonds x i j := fun b hb => mem_squareBonds.2 hb
  by_cases h : ∃ q ∈ squareBonds x i j, q ∈ SandpileBall.plaquetteComponent E b₀
  · obtain ⟨q, hq, hqC⟩ := h
    have key : ∀ q' ∈ squareBonds x i j,
        bondParity (SandpileBall.plaquetteComponent E b₀) q' = bondParity E q' := by
      intro q' hq'
      have hiff : q' ∈ SandpileBall.plaquetteComponent E b₀ ↔ q' ∈ E := by
        refine ⟨fun h => (mem_plaquetteComponent.1 h).1, fun h => ?_⟩
        obtain ⟨hqE, hq₀⟩ := mem_plaquetteComponent.1 hqC
        refine mem_plaquetteComponent.2 ⟨h, ?_⟩
        by_cases hqq : q = q'
        · exact hqq ▸ hq₀
        · exact hq₀.tail ⟨hqE, h, hqq, x, i, j, hij, hq, hq'⟩
      simp only [bondParity, hiff]
    rw [key _ (hmem _ (by simp)), key _ (hmem _ (by simp)), key _ (hmem _ (by simp)),
      key _ (hmem _ (by simp))]
    exact hE x i j hij
  · push Not at h
    rw [bondParity_of_notMem (h _ (hmem _ (by simp))),
      bondParity_of_notMem (h _ (hmem _ (by simp))),
      bondParity_of_notMem (h _ (hmem _ (by simp))),
      bondParity_of_notMem (h _ (hmem _ (by simp)))]
    decide

/-- A function on sites that takes equal values at adjacent sites satisfying `p` is constant
along chains of nearest-neighbour steps inside `p`. -/
private theorem eq_of_reflTransGen {σ : Site d → ZMod 2} {p : Site d → Prop}
    (hσ : ∀ x y, LatticeAdj x y → p x → p y → σ x = σ y) {x y : Site d}
    (h : Relation.ReflTransGen (fun a b => p a ∧ p b ∧ LatticeAdj a b) x y) : σ x = σ y := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hσ _ _ hbc.2.2 hbc.1 hbc.2.1)

/-- **Minimal cuts are plaquette connected.** If a finite set `F ⊆ ℤ^d` and its complement are
both connected for nearest-neighbour adjacency, then the edge boundary of `F` is connected for
plaquette adjacency: any two of its bonds are joined by a chain of bonds of the boundary, each
consecutive two lying on a common unit square. -/
theorem isConnectedFor_plaquetteAdj_edgeBoundary (hF : IsConnectedFor LatticeAdj F)
    (hFc : IsConnectedOn LatticeAdj (↑F : Set (Site d))ᶜ) :
    IsConnectedFor PlaquetteAdj (edgeBoundary F) := by
  rintro ⟨y₀, i₀⟩ hb₀ ⟨y, i⟩ hb
  set C := plaquetteComponent (edgeBoundary F) (y₀, i₀)
  suffices hC : (y, i) ∈ C from (mem_plaquetteComponent.1 hC).2
  set σ := rayParity C i₀
  have hσ : ∀ x j, σ x + σ (x + unitVec j) = bondParity C (x, j) :=
    rayParity_add_rayParity ((isEvenOnSquares_edgeBoundary F).plaquetteComponent _) i₀
  have hstep : ∀ x z, LatticeAdj x z → (x ∈ F ↔ z ∈ F) → σ x = σ z := by
    have h₀ : ∀ x j, (x ∈ F ↔ x + unitVec j ∈ F) → σ x = σ (x + unitVec j) := by
      intro x j hx
      have h := hσ x j
      rw [bondParity_of_notMem fun h => (mem_edgeBoundary.1
        (mem_plaquetteComponent.1 h).1) hx] at h
      generalize σ x = a at h ⊢
      generalize σ (x + unitVec j) = b at h ⊢
      revert a b
      decide
    rintro x z ⟨j, rfl | rfl⟩ hxz
    · exact h₀ x j hxz
    · exact (h₀ z j hxz.symm).symm
  have hconst : ∀ x z, (x ∈ F ↔ z ∈ F) → σ x = σ z := by
    intro x z hxz
    by_cases hx : x ∈ F
    · exact eq_of_reflTransGen (p := (· ∈ F)) (fun a b hab ha hb => hstep a b hab (by tauto))
        (hF x hx z (hxz.1 hx))
    · exact eq_of_reflTransGen (p := (· ∈ (↑F : Set (Site d))ᶜ))
        (fun a b hab ha hb => hstep a b hab (by simp_all))
        (hFc x hx z (by simpa [hxz] using hx))
  rw [mem_edgeBoundary] at hb₀ hb
  have h₀ : bondParity C (y₀, i₀) = 1 :=
    bondParity_of_mem (mem_plaquetteComponent.2 ⟨mem_edgeBoundary.2 hb₀, .refl⟩)
  have key : σ y + σ (y + unitVec i) = σ y₀ + σ (y₀ + unitVec i₀) := by
    by_cases h₁ : y ∈ F <;> by_cases h₂ : y₀ ∈ F
    · rw [hconst y y₀ (by tauto), hconst (y + unitVec i) (y₀ + unitVec i₀) (by tauto)]
    · rw [hconst y (y₀ + unitVec i₀) (by tauto), hconst (y + unitVec i) y₀ (by tauto),
        add_comm]
    · rw [hconst y (y₀ + unitVec i₀) (by tauto), hconst (y + unitVec i) y₀ (by tauto),
        add_comm]
    · rw [hconst y y₀ (by tauto), hconst (y + unitVec i) (y₀ + unitVec i₀) (by tauto)]
  rw [hσ, hσ, h₀] at key
  by_contra hyC
  rw [bondParity_of_notMem hyC] at key
  exact absurd key (by decide)

end Components

/-! ### Counting plaquette-connected sets of bonds -/

section Counting

/-- The code `2x + eᵢ` of the bond `(x, i)`: twice its midpoint. -/
def bondCode (b : Bond d) : Site d := fun k => 2 * b.1 k + unitVec b.2 k

theorem bondCode_injective : Function.Injective (bondCode (d := d)) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hk : ∀ k, 2 * x k + unitVec i k = 2 * y k + unitVec j k := fun k => congrFun h k
  obtain rfl : i = j := by
    by_contra hij
    have h₁ := hk i
    rw [unitVec_apply_self, unitVec_apply_of_ne' hij] at h₁
    omega
  have hxy : x = y := funext fun k => by
    have := hk k
    omega
  rw [hxy]

/-- The code of a bond of the unit square `(x; i, j)` differs from `2x + eᵢ + eⱼ`, twice the
centre of the square, by at most `1` in every coordinate. -/
private theorem abs_bondCode_sub_le {x : Site d} {i j : Fin d} {b : Bond d}
    (hb : b ∈ squareBonds x i j) (k : Fin d) :
    |bondCode b k - (2 * x k + unitVec i k + unitVec j k)| ≤ 1 := by
  have hi := unitVec_apply_nonneg_le_one i k
  have hj := unitVec_apply_nonneg_le_one j k
  rw [abs_le]
  rcases mem_squareBonds.1 hb with rfl | rfl | rfl | rfl <;>
    simp only [bondCode, Pi.add_apply] <;> constructor <;> omega

/-- Plaquette-adjacent bonds have codes at sup-distance at most `2`. -/
theorem PlaquetteAdj.supAdj_bondCode {b b' : Bond d} (h : PlaquetteAdj b b') :
    supAdj 2 (bondCode b) (bondCode b') := by
  obtain ⟨hne, x, i, j, -, hb, hb'⟩ := h
  refine ⟨bondCode_injective.ne hne, fun k => ?_⟩
  have h₁ := abs_le.1 (abs_bondCode_sub_le hb k)
  have h₂ := abs_le.1 (abs_bondCode_sub_le hb' k)
  rw [abs_le]
  push_cast
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem IsConnectedFor.image_of_map {α β : Type*} [DecidableEq β] {r : α → α → Prop}
    {s : β → β → Prop} {f : α → β} (hf : ∀ a b, r a b → s (f a) (f b)) {A : Finset α}
    (hA : IsConnectedFor r A) : IsConnectedFor s (A.image f) := by
  intro u hu v hv
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hv
  exact Relation.ReflTransGen.lift f
    (fun a b h => ⟨mem_image_of_mem f h.1, mem_image_of_mem f h.2.1, hf a b h.2.2⟩) _ _
    (hA a ha b hb)

/-- The codes of a plaquette-connected set of bonds form a lattice animal for `supAdj 2`. -/
theorem IsConnectedFor.supAdj_image_bondCode {E : Finset (Bond d)}
    (hE : IsConnectedFor PlaquetteAdj E) : IsConnectedFor (supAdj 2) (E.image bondCode) :=
  IsConnectedFor.image_of_map (fun _ _ h => h.supAdj_bondCode) hE

/-- The growth constant `d * 5^(2d)` of plaquette-connected sets of bonds. -/
def plaquetteConst (d : ℕ) : ℕ := d * animalConst d 2

/-- **Plaquette-connected sets of bonds meeting a set.** A family of plaquette-connected sets of
`N` bonds, each containing a bond whose lower endpoint lies in the finite set `Z`, has at most
`#Z * d * animalConst d 2 ^ N` members. -/
theorem card_le_of_isConnectedFor_plaquetteAdj {𝓔 : Finset (Finset (Bond d))}
    {Z : Finset (Site d)} {N : ℕ}
    (h𝓔 : ∀ E ∈ 𝓔, #E = N ∧ (∃ b ∈ E, b.1 ∈ Z) ∧ IsConnectedFor PlaquetteAdj E) :
    #𝓔 ≤ #Z * d * animalConst d 2 ^ N := by
  classical
  have hinj : Function.Injective fun E : Finset (Bond d) => E.image bondCode :=
    image_injective bondCode_injective
  calc #𝓔 = #(𝓔.image fun E => E.image bondCode) := (card_image_of_injective _ hinj).symm
    _ ≤ #((Z ×ˢ (univ : Finset (Fin d))).image bondCode) * animalConst d 2 ^ N := by
        refine card_le_mul_animalConst_pow fun A hA => ?_
        obtain ⟨E, hE, rfl⟩ := mem_image.1 hA
        obtain ⟨hcard, ⟨b, hbE, hbZ⟩, hconn⟩ := h𝓔 E hE
        refine ⟨by rw [card_image_of_injective _ bondCode_injective, hcard], ⟨bondCode b,
          mem_image_of_mem _ (mem_product.2 ⟨hbZ, mem_univ _⟩), mem_image_of_mem _ hbE⟩,
          hconn.supAdj_image_bondCode⟩
    _ ≤ #Z * d * animalConst d 2 ^ N := by
        gcongr
        refine card_image_le.trans ?_
        rw [card_product, card_univ, Fintype.card_fin]

/-- **Plaquette-connected sets of bonds meeting a set**, exponential form: at most
`#Z * plaquetteConst d ^ N`. -/
theorem card_le_mul_plaquetteConst_pow {𝓔 : Finset (Finset (Bond d))}
    {Z : Finset (Site d)} {N : ℕ}
    (h𝓔 : ∀ E ∈ 𝓔, #E = N ∧ (∃ b ∈ E, b.1 ∈ Z) ∧ IsConnectedFor PlaquetteAdj E) :
    #𝓔 ≤ #Z * plaquetteConst d ^ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h𝓔₀ : 𝓔 = ∅ := eq_empty_of_forall_notMem fun E hE => by
      obtain ⟨hcard, ⟨b, hb, -⟩, -⟩ := h𝓔 E hE
      rw [card_eq_zero] at hcard
      simp [hcard] at hb
    simp [h𝓔₀]
  · refine (card_le_of_isConnectedFor_plaquetteAdj h𝓔).trans ?_
    rw [plaquetteConst, mul_pow, mul_assoc]
    gcongr
    exact Nat.le_self_pow hN.ne' d

/-- In a plaquette-connected set `E` of bonds, the lower endpoints of any two bonds are at
sup-distance at most `#E`. -/
theorem IsConnectedFor.abs_sub_le_of_plaquetteAdj {E : Finset (Bond d)}
    (hE : IsConnectedFor PlaquetteAdj E) {b₀ b : Bond d} (hb₀ : b₀ ∈ E) (hb : b ∈ E)
    (k : Fin d) : |b.1 k - b₀.1 k| ≤ #E := by
  classical
  have h := hE.supAdj_image_bondCode.abs_sub_add_le (mem_image_of_mem bondCode hb₀)
    (mem_image_of_mem bondCode hb) k
  rw [card_image_of_injective _ bondCode_injective] at h
  have h₁ := unitVec_apply_nonneg_le_one b.2 k
  have h₂ := unitVec_apply_nonneg_le_one b₀.2 k
  simp only [bondCode] at h
  push_cast at h
  have h₃ := le_abs_self (2 * b.1 k + unitVec b.2 k - (2 * b₀.1 k + unitVec b₀.2 k))
  have h₄ := neg_abs_le (2 * b.1 k + unitVec b.2 k - (2 * b₀.1 k + unitVec b₀.2 k))
  rw [abs_le]
  constructor <;> omega

open scoped Classical in
/-- The plaquette-connected sets of `N` bonds containing a bond whose lower endpoint lies in the
box `[-R, R]^d`. Such sets consist of bonds based in the box of radius `R + N`; see
`SandpileBall.mem_plaquetteAnimals`. -/
noncomputable def plaquetteAnimals (N R : ℕ) : Finset (Finset (Bond d)) :=
  (boxFinset (R + N) ×ˢ (univ : Finset (Fin d))).powerset.filter fun E =>
    #E = N ∧ (∃ b ∈ E, b.1 ∈ boxFinset R) ∧ IsConnectedFor PlaquetteAdj E

theorem mem_plaquetteAnimals {N R : ℕ} {E : Finset (Bond d)} :
    E ∈ plaquetteAnimals N R ↔
      #E = N ∧ (∃ b ∈ E, b.1 ∈ boxFinset R) ∧ IsConnectedFor PlaquetteAdj E := by
  simp only [plaquetteAnimals, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨rfl, ⟨b₀, hb₀, hR⟩, hE⟩ b hb
  refine mem_product.2 ⟨mem_boxFinset.2 fun k => ?_, mem_univ _⟩
  have h₁ := abs_le.1 (hE.abs_sub_le_of_plaquetteAdj hb₀ hb k)
  have h₂ := abs_le.1 (mem_boxFinset.1 hR k)
  rw [abs_le]
  push_cast
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Counting plaquette-connected sets of bonds.** The plaquette-connected sets of `N` bonds
containing a bond based in the box `[-R, R]^d` number at most `(2R+1)^d * plaquetteConst d ^ N`,
where `plaquetteConst d = d * 5^(2d)`. -/
theorem card_plaquetteAnimals_le (N R : ℕ) :
    #(plaquetteAnimals (d := d) N R) ≤ (2 * R + 1) ^ d * plaquetteConst d ^ N := by
  rw [← card_boxFinset]
  exact card_le_mul_plaquetteConst_pow fun _ hE => mem_plaquetteAnimals.1 hE

/-- **Counting minimal cuts.** Among finite sets `F ⊆ ℤ^d` such that `F` and its complement are
connected for nearest-neighbour adjacency, the edge boundaries with `N` bonds that contain a
bond based in the box `[-R, R]^d` number at most `(2R+1)^d * plaquetteConst d ^ N`. -/
theorem card_image_edgeBoundary_le {𝓕 : Finset (Finset (Site d))} {N R : ℕ}
    (h𝓕 : ∀ F ∈ 𝓕, IsConnectedFor LatticeAdj F ∧ IsConnectedOn LatticeAdj (↑F : Set (Site d))ᶜ ∧
      #(edgeBoundary F) = N ∧ ∃ b ∈ edgeBoundary F, b.1 ∈ boxFinset R) :
    #(𝓕.image edgeBoundary) ≤ (2 * R + 1) ^ d * plaquetteConst d ^ N := by
  classical
  rw [← card_boxFinset]
  refine card_le_mul_plaquetteConst_pow fun E hE => ?_
  obtain ⟨F, hF, rfl⟩ := mem_image.1 hE
  obtain ⟨hFc, hFcc, hcard, hR⟩ := h𝓕 F hF
  exact ⟨hcard, hR, isConnectedFor_plaquetteAdj_edgeBoundary hFc hFcc⟩

end Counting

end SandpileBall
