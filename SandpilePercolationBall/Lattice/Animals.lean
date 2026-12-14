import SandpilePercolationBall.Lattice.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

/-!
# Lattice animals and increment counts

This file proves two counting estimates on `ℤ^d`.

*Lattice animals.* Two sites are `k`-adjacent (`supAdj k`) if they are distinct and all their
coordinates differ by at most `k`. A finite set is connected for a relation `r`
(`IsConnectedFor r A`) if any two of its points are joined by a chain of `r`-steps inside the
set. The number of `k`-connected sets of `N` sites containing a given site is at most
`((2k+1)^d - 1)^(2(N-1)) ≤ animalConst d k ^ N`, where `animalConst d k = (2k+1)^(2d)`.

The proof explores a connected set by a depth-first walk. Adding a point `v` adjacent to an
already visited point `u` inserts the excursion `u → v → u` into the walk. A connected set of
`N` points is therefore the set of points visited by a walk of exactly `2(N-1)` steps, each step
a nonzero vector of `[-k, k]^d`, and the set is determined by the sequence of steps.

*Increments.* The number of `h`-tuples of vectors of `ℤ^d` with total `ℓ¹` norm at most `L` is
at most `2^(dh) * binom(L + dh, dh)`: the signs of the coordinates account for the factor
`2^(dh)`, and the absolute values are counted by stars and bars. Together with the bound
`binom(n, m) ≤ (e n / m)^m`, this counts the paths `y_0, …, y_h` with prescribed starting point
and total `ℓ¹` length at most `L`.

## Main statements

* `SandpileBall.IsConnectedFor.induction_on`: a connected set is built from any of its points
  by adding, one at a time, points adjacent to points already present.
* `SandpileBall.card_le_pow_of_isConnectedFor`: the walk-encoding bound for a relation whose
  steps lie in a finite set.
* `SandpileBall.card_connected_finsets_le`, `SandpileBall.card_le_animalConst_pow`,
  `SandpileBall.card_animalsAt_le`: connected sets of `N` sites containing the origin, or a
  prescribed site.
* `SandpileBall.card_le_mul_animalConst_pow`, `SandpileBall.card_animalsMeeting_le`: connected
  sets of `N` sites meeting a box.
* `SandpileBall.card_tuples_l1Norm_le`, `SandpileBall.choose_add_le_exp_mul_div_pow`,
  `SandpileBall.card_le_of_sum_l1Norm_sub_le`: increment counts.
-/

namespace SandpileBall

open Finset

/-! ### Connected finite sets -/

section Connected

variable {α : Type*} {r s : α → α → Prop} {A : Finset α}

/-- A finite set `A` is connected for the relation `r` if any two of its points are joined by a
finite chain of `r`-steps whose points all lie in `A`. -/
def IsConnectedFor (r : α → α → Prop) (A : Finset α) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ r a b) x y

theorem IsConnectedFor.mono (hrs : ∀ a b, r a b → s a b) (hA : IsConnectedFor r A) :
    IsConnectedFor s A := fun x hx y hy =>
  Relation.ReflTransGen.mono (fun a b h => ⟨h.1, h.2.1, hrs a b h.2.2⟩) _ _ (hA x hx y hy)

theorem isConnectedFor_singleton (r : α → α → Prop) (z : α) : IsConnectedFor r {z} := by
  intro x hx y hy
  rw [mem_singleton] at hx hy
  subst hx hy
  exact Relation.ReflTransGen.refl

/-- Connectedness for the adjacency relation of a simple graph is preconnectedness of the
induced subgraph. -/
theorem isConnectedFor_iff_preconnected_induce (G : SimpleGraph α) (A : Finset α) :
    IsConnectedFor G.Adj A ↔ (G.induce (A : Set α)).Preconnected := by
  constructor
  · rintro hA ⟨x, hx⟩ ⟨y, hy⟩
    have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ G.Adj a b) x w →
        ∀ hw : w ∈ (A : Set α), (G.induce (A : Set α)).Reachable ⟨x, hx⟩ ⟨w, hw⟩ := by
      intro w hw
      induction hw with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail b c _ hbc ih =>
        exact fun _ => (ih hbc.1).trans (SimpleGraph.Adj.reachable (by simpa using hbc.2.2))
    exact key y (hA x hx y hy) hy
  · intro hG x hx y hy
    have h := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hG ⟨x, hx⟩ ⟨y, hy⟩)
    exact Relation.ReflTransGen.lift Subtype.val
      (fun a b hab => ⟨a.2, b.2, by simpa using hab⟩) _ _ h

/-- If `B` is a proper subset of a connected set `A` and `B` is nonempty, then some point of `A`
outside `B` is `r`-adjacent to a point of `B`. -/
theorem IsConnectedFor.exists_adj_of_subset (hA : IsConnectedFor r A) {B : Finset α}
    (hBA : B ⊆ A) (hB : B ≠ A) {z : α} (hz : z ∈ B) : ∃ u ∈ B, ∃ v ∈ A, v ∉ B ∧ r u v := by
  obtain ⟨y, hyA, hyB⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hBA, hB⟩)
  have key : ∀ w, Relation.ReflTransGen (fun a b => a ∈ A ∧ b ∈ A ∧ r a b) z w →
      w ∈ B ∨ ∃ u ∈ B, ∃ v ∈ A, v ∉ B ∧ r u v := by
    intro w hw
    induction hw with
    | refl => exact Or.inl hz
    | @tail b c _ hbc ih =>
      rcases ih with hb | h
      · by_cases hc : c ∈ B
        · exact Or.inl hc
        · exact Or.inr ⟨b, hb, c, hbc.2.1, hc, hbc.2.2⟩
      · exact Or.inr h
  exact (key y (hA z (hBA hz) y hyA)).resolve_left hyB

/-- **Growth induction for connected sets.** Let `A` be connected and `z ∈ A`. A property of
finite sets that holds for `{z}` and is preserved by adding a point of `A` that is adjacent to a
point already present holds for `A`. -/
theorem IsConnectedFor.induction_on [DecidableEq α] {P : Finset α → Prop}
    (hA : IsConnectedFor r A) {z : α} (hz : z ∈ A) (h₀ : P {z})
    (step : ∀ B ⊆ A, ∀ u ∈ B, ∀ v ∈ A, v ∉ B → r u v → P B → P (insert v B)) : P A := by
  have key : ∀ n, n < #A → ∃ B ⊆ A, z ∈ B ∧ #B = n + 1 ∧ P B := by
    intro n
    induction n with
    | zero =>
      exact fun _ => ⟨{z}, singleton_subset_iff.2 hz, mem_singleton_self z, card_singleton z, h₀⟩
    | succ n ih =>
      intro hn
      obtain ⟨B, hBA, hzB, hB, hP⟩ := ih (by omega)
      obtain ⟨u, hu, v, hv, hvB, huv⟩ :=
        hA.exists_adj_of_subset hBA (by rintro rfl; omega) hzB
      exact ⟨insert v B, insert_subset hv hBA, mem_insert_of_mem hzB,
        by rw [card_insert_of_notMem hvB, hB], step B hBA u hu v hv hvB huv hP⟩
  have hpos : 0 < #A := card_pos.2 ⟨z, hz⟩
  obtain ⟨B, hBA, -, hB, hP⟩ := key (#A - 1) (by omega)
  rwa [eq_of_subset_of_card_le hBA (by omega)] at hP

end Connected

/-! ### Walks encoded by their steps -/

section Walk

variable {α : Type*} [AddCommGroup α] [DecidableEq α]

/-- The set of points visited by the walk that starts at `z` and makes the successive steps
listed in `l`. -/
def walkSupport : α → List α → Finset α
  | z, [] => {z}
  | z, s :: l => insert z (walkSupport (z + s) l)

@[simp]
theorem walkSupport_nil (z : α) : walkSupport z [] = {z} := rfl

@[simp]
theorem walkSupport_cons (z s : α) (l : List α) :
    walkSupport z (s :: l) = insert z (walkSupport (z + s) l) := rfl

theorem self_mem_walkSupport (z : α) (l : List α) : z ∈ walkSupport z l := by
  cases l <;> simp

/-- Prepending the excursion `u → v → u` to a walk from `u` adds `v` to the visited set. -/
theorem walkSupport_excursion (u v : α) (l : List α) :
    walkSupport u ((v - u) :: (u - v) :: l) = insert v (walkSupport u l) := by
  rw [walkSupport_cons, walkSupport_cons, add_sub_cancel, add_sub_cancel, insert_comm,
    insert_eq_of_mem (self_mem_walkSupport u l)]

/-- Inserting the excursion `u → v → u` at a visit of `u` adds `v` to the visited set and two
steps to the walk. -/
theorem exists_walkSupport_eq_insert {u : α} (v : α) {l : List α} {z : α}
    (hu : u ∈ walkSupport z l) :
    ∃ l' : List α, l'.length = l.length + 2 ∧ (∀ s ∈ l', s ∈ l ∨ s = v - u ∨ s = u - v) ∧
      walkSupport z l' = insert v (walkSupport z l) := by
  induction l generalizing z with
  | nil =>
    rw [walkSupport_nil, mem_singleton] at hu
    subst hu
    exact ⟨[v - u, u - v], rfl, by simp, walkSupport_excursion u v []⟩
  | cons s t ih =>
    by_cases huz : u = z
    · subst huz
      refine ⟨(v - u) :: (u - v) :: s :: t, by simp, fun x hx => ?_,
        walkSupport_excursion u v _⟩
      simp only [List.mem_cons] at hx ⊢
      tauto
    · rw [walkSupport_cons, mem_insert] at hu
      obtain ⟨t', hlen, hmem, ht'⟩ := ih (hu.resolve_left huz)
      refine ⟨s :: t', by simp [hlen], fun x hx => ?_, ?_⟩
      · rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact Or.inl List.mem_cons_self
        · rcases hmem x hx with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rw [walkSupport_cons, walkSupport_cons, ht', insert_comm]

/-- **Depth-first walk through a connected set.** If every step of `r` (in either direction)
lies in `S`, then a connected set `A` containing `z` is the set of points visited by a walk from
`z` with exactly `2 (#A - 1)` steps, all in `S`. -/
theorem IsConnectedFor.exists_walkSupport_eq {r : α → α → Prop} {S : Finset α}
    (hS : ∀ x y, r x y → y - x ∈ S ∧ x - y ∈ S) {A : Finset α} (hA : IsConnectedFor r A)
    {z : α} (hz : z ∈ A) :
    ∃ l : List α, l.length = 2 * (#A - 1) ∧ (∀ s ∈ l, s ∈ S) ∧ walkSupport z l = A := by
  refine hA.induction_on (P := fun B => ∃ l : List α, l.length = 2 * (#B - 1) ∧
    (∀ s ∈ l, s ∈ S) ∧ walkSupport z l = B) hz ⟨[], by simp, by simp, rfl⟩ ?_
  rintro B - u hu v - hvB huv ⟨l, hlen, hmem, rfl⟩
  obtain ⟨l', hlen', hmem', hl'⟩ := exists_walkSupport_eq_insert v hu
  refine ⟨l', ?_, fun s hs => ?_, hl'⟩
  · have hpos : 0 < #(walkSupport z l) := card_pos.2 ⟨u, hu⟩
    rw [card_insert_of_notMem hvB, hlen', hlen]
    omega
  · rcases hmem' s hs with h | rfl | rfl
    · exact hmem s h
    · exact (hS u v huv).1
    · exact (hS u v huv).2

omit [DecidableEq α] in
/-- **Walk encoding of connected sets.** If every step of `r` (in either direction) lies in the
finite set `S`, then a family of `r`-connected sets of `N` points, all containing a common point
`z`, has at most `#S ^ (2 (N - 1))` members. -/
theorem card_le_pow_of_isConnectedFor {r : α → α → Prop} {S : Finset α}
    (hS : ∀ x y, r x y → y - x ∈ S ∧ x - y ∈ S) {𝒜 : Finset (Finset α)} {z : α} {N : ℕ}
    (h𝒜 : ∀ A ∈ 𝒜, #A = N ∧ z ∈ A ∧ IsConnectedFor r A) : #𝒜 ≤ #S ^ (2 * (N - 1)) := by
  classical
  calc #𝒜 ≤ #((Fintype.piFinset fun _ : Fin (2 * (N - 1)) => S).image
        fun w => walkSupport z (List.ofFn w)) := by
        refine card_le_card fun A hA => ?_
        obtain ⟨hcard, hz, hconn⟩ := h𝒜 A hA
        obtain ⟨l, hlen, hmem, rfl⟩ := hconn.exists_walkSupport_eq hS hz
        refine mem_image.2 ⟨fun i => l[i.1]'(by have := i.2; omega),
          Fintype.mem_piFinset.2 fun i => hmem _ (List.getElem_mem _), ?_⟩
        congr 1
        exact List.ext_getElem (by simp; omega) fun i _ _ => by simp
    _ ≤ #(Fintype.piFinset fun _ : Fin (2 * (N - 1)) => S) := card_image_le
    _ = #S ^ (2 * (N - 1)) := by simp

end Walk

/-! ### Boxes and sup-distance adjacency on `ℤ^d` -/

section Box

variable {d : ℕ}

/-- The box `[-r, r]^d` of sites, as a finite set. -/
def boxFinset (r : ℕ) : Finset (Site d) := Fintype.piFinset fun _ => Icc (-(r : ℤ)) r

theorem mem_boxFinset {r : ℕ} {x : Site d} : x ∈ boxFinset r ↔ ∀ i, |x i| ≤ r := by
  simp only [boxFinset, Fintype.mem_piFinset, mem_Icc, abs_le]

theorem card_boxFinset (r : ℕ) : #(boxFinset (d := d) r) = (2 * r + 1) ^ d := by
  rw [boxFinset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

theorem zero_mem_boxFinset (r : ℕ) : (0 : Site d) ∈ boxFinset r :=
  mem_boxFinset.2 fun _ => by simp

theorem boxFinset_mono {r s : ℕ} (h : r ≤ s) : boxFinset (d := d) r ⊆ boxFinset s :=
  fun _ hx => mem_boxFinset.2 fun i => (mem_boxFinset.1 hx i).trans (by exact_mod_cast h)

/-- The box `z + [-r, r]^d` of sites, as a finite set. -/
def boxFinsetAt (z : Site d) (r : ℕ) : Finset (Site d) :=
  Fintype.piFinset fun i => Icc (z i - r) (z i + r)

theorem mem_boxFinsetAt {z : Site d} {r : ℕ} {x : Site d} :
    x ∈ boxFinsetAt z r ↔ ∀ i, |x i - z i| ≤ r := by
  simp only [boxFinsetAt, Fintype.mem_piFinset, mem_Icc, abs_le]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- Sup-distance adjacency of range `k`: two sites are `k`-adjacent if they are distinct and
all their coordinates differ by at most `k`. -/
def supAdj (k : ℕ) (x y : Site d) : Prop := x ≠ y ∧ ∀ i, |x i - y i| ≤ k

variable {k : ℕ} {x y : Site d}

theorem supAdj.symm (h : supAdj k x y) : supAdj k y x :=
  ⟨h.1.symm, fun i => by rw [abs_sub_comm]; exact h.2 i⟩

theorem supAdj_comm : supAdj k x y ↔ supAdj k y x := ⟨supAdj.symm, supAdj.symm⟩

theorem supAdj.mono {l : ℕ} (hkl : k ≤ l) (h : supAdj k x y) : supAdj l x y :=
  ⟨h.1, fun i => (h.2 i).trans (by exact_mod_cast hkl)⟩

/-- Two sites are `k`-adjacent exactly when their difference is a nonzero point of the box
`[-k, k]^d`. -/
theorem supAdj_iff_sub_mem : supAdj k x y ↔ y - x ∈ (boxFinset k).erase 0 := by
  rw [mem_erase, mem_boxFinset, sub_ne_zero, supAdj, ne_comm]
  simp only [Pi.sub_apply, abs_sub_comm (y _)]

/-- The graph on `ℤ^d` of sup-distance adjacency of range `k`. -/
def supGraph (k : ℕ) : SimpleGraph (Site d) where
  Adj := supAdj k
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp]
theorem supGraph_adj : (supGraph k).Adj x y ↔ supAdj k x y := Iff.rfl

theorem isConnectedFor_supAdj_iff {A : Finset (Site d)} :
    IsConnectedFor (supAdj k) A ↔ ((supGraph k).induce (A : Set (Site d))).Preconnected :=
  isConnectedFor_iff_preconnected_induce (supGraph k) A

end Box

/-! ### Counting lattice animals -/

section Animals

variable {d k N : ℕ}

/-- The growth constant `(2k+1)^(2d)` of sets of sites connected for `supAdj k`. -/
def animalConst (d k : ℕ) : ℕ := (2 * k + 1) ^ (2 * d)

theorem pow_le_animalConst_pow (d k N : ℕ) :
    ((2 * k + 1) ^ d - 1) ^ (2 * (N - 1)) ≤ animalConst d k ^ N := by
  calc ((2 * k + 1) ^ d - 1) ^ (2 * (N - 1)) ≤ ((2 * k + 1) ^ d) ^ (2 * (N - 1)) :=
        Nat.pow_le_pow_left (Nat.sub_le _ _) _
    _ ≤ ((2 * k + 1) ^ d) ^ (2 * N) := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = animalConst d k ^ N := by
        rw [animalConst, ← pow_mul, ← pow_mul]
        congr 1
        ring

/-- A connected set containing `z` lies within sup-distance `(#A - 1) k` of `z`, in the sharp
form `|x i - z i| + k ≤ #A * k`. -/
theorem IsConnectedFor.abs_sub_add_le {A : Finset (Site d)} (hA : IsConnectedFor (supAdj k) A)
    {z : Site d} (hz : z ∈ A) {x : Site d} (hx : x ∈ A) (i : Fin d) :
    |x i - z i| + k ≤ (#A : ℤ) * k := by
  classical
  refine hA.induction_on (P := fun B => ∀ x ∈ B, ∀ i, |x i - z i| + k ≤ (#B : ℤ) * k) hz
    ?_ ?_ x hx i
  · intro x hx i
    rw [mem_singleton.1 hx]
    simp
  · intro B _ u hu v _ hvB huv hB x hx i
    rw [card_insert_of_notMem hvB]
    push_cast
    have hk : (0 : ℤ) ≤ k := by positivity
    rcases mem_insert.1 hx with rfl | hx
    · have h₁ := abs_sub_le (x i) (u i) (z i)
      have h₂ : |x i - u i| ≤ k := by rw [abs_sub_comm]; exact huv.2 i
      linarith [hB u hu i]
    · linarith [hB x hx i]

theorem IsConnectedFor.abs_sub_le {A : Finset (Site d)} (hA : IsConnectedFor (supAdj k) A)
    {z : Site d} (hz : z ∈ A) {x : Site d} (hx : x ∈ A) (i : Fin d) :
    |x i - z i| ≤ ((#A - 1) * k : ℕ) := by
  have h := hA.abs_sub_add_le hz hx i
  have hpos : 1 ≤ #A := card_pos.2 ⟨z, hz⟩
  push_cast [Nat.cast_sub hpos]
  linarith

/-- A connected set of sites containing `z` lies in the box of radius `(#A - 1) k` about `z`. -/
theorem IsConnectedFor.subset_boxFinsetAt {A : Finset (Site d)}
    (hA : IsConnectedFor (supAdj k) A) {z : Site d} (hz : z ∈ A) :
    A ⊆ boxFinsetAt z ((#A - 1) * k) :=
  fun _ hx => mem_boxFinsetAt.2 (hA.abs_sub_le hz hx)

/-- **Lattice animals, sharp form.** A family of `supAdj k`-connected sets of `N` sites, all
containing the site `z`, has at most `((2k+1)^d - 1)^(2(N-1))` members. -/
theorem card_le_of_isConnectedFor_supAdj {𝒜 : Finset (Finset (Site d))} {z : Site d}
    (h𝒜 : ∀ A ∈ 𝒜, #A = N ∧ z ∈ A ∧ IsConnectedFor (supAdj k) A) :
    #𝒜 ≤ ((2 * k + 1) ^ d - 1) ^ (2 * (N - 1)) := by
  have h := card_le_pow_of_isConnectedFor (S := (boxFinset k).erase 0)
    (fun _ _ hxy => ⟨supAdj_iff_sub_mem.1 hxy, supAdj_iff_sub_mem.1 hxy.symm⟩) h𝒜
  rwa [card_erase_of_mem (zero_mem_boxFinset k), card_boxFinset] at h

/-- **Lattice animals.** A family of `supAdj k`-connected sets of `N` sites, all containing the
site `z`, has at most `animalConst d k ^ N` members. -/
theorem card_le_animalConst_pow {𝒜 : Finset (Finset (Site d))} {z : Site d}
    (h𝒜 : ∀ A ∈ 𝒜, #A = N ∧ z ∈ A ∧ IsConnectedFor (supAdj k) A) :
    #𝒜 ≤ animalConst d k ^ N :=
  (card_le_of_isConnectedFor_supAdj h𝒜).trans (pow_le_animalConst_pow d k N)

/-- **Lattice animals meeting a set.** A family of `supAdj k`-connected sets of `N` sites, each
meeting the finite set `Z`, has at most `#Z * animalConst d k ^ N` members. -/
theorem card_le_mul_animalConst_pow {𝒜 : Finset (Finset (Site d))} {Z : Finset (Site d)}
    (h𝒜 : ∀ A ∈ 𝒜, #A = N ∧ (∃ z ∈ Z, z ∈ A) ∧ IsConnectedFor (supAdj k) A) :
    #𝒜 ≤ #Z * animalConst d k ^ N := by
  classical
  calc #𝒜 ≤ #(Z.biUnion fun z => 𝒜.filter (z ∈ ·)) := by
        refine card_le_card fun A hA => ?_
        obtain ⟨-, ⟨z, hz, hzA⟩, -⟩ := h𝒜 A hA
        exact mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨hA, hzA⟩⟩
    _ ≤ #Z * animalConst d k ^ N := by
        refine card_biUnion_le_card_mul _ _ _ fun z _ =>
          card_le_animalConst_pow (z := z) fun A hA => ?_
        obtain ⟨hA, hzA⟩ := mem_filter.1 hA
        obtain ⟨hcard, -, hconn⟩ := h𝒜 A hA
        exact ⟨hcard, hzA, hconn⟩

open scoped Classical in
/-- The `supAdj k`-connected sets of `N` sites containing the site `z` (lattice animals rooted
at `z`). Such sets lie in the box of radius `N k` about `z`; see `mem_animalsAt`. -/
noncomputable def animalsAt (k N : ℕ) (z : Site d) : Finset (Finset (Site d)) :=
  (boxFinsetAt z (N * k)).powerset.filter fun A => #A = N ∧ z ∈ A ∧ IsConnectedFor (supAdj k) A

theorem mem_animalsAt {z : Site d} {A : Finset (Site d)} :
    A ∈ animalsAt k N z ↔ #A = N ∧ z ∈ A ∧ IsConnectedFor (supAdj k) A := by
  simp only [animalsAt, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨rfl, hz, hA⟩ x hx
  refine mem_boxFinsetAt.2 fun i => ?_
  have h₁ := hA.abs_sub_add_le hz hx i
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  push_cast
  linarith

theorem card_animalsAt_le (k N : ℕ) (z : Site d) : #(animalsAt k N z) ≤ animalConst d k ^ N :=
  card_le_animalConst_pow fun _ hA => mem_animalsAt.1 hA

open scoped Classical in
/-- The `supAdj k`-connected sets of `N` sites meeting the box `[-R, R]^d`. Such sets lie in the
box of radius `R + N k`; see `mem_animalsMeeting`. -/
noncomputable def animalsMeeting (k N R : ℕ) : Finset (Finset (Site d)) :=
  (boxFinset (R + N * k)).powerset.filter
    fun A => #A = N ∧ (∃ z ∈ boxFinset R, z ∈ A) ∧ IsConnectedFor (supAdj k) A

theorem mem_animalsMeeting {R : ℕ} {A : Finset (Site d)} :
    A ∈ animalsMeeting k N R ↔
      #A = N ∧ (∃ z ∈ boxFinset R, z ∈ A) ∧ IsConnectedFor (supAdj k) A := by
  simp only [animalsMeeting, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨rfl, ⟨z, hzR, hz⟩, hA⟩ x hx
  refine mem_boxFinset.2 fun i => ?_
  have h₁ := hA.abs_sub_add_le hz hx i
  have h₂ := mem_boxFinset.1 hzR i
  have h₃ := abs_add_le (x i - z i) (z i)
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  rw [sub_add_cancel] at h₃
  push_cast
  linarith

theorem card_animalsMeeting_le (k N R : ℕ) :
    #(animalsMeeting (d := d) k N R) ≤ (2 * R + 1) ^ d * animalConst d k ^ N := by
  rw [← card_boxFinset]
  exact card_le_mul_animalConst_pow fun _ hA => mem_animalsMeeting.1 hA

open scoped Classical in
/-- **Lattice animals containing the origin.** The `supAdj k`-connected sets of `N` sites
containing `0` (all of which lie in the box of radius `N k`) number at most
`animalConst d k ^ N`. -/
theorem card_connected_finsets_le (d k N : ℕ) :
    #((boxFinset (d := d) (N * k)).powerset.filter
      fun A => #A = N ∧ (0 : Site d) ∈ A ∧ IsConnectedFor (supAdj k) A) ≤
      animalConst d k ^ N :=
  card_le_animalConst_pow fun _ hA => (mem_filter.1 hA).2

end Animals

/-! ### Counting increments -/

section Increments

/-- **Stars and bars.** The number of maps `a : ι → ℕ` with `∑ i, a i ≤ L` is at most
`binom(L + #ι, #ι)`. -/
theorem card_filter_sum_le_choose (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    #((Fintype.piFinset fun _ : ι => range (L + 1)).filter fun a => ∑ i, a i ≤ L) ≤
      (L + Fintype.card ι).choose (Fintype.card ι) := by
  calc _ ≤ #((univ : Finset (Sym (Option ι) L)).image
        fun (s : Sym (Option ι) L) i => (s : Multiset (Option ι)).count (some i)) := by
        refine card_le_card fun a ha => ?_
        have hle := (mem_filter.1 ha).2
        have hsum : ∑ o, Option.elim o (L - ∑ i, a i) a = L := by
          rw [Fintype.sum_option]
          simp only [Option.elim]
          omega
        refine mem_image.2 ⟨(Sym.equivNatSumOfFintype (Option ι) L).symm ⟨_, hsum⟩,
          mem_univ _, funext fun i => ?_⟩
        rw [← Sym.coe_equivNatSumOfFintype_apply_apply, Equiv.apply_symm_apply]
        rfl
    _ ≤ Fintype.card (Sym (Option ι) L) := card_image_le.trans card_univ.le
    _ = (L + Fintype.card ι).choose (Fintype.card ι) := by
        rw [Sym.card_sym_eq_choose, Fintype.card_option,
          show Fintype.card ι + 1 + L - 1 = Fintype.card ι + L by omega, ← Nat.choose_symm_add,
          add_comm]

/-- The number of maps `f : ι → ℤ` with `∑ i, |f i| ≤ L` is at most
`2 ^ #ι * binom(L + #ι, #ι)`. -/
theorem card_filter_sum_natAbs_le (ι : Type*) [Fintype ι] [DecidableEq ι] (L : ℕ) :
    #((Fintype.piFinset fun _ : ι => Icc (-(L : ℤ)) L).filter fun f => ∑ i, (f i).natAbs ≤ L) ≤
      2 ^ Fintype.card ι * (L + Fintype.card ι).choose (Fintype.card ι) := by
  set T := (Fintype.piFinset fun _ : ι => range (L + 1)).filter fun a => ∑ i, a i ≤ L
  calc _ ≤ #(((univ : Finset (ι → Bool)) ×ˢ T).image
        fun p i => if p.1 i then -((p.2 i : ℕ) : ℤ) else p.2 i) := by
        refine card_le_card fun f hf => ?_
        rw [mem_filter] at hf
        refine mem_image.2 ⟨(fun i => decide (f i < 0), fun i => (f i).natAbs),
          mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
            mem_range.2 ?_, hf.2⟩⟩, funext fun i => ?_⟩
        · have := single_le_sum (f := fun i => (f i).natAbs) (fun _ _ => Nat.zero_le _)
            (mem_univ i)
          change (f i).natAbs < L + 1
          omega
        · by_cases h : f i < 0
          · simp [h, abs_of_neg h]
          · simp [h, abs_of_nonneg (not_lt.1 h)]
    _ ≤ #((univ : Finset (ι → Bool)) ×ˢ T) := card_image_le
    _ = 2 ^ Fintype.card ι * #T := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (card_filter_sum_le_choose ι L)

variable {d : ℕ}

/-- The `ℓ¹` norm `∑ i, |x i|` of a site. -/
def l1Norm (x : Site d) : ℕ := ∑ i, (x i).natAbs

theorem natAbs_le_l1Norm (x : Site d) (i : Fin d) : (x i).natAbs ≤ l1Norm x :=
  single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

/-- **Increment count.** The number of `h`-tuples of vectors of `ℤ^d` with total `ℓ¹` norm at
most `L` is at most `2^(dh) * binom(L + dh, dh)`. -/
theorem card_tuples_l1Norm_le (d h L : ℕ) :
    #((Fintype.piFinset fun _ : Fin h => boxFinset (d := d) L).filter
      fun y => ∑ j, l1Norm (y j) ≤ L) ≤ 2 ^ (d * h) * (L + d * h).choose (d * h) := by
  have key := card_filter_sum_natAbs_le (Fin h × Fin d) L
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm h d] at key
  refine le_trans (card_le_card_of_injOn (fun y p => y p.1 p.2) ?_ ?_) key
  · intro y hy
    rw [mem_coe, mem_filter, Fintype.mem_piFinset] at hy
    rw [mem_coe, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun p => mem_Icc.2 (abs_le.1 (mem_boxFinset.1 (hy.1 p.1) p.2)), ?_⟩
    rw [Fintype.sum_prod_type]
    exact hy.2
  · intro y _ y' _ hyy
    funext j i
    exact congrFun hyy (j, i)

/-- **Binomial bound.** `binom(n, m) ≤ (e n / m)^m`. -/
theorem choose_le_exp_mul_div_pow (n m : ℕ) :
    (n.choose m : ℝ) ≤ (Real.exp 1 * n / m) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hm₀ : (m : ℝ) ≠ 0 := hm'.ne'
  calc (n.choose m : ℝ) ≤ (n : ℝ) ^ m / m.factorial := Nat.choose_le_pow_div m n
    _ = ((n : ℝ) / m) ^ m * ((m : ℝ) ^ m / m.factorial) := by
        rw [div_pow]
        field_simp
    _ ≤ ((n : ℝ) / m) ^ m * Real.exp m := by
        gcongr
        exact Real.pow_div_factorial_le_exp _ hm'.le m
    _ = (Real.exp 1 * n / m) ^ m := by
        rw [show (m : ℝ) = m * 1 by ring, Real.exp_nat_mul, mul_one]
        ring

/-- **Binomial bound.** `binom(L + m, m) ≤ (e (L + m) / m)^m`. -/
theorem choose_add_le_exp_mul_div_pow (L m : ℕ) :
    ((L + m).choose m : ℝ) ≤ (Real.exp 1 * (L + m) / m) ^ m := by
  exact_mod_cast choose_le_exp_mul_div_pow (L + m) m

/-- **Increment count, exponential form.** The number of `h`-tuples of vectors of `ℤ^d` with
total `ℓ¹` norm at most `L` is at most `(2 e (L + dh) / (dh))^(dh)`. -/
theorem card_tuples_l1Norm_le_exp (d h L : ℕ) :
    (#((Fintype.piFinset fun _ : Fin h => boxFinset (d := d) L).filter
      fun y => ∑ j, l1Norm (y j) ≤ L) : ℝ) ≤
      (2 * Real.exp 1 * (L + d * h) / (d * h)) ^ (d * h) := by
  have h₁ := card_tuples_l1Norm_le d h L
  have h₂ := choose_le_exp_mul_div_pow (L + d * h) (d * h)
  calc (#((Fintype.piFinset fun _ : Fin h => boxFinset (d := d) L).filter
        fun y => ∑ j, l1Norm (y j) ≤ L) : ℝ) ≤
        ((2 ^ (d * h) * (L + d * h).choose (d * h) : ℕ) : ℝ) := by exact_mod_cast h₁
    _ = 2 ^ (d * h) * ((L + d * h).choose (d * h) : ℝ) := by push_cast; ring
    _ ≤ 2 ^ (d * h) * (Real.exp 1 * ((L + d * h : ℕ) : ℝ) / ((d * h : ℕ) : ℝ)) ^ (d * h) := by
        gcongr
    _ = (2 * Real.exp 1 * (L + d * h) / (d * h)) ^ (d * h) := by
        rw [← mul_pow]
        push_cast
        ring

/-- **Path count.** The number of sequences `y_0 = z, y_1, …, y_h` of sites whose increments
have total `ℓ¹` norm at most `L` is at most `2^(dh) * binom(L + dh, dh)`. -/
theorem card_le_of_sum_l1Norm_sub_le {z : Site d} {h L : ℕ}
    {𝒮 : Finset (Fin (h + 1) → Site d)}
    (h𝒮 : ∀ y ∈ 𝒮, y 0 = z ∧ ∑ j : Fin h, l1Norm (y j.succ - y j.castSucc) ≤ L) :
    #𝒮 ≤ 2 ^ (d * h) * (L + d * h).choose (d * h) := by
  refine le_trans (card_le_card_of_injOn (fun y j => y j.succ - y j.castSucc) ?_ ?_)
    (card_tuples_l1Norm_le d h L)
  · intro y hy
    obtain ⟨-, hy⟩ := h𝒮 y hy
    rw [mem_coe, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => mem_boxFinset.2 fun i => ?_, hy⟩
    have h₁ := natAbs_le_l1Norm (y j.succ - y j.castSucc) i
    have h₂ := single_le_sum (f := fun j => l1Norm (y j.succ - y j.castSucc))
      (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [← Int.natCast_natAbs]
    exact_mod_cast (h₁.trans h₂).trans hy
  · intro y hy y' hy' hyy
    have h₀ : y 0 = y' 0 := (h𝒮 y hy).1.trans (h𝒮 y' hy').1.symm
    funext j
    induction j using Fin.induction with
    | zero => exact h₀
    | succ j ih =>
      have hj := congrFun hyy j
      simp only at hj
      rw [ih] at hj
      exact sub_left_inj.1 hj

end Increments

end SandpileBall
