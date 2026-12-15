/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/Existence.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Connectivity
import RandomSandpile.Periodic.LeastAction


open SandpileBall

/-!
# Finiteness of legal sequences and existence of the odometer

Let `G` be a `ℤ^d`-periodic directed multigraph that is connected when directions are forgotten,
balanced at each type, and has total shift zero.

## Main results

* `PeriodicGraph.exists_closed_walk_vertex_pos` (last toppling): along a legal sequence from a
  nonnegative configuration, every vertex that has toppled lies on a directed closed walk of
  length `card A` on which some vertex carries a grain in the current configuration. The same
  holds for the final heights of an odometer
  (`PeriodicGraph.IsOdometer.exists_closed_walk_vertex_pos`).
* `PeriodicGraph.IsLegalSequence.card_toFinset_le`: at most `C n` vertices topple in a legal
  sequence from `n` grains, with `C = ∑_{j ≤ card A} (card A)^j`.
* `PeriodicGraph.IsLegalSequence.mem_reachWithin_of_mem`: the toppled vertices lie in the fixed
  finite set `reachWithin (C n) o` of vertices reached from the source by at most `C n` arrows.
* `PeriodicGraph.IsLegalSequence.count_le_countBound`, `PeriodicGraph.IsLegalSequence.length_le`:
  no vertex topples more than `countBound n (C n)` times, and every legal sequence has length at
  most `C n * countBound n (C n)`. This needs `0 < d`: for `d = 0` the vertex set is finite and a
  loop topples forever.
* `PeriodicGraph.exists_isOdometer`: the odometer exists (a legal sequence of maximal length ends in
  a stable configuration), and `PeriodicGraph.IsOdometer.le_countBound`,
  `PeriodicGraph.IsOdometer.mem_reachWithin_of_ne_zero`,
  `PeriodicGraph.IsOdometer.exists_finset_card_le` give the bounds for it.
-/

namespace RandomSandpile

/-- The number of entries of the list after the last occurrence of `w` (for `w` in the list). -/
def lastAfter {α : Type*} [DecidableEq α] (w : α) : List α → ℕ
  | [] => 0
  | _ :: ys => if w ∈ ys then lastAfter w ys else ys.length

theorem lastAfter_lt_length {α : Type*} [DecidableEq α] {w : α} :
    ∀ {ys : List α}, w ∈ ys → lastAfter w ys < ys.length
  | [], h => absurd h (by simp)
  | y :: ys, h => by
    simp only [lastAfter]
    split_ifs with h1
    · have := lastAfter_lt_length h1
      simp only [List.length_cons]
      omega
    · simp

namespace PeriodicGraph

variable {d : ℕ} {F A : Type*} [Fintype A] [DecidableEq F] {G : PeriodicGraph d F A}

/-! ### Toppling only adds grains elsewhere -/

theorem arrowCount_pos_of_arrow {x y : Site d × F} (h : G.Arrow x y) : 0 < G.arrowCount x y := by
  obtain ⟨a, h1, h2, h3⟩ := h
  unfold arrowCount
  exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, h3⟩⟩

theorem le_fire_apply_of_ne (η : Site d × F → ℤ) {x y : Site d × F} (hyx : y ≠ x) :
    η y ≤ G.fire x η y := by
  unfold fire
  simp only [hyx, ↓reduceIte, sub_zero]
  have := Int.natCast_nonneg (G.arrowCount x y)
  omega

theorem le_fireList_apply_of_notMem (xs : List (Site d × F)) (η : Site d × F → ℤ)
    {y : Site d × F} (hy : y ∉ xs) : η y ≤ G.fireList xs η y := by
  induction xs generalizing η with
  | nil => exact le_rfl
  | cons x xs ih =>
    have hyx : y ≠ x := fun h => hy (List.mem_cons.2 (Or.inl h))
    have hy' : y ∉ xs := fun h => hy (List.mem_cons.2 (Or.inr h))
    exact (le_fire_apply_of_ne η hyx).trans (ih _ hy')

/-! ### The last toppling -/

/-- If `w` has toppled, `w → v` is an arrow, and `v` is empty at the end, then `v` has toppled and
its last toppling is strictly later than that of `w`: after the last toppling of `w`, the vertex
`v` holds a grain, and it can lose it only by toppling. -/
theorem Arrow.mem_lastAfter {xs : List (Site d × F)} {η : Site d × F → ℤ}
    (hxs : G.IsLegalSequence η xs) (hη : ∀ y, 0 ≤ η y) {w v : Site d × F} (hwv : G.Arrow w v)
    (hw : w ∈ xs) (hv : G.fireList xs η v = 0) :
    v ∈ xs ∧ lastAfter v xs < lastAfter w xs := by
  induction xs generalizing η with
  | nil => simp at hw
  | cons x ys ih =>
    obtain ⟨hcan, hrest⟩ := hxs
    have hη' := fire_nonneg hη hcan
    have hv' : G.fireList ys (G.fire x η) v = 0 := hv
    by_cases hwy : w ∈ ys
    · obtain ⟨h1, h2⟩ := ih hrest hη' hwy hv'
      refine ⟨List.mem_cons.2 (Or.inr h1), ?_⟩
      simp only [lastAfter, hwy, h1, ↓reduceIte]
      exact h2
    · have hwx : w = x := by
        rcases List.mem_cons.1 hw with h | h
        · exact h
        · exact absurd h hwy
      subst hwx
      have hc : (G.outDeg w.2 : ℤ) ≤ η w := hcan
      have hvy : v ∈ ys := by
        by_contra hvy
        have h1 := le_fireList_apply_of_notMem (G := G) ys (G.fire w η) hvy
        have h2 : 1 ≤ G.fire w η v := by
          have hpos := arrowCount_pos_of_arrow hwv
          unfold fire
          by_cases hvw : v = w
          · subst hvw
            simp only [↓reduceIte]
            omega
          · simp only [hvw, ↓reduceIte, sub_zero]
            have := hη v
            omega
        omega
      refine ⟨List.mem_cons.2 (Or.inr hvy), ?_⟩
      simp only [lastAfter, hvy, hwy, ↓reduceIte]
      exact lastAfter_lt_length hvy

/-- Along a walk from a vertex that has toppled on which every vertex is empty at the end, the last
toppling times strictly increase, by at least the length of the walk. -/
theorem arrowWalk_lastAfter {xs : List (Site d × F)} {η : Site d × F → ℤ}
    (hxs : G.IsLegalSequence η xs) (hη : ∀ y, 0 ≤ η y) :
    ∀ {m : ℕ} {x z : Site d × F}, G.ArrowWalk m x z → x ∈ xs →
      (∀ j y, j ≤ m → G.ArrowWalk j x y → G.ArrowWalk (m - j) y z →
        G.fireList xs η y = 0) →
      z ∈ xs ∧ lastAfter z xs + m ≤ lastAfter x xs := by
  intro m
  induction m with
  | zero =>
    intro x z hw hx _
    obtain rfl : x = z := hw
    exact ⟨hx, le_rfl⟩
  | succ m ih =>
    intro x z hw hx hz
    obtain ⟨y, hxy, hyz⟩ := hw
    have h0 : G.fireList xs η y = 0 :=
      hz 1 y (by omega) hxy.arrowWalk_one (by simpa using hyz)
    obtain ⟨hy, hlt⟩ := Arrow.mem_lastAfter hxs hη hxy hx h0
    obtain ⟨hz', hle⟩ := ih hyz hy fun j y' hj h1 h2 =>
      hz (j + 1) y' (by omega) ⟨y, hxy, h1⟩ (by rwa [Nat.add_sub_add_right])
    exact ⟨hz', by omega⟩

/-- **The last toppling.** Along a legal sequence from a nonnegative configuration, every vertex
`x` that has toppled lies on a directed closed walk of length `card A` on which some vertex `y`
has at least one grain in the current configuration. Otherwise the next vertex of the walk would
topple after the last toppling of `x`, and so on around the walk, which gives a strictly later last
toppling of `x`. -/
theorem exists_closed_walk_vertex_pos [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {η : Site d × F → ℤ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence η xs) (hη : ∀ y, 0 ≤ η y) {x : Site d × F} (hx : x ∈ xs) :
    ∃ (j : ℕ) (y : Site d × F), j ≤ Fintype.card A ∧ G.ArrowWalk j x y ∧
      G.ArrowWalk (Fintype.card A - j) y x ∧ 1 ≤ G.fireList xs η y := by
  by_contra hcon
  push Not at hcon
  have hw := G.arrowWalk_self_card hc hb hd x
  have hnn := hxs.fireList_nonneg hη
  obtain ⟨-, hle⟩ := arrowWalk_lastAfter hxs hη hw hx fun j y hj h1 h2 => by
    have h3 := hcon j y hj h1 h2
    have h4 := hnn y
    omega
  have := Fintype.card_pos (α := A)
  omega

/-- The same for the final heights of an odometer: every vertex that topples lies on a directed
closed walk of length `card A` on which some vertex has a grain in the final configuration. -/
theorem IsOdometer.exists_closed_walk_vertex_pos [Nonempty A] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}
    (hu : G.IsOdometer o n u) {x : Site d × F} (hx : u x ≠ 0) :
    ∃ (j : ℕ) (y : Site d × F), j ≤ Fintype.card A ∧ G.ArrowWalk j x y ∧
      G.ArrowWalk (Fintype.card A - j) y x ∧ 1 ≤ G.heights o n u y := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  have hxm : x ∈ xs := List.count_pos_iff.1 (Nat.pos_of_ne_zero hx)
  rw [← fireList_pointMass_eq_heights G hb]
  exact PeriodicGraph.exists_closed_walk_vertex_pos hc hb hd hxs (pointMass_nonneg o n) hxm

/-! ### Neighbors and balls -/

section Balls

variable (G)

/-- The tails of the arrows into `y`. -/
def inNbrs (y : Site d × F) : Finset (Site d × F) :=
  (Finset.univ.filter fun a => G.tgt a = y.2).image fun a => (y.1 - G.shift a, G.src a)

/-- The heads of the arrows out of `x`. -/
def outNbrs (x : Site d × F) : Finset (Site d × F) :=
  (Finset.univ.filter fun a => G.src a = x.2).image fun a => (x.1 + G.shift a, G.tgt a)

/-- The vertices from which `y` is reached by a directed path of exactly `j` arrows. -/
def ballTo (y : Site d × F) : ℕ → Finset (Site d × F)
  | 0 => {y}
  | j + 1 => (ballTo y j).biUnion G.inNbrs

/-- The vertices reached from `x` by a directed path of exactly `j` arrows. -/
def fwd : ℕ → Site d × F → Finset (Site d × F)
  | 0, x => {x}
  | j + 1, x => (G.outNbrs x).biUnion (fwd j)

/-- The vertices from which `y` is reached by a directed path of at most `M` arrows. -/
def ballUpTo (M : ℕ) (y : Site d × F) : Finset (Site d × F) :=
  (Finset.range (M + 1)).biUnion (G.ballTo y)

/-- The vertices reached from `x` by a directed path of at most `M` arrows. -/
def reachWithin (M : ℕ) (x : Site d × F) : Finset (Site d × F) :=
  (Finset.range (M + 1)).biUnion fun j => G.fwd j x

/-- A bound for the number of directed paths of at most `M` arrows ending (or starting) at a
vertex: `∑_{j ≤ M} (card A)^j`. -/
def ballSize (M : ℕ) : ℕ := ∑ j ∈ Finset.range (M + 1), Fintype.card A ^ j

variable {G}

theorem mem_inNbrs {x y : Site d × F} : x ∈ G.inNbrs y ↔ G.Arrow x y := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩
  · rintro ⟨a, h1, h2, h3⟩
    refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, ?_⟩
    exact Prod.ext (by rw [h3]; exact add_sub_cancel_right _ _) h1

theorem mem_outNbrs {x y : Site d × F} : y ∈ G.outNbrs x ↔ G.Arrow x y := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    exact ⟨a, (Finset.mem_filter.1 ha).2, rfl, rfl⟩
  · rintro ⟨a, h1, h2, h3⟩
    refine Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩, ?_⟩
    exact Prod.ext h3.symm h2

theorem card_inNbrs_le (G : PeriodicGraph d F A) (y : Site d × F) :
    (G.inNbrs y).card ≤ Fintype.card A :=
  calc (G.inNbrs y).card ≤ (Finset.univ.filter fun a => G.tgt a = y.2).card :=
        Finset.card_image_le
    _ ≤ (Finset.univ : Finset A).card := Finset.card_filter_le _ _
    _ = Fintype.card A := Finset.card_univ

theorem card_outNbrs_le (G : PeriodicGraph d F A) (x : Site d × F) :
    (G.outNbrs x).card ≤ Fintype.card A :=
  calc (G.outNbrs x).card ≤ (Finset.univ.filter fun a => G.src a = x.2).card :=
        Finset.card_image_le
    _ ≤ (Finset.univ : Finset A).card := Finset.card_filter_le _ _
    _ = Fintype.card A := Finset.card_univ

theorem mem_ballTo {y : Site d × F} {j : ℕ} {x : Site d × F} :
    x ∈ G.ballTo y j ↔ G.ArrowWalk j x y := by
  induction j generalizing x with
  | zero => simp [ballTo, arrowWalk_zero_iff]
  | succ j ih =>
    simp only [ballTo, Finset.mem_biUnion, mem_inNbrs, ih, arrowWalk_succ_iff]
    constructor
    · rintro ⟨z, h1, h2⟩
      exact ⟨z, h2, h1⟩
    · rintro ⟨z, h1, h2⟩
      exact ⟨z, h2, h1⟩

theorem mem_fwd {x y : Site d × F} {j : ℕ} : y ∈ G.fwd j x ↔ G.ArrowWalk j x y := by
  induction j generalizing x with
  | zero => simp [fwd, arrowWalk_zero_iff, eq_comm]
  | succ j ih =>
    simp only [fwd, Finset.mem_biUnion, mem_outNbrs, ih, arrowWalk_succ_iff]

theorem mem_ballUpTo {M : ℕ} {x y : Site d × F} :
    x ∈ G.ballUpTo M y ↔ ∃ j ≤ M, G.ArrowWalk j x y := by
  simp only [ballUpTo, Finset.mem_biUnion, Finset.mem_range, mem_ballTo]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by omega, h⟩

theorem mem_reachWithin {M : ℕ} {x y : Site d × F} :
    y ∈ G.reachWithin M x ↔ ∃ j ≤ M, G.ArrowWalk j x y := by
  simp only [reachWithin, Finset.mem_biUnion, Finset.mem_range, mem_fwd]
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by omega, h⟩
  · rintro ⟨j, hj, h⟩
    exact ⟨j, by omega, h⟩

theorem card_ballTo_le (G : PeriodicGraph d F A) (y : Site d × F) (j : ℕ) :
    (G.ballTo y j).card ≤ Fintype.card A ^ j := by
  induction j with
  | zero => simp [ballTo]
  | succ j ih =>
    calc (G.ballTo y (j + 1)).card ≤ (G.ballTo y j).card * Fintype.card A :=
          Finset.card_biUnion_le_card_mul _ _ _ fun z _ => card_inNbrs_le G z
      _ ≤ Fintype.card A ^ j * Fintype.card A := Nat.mul_le_mul_right _ ih
      _ = Fintype.card A ^ (j + 1) := (pow_succ _ _).symm

theorem card_fwd_le (G : PeriodicGraph d F A) (j : ℕ) :
    ∀ x : Site d × F, (G.fwd j x).card ≤ Fintype.card A ^ j := by
  induction j with
  | zero => intro x; simp [fwd]
  | succ j ih =>
    intro x
    calc (G.fwd (j + 1) x).card ≤ (G.outNbrs x).card * Fintype.card A ^ j :=
          Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ih z
      _ ≤ Fintype.card A * Fintype.card A ^ j := Nat.mul_le_mul_right _ (card_outNbrs_le G x)
      _ = Fintype.card A ^ (j + 1) := (pow_succ' _ _).symm

theorem card_ballUpTo_le (G : PeriodicGraph d F A) (M : ℕ) (y : Site d × F) :
    (G.ballUpTo M y).card ≤ ballSize (A := A) M :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => card_ballTo_le G y j)

theorem card_reachWithin_le (G : PeriodicGraph d F A) (M : ℕ) (x : Site d × F) :
    (G.reachWithin M x).card ≤ ballSize (A := A) M :=
  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => card_fwd_le G j x)

end Balls

/-! ### Escaping a finite set -/

omit [Fintype A] [DecidableEq F] in
theorem infinite_vertices (hd : 0 < d) (x : Site d × F) : Infinite (Site d × F) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine Infinite.of_injective (fun n : ℤ => ((fun _ => n : Site d), x.2)) ?_
  intro a b h
  have := congrArg (fun p : Site d × F => p.1 ⟨0, hd⟩) h
  simpa using this

/-- The set reached from `x` in at most `j` arrows has at least `j + 1` elements: it grows at every
step, since a set closed under arrows would be everything, and the vertex set is infinite. -/
theorem le_card_reachWithin [Nonempty A] [Infinite (Site d × F)] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) (x : Site d × F) :
    ∀ j, j + 1 ≤ (G.reachWithin j x).card := by
  intro j
  induction j with
  | zero =>
    exact Finset.card_pos.2 ⟨x, mem_reachWithin.2 ⟨0, le_rfl, rfl⟩⟩
  | succ j ih =>
    have hsub : G.reachWithin j x ⊆ G.reachWithin (j + 1) x := by
      intro z hz
      obtain ⟨i, hi, hw⟩ := mem_reachWithin.1 hz
      exact mem_reachWithin.2 ⟨i, by omega, hw⟩
    have hne : G.reachWithin j x ≠ G.reachWithin (j + 1) x := by
      intro heq
      have hclosed : ∀ z, z ∈ G.reachWithin j x := by
        intro z
        have h := G.reflTransGen_arrow hc hb hd x z
        induction h with
        | refl => exact mem_reachWithin.2 ⟨0, Nat.zero_le _, rfl⟩
        | tail _ hbc ih2 =>
          obtain ⟨i, hi, hw⟩ := mem_reachWithin.1 ih2
          have h3 : _ ∈ G.reachWithin (j + 1) x :=
            mem_reachWithin.2 ⟨i + 1, by omega, hw.trans hbc.arrowWalk_one⟩
          rwa [← heq] at h3
      obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (G.reachWithin j x)
      exact hz (hclosed z)
    have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
    omega

/-- From every vertex, a finite set `T` is left by a directed path of at most `card T` arrows. -/
theorem exists_arrowWalk_outside [Nonempty A] [Infinite (Site d × F)] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) (T : Finset (Site d × F)) (x : Site d × F) :
    ∃ y, y ∉ T ∧ ∃ i ≤ T.card, G.ArrowWalk i x y := by
  by_contra h
  have hsub : G.reachWithin T.card x ⊆ T := by
    intro y hy
    by_contra hyT
    obtain ⟨i, hi, hw⟩ := mem_reachWithin.1 hy
    exact h ⟨y, hyT, i, hi, hw⟩
  have h1 := Finset.card_le_card hsub
  have h2 := le_card_reachWithin hc hb hd x T.card
  omega

/-! ### Conservation of grains -/

theorem arrow_of_arrowCount_ne_zero {x y : Site d × F} (h : G.arrowCount x y ≠ 0) :
    G.Arrow x y := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  exact ⟨a, (Finset.mem_filter.1 ha).2⟩

theorem sum_arrowCount_eq (x : Site d × F) (S : Finset (Site d × F))
    (hS : ∀ y, G.Arrow x y → y ∈ S) :
    ∑ y ∈ S, (G.arrowCount x y : ℤ) = G.outDeg x.2 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun a => G.src a = x.2) (t := S)
    (f := fun a => (x.1 + G.shift a, G.tgt a))
    (fun a ha => hS _ ⟨a, (Finset.mem_filter.1 ha).2, rfl, rfl⟩)
  have h2 : ∀ y, ((Finset.univ.filter fun a => G.src a = x.2).filter
      fun a => (x.1 + G.shift a, G.tgt a) = y).card = G.arrowCount x y := by
    intro y
    unfold arrowCount
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3, h2.symm⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h3.symm, h2⟩
  have h3 : G.outDeg x.2 = ∑ y ∈ S, G.arrowCount x y := by
    rw [outDeg, h]
    exact Finset.sum_congr rfl fun y _ => h2 y
  rw [h3]
  push_cast
  rfl

theorem sum_fire (x : Site d × F) (S : Finset (Site d × F)) (hx : x ∈ S)
    (hS : ∀ y, G.Arrow x y → y ∈ S) (η : Site d × F → ℤ) :
    ∑ y ∈ S, G.fire x η y = ∑ y ∈ S, η y := by
  have h1 := sum_arrowCount_eq x S hS
  have h2 : ∀ y, G.fire x η y =
      η y - (if y = x then (G.outDeg x.2 : ℤ) else 0) + G.arrowCount x y := fun _ => rfl
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, Finset.sum_ite_eq', hx,
    ite_true]
  ring

theorem sum_fireList (S : Finset (Site d × F)) (xs : List (Site d × F))
    (hS : ∀ x ∈ xs, x ∈ S ∧ ∀ y, G.Arrow x y → y ∈ S) (η : Site d × F → ℤ) :
    ∑ y ∈ S, G.fireList xs η y = ∑ y ∈ S, η y := by
  induction xs generalizing η with
  | nil => rfl
  | cons x xs ih =>
    have hx := hS x (List.mem_cons.2 (Or.inl rfl))
    rw [fireList, ih (fun z hz => hS z (List.mem_cons.2 (Or.inr hz)))]
    exact sum_fire x S hx.1 hx.2 η

theorem fireList_apply_of_notMem (S : Finset (Site d × F)) (xs : List (Site d × F))
    (hS : ∀ x ∈ xs, x ∈ S ∧ ∀ y, G.Arrow x y → y ∈ S) (η : Site d × F → ℤ)
    {y : Site d × F} (hy : y ∉ S) : G.fireList xs η y = η y := by
  induction xs generalizing η with
  | nil => rfl
  | cons x xs ih =>
    have hx := hS x (List.mem_cons.2 (Or.inl rfl))
    rw [fireList, ih (fun z hz => hS z (List.mem_cons.2 (Or.inr hz)))]
    have hyx : y ≠ x := fun h => hy (h ▸ hx.1)
    have h0 : G.arrowCount x y = 0 := by
      by_contra h
      exact hy (hx.2 y (arrow_of_arrowCount_ne_zero h))
    unfold fire
    rw [h0]
    simp [hyx]

/-- Along any list of topplings from `n` grains at `o`, the configuration is supported in a finite
set `S` containing the list, and the total number of grains in `S` is `n`. -/
theorem exists_support_finset (o : Site d × F) (n : ℕ) (xs : List (Site d × F)) :
    ∃ S : Finset (Site d × F), o ∈ S ∧ (∀ x ∈ xs, x ∈ S) ∧
      (∀ y ∉ S, G.fireList xs (pointMass o n) y = 0) ∧
      ∑ y ∈ S, G.fireList xs (pointMass o n) y = n := by
  let S : Finset (Site d × F) := insert o (xs.toFinset ∪ xs.toFinset.biUnion G.outNbrs)
  have hxS : ∀ x ∈ xs, x ∈ S := fun x hx =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.2 hx))
  have hS : ∀ x ∈ xs, x ∈ S ∧ ∀ y, G.Arrow x y → y ∈ S := fun x hx =>
    ⟨hxS x hx, fun y hy => Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x, List.mem_toFinset.2 hx, mem_outNbrs.2 hy⟩))⟩
  have hoS : o ∈ S := Finset.mem_insert_self _ _
  refine ⟨S, hoS, hxS, fun y hy => ?_, ?_⟩
  · rw [fireList_apply_of_notMem S xs hS _ hy]
    have : y ≠ o := fun h => hy (h ▸ hoS)
    simp [pointMass, this]
  · rw [sum_fireList S xs hS]
    simp [pointMass, Finset.sum_ite_eq', hoS]

/-- Along a legal sequence from `n` grains at `o`, every height is at most `n`. -/
theorem IsLegalSequence.fireList_le {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) (y : Site d × F) :
    G.fireList xs (pointMass o n) y ≤ n := by
  obtain ⟨S, -, -, h0, hsum⟩ := exists_support_finset (G := G) o n xs
  have hnn := hxs.fireList_nonneg (pointMass_nonneg o n)
  by_cases hy : y ∈ S
  · rw [← hsum]
    exact Finset.single_le_sum (f := fun y => G.fireList xs (pointMass o n) y)
      (fun z _ => hnn z) hy
  · rw [h0 y hy]
    exact Int.natCast_nonneg n

/-- Along a legal sequence from `n` grains at `o`, at most `n` vertices carry a grain. -/
theorem IsLegalSequence.exists_finset_card_le {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) :
    ∃ Y : Finset (Site d × F), (∀ y, 1 ≤ G.fireList xs (pointMass o n) y → y ∈ Y) ∧
      Y.card ≤ n := by
  obtain ⟨S, -, -, h0, hsum⟩ := exists_support_finset (G := G) o n xs
  have hnn := hxs.fireList_nonneg (pointMass_nonneg o n)
  refine ⟨S.filter fun y => 1 ≤ G.fireList xs (pointMass o n) y, fun y hy => ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨?_, hy⟩
    by_contra hyS
    have := h0 y hyS
    omega
  · have h1 : ((S.filter fun y => 1 ≤ G.fireList xs (pointMass o n) y).card : ℤ) ≤
        ∑ y ∈ S.filter (fun y => 1 ≤ G.fireList xs (pointMass o n) y),
          G.fireList xs (pointMass o n) y := by
      calc _ = ∑ y ∈ S.filter (fun y => 1 ≤ G.fireList xs (pointMass o n) y), (1 : ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun y hy => (Finset.mem_filter.1 hy).2
    have h2 : ∑ y ∈ S.filter (fun y => 1 ≤ G.fireList xs (pointMass o n) y),
        G.fireList xs (pointMass o n) y ≤ ∑ y ∈ S, G.fireList xs (pointMass o n) y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => hnn y
    omega

/-! ### At most `C n` vertices topple -/

/-- **At most `C n` vertices topple.** Every vertex that has toppled lies within `card A` arrows
(on a closed walk) of a vertex carrying a grain, and there are at most `n` such vertices, so at
most `∑_{j ≤ card A} (card A)^j · n` vertices have toppled. -/
theorem IsLegalSequence.card_toFinset_le [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) :
    xs.toFinset.card ≤ ballSize (A := A) (Fintype.card A) * n := by
  obtain ⟨Y, hY, hcard⟩ := hxs.exists_finset_card_le
  have hsub : xs.toFinset ⊆ Y.biUnion (G.ballUpTo (Fintype.card A)) := by
    intro x hx
    obtain ⟨j, y, hj, hw, -, hy⟩ :=
      exists_closed_walk_vertex_pos hc hb hd hxs (pointMass_nonneg o n) (List.mem_toFinset.1 hx)
    exact Finset.mem_biUnion.2 ⟨y, hY y hy, mem_ballUpTo.2 ⟨j, hj, hw⟩⟩
  calc xs.toFinset.card ≤ (Y.biUnion (G.ballUpTo (Fintype.card A))).card :=
        Finset.card_le_card hsub
    _ ≤ Y.card * ballSize (A := A) (Fintype.card A) :=
        Finset.card_biUnion_le_card_mul _ _ _ fun y _ => card_ballUpTo_le G _ y
    _ ≤ n * ballSize (A := A) (Fintype.card A) := Nat.mul_le_mul_right _ hcard
    _ = ballSize (A := A) (Fintype.card A) * n := Nat.mul_comm _ _

/-! ### Connectedness to the source -/

theorem fireList_append (xs ys : List (Site d × F)) (η : Site d × F → ℤ) :
    G.fireList (xs ++ ys) η = G.fireList ys (G.fireList xs η) := by
  induction xs generalizing η with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem isLegalSequence_append {xs ys : List (Site d × F)} {η : Site d × F → ℤ} :
    G.IsLegalSequence η (xs ++ ys) ↔
      G.IsLegalSequence η xs ∧ G.IsLegalSequence (G.fireList xs η) ys := by
  induction xs generalizing η with
  | nil => simp [IsLegalSequence, fireList]
  | cons x xs ih =>
    simp only [List.cons_append, IsLegalSequence, ih, fireList, and_assoc]

theorem one_le_outDeg [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    (x : Site d × F) : 1 ≤ G.outDeg x.2 := by
  obtain ⟨y, a, h1, -⟩ := G.exists_arrow hc hb hd x
  exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩⟩

/-- Every vertex that topples in a legal sequence from `n` grains at `o` is reached from `o` by a
directed path with fewer arrows than the number of distinct vertices that have toppled: a vertex
that topples for the first time holds a grain, which came from the source or from an earlier
toppling of a vertex with an arrow to it. -/
theorem IsLegalSequence.exists_arrowWalk_of_mem [Nonempty A] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) {o : Site d × F} {n : ℕ}
    {xs : List (Site d × F)} (hxs : G.IsLegalSequence (pointMass o n) xs) :
    ∀ x ∈ xs, ∃ j, j < xs.toFinset.card ∧ G.ArrowWalk j o x := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    obtain ⟨hxs', hx⟩ := isLegalSequence_append.1 hxs
    have hcan : G.CanFire (G.fireList xs (pointMass o n)) x := hx.1
    have ih' := ih hxs'
    have hsub : xs.toFinset ⊆ (xs ++ [x]).toFinset := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_append] at hz ⊢
      exact Or.inl hz
    intro z hz
    by_cases hzxs : z ∈ xs
    · obtain ⟨j, hj, hw⟩ := ih' z hzxs
      exact ⟨j, lt_of_lt_of_le hj (Finset.card_le_card hsub), hw⟩
    · have hzx : z = x := by
        rcases List.mem_append.1 hz with h | h
        · exact absurd h hzxs
        · exact List.mem_singleton.1 h
      subst hzx
      have hcard : (xs ++ [z]).toFinset.card = xs.toFinset.card + 1 := by
        have h1 : (xs ++ [z]).toFinset = insert z xs.toFinset := by
          ext w
          simp only [List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_insert]
          exact or_comm
        rw [h1, Finset.card_insert_of_notMem (by simpa using hzxs)]
      by_cases hzo : z = o
      · exact ⟨0, by omega, hzo.symm⟩
      · have h1 := one_le_outDeg hc hb hd z
        have hη := congrFun (fireList_eq G hb xs (pointMass o n)) z
        have hcz : (1 : ℤ) ≤ G.fireList xs (pointMass o n) z := by
          have : (1 : ℤ) ≤ G.outDeg z.2 := by exact_mod_cast h1
          exact this.trans hcan
        have hpm : pointMass o n z = 0 := by simp [pointMass, hzo]
        have hcount0 : xs.count z = 0 := List.count_eq_zero.2 hzxs
        have hLdef : G.laplacian (fun y => (xs.count y : ℤ)) z =
            ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = z.2),
              ((xs.count (z.1 - G.shift a, G.src a) : ℤ) - (xs.count z : ℤ)) := rfl
        rw [Pi.add_apply] at hη
        obtain ⟨a, ha, hpos⟩ : ∃ a ∈ Finset.univ.filter (fun a => G.tgt a = z.2),
            0 < xs.count (z.1 - G.shift a, G.src a) := by
          by_contra hcon
          have hsum : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = z.2),
              ((xs.count (z.1 - G.shift a, G.src a) : ℤ) - (xs.count z : ℤ)) = 0 := by
            apply Finset.sum_eq_zero
            intro a ha
            have h0 : xs.count (z.1 - G.shift a, G.src a) = 0 := by
              by_contra hne
              exact hcon ⟨a, ha, Nat.pos_of_ne_zero hne⟩
            rw [h0, hcount0]
            simp
          rw [hsum] at hLdef
          omega
        have harrow : G.Arrow (z.1 - G.shift a, G.src a) z :=
          ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩
        obtain ⟨j, hj, hw⟩ := ih' _ (List.count_pos_iff.1 hpos)
        exact ⟨j + 1, by omega, hw.trans harrow.arrowWalk_one⟩

/-- **The toppled vertices lie in a fixed finite set.** Every vertex that topples in a legal
sequence from `n` grains at `o` is reached from `o` by a directed path of at most
`∑_{j ≤ card A} (card A)^j · n` arrows. -/
theorem IsLegalSequence.mem_reachWithin_of_mem [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) {x : Site d × F} (hx : x ∈ xs) :
    x ∈ G.reachWithin (ballSize (A := A) (Fintype.card A) * n) o := by
  obtain ⟨j, hj, hw⟩ := hxs.exists_arrowWalk_of_mem hc hb hd x hx
  have := hxs.card_toFinset_le hc hb hd
  exact mem_reachWithin.2 ⟨j, by omega, hw⟩

/-! ### Bounds on the number of topplings -/

/-- A bound for the number of topplings of a vertex within `j` arrows of a vertex that does not
topple, for `n` grains: `b 0 = 0` and `b (j + 1) = n + card A * b j`. -/
def countBound (G : PeriodicGraph d F A) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => n + Fintype.card A * countBound G n j

omit [DecidableEq F] in
theorem countBound_mono (G : PeriodicGraph d F A) (n : ℕ) {j k : ℕ} (h : j ≤ k) :
    G.countBound n j ≤ G.countBound n k := by
  refine monotone_nat_of_le_succ (fun j => ?_) h
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    change n + Fintype.card A * G.countBound n j ≤ n + Fintype.card A * G.countBound n (j + 1)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

/-- If `w → y` is an arrow, then `w` topples at most `n + card A` times as often as `y`, up to the
`n` grains: otherwise `y` would hold more than `n` grains. -/
theorem IsLegalSequence.count_le_of_arrow (hb : G.IsBalanced) {o : Site d × F} {n : ℕ}
    {xs : List (Site d × F)} (hxs : G.IsLegalSequence (pointMass o n) xs) {w y : Site d × F}
    (hwy : G.Arrow w y) :
    (xs.count w : ℤ) ≤ n + Fintype.card A * (xs.count y : ℤ) := by
  have hle := hxs.fireList_le y
  have hη := congrFun (fireList_eq G hb xs (pointMass o n)) y
  have hpm := pointMass_nonneg o n y
  rw [Pi.add_apply] at hη
  have hLdef : G.laplacian (fun z => (xs.count z : ℤ)) y =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
        ((xs.count (y.1 - G.shift a, G.src a) : ℤ) - (xs.count y : ℤ)) := rfl
  have hL : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
      ((xs.count (y.1 - G.shift a, G.src a) : ℤ) - (xs.count y : ℤ)) ≤ n := by
    linarith
  obtain ⟨a0, h1, h2, h3⟩ := hwy
  have ha0 : a0 ∈ Finset.univ.filter (fun a => G.tgt a = y.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  have hpred : (y.1 - G.shift a0, G.src a0) = w :=
    Prod.ext (by rw [h3]; exact add_sub_cancel_right _ _) h1
  have hnn : ∀ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
      0 ≤ ((xs.count (y.1 - G.shift a, G.src a) : ℤ) - (xs.count y : ℤ)) + (xs.count y : ℤ) := by
    intro a _
    have h := Int.natCast_nonneg (xs.count (y.1 - G.shift a, G.src a))
    linarith
  have hsingle := Finset.single_le_sum hnn ha0
  simp only [hpred] at hsingle
  have hsum : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
      (((xs.count (y.1 - G.shift a, G.src a) : ℤ) - (xs.count y : ℤ)) + (xs.count y : ℤ)) =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = y.2),
        ((xs.count (y.1 - G.shift a, G.src a) : ℤ) - (xs.count y : ℤ)) +
        ((Finset.univ.filter (fun a => G.tgt a = y.2)).card : ℤ) * (xs.count y : ℤ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hK : ((Finset.univ.filter (fun a => G.tgt a = y.2)).card : ℤ) ≤ Fintype.card A := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ
  have hcy : (0 : ℤ) ≤ xs.count y := Int.natCast_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hK hcy
  linarith

/-- A vertex with a directed path of `j` arrows to a vertex that does not topple topples at most
`countBound n j` times. -/
theorem IsLegalSequence.count_le_countBound_of_arrowWalk (hb : G.IsBalanced) {o : Site d × F}
    {n : ℕ} {xs : List (Site d × F)} (hxs : G.IsLegalSequence (pointMass o n) xs) :
    ∀ {j : ℕ} {x y : Site d × F}, G.ArrowWalk j x y → xs.count y = 0 →
      xs.count x ≤ G.countBound n j := by
  intro j
  induction j with
  | zero =>
    intro x y hw hy
    obtain rfl : x = y := hw
    simp [hy, countBound]
  | succ j ih =>
    intro x y hw hy
    obtain ⟨z, hxz, hzy⟩ := hw
    have h1 := ih hzy hy
    have h2 := hxs.count_le_of_arrow hb hxz
    have h3 : (xs.count z : ℤ) ≤ G.countBound n j := by exact_mod_cast h1
    have h4 := mul_le_mul_of_nonneg_left h3 (Int.natCast_nonneg (Fintype.card A))
    have h5 : (xs.count x : ℤ) ≤ (G.countBound n (j + 1) : ℕ) := by
      change _ ≤ ((n + Fintype.card A * G.countBound n j : ℕ) : ℤ)
      push_cast
      linarith
    exact_mod_cast h5

/-- **Every vertex topples a bounded number of times.** In a legal sequence from `n` grains at `o`
no vertex topples more than `countBound n (∑_{j ≤ card A} (card A)^j · n)` times: a vertex that has
toppled is joined by a directed path of at most that many arrows to a vertex that has not, and
the number of topplings grows by at most `n + card A ·` the previous bound along each arrow
backwards, since no vertex ever holds more than `n` grains. -/
theorem IsLegalSequence.count_le_countBound [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) (x : Site d × F) :
    xs.count x ≤ G.countBound n (ballSize (A := A) (Fintype.card A) * n) := by
  have := infinite_vertices hpos o
  by_cases hx : x ∈ xs
  · obtain ⟨y, hyT, i, hi, hw⟩ := exists_arrowWalk_outside hc hb hd xs.toFinset x
    have hy0 : xs.count y = 0 := List.count_eq_zero.2 fun h => hyT (List.mem_toFinset.2 h)
    have h1 := hxs.count_le_countBound_of_arrowWalk hb hw hy0
    have h2 := hxs.card_toFinset_le hc hb hd
    exact h1.trans (countBound_mono G n (by omega))
  · rw [List.count_eq_zero.2 hx]
    exact Nat.zero_le _

/-- **Legal sequences have bounded length.** Every legal sequence from `n` grains at `o` has length
at most `N * countBound n N`, where `N = ∑_{j ≤ card A} (card A)^j · n`. -/
theorem IsLegalSequence.length_le [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) {o : Site d × F} {n : ℕ} {xs : List (Site d × F)}
    (hxs : G.IsLegalSequence (pointMass o n) xs) :
    xs.length ≤ ballSize (A := A) (Fintype.card A) * n *
      G.countBound n (ballSize (A := A) (Fintype.card A) * n) := by
  rw [← List.sum_toFinset_count_eq_length]
  calc ∑ x ∈ xs.toFinset, xs.count x
      ≤ ∑ _x ∈ xs.toFinset, G.countBound n (ballSize (A := A) (Fintype.card A) * n) :=
        Finset.sum_le_sum fun x _ => hxs.count_le_countBound hc hb hd hpos x
    _ = xs.toFinset.card * G.countBound n (ballSize (A := A) (Fintype.card A) * n) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (hxs.card_toFinset_le hc hb hd)

/-! ### Existence of the odometer -/

/-- **Existence of the odometer.** For `n` grains at `o` on a periodic graph (connected, balanced,
total shift zero, `d ≥ 1`) there is an odometer function: a legal sequence of maximal length ends
in a stable configuration. -/
theorem exists_isOdometer [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) (o : Site d × F) (n : ℕ) :
    ∃ u : Site d × F → ℕ, G.IsOdometer o n u := by
  by_contra hno
  have hne : ∀ xs, G.IsLegalSequence (pointMass o n) xs →
      ¬ G.IsStable (G.fireList xs (pointMass o n)) := fun xs hxs hst =>
    hno ⟨fun x => xs.count x, xs, hxs, hst, rfl⟩
  have hlen : ∀ k : ℕ, ∃ xs : List (Site d × F),
      G.IsLegalSequence (pointMass o n) xs ∧ xs.length = k := by
    intro k
    induction k with
    | zero => exact ⟨[], trivial, rfl⟩
    | succ k ih =>
      obtain ⟨xs, hxs, hk⟩ := ih
      have h := hne xs hxs
      unfold IsStable at h
      push Not at h
      obtain ⟨x, hx⟩ := h
      exact ⟨xs ++ [x], isLegalSequence_append.2 ⟨hxs, hx, trivial⟩, by simp [hk]⟩
  obtain ⟨xs, hxs, hl⟩ := hlen (ballSize (A := A) (Fintype.card A) * n *
    G.countBound n (ballSize (A := A) (Fintype.card A) * n) + 1)
  have := hxs.length_le hc hb hd hpos
  omega

section Odometer

variable {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ}

/-- The odometer function topples a bounded number of times at each vertex. -/
theorem IsOdometer.le_countBound [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hpos : 0 < d) (hu : G.IsOdometer o n u) (x : Site d × F) :
    u x ≤ G.countBound n (ballSize (A := A) (Fintype.card A) * n) := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.count_le_countBound hc hb hd hpos x

/-- The vertices that topple in the odometer lie in a fixed finite set depending on `n`: the set
reached from the source by directed paths of at most `∑_{j ≤ card A} (card A)^j · n` arrows. -/
theorem IsOdometer.mem_reachWithin_of_ne_zero [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hu : G.IsOdometer o n u) {x : Site d × F} (hx : u x ≠ 0) :
    x ∈ G.reachWithin (ballSize (A := A) (Fintype.card A) * n) o := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact hxs.mem_reachWithin_of_mem hc hb hd (List.count_pos_iff.1 (Nat.pos_of_ne_zero hx))

/-- At most `∑_{j ≤ card A} (card A)^j · n` vertices topple in the odometer. -/
theorem IsOdometer.exists_finset_card_le [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (hu : G.IsOdometer o n u) :
    ∃ S : Finset (Site d × F), (∀ x, u x ≠ 0 → x ∈ S) ∧
      S.card ≤ ballSize (A := A) (Fintype.card A) * n := by
  obtain ⟨xs, hxs, -, rfl⟩ := hu
  exact ⟨xs.toFinset, fun x hx => List.mem_toFinset.2
    (List.count_pos_iff.1 (Nat.pos_of_ne_zero hx)), hxs.card_toFinset_le hc hb hd⟩

end Odometer

end PeriodicGraph

end RandomSandpile
