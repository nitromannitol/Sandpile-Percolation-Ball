/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Connectivity.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Basic


open SandpileBall

/-!
# Strong connectivity with bounded returns on a periodic directed graph

Let `G` be a `ℤ^d`-periodic directed multigraph that is connected when directions are forgotten,
balanced at each type, and has total shift zero.

The quotient graph on the types joins `i` and `j` when some label goes from `i` to `j` or from `j`
to `i`. The quotient of a connected lift is connected. Euler's theorem for the balanced connected
quotient multigraph gives a closed walk of labels that uses every label exactly once. Its
displacement is the sum of all shifts, hence zero, so lifting the walk to `ℤ^d × F` gives a closed
directed path of length `card A` through every arrow.

## Main definitions

* `PeriodicGraph.Arrow x y`: the arrow relation of the lift.
* `PeriodicGraph.ArrowWalk n x y`: a directed path of exactly `n` arrows from `x` to `y`.
* `PeriodicGraph.LabelWalk i l j`: the list `l` of labels is a walk from type `i` to type `j`.
* `PeriodicGraph.quotient`: the graph on the types obtained by forgetting directions.

## Main results

* `PeriodicGraph.exists_eulerian_closed_walk`: a balanced graph with connected quotient has a
  closed walk of labels using each label exactly once.
* `PeriodicGraph.arrowWalk_back`: under the three hypotheses, for every arrow `x → y` there is a
  directed path from `y` to `x` of length `card A - 1`.
* `PeriodicGraph.reflTransGen_arrow`, `PeriodicGraph.exists_arrowWalk`: the lift is strongly
  connected.
* `PeriodicGraph.arrowWalk_self_card`: when there is a label, every vertex lies on a directed
  closed walk of length `card A`.
-/

namespace RandomSandpile

namespace PeriodicGraph

variable {d : ℕ} {F A : Type*}

/-! ### Directed paths in the lift -/

/-- The arrow relation of the lift: there is an arrow from `x` to `y` when some label `a` starts at
the type of `x`, ends at the type of `y`, and shifts the position of `x` to that of `y`. -/
def Arrow (G : PeriodicGraph d F A) (x y : Site d × F) : Prop :=
  ∃ a, G.src a = x.2 ∧ G.tgt a = y.2 ∧ y.1 = x.1 + G.shift a

/-- A directed path of exactly `n` arrows from `x` to `y` in the lift. -/
def ArrowWalk (G : PeriodicGraph d F A) : ℕ → Site d × F → Site d × F → Prop
  | 0, x, y => x = y
  | n + 1, x, z => ∃ y, G.Arrow x y ∧ G.ArrowWalk n y z

section Walks

variable {G : PeriodicGraph d F A}

theorem arrowWalk_zero_iff {x y : Site d × F} : G.ArrowWalk 0 x y ↔ x = y := Iff.rfl

theorem arrowWalk_succ_iff {n : ℕ} {x z : Site d × F} :
    G.ArrowWalk (n + 1) x z ↔ ∃ y, G.Arrow x y ∧ G.ArrowWalk n y z := Iff.rfl

theorem arrowWalk_refl (x : Site d × F) : G.ArrowWalk 0 x x := rfl

theorem Arrow.arrowWalk_one {x y : Site d × F} (h : G.Arrow x y) : G.ArrowWalk 1 x y :=
  ⟨y, h, rfl⟩

theorem ArrowWalk.trans {m n : ℕ} {x y z : Site d × F} (h₁ : G.ArrowWalk m x y)
    (h₂ : G.ArrowWalk n y z) : G.ArrowWalk (m + n) x z := by
  induction m generalizing x with
  | zero =>
    obtain rfl : x = y := h₁
    simpa using h₂
  | succ m ih =>
    obtain ⟨w, hxw, hw⟩ := h₁
    rw [Nat.add_right_comm]
    exact ⟨w, hxw, ih hw⟩

/-- Reachability by directed paths is the same as the existence of a directed path of some
length. -/
theorem reflTransGen_arrow_iff {x y : Site d × F} :
    Relation.ReflTransGen G.Arrow x y ↔ ∃ n, G.ArrowWalk n x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, hn.trans hbc.arrowWalk_one⟩
  · rintro ⟨n, hn⟩
    induction n generalizing x with
    | zero =>
      obtain rfl : x = y := hn
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      obtain ⟨w, hxw, hw⟩ := hn
      exact Relation.ReflTransGen.head hxw (ih hw)

/-- The arrow relation is invariant under translation by a lattice vector. -/
theorem Arrow.translate {x y : Site d × F} (h : G.Arrow x y) (k : Site d) :
    G.Arrow (x.1 + k, x.2) (y.1 + k, y.2) := by
  obtain ⟨a, h₁, h₂, h₃⟩ := h
  refine ⟨a, h₁, h₂, ?_⟩
  change y.1 + k = x.1 + k + G.shift a
  rw [h₃, add_right_comm]

/-- Directed paths are invariant under translation by a lattice vector. -/
theorem ArrowWalk.translate {n : ℕ} {x y : Site d × F} (h : G.ArrowWalk n x y) (k : Site d) :
    G.ArrowWalk n (x.1 + k, x.2) (y.1 + k, y.2) := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = y := h
    rfl
  | succ n ih =>
    obtain ⟨w, hxw, hw⟩ := h
    exact ⟨(w.1 + k, w.2), hxw.translate k, ih hw⟩

end Walks

/-! ### Walks of labels -/

/-- The list `l` of labels is a walk from the type `i` to the type `j`: each label starts where the
previous one ends. -/
def LabelWalk (G : PeriodicGraph d F A) : F → List A → F → Prop
  | i, [], j => i = j
  | i, a :: l, j => G.src a = i ∧ G.LabelWalk (G.tgt a) l j

variable (G : PeriodicGraph d F A)

theorem labelWalk_nil {i j : F} : G.LabelWalk i [] j ↔ i = j := Iff.rfl

theorem labelWalk_cons {i j : F} {a : A} {l : List A} :
    G.LabelWalk i (a :: l) j ↔ G.src a = i ∧ G.LabelWalk (G.tgt a) l j := Iff.rfl

theorem labelWalk_append {i k : F} {l₁ l₂ : List A} :
    G.LabelWalk i (l₁ ++ l₂) k ↔ ∃ j, G.LabelWalk i l₁ j ∧ G.LabelWalk j l₂ k := by
  induction l₁ generalizing i with
  | nil => simp [labelWalk_nil]
  | cons a l ih =>
    simp only [List.cons_append, labelWalk_cons, ih]
    constructor
    · rintro ⟨h, j, h₁, h₂⟩
      exact ⟨j, ⟨h, h₁⟩, h₂⟩
    · rintro ⟨j, ⟨h, h₁⟩, h₂⟩
      exact ⟨h, j, h₁, h₂⟩

theorem labelWalk_concat {i j : F} {l : List A} {b : A} (h : G.LabelWalk i l j)
    (hb : G.src b = j) : G.LabelWalk i (l ++ [b]) (G.tgt b) :=
  (G.labelWalk_append).2 ⟨j, h, hb, rfl⟩

/-- A walk of labels from the type `i` lifts to a directed path from `(k, i)`, with displacement the
sum of the shifts. -/
theorem arrowWalk_of_labelWalk {i j : F} {l : List A} (h : G.LabelWalk i l j) (k : Site d) :
    G.ArrowWalk l.length (k, i) (k + (l.map G.shift).sum, j) := by
  induction l generalizing i k with
  | nil =>
    obtain rfl : i = j := h
    simp [ArrowWalk]
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := h
    have := ih h₂ (k + G.shift a)
    rw [add_assoc] at this
    rw [List.length_cons, List.map_cons, List.sum_cons]
    exact ⟨(k + G.shift a, G.tgt a), ⟨a, h₁, rfl, rfl⟩, this⟩

/-! ### Counting in a walk -/

section Counting

variable [DecidableEq F]

/-- In a walk from `s` to `t`, the numbers of labels leaving and entering a type `i` differ by the
indicators of the endpoints. -/
theorem labelWalk_countP {s t : F} {l : List A} (h : G.LabelWalk s l t) (i : F) :
    l.countP (fun a => G.src a = i) + (if t = i then 1 else 0) =
      l.countP (fun a => G.tgt a = i) + (if s = i then 1 else 0) := by
  induction l generalizing s with
  | nil =>
    obtain rfl : s = t := h
    simp
  | cons a l ih =>
    obtain ⟨h₁, h₂⟩ := h
    have := ih h₂
    subst h₁
    simp only [List.countP_cons, decide_eq_true_eq]
    split_ifs at this ⊢ <;> omega

theorem countP_le_card_filter [Fintype A] {l : List A} (hl : l.Nodup) (f : A → F) (i : F) :
    l.countP (fun a => f a = i) ≤ (Finset.univ.filter fun a => f a = i).card := by
  classical
  have hn : (l.filter fun a => decide (f a = i)).Nodup := hl.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hn]
  apply Finset.card_le_card
  intro a ha
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at ha
  simp [ha.2]

theorem card_filter_le_countP [Fintype A] {l : List A} (f : A → F) (i : F)
    (h : ∀ b, f b = i → b ∈ l) :
    (Finset.univ.filter fun a => f a = i).card ≤ l.countP (fun a => f a = i) := by
  classical
  rw [List.countP_eq_length_filter]
  refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
  intro b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  simp [h b hb, hb]

end Counting

/-- A list containing every element of a finite type once has length the cardinality. -/
theorem length_eq_card_of_complete [Fintype A] {l : List A} (hnd : l.Nodup) (h : ∀ a, a ∈ l) :
    l.length = Fintype.card A := by
  classical
  have : l.toFinset = Finset.univ := by
    ext a
    simp [h a]
  rw [← List.toFinset_card_of_nodup hnd, this, Finset.card_univ]

/-- Summing over a list containing every element of a finite type once is summing over the type. -/
theorem sum_map_eq_of_complete [Fintype A] {M : Type*} [AddCommMonoid M] {l : List A}
    (hnd : l.Nodup) (h : ∀ a, a ∈ l) (f : A → M) : (l.map f).sum = ∑ b, f b := by
  classical
  have : l.toFinset = Finset.univ := by
    ext a
    simp [h a]
  rw [← List.sum_toFinset f hnd, this]

theorem nodup_concat {l : List A} {b : A} (hnd : l.Nodup) (hb : b ∉ l) : (l ++ [b]).Nodup :=
  ((List.perm_append_singleton b l).nodup_iff).2 (List.nodup_cons.2 ⟨hb, hnd⟩)

/-! ### The quotient graph -/

/-- The graph on the types obtained by forgetting the directions of the labels (and the loops). -/
def quotient : SimpleGraph F :=
  SimpleGraph.fromRel fun i j => ∃ a, G.src a = i ∧ G.tgt a = j

theorem quotient_adj_iff {i j : F} :
    G.quotient.Adj i j ↔
      i ≠ j ∧ ((∃ a, G.src a = i ∧ G.tgt a = j) ∨ ∃ a, G.src a = j ∧ G.tgt a = i) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The quotient of a connected lift is connected. -/
theorem IsConnected.quotient_connected (h : G.IsConnected) : G.quotient.Connected := by
  have hc : G.undirected.Connected := h
  have key : ∀ x y : Site d × F, G.undirected.Reachable x y → G.quotient.Reachable x.2 y.2 := by
    intro x y hxy
    rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      refine ih.trans ?_
      by_cases hs : u.2 = v.2
      · rw [hs]
      · apply Relation.ReflTransGen.single
        rw [quotient_adj_iff]
        refine ⟨hs, ?_⟩
        simp only [undirected, SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with ⟨a, h₁, h₂, -⟩ | ⟨a, h₁, h₂, -⟩
        · exact Or.inl ⟨a, h₁, h₂⟩
        · exact Or.inr ⟨a, h₁, h₂⟩
  have : Nonempty F := ⟨hc.nonempty.some.2⟩
  exact ⟨fun i j => key (0, i) (0, j) (hc.preconnected _ _)⟩

/-- The degenerate case: with no labels, a connected lift has a single vertex. -/
theorem subsingleton_of_isEmpty [IsEmpty A] (hc : G.IsConnected) :
    Subsingleton (Site d × F) := by
  have hc' : G.undirected.Connected := hc
  refine ⟨fun x y => ?_⟩
  have hr := hc'.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | @tail u v _ hadj _ =>
    exfalso
    simp only [undirected, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> exact isEmptyElim a

/-- A trail is a walk of labels in which no label is repeated. -/
def IsTrail (l : List A) : Prop := l.Nodup ∧ ∃ s t, G.LabelWalk s l t

variable [DecidableEq F]

/-! ### Euler's theorem for the quotient -/

/-- **Euler's theorem** for a balanced multigraph with connected quotient: there is a closed walk of
labels that uses every label exactly once. -/
theorem exists_eulerian_closed_walk [Fintype A] (hb : G.IsBalanced) (hc : G.quotient.Connected) :
    ∃ (s : F) (l : List A), l.Nodup ∧ (∀ a, a ∈ l) ∧ G.LabelWalk s l s := by
  classical
  obtain ⟨s₀⟩ := hc.nonempty
  -- a trail of maximal length
  have hex : ∃ l, G.IsTrail l ∧ ∀ l', G.IsTrail l' → l'.length ≤ l.length := by
    have h0 : (fun n => ∃ l, G.IsTrail l ∧ l.length = n) 0 :=
      ⟨[], ⟨List.nodup_nil, s₀, s₀, rfl⟩, rfl⟩
    obtain ⟨l, hl, hlen⟩ := Nat.findGreatest_spec (P := fun n => ∃ l, G.IsTrail l ∧ l.length = n)
      (Nat.zero_le (Fintype.card A)) h0
    refine ⟨l, hl, fun l' hl' => ?_⟩
    rw [hlen]
    exact Nat.le_findGreatest hl'.1.length_le_card ⟨l', hl', rfl⟩
  obtain ⟨l, ⟨hnd, s, t, hw⟩, hmax⟩ := hex
  -- a maximal trail cannot be extended at its end
  have hext_back : ∀ b, G.src b = t → b ∈ l := by
    intro b hbt
    by_contra hbl
    have := hmax _ ⟨nodup_concat hnd hbl, s, G.tgt b, G.labelWalk_concat hw hbt⟩
    simp at this
  -- the trail is closed
  have hclosed : s = t := by
    by_contra hst
    have hcount := G.labelWalk_countP hw t
    simp [hst] at hcount
    have h1 := countP_le_card_filter hnd G.tgt t
    have h2 := card_filter_le_countP (l := l) G.src t hext_back
    have h3 : G.inDeg t = G.outDeg t := hb t
    unfold PeriodicGraph.inDeg PeriodicGraph.outDeg at h3
    omega
  subst hclosed
  -- the types visited by the trail
  obtain ⟨V, hV⟩ : ∃ V : F → Prop, ∀ j, V j ↔
      ∃ l₁ l₂, l = l₁ ++ l₂ ∧ G.LabelWalk s l₁ j ∧ G.LabelWalk j l₂ s := ⟨_, fun j => Iff.rfl⟩
  have hsV : V s := (hV s).2 ⟨[], l, rfl, rfl, hw⟩
  -- rotation of a closed trail
  have hrot : ∀ l₁ l₂ j, l = l₁ ++ l₂ → G.LabelWalk s l₁ j → G.LabelWalk j l₂ s →
      (l₂ ++ l₁).Nodup ∧ G.LabelWalk j (l₂ ++ l₁) j ∧ (l₂ ++ l₁).length = l.length ∧
        ∀ b, b ∈ l₂ ++ l₁ → b ∈ l := by
    intro l₁ l₂ j hl h₁ h₂
    have hperm : (l₂ ++ l₁).Perm l := hl ▸ List.perm_append_comm
    exact ⟨hperm.nodup_iff.2 hnd, (G.labelWalk_append).2 ⟨s, h₂, h₁⟩, hperm.length_eq,
      fun b hb => hperm.subset hb⟩
  -- every label that starts or ends at a visited type is in the trail
  have hsrc : ∀ b, V (G.src b) → b ∈ l := by
    intro b hVb
    obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := (hV _).1 hVb
    by_contra hbl
    obtain ⟨hnd', hw', hlen, hsub⟩ := hrot l₁ l₂ _ hl h₁ h₂
    have := hmax _ ⟨nodup_concat hnd' (fun hh => hbl (hsub b hh)), _, _,
      G.labelWalk_concat hw' rfl⟩
    simp only [List.length_append, List.length_singleton] at this hlen
    omega
  have htgt : ∀ b, V (G.tgt b) → b ∈ l := by
    intro b hVb
    obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := (hV _).1 hVb
    by_contra hbl
    obtain ⟨hnd', hw', hlen, hsub⟩ := hrot l₁ l₂ _ hl h₁ h₂
    have hnd'' : (b :: (l₂ ++ l₁)).Nodup :=
      List.nodup_cons.2 ⟨fun hh => hbl (hsub b hh), hnd'⟩
    have := hmax _ ⟨hnd'', G.src b, _, (show G.LabelWalk (G.src b) (b :: (l₂ ++ l₁)) _ from
      ⟨rfl, hw'⟩)⟩
    simp only [List.length_cons] at this
    omega
  -- every label of the trail starts and ends at a visited type
  have hmemV : ∀ b ∈ l, V (G.src b) ∧ V (G.tgt b) := by
    intro b hbl
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hbl
    have hw2 : G.LabelWalk s (l₁ ++ b :: l₂) s := by
      rw [← hl]
      exact hw
    obtain ⟨j, h₁, h₂⟩ := (G.labelWalk_append).1 hw2
    obtain ⟨hj, h₃⟩ := h₂
    have h₁' : G.LabelWalk s l₁ (G.src b) := by
      rw [hj]
      exact h₁
    exact ⟨(hV _).2 ⟨l₁, b :: l₂, hl, h₁', rfl, h₃⟩,
      (hV _).2 ⟨l₁ ++ [b], l₂, by rw [hl]; simp, G.labelWalk_concat h₁' rfl, h₃⟩⟩
  -- the visited types are closed under adjacency, hence everything
  have hVall : ∀ j, V j := by
    intro j
    have hr := hc.preconnected s j
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hsV
    | @tail u v _ hadj ih =>
      rw [quotient_adj_iff] at hadj
      rcases hadj.2 with ⟨b, hb₁, hb₂⟩ | ⟨b, hb₁, hb₂⟩
      · have hbl : b ∈ l := hsrc b (by rw [hb₁]; exact ih)
        rw [← hb₂]
        exact (hmemV b hbl).2
      · have hbl : b ∈ l := htgt b (by rw [hb₂]; exact ih)
        rw [← hb₁]
        exact (hmemV b hbl).1
  exact ⟨s, l, hnd, fun b => hsrc b (hVall _), hw⟩

/-- A closed Eulerian walk of labels that starts with the given label `a`: the labels `a :: l`
are distinct, are all the labels, and `l` leads from the end of `a` back to its start. -/
theorem exists_eulerian_closed_walk_cons [Fintype A] (hb : G.IsBalanced)
    (hc : G.quotient.Connected) (a : A) :
    ∃ l : List A, (a :: l).Nodup ∧ (∀ b, b ∈ a :: l) ∧ G.LabelWalk (G.tgt a) l (G.src a) := by
  obtain ⟨s, l, hnd, hall, hw⟩ := G.exists_eulerian_closed_walk hb hc
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hall a)
  subst hl
  obtain ⟨j, h₁, h₂⟩ := (G.labelWalk_append).1 hw
  obtain ⟨hj, h₃⟩ := h₂
  have hperm : (l₁ ++ a :: l₂).Perm (a :: (l₂ ++ l₁)) := List.perm_append_comm
  refine ⟨l₂ ++ l₁, hperm.nodup_iff.1 hnd, fun b => hperm.subset (hall b), ?_⟩
  refine (G.labelWalk_append).2 ⟨s, h₃, ?_⟩
  rw [hj]
  exact h₁

/-! ### Consequences of the three hypotheses -/

/-- If the arrow `x → y` exists, there is a directed path from `y` back to `x` of length
`card A - 1`: the closed Eulerian walk through the label of the arrow has displacement the sum of
all shifts, which is zero. -/
theorem arrowWalk_back [Fintype A] (hc : G.IsConnected) (hb : G.IsBalanced) (hd : G.HasZeroDrift)
    {x y : Site d × F} (hxy : G.Arrow x y) : G.ArrowWalk (Fintype.card A - 1) y x := by
  rcases x with ⟨x₁, x₂⟩
  rcases y with ⟨y₁, y₂⟩
  obtain ⟨a, h₁, h₂, h₃⟩ := hxy
  simp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  obtain ⟨l, hnd, hall, hw⟩ :=
    G.exists_eulerian_closed_walk_cons hb hc.quotient_connected a
  have hlen : l.length = Fintype.card A - 1 := by
    have := length_eq_card_of_complete hnd hall
    simp only [List.length_cons] at this
    omega
  have hsum := sum_map_eq_of_complete hnd hall G.shift
  have hd' : ∑ b, G.shift b = 0 := hd
  have hs : x₁ + G.shift a + (l.map G.shift).sum = x₁ := by
    rw [List.map_cons, List.sum_cons, hd'] at hsum
    rw [add_assoc, hsum, add_zero]
  have := G.arrowWalk_of_labelWalk hw (x₁ + G.shift a)
  rw [hs, hlen] at this
  exact this

theorem exists_arrowWalk_back_lt [Fintype A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {x y : Site d × F} (hxy : G.Arrow x y) :
    ∃ n, n < Fintype.card A ∧ G.ArrowWalk n y x := by
  have : 0 < Fintype.card A := by
    obtain ⟨a, -⟩ := hxy
    exact Fintype.card_pos_iff.2 ⟨a⟩
  exact ⟨_, by omega, G.arrowWalk_back hc hb hd hxy⟩

/-- The lift is strongly connected: every vertex reaches every vertex by a directed path. -/
theorem reflTransGen_arrow [Fintype A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (x y : Site d × F) : Relation.ReflTransGen G.Arrow x y := by
  have hc' : G.undirected.Connected := hc
  have hr := hc'.preconnected x y
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v _ hadj ih =>
    refine ih.trans ?_
    simp only [undirected, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact Relation.ReflTransGen.single h
    · exact reflTransGen_arrow_iff.2 ⟨_, G.arrowWalk_back hc hb hd h⟩

theorem exists_arrowWalk [Fintype A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (x y : Site d × F) : ∃ n, G.ArrowWalk n x y :=
  reflTransGen_arrow_iff.1 (G.reflTransGen_arrow hc hb hd x y)

/-- If there is at least one label, every vertex has an arrow leaving it. -/
theorem exists_arrow [Fintype A] [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (x : Site d × F) : ∃ y, G.Arrow x y := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  have hz : G.Arrow (0, G.src a₀) (G.shift a₀, G.tgt a₀) := ⟨a₀, rfl, rfl, by simp⟩
  obtain ⟨n, hn⟩ := G.exists_arrowWalk hc hb hd x (0, G.src a₀)
  cases n with
  | zero =>
    obtain rfl : x = (0, G.src a₀) := hn
    exact ⟨_, hz⟩
  | succ n =>
    obtain ⟨y, hy, -⟩ := hn
    exact ⟨y, hy⟩

/-- When there is a label, every vertex lies on a directed closed walk of length `card A`. -/
theorem arrowWalk_self_card [Fintype A] [Nonempty A] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (x : Site d × F) : G.ArrowWalk (Fintype.card A) x x := by
  obtain ⟨y, hy⟩ := G.exists_arrow hc hb hd x
  have hpos : 0 < Fintype.card A := Fintype.card_pos
  have h := hy.arrowWalk_one.trans (G.arrowWalk_back hc hb hd hy)
  rwa [Nat.add_sub_cancel' hpos] at h

/-- When there is a label, every vertex lies on a directed closed walk of length between `1` and
`card A`. -/
theorem exists_closed_arrowWalk_le [Fintype A] [Nonempty A] (hc : G.IsConnected)
    (hb : G.IsBalanced) (hd : G.HasZeroDrift) (x : Site d × F) :
    ∃ n, 1 ≤ n ∧ n ≤ Fintype.card A ∧ G.ArrowWalk n x x :=
  ⟨Fintype.card A, Fintype.card_pos, le_rfl, G.arrowWalk_self_card hc hb hd x⟩

end PeriodicGraph

end RandomSandpile
