import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decomposition of an acyclic flow into paths

A flow on a finite vertex type `V` is a function `φ : V → V → ℝ` with nonnegative values; `φ x y`
is the amount flowing along the arc from `x` to `y`. Its net outflow `netFlow φ x` is positive at
the sources and negative at the sinks. The flow is acyclic when it admits a potential
`h : V → ℝ` that strictly decreases along every arc carrying positive flow; this is the situation
of an electrical current, which flows from higher to lower potential.

A path is a list of vertices `[x₀, x₁, …, xₙ]`; its arcs `pathArcs p` are the consecutive pairs
`(xᵢ, xᵢ₊₁)`. The predicate `IsFlowPath φ s t p` says that `p` is a simple path from `s` to `t`
all of whose arcs carry positive flow.

## Main statements

* `SandpileBall.exists_flowDecomposition`: an acyclic flow is a positive combination
  `φ x y = ∑ᵢ wᵢ 1[(x, y) ∈ Pᵢ]` of at most `#(flowSupport φ)` simple paths `Pᵢ`, each running
  along arcs of positive flow from a vertex of positive net outflow to a vertex of negative net
  outflow.
* `SandpileBall.exists_heavy_flowPath`: through every arc `(x, y)` of positive flow runs such a
  path `p` together with a weight `w ≥ φ x y / #(flowSupport φ)` such that every arc of `p`
  carries flow at least `w`. Being simple, `p` has at most `Fintype.card V` vertices
  (`SandpileBall.IsFlowPath.length_le_card`). The variant
  `SandpileBall.exists_heavy_flowPath_of_support_subset` replaces `#(flowSupport φ)` by the size
  of any finite set of arcs containing the support of `φ`.

## Proof

By well-founded recursion on the number of arcs carrying positive flow. If there is such an arc,
let `s` be a vertex of maximal potential among those with positive outflow. No positive flow
enters `s`, since it would come from a vertex of higher potential with positive outflow. Starting
from `s`, follow arcs of positive flow as long as possible; the potential strictly decreases, so
this terminates at a vertex `t` without positive outflow and produces a simple path. Subtracting
the smallest flow `w` along this path (its bottleneck) from every arc of the path leaves a
nonnegative acyclic flow `φ'` in which the bottleneck arc no longer carries flow. The net outflow
changes only at the endpoints: `netFlow φ = netFlow φ' + w (1_s - 1_t)`. Since no flow enters `s`
and none leaves `t`, also under `φ'`, the endpoints of the paths decomposing `φ'` keep the sign
of their net outflow under `φ`.
-/

namespace SandpileBall

open Finset

variable {V : Type*}

/-! ### Arcs of a list of vertices -/

/-- The arcs `(x₀, x₁), (x₁, x₂), …, (xₙ₋₁, xₙ)` of the path `[x₀, x₁, …, xₙ]`. -/
def pathArcs (p : List V) : List (V × V) := p.zip p.tail

@[simp]
lemma pathArcs_nil : pathArcs ([] : List V) = [] := rfl

@[simp]
lemma pathArcs_singleton (x : V) : pathArcs [x] = [] := rfl

@[simp]
lemma pathArcs_cons_cons (x y : V) (l : List V) :
    pathArcs (x :: y :: l) = (x, y) :: pathArcs (y :: l) := rfl

lemma fst_mem_of_mem_pathArcs {p : List V} {e : V × V} (he : e ∈ pathArcs p) : e.1 ∈ p := by
  induction p with
  | nil => simp at he
  | cons x l ih =>
    cases l with
    | nil => simp at he
    | cons y l =>
      rw [pathArcs_cons_cons, List.mem_cons] at he
      rcases he with rfl | he
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih he)

lemma nodup_pathArcs {p : List V} (hp : p.Nodup) : (pathArcs p).Nodup := by
  induction p with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      rw [List.nodup_cons] at hp
      rw [pathArcs_cons_cons, List.nodup_cons]
      exact ⟨fun h ↦ hp.1 (fst_mem_of_mem_pathArcs h), ih hp.2⟩

/-- A list is a chain for `R` if and only if `R` holds along each of its arcs. -/
lemma isChain_iff_forall_mem_pathArcs {R : V → V → Prop} {p : List V} :
    p.IsChain R ↔ ∀ x y, (x, y) ∈ pathArcs p → R x y := by
  induction p with
  | nil => simp
  | cons x l ih =>
    cases l with
    | nil => simp
    | cons y l =>
      simp only [List.isChain_cons_cons, ih, pathArcs_cons_cons, List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ⟨h, h'⟩ a b (⟨rfl, rfl⟩ | hab)
        exacts [h, h' a b hab]
      · intro h
        exact ⟨h x y (Or.inl ⟨rfl, rfl⟩), fun a b hab ↦ h a b (Or.inr hab)⟩

/-- A list with two distinct endpoints has at least one arc. -/
lemma pathArcs_ne_nil {p : List V} {s t : V} (hs : p.head? = some s) (ht : p.getLast? = some t)
    (hst : s ≠ t) : pathArcs p ≠ [] := by
  match p, hs, ht with
  | [x], hs, ht =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hs ht
    exact absurd (hs.symm.trans ht) hst
  | x :: y :: l, _, _ => simp

/-! ### Flows and flow paths -/

/-- `IsFlowPath φ s t p`: the list `p` is a simple path from `s` to `t` all of whose arcs carry
positive flow under `φ`. -/
structure IsFlowPath (φ : V → V → ℝ) (s t : V) (p : List V) : Prop where
  head?_eq : p.head? = some s
  getLast?_eq : p.getLast? = some t
  nodup : p.Nodup
  isChain : p.IsChain fun x y ↦ 0 < φ x y

lemma IsFlowPath.pos_of_mem_pathArcs {φ : V → V → ℝ} {s t : V} {p : List V}
    (hp : IsFlowPath φ s t p) {x y : V} (hxy : (x, y) ∈ pathArcs p) : 0 < φ x y :=
  isChain_iff_forall_mem_pathArcs.1 hp.isChain x y hxy

lemma IsFlowPath.mono {φ ψ : V → V → ℝ} (hφψ : ∀ x y, φ x y ≤ ψ x y) {s t : V} {p : List V}
    (hp : IsFlowPath φ s t p) : IsFlowPath ψ s t p :=
  ⟨hp.head?_eq, hp.getLast?_eq, hp.nodup,
    hp.isChain.imp fun _ _ h ↦ h.trans_le (hφψ _ _)⟩

/-- A flow path is simple, so it has at most `Fintype.card V` vertices. -/
lemma IsFlowPath.length_le_card [Fintype V] {φ : V → V → ℝ} {s t : V} {p : List V}
    (hp : IsFlowPath φ s t p) : p.length ≤ Fintype.card V :=
  hp.nodup.length_le_card

/-! ### Greedy paths -/

/-- In an acyclic flow, following arcs of positive flow from `v` as long as possible gives a path
ending at a vertex without outgoing positive flow. -/
lemma exists_isChain_to_terminal [Finite V] {φ : V → V → ℝ} {h : V → ℝ}
    (hh : ∀ x y, 0 < φ x y → h y < h x) (v : V) :
    ∃ (p : List V) (t : V), p.head? = some v ∧ p.getLast? = some t ∧
      p.IsChain (fun x y ↦ 0 < φ x y) ∧ ∀ z, ¬ 0 < φ t z := by
  by_cases hv : ∃ z, 0 < φ v z
  · obtain ⟨z, hz⟩ := hv
    have : {u | h u < h z}.ncard < {u | h u < h v}.ncard := by
      refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun u (hu : h u < h z) ↦ ?_).2
        ⟨z, hh v z hz, ?_⟩)
      · exact show h u < h v from hu.trans (hh v z hz)
      · exact lt_irrefl (h z)
    obtain ⟨q, t, hq, ht, hchain, hterm⟩ := exists_isChain_to_terminal hh z
    obtain ⟨l, rfl⟩ : ∃ l, q = z :: l := by
      cases q with
      | nil => simp at hq
      | cons a l => simp only [List.head?_cons, Option.some.injEq] at hq; exact ⟨l, hq ▸ rfl⟩
    refine ⟨v :: z :: l, t, rfl, ?_, List.isChain_cons_cons.2 ⟨hz, hchain⟩, hterm⟩
    rwa [List.getLast?_cons_cons]
  · push Not at hv
    exact ⟨[v], v, rfl, rfl, List.isChain_singleton v, fun z ↦ (hv z).not_gt⟩
termination_by {u | h u < h v}.ncard

section DecidableEq

variable [DecidableEq V]

/-! ### The unit flow along a path -/

/-- The unit flow along a list of vertices: the number of occurrences of `(x, y)` among its
arcs. -/
def pathFlow (p : List V) (x y : V) : ℝ := ((pathArcs p).count (x, y) : ℝ)

lemma pathFlow_eq_ite {p : List V} (hp : p.Nodup) (x y : V) :
    pathFlow p x y = if (x, y) ∈ pathArcs p then 1 else 0 := by
  rw [pathFlow, (nodup_pathArcs hp).count]
  split_ifs <;> simp

lemma pathFlow_cons_cons (x y : V) (l : List V) (a b : V) :
    pathFlow (x :: y :: l) a b = pathFlow (y :: l) a b + if a = x ∧ b = y then 1 else 0 := by
  simp only [pathFlow, pathArcs_cons_cons, List.count_cons, beq_iff_eq, Prod.mk.injEq]
  split_ifs with h₁ h₂ h₂
  · simp
  · exact absurd ⟨h₁.1.symm, h₁.2.symm⟩ h₂
  · exact absurd ⟨h₂.1.symm, h₂.2.symm⟩ h₁
  · simp

end DecidableEq

variable [Fintype V]

/-- The net outflow `∑_y φ x y - ∑_y φ y x` of a flow `φ` at the vertex `x`. It is positive at
the sources of `φ` and negative at its sinks. -/
def netFlow (φ : V → V → ℝ) (x : V) : ℝ := ∑ y, φ x y - ∑ y, φ y x

/-- The arcs carrying positive flow. -/
noncomputable def flowSupport (φ : V → V → ℝ) : Finset (V × V) := {e | 0 < φ e.1 e.2}

@[simp]
lemma mem_flowSupport {φ : V → V → ℝ} {e : V × V} : e ∈ flowSupport φ ↔ 0 < φ e.1 e.2 := by
  simp [flowSupport]

/-- The net outflow is linear in the flow. -/
lemma netFlow_sub_mul (φ ψ : V → V → ℝ) (c : ℝ) (v : V) :
    netFlow (fun x y ↦ φ x y - c * ψ x y) v = netFlow φ v - c * netFlow ψ v := by
  simp only [netFlow, sum_sub_distrib, ← mul_sum]
  ring

section Decomposition

variable [DecidableEq V]

/-- The unit flow along a path from `s` to `t` has net outflow `1` at `s` and `-1` at `t`
(and `0` everywhere if `s = t`). -/
lemma netFlow_pathFlow {p : List V} {s t : V} (hs : p.head? = some s)
    (ht : p.getLast? = some t) (v : V) :
    netFlow (pathFlow p) v = (if v = s then 1 else 0) - if v = t then 1 else 0 := by
  induction p generalizing s with
  | nil => simp at hs
  | cons x l ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst hs
    cases l with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      simp [netFlow, pathFlow]
    | cons y l =>
      rw [List.getLast?_cons_cons] at ht
      have key := ih rfl ht
      simp only [netFlow, pathFlow_cons_cons, sum_add_distrib] at key ⊢
      have h₁ : ∑ b : V, (if v = x ∧ b = y then (1 : ℝ) else 0) = if v = x then 1 else 0 := by
        by_cases hv : v = x <;> simp [hv]
      have h₂ : ∑ a : V, (if a = x ∧ v = y then (1 : ℝ) else 0) = if v = y then 1 else 0 := by
        by_cases hv : v = y <;> simp [hv]
      rw [h₁, h₂]
      linear_combination key

/-! ### The decomposition -/

/-- List form of `exists_flowDecomposition`: an acyclic flow is a sum `∑ wᵢ • pathFlow pᵢ` over a
list of at most `#(flowSupport φ)` weighted source-to-sink flow paths. -/
theorem exists_flowDecomposition_list {φ : V → V → ℝ} (hφ : ∀ x y, 0 ≤ φ x y) {h : V → ℝ}
    (hh : ∀ x y, 0 < φ x y → h y < h x) :
    ∃ D : List (List V × ℝ), D.length ≤ #(flowSupport φ) ∧
      (∀ d ∈ D, 0 < d.2 ∧ ∃ s t, IsFlowPath φ s t d.1 ∧ 0 < netFlow φ s ∧ netFlow φ t < 0) ∧
      ∀ x y, φ x y = (D.map fun d ↦ d.2 * pathFlow d.1 x y).sum := by
  by_cases hne : ∃ x y, 0 < φ x y
  swap
  · push Not at hne
    refine ⟨[], by simp, by simp, fun x y ↦ ?_⟩
    simpa using le_antisymm (hne x y) (hφ x y)
  -- The start `s`: a vertex of maximal potential among those with positive outflow.
  obtain ⟨s, hsS, hsmax⟩ := exists_max_image ({v | ∃ z, 0 < φ v z} : Finset V) h
    (by obtain ⟨x, y, hxy⟩ := hne; exact ⟨x, by simpa using ⟨y, hxy⟩⟩)
  simp only [mem_filter, mem_univ, true_and] at hsS hsmax
  have hs_in : ∀ u, φ u s = 0 := fun u ↦ by
    refine le_antisymm (not_lt.1 fun hus ↦ ?_) (hφ u s)
    exact (hh u s hus).not_ge (hsmax u ⟨s, hus⟩)
  -- The greedy path from `s` to a vertex `t` without outgoing flow.
  obtain ⟨p, t, hps, hpt, hchain, ht_out⟩ := exists_isChain_to_terminal hh s
  have ht_out' : ∀ z, φ t z = 0 := fun z ↦ le_antisymm (not_lt.1 (ht_out z)) (hφ t z)
  have hst : s ≠ t := by
    rintro rfl
    obtain ⟨z, hz⟩ := hsS
    exact ht_out z hz
  have hnodup : p.Nodup := by
    have : (p.map h).IsChain (· > ·) := (List.isChain_map h).2 (hchain.imp fun x y ↦ hh x y)
    exact List.Nodup.of_map h (this.pairwise.imp fun hab ↦ hab.ne')
  have hP : IsFlowPath φ s t p := ⟨hps, hpt, hnodup, hchain⟩
  -- The bottleneck `w` of the path.
  set A := (pathArcs p).toFinset with hA
  have hAne : A.Nonempty := by
    rw [hA, List.toFinset_nonempty_iff]
    exact pathArcs_ne_nil hps hpt hst
  set w := A.inf' hAne fun e ↦ φ e.1 e.2 with hw
  have hw_le : ∀ x y, (x, y) ∈ pathArcs p → w ≤ φ x y := fun x y hxy ↦
    inf'_le (fun e : V × V ↦ φ e.1 e.2) (List.mem_toFinset.2 hxy)
  have hw_pos : 0 < w := (lt_inf'_iff hAne).2 fun e he ↦
    hP.pos_of_mem_pathArcs (List.mem_toFinset.1 he)
  obtain ⟨e₀, he₀, hwe₀⟩ := exists_mem_eq_inf' hAne fun e : V × V ↦ φ e.1 e.2
  rw [← hw] at hwe₀
  -- The residual flow.
  set φ' : V → V → ℝ := fun x y ↦ φ x y - w * pathFlow p x y with hφ'
  have hpf := pathFlow_eq_ite hnodup
  have hφ'_nonneg : ∀ x y, 0 ≤ φ' x y := fun x y ↦ by
    simp only [hφ', hpf]
    split_ifs with hxy
    · linarith [hw_le x y hxy]
    · simpa using hφ x y
  have hφ'_le : ∀ x y, φ' x y ≤ φ x y := fun x y ↦ by
    simp only [hφ', hpf]
    split_ifs <;> linarith
  have hh' : ∀ x y, 0 < φ' x y → h y < h x := fun x y hxy ↦
    hh x y (hxy.trans_le (hφ'_le x y))
  have hcard : #(flowSupport φ') < #(flowSupport φ) := by
    refine card_lt_card ((ssubset_iff_of_subset fun e he ↦ ?_).2 ⟨e₀, ?_, ?_⟩)
    · rw [mem_flowSupport] at he ⊢
      exact he.trans_le (hφ'_le _ _)
    · rw [mem_flowSupport, ← hwe₀]
      exact hw_pos
    · have he₀' : (e₀.1, e₀.2) ∈ pathArcs p := List.mem_toFinset.1 he₀
      have : φ' e₀.1 e₀.2 = 0 := by
        simp only [hφ', hpf, he₀', ↓reduceIte, mul_one, hwe₀, sub_self]
      simp [this]
  obtain ⟨D', hlen, hD', hsum⟩ := exists_flowDecomposition_list hφ'_nonneg hh'
  -- Net outflows.
  have hnet : ∀ v, netFlow φ v =
      netFlow φ' v + w * ((if v = s then 1 else 0) - if v = t then 1 else 0) := fun v ↦ by
    rw [hφ', netFlow_sub_mul, netFlow_pathFlow hps hpt]
    ring
  have hnet_s : 0 ≤ netFlow φ' s := by
    have h1 : ∀ u, φ' u s ≤ 0 := fun u ↦ (hφ'_le u s).trans (hs_in u).le
    have : ∑ u, φ' u s ≤ 0 := sum_nonpos fun u _ ↦ h1 u
    have : 0 ≤ ∑ z, φ' s z := sum_nonneg fun z _ ↦ hφ'_nonneg s z
    simp only [netFlow]
    linarith
  have hnet_t : netFlow φ' t ≤ 0 := by
    have h1 : ∀ z, φ' t z ≤ 0 := fun z ↦ (hφ'_le t z).trans (ht_out' z).le
    have : ∑ z, φ' t z ≤ 0 := sum_nonpos fun z _ ↦ h1 z
    have : 0 ≤ ∑ u, φ' u t := sum_nonneg fun u _ ↦ hφ'_nonneg u t
    simp only [netFlow]
    linarith
  refine ⟨(p, w) :: D', ?_, ?_, fun x y ↦ ?_⟩
  · exact Nat.succ_le_of_lt (hlen.trans_lt hcard)
  · rintro d (_ | ⟨_, hd⟩)
    · refine ⟨hw_pos, s, t, hP, ?_, ?_⟩
      · rw [hnet s]
        simp only [↓reduceIte, hst]
        linarith
      · rw [hnet t]
        simp only [↓reduceIte, hst.symm]
        linarith
    · obtain ⟨hd_pos, s', t', hP', hs', ht'⟩ := hD' d hd
      refine ⟨hd_pos, s', t', hP'.mono hφ'_le, ?_, ?_⟩
      · have hs't : s' ≠ t := by rintro rfl; linarith
        rw [hnet s']
        simp only [hs't, ↓reduceIte, sub_zero]
        split_ifs <;> linarith
      · have ht's : t' ≠ s := by rintro rfl; linarith
        rw [hnet t']
        simp only [ht's, ↓reduceIte, zero_sub]
        split_ifs <;> linarith
  · rw [List.map_cons, List.sum_cons, ← hsum x y, hφ']
    ring
termination_by #(flowSupport φ)

/-- **Acyclic flow decomposition.** A nonnegative flow `φ` admitting a potential `h` that strictly
decreases along every arc of positive flow is a positive combination
`φ x y = ∑ᵢ wᵢ 1[(x, y) ∈ pathArcs (P i)]` of at most `#(flowSupport φ)` simple paths `P i` along
arcs of positive flow, each running from a vertex of positive net outflow to a vertex of negative
net outflow. -/
theorem exists_flowDecomposition {φ : V → V → ℝ} (hφ : ∀ x y, 0 ≤ φ x y) {h : V → ℝ}
    (hh : ∀ x y, 0 < φ x y → h y < h x) :
    ∃ (n : ℕ) (P : Fin n → List V) (w : Fin n → ℝ), n ≤ #(flowSupport φ) ∧ (∀ i, 0 < w i) ∧
      (∀ i, ∃ s t, IsFlowPath φ s t (P i) ∧ 0 < netFlow φ s ∧ netFlow φ t < 0) ∧
      ∀ x y, φ x y = ∑ i, if (x, y) ∈ pathArcs (P i) then w i else 0 := by
  obtain ⟨D, hlen, hD, hsum⟩ := exists_flowDecomposition_list hφ hh
  refine ⟨D.length, fun i ↦ D[i.1].1, fun i ↦ D[i.1].2, hlen, fun i ↦ (hD _ (by simp)).1,
    fun i ↦ (hD _ (by simp)).2, fun x y ↦ ?_⟩
  rw [hsum x y, ← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun i _ ↦ ?_
  obtain ⟨-, s, t, hP, -⟩ := hD D[i.1] (by simp)
  rw [pathFlow_eq_ite hP.nodup]
  split_ifs <;> simp

end Decomposition

/-- **A heavy flow path.** In a nonnegative acyclic flow, through every arc `(x, y)` of positive
flow runs a simple path `p`, from a vertex of positive net outflow to a vertex of negative net
outflow, together with a weight `w ≥ φ x y / #(flowSupport φ)` such that every arc of `p` carries
flow at least `w`. -/
theorem exists_heavy_flowPath {φ : V → V → ℝ} (hφ : ∀ x y, 0 ≤ φ x y) {h : V → ℝ}
    (hh : ∀ x y, 0 < φ x y → h y < h x) {x y : V} (hxy : 0 < φ x y) :
    ∃ (s t : V) (p : List V) (w : ℝ), IsFlowPath φ s t p ∧ 0 < netFlow φ s ∧
      netFlow φ t < 0 ∧ (x, y) ∈ pathArcs p ∧ φ x y / #(flowSupport φ) ≤ w ∧
      ∀ a b, (a, b) ∈ pathArcs p → w ≤ φ a b := by
  classical
  obtain ⟨n, P, w, hn, hw, hP, hsum⟩ := exists_flowDecomposition hφ hh
  -- Each path weight is at most the flow on each arc of the path.
  have hw_le : ∀ i a b, (a, b) ∈ pathArcs (P i) → w i ≤ φ a b := fun i a b hab ↦ by
    rw [hsum a b]
    refine single_le_sum (f := fun j ↦ if (a, b) ∈ pathArcs (P j) then w j else 0)
      (fun j _ ↦ ?_) (mem_univ i) |>.trans_eq' (by simp [hab])
    split_ifs
    exacts [(hw j).le, le_rfl]
  -- Pigeonhole among the paths through `(x, y)`.
  set S : Finset (Fin n) := {i | (x, y) ∈ pathArcs (P i)} with hS
  have hxy_sum : φ x y = ∑ i ∈ S, w i := by rw [hsum x y, hS, sum_filter]
  have hSne : S.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro hS0
    rw [hS0, sum_empty] at hxy_sum
    exact hxy.ne' hxy_sum
  have hcard_pos : (0 : ℝ) < #(flowSupport φ) := by
    exact_mod_cast card_pos.2 ⟨(x, y), by simpa using hxy⟩
  have hle : ∑ _i ∈ S, φ x y / #(flowSupport φ) ≤ ∑ i ∈ S, w i := by
    rw [sum_const, nsmul_eq_mul, ← hxy_sum, mul_div_assoc', div_le_iff₀ hcard_pos,
      mul_comm (φ x y)]
    gcongr
    exact (card_le_univ S).trans ((Fintype.card_fin n).trans_le hn)
  obtain ⟨i, hiS, hi⟩ := exists_le_of_sum_le hSne hle
  obtain ⟨s, t, hPi, hs, ht⟩ := hP i
  refine ⟨s, t, P i, w i, hPi, hs, ht, ?_, hi, hw_le i⟩
  simpa [hS] using hiS

/-- **A heavy flow path**, for a flow supported in a given finite set `E` of arcs: some simple
path from a vertex of positive net outflow to a vertex of negative net outflow passes through
`(x, y)`, and every arc of it carries flow at least `φ x y / #E`. -/
theorem exists_heavy_flowPath_of_support_subset {φ : V → V → ℝ} (hφ : ∀ x y, 0 ≤ φ x y)
    {h : V → ℝ} (hh : ∀ x y, 0 < φ x y → h y < h x) {E : Finset (V × V)}
    (hE : ∀ a b, 0 < φ a b → (a, b) ∈ E) {x y : V} (hxy : 0 < φ x y) :
    ∃ (s t : V) (p : List V), IsFlowPath φ s t p ∧ 0 < netFlow φ s ∧ netFlow φ t < 0 ∧
      (x, y) ∈ pathArcs p ∧ ∀ a b, (a, b) ∈ pathArcs p → φ x y / #E ≤ φ a b := by
  obtain ⟨s, t, p, w, hp, hs, ht, hxyp, hw, hwp⟩ := exists_heavy_flowPath hφ hh hxy
  refine ⟨s, t, p, hp, hs, ht, hxyp, fun a b hab ↦ le_trans ?_ (hw.trans (hwp a b hab))⟩
  have hsub : flowSupport φ ⊆ E := fun e he ↦ hE e.1 e.2 (mem_flowSupport.1 he)
  have hpos : (0 : ℝ) < #(flowSupport φ) := by
    exact_mod_cast card_pos.2 ⟨(x, y), mem_flowSupport.2 hxy⟩
  gcongr

end SandpileBall
