import SandpilePercolationBall.Percolation.PatternTest

/-!
# Local proxies for the infinite cluster

Membership of a site in the infinite cluster `C∞` is not determined by the bonds of a finite box.
The *local proxy* of a configuration `ω` at a set `B` of sites is the configuration
`openOutside B ω`, equal to `ω` on the bonds with both endpoints in `B` and open on every other
bond. It only reads the bonds of `ω` inside `B`, and it has at least the open bonds of `ω`, so its
infinite cluster contains that of `ω`.

For the cube `B = Q_R(c)`, every bond leaving the cube is open, and from each site of the boundary
layer of the cube a straight half-line of open bonds runs to infinity outside the cube. Hence a site
is in the infinite cluster of the proxy exactly when it is joined inside the cube to the boundary
layer, that is, when it carries the local label `localLabel ω c R` of the cube. A site of the inner
cube `Q_r(c)` is therefore labelled wrongly by the proxy only when its open cluster in `ω` is finite
but reaches the boundary layer, at sup-distance at least `R - r` from the site. By the finite
cluster bound, under the good-cube estimate this happens somewhere in `Q_r(c)` with probability at
most `(2r + 1)^d A exp(-(R - r) / A)`.

## Main definitions

* `openOutside B ω`: the local proxy of `ω` at `B`.

## Main statements

* `dependsOn_openOutside`, `measurable_comp_openOutside`: the proxy at `Q_R(c)` only depends on the
  bonds with base point in `Q_R(c)`; so does every function of it, which is therefore measurable.
* `mem_infiniteCluster_openOutside_of_mem`: `C∞(ω) ⊆ C∞(openOutside B ω)`.
* `mem_infiniteCluster_openOutside_iff`: the infinite cluster of the proxy at `Q_R(c)` consists of
  the sites joined inside `Q_R(c)` to its boundary layer.
* `exists_measure_labelError_le`: the probability of a wrong label in `Q_r(c)`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The proxy configuration -/

section Proxy

variable {B : Set (Site d)} {b : Bond d}

open Classical in
/-- The local proxy of `ω` at a set `B` of sites: the configuration equal to `ω` on the bonds with
both endpoints in `B`, and open on every other bond. -/
noncomputable def openOutside (B : Set (Site d)) (ω : Config d) : Config d :=
  fun b => if b.1 ∈ B ∧ b.1 + unitVec b.2 ∈ B then ω b else true

theorem openOutside_of_mem (h₁ : b.1 ∈ B) (h₂ : b.1 + unitVec b.2 ∈ B) :
    openOutside B ω b = ω b := by
  simp only [openOutside, h₁, h₂, and_self, ↓reduceIte]

theorem openOutside_of_not (h : ¬(b.1 ∈ B ∧ b.1 + unitVec b.2 ∈ B)) :
    openOutside B ω b = true := by
  simp only [openOutside, h, ↓reduceIte]

/-- The proxy has at least the open bonds of `ω`. -/
theorem openOutside_eq_true (h : ω b = true) : openOutside B ω b = true := by
  by_cases hb : b.1 ∈ B ∧ b.1 + unitVec b.2 ∈ B
  · rw [openOutside_of_mem hb.1 hb.2, h]
  · exact openOutside_of_not hb

theorem openAdj_openOutside {x y : Site d} (h : OpenAdj ω x y) :
    OpenAdj (openOutside B ω) x y := by
  obtain ⟨i, ⟨hy, hb⟩ | ⟨hx, hb⟩⟩ := h
  · exact ⟨i, Or.inl ⟨hy, openOutside_eq_true hb⟩⟩
  · exact ⟨i, Or.inr ⟨hx, openOutside_eq_true hb⟩⟩

/-- An open path of `ω` is an open path of the proxy. -/
theorem reachable_openOutside {x y : Site d} (h : (openGraph ω).Reachable x y) :
    (openGraph (openOutside B ω)).Reachable x y :=
  h.mono fun _ _ hxy => openAdj_openOutside hxy

/-- The infinite cluster of the proxy contains the infinite cluster of `ω`. -/
theorem mem_infiniteCluster_openOutside_of_mem {x : Site d} (hx : x ∈ infiniteCluster ω) :
    x ∈ infiniteCluster (openOutside B ω) :=
  Set.Infinite.mono (fun _ hy => reachable_openOutside hy) hx

/-- Inside `B`, the open bonds of the proxy are those of `ω`. -/
theorem openGraphIn_openOutside (B : Set (Site d)) (ω : Config d) :
    openGraphIn (openOutside B ω) B = openGraphIn ω B := by
  ext x y
  constructor
  · rintro ⟨⟨i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩, hx, hy⟩
    · exact ⟨⟨i, Or.inl ⟨rfl, by rwa [openOutside_of_mem (b := (x, i)) hx hy] at h⟩⟩, hx, hy⟩
    · exact ⟨⟨i, Or.inr ⟨rfl, by rwa [openOutside_of_mem (b := (y, i)) hy hx] at h⟩⟩, hx, hy⟩
  · rintro ⟨⟨i, ⟨rfl, h⟩ | ⟨rfl, h⟩⟩, hx, hy⟩
    · exact ⟨⟨i, Or.inl ⟨rfl, by rwa [openOutside_of_mem (b := (x, i)) hx hy]⟩⟩, hx, hy⟩
    · exact ⟨⟨i, Or.inr ⟨rfl, by rwa [openOutside_of_mem (b := (y, i)) hy hx]⟩⟩, hx, hy⟩

end Proxy

/-! ### Locality -/

section Locality

variable {c : Site d} {R : ℕ}

/-- The proxy at the cube `Q_R(c)` only depends on the bonds with base point in `Q_R(c)`. -/
theorem dependsOn_openOutside (c : Site d) (R : ℕ) :
    DependsOn (openOutside (latticeCube c R)) (bondsNear c R) := by
  intro ω ω' h
  funext b
  by_cases hb : b.1 ∈ latticeCube c R ∧ b.1 + unitVec b.2 ∈ latticeCube c R
  · rw [openOutside_of_mem hb.1 hb.2, openOutside_of_mem hb.1 hb.2]
    exact h b (mem_bondsNear_natCast_iff.2 hb.1)
  · rw [openOutside_of_not hb, openOutside_of_not hb]

/-- A function of the states of the bonds of a finite set is measurable. -/
theorem measurable_of_dependsOn_of_finite {β : Type*} [MeasurableSpace β] {F : Config d → β}
    {S : Set (Bond d)} (hS : S.Finite) (hF : DependsOn F S) : Measurable F := fun _ _ =>
  measurableSet_of_local hS fun ω ω' h => by rw [Set.mem_preimage, Set.mem_preimage, hF h]

/-- Every function of the proxy at `Q_R(c)` only depends on the bonds with base point in
`Q_R(c)`. -/
theorem dependsOn_comp_openOutside {β : Type*} (F : Config d → β) (c : Site d) (R : ℕ) :
    DependsOn (fun ω => F (openOutside (latticeCube c R) ω)) (bondsNear c R) :=
  fun _ _ h => by simp only [dependsOn_openOutside c R h]

/-- Every function of the proxy at `Q_R(c)` is measurable. -/
theorem measurable_comp_openOutside {β : Type*} [MeasurableSpace β] (F : Config d → β)
    (c : Site d) (R : ℕ) : Measurable fun ω => F (openOutside (latticeCube c R) ω) :=
  measurable_of_dependsOn_of_finite (finite_bondsNear_natCast c R)
    (dependsOn_comp_openOutside F c R)

end Locality

/-! ### The infinite cluster of the proxy -/

section Labels

/-- A site from which an injective sequence of sites is joined by consecutive open bonds lies in
the infinite cluster. -/
theorem mem_infiniteCluster_of_openAdj_succ {f : ℕ → Site d} (hf : Function.Injective f)
    (h : ∀ k, OpenAdj ω (f k) (f (k + 1))) : f 0 ∈ infiniteCluster ω := by
  have hr : ∀ k, (openGraph ω).Reachable (f 0) (f k) := by
    intro k
    induction k with
    | zero => exact .refl _
    | succ k ih => exact ih.trans (SimpleGraph.Adj.reachable (G := openGraph ω) (h k))
  exact Set.infinite_of_injective_forall_mem hf hr

private theorem coord_add_smul_unitVec (w : Site d) (i : Fin d) (k : ℤ) :
    (w + k • unitVec i) i = w i + k := by
  simp [unitVec]

private theorem coord_sub_smul_unitVec (w : Site d) (i : Fin d) (k : ℤ) :
    (w - k • unitVec i) i = w i - k := by
  simp [unitVec]

/-- A site of the boundary layer of the cube `Q_R(c)` is in the infinite cluster of the proxy at
`Q_R(c)`: a straight half-line of open bonds leaves it outside the cube. -/
theorem mem_infiniteCluster_openOutside_of_le_abs {c w : Site d} {R : ℕ} {i : Fin d}
    (hw : (R : ℤ) ≤ |w i - c i|) : w ∈ infiniteCluster (openOutside (latticeCube c R) ω) := by
  rcases le_abs.1 hw with hpos | hneg
  · have h := mem_infiniteCluster_of_openAdj_succ (ω := openOutside (latticeCube c R) ω)
      (f := fun k : ℕ => w + (k : ℤ) • unitVec i) (fun a b hab => by
        have := congrFun hab i
        simp only [coord_add_smul_unitVec, add_right_inj, Nat.cast_inj] at this
        exact this) fun k => ⟨i, Or.inl ⟨by push_cast; rw [add_smul, one_smul, add_assoc], ?_⟩⟩
    · simpa using h
    · refine openOutside_of_not fun hk => ?_
      have := hk.2 i
      dsimp only at this
      rw [Pi.add_apply, coord_add_smul_unitVec, abs_le] at this
      have h₁ : unitVec i i = 1 := by simp [unitVec]
      omega
  · have h := mem_infiniteCluster_of_openAdj_succ (ω := openOutside (latticeCube c R) ω)
      (f := fun k : ℕ => w - (k : ℤ) • unitVec i) (fun a b hab => by
        have := congrFun hab i
        simp only [coord_sub_smul_unitVec, sub_right_inj, Nat.cast_inj] at this
        exact this) fun k => ⟨i, Or.inr ⟨by push_cast; rw [add_smul, one_smul]; abel, ?_⟩⟩
    · simpa using h
    · refine openOutside_of_not fun hk => ?_
      have := hk.1 i
      dsimp only at this
      rw [coord_sub_smul_unitVec, abs_le] at this
      push_cast at this
      omega

/-- **Labels of the proxy.** A site is in the infinite cluster of the proxy at the cube `Q_R(c)`
if and only if it is joined by an open path inside the cube to the boundary layer of the cube. -/
theorem mem_infiniteCluster_openOutside_iff {c x : Site d} {R : ℕ} :
    x ∈ infiniteCluster (openOutside (latticeCube c R) ω) ↔ localLabel ω c R x := by
  constructor
  · intro hx
    obtain ⟨w, hxw, i, hi⟩ := localLabel_of_mem_infiniteCluster (c := c) (R := R) hx
    rw [openGraphIn_openOutside] at hxw
    exact ⟨w, hxw, i, hi⟩
  · rintro ⟨w, hxw, i, hi⟩
    rw [← openGraphIn_openOutside] at hxw
    exact mem_infiniteCluster_of_reachable (hxw.mono (openGraphIn_le_openGraph _ _))
      (mem_infiniteCluster_openOutside_of_le_abs hi)

/-- **Label errors of the proxy.** Under the good-cube estimate there is `A > 0`, depending on
`d` and `p` only, such that the probability that some site of the cube `Q_r(c)` is in the infinite
cluster of the proxy at `Q_R(c)` but not in that of `ω` is at most
`(2r + 1)^d A exp(-(R - r) / A)`. -/
theorem exists_measure_labelError_le {p : unitInterval} (hp : GoodCubeEstimate d p) :
    ∃ A : ℝ, 0 < A ∧ ∀ (c : Site d) (r R : ℕ),
      percolation d p {ω | ∃ x ∈ latticeCube c r,
          x ∈ infiniteCluster (openOutside (latticeCube c R) ω) ∧ x ∉ infiniteCluster ω} ≤
        ENNReal.ofReal ((2 * (r : ℝ) + 1) ^ d * (A * Real.exp (-((R : ℝ) - r) / A))) := by
  obtain ⟨A, hA, h⟩ := exists_measure_localLabel_notMem_le hp
  refine ⟨A, hA, fun c r R => le_of_eq_of_le ?_ (h c r R)⟩
  simp only [mem_infiniteCluster_openOutside_iff]

end Labels

end SandpileBall
