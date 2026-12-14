import SandpilePercolationBall.LocalDensity.HeavyPathDrop
import SandpilePercolationBall.Combinatorics.FlowDecomposition
import SandpilePercolationBall.LocalDensity.MassMomentDeterminant

/-!
# A heavy flow path through a large drop

Let `w` vanish off a finite set `D` of sites, and let `W = D ∪ ∂D`, where the exit set `∂D`
consists of the sites outside `D` with an open neighbour in `D`. Orient the positive currents of
`w` downhill: along an open bond `(a, b)` between sites of `W` the current from `a` to `b` is
`(w a - w b)_+`. Its net outflow at a site `a` of `W` is `∑_{b ∼ a} (w a - w b) = L w (a)`: for
`a ∈ D` every open neighbour of `a` lies in `W`, and for `a ∈ ∂D` the open neighbours outside `W`
lie outside `D`, where `w` vanishes as it does at `a`. The current is acyclic, since `w` strictly
decreases along it. Its arcs of positive current have an endpoint in `D`, so there are at most
`4 d #D` of them.

By the decomposition of acyclic flows (`exists_heavy_flowPath`), through every open bond `(x, y)`
with `w y < w x` runs a simple open path along which `w` strictly decreases, from a site of
positive divergence `L w > 0` to a site of negative divergence `L w < 0`, every bond of which
carries a drop of `w` at least `(w x - w y) / (4 d #D)`.

*Application to a failing layer.* For the killed solution `w` of `L w = f` on `D = V ∩ Q_b(z)`,
the divergence is `f` on `D` and the exterior flux on the exit set, which lies outside `Q_b(z)`.
If `f` is carried by `S ⊆ Q_n(z)`, the two ends of the path lie in `S` or outside `Q_b(z)`: the
path continues both ways out of the layer `Q_b(z) ∖ Q_n(z)`, in which the divergence vanishes.
Starting from the open bond with a large drop near the shell at radius `t` given by
`exists_openAdj_killedPotential_le_sub_of_fail`, this gives a path through it every bond of which
carries a drop at least `A / (8 d (2 b + 1)^d (2 (t + 2 (P + 1)) + 1)^d)`, where
`A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|`. For the layer `(n, b]` with `r = ⌊(n + b) / 2⌋` and the shell
at `t = n + ⌊(b - n) / 4⌋`, the bond lies in the first half-layer `Q_r(z) ∖ Q_n(z)` and the
bounds read `A / (2 (2 b + 1)^d)` for the bond and `A / (8 d (2 b + 1)^{2d})` along the path.

## Main statements

* `pathArcs_map`, `mem_pathArcs_iff`: arcs of mapped lists, and arcs as splittings of a list.
* `laplacian_eq_sum_ite_openAdj`: the Laplacian at `x` as a sum over a finite set containing the
  open neighbours of `x` at which the function differs from its value at `x`.
* `exists_heavy_currentPath`: the heavy path through a bond for a function vanishing off `D`.
* `exists_heavy_path_killedPotential_of_fail`: the heavy path of the killed solution in a failing
  layer, through a bond with a large drop near the shell at radius `t`.
* `exists_heavy_path_killedPotential_of_fail_layer`: the same for the layer `(n, b]`, with the
  bond in the first half-layer.
-/

open Filter Topology Finset

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Arcs of lists -/

section Arcs

variable {α β : Type*}

/-- The arcs of a mapped list are the mapped arcs. -/
theorem pathArcs_map (f : α → β) (l : List α) :
    pathArcs (l.map f) = (pathArcs l).map (Prod.map f f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y l =>
      simp only [List.map_cons, pathArcs_cons_cons] at ih ⊢
      rw [ih]
      rfl

/-- `(x, y)` is an arc of `l` exactly when `l` splits as `l₁ ++ x :: y :: l₂`. -/
theorem mem_pathArcs_iff {l : List α} {x y : α} :
    (x, y) ∈ pathArcs l ↔ ∃ l₁ l₂, l = l₁ ++ x :: y :: l₂ := by
  induction l with
  | nil =>
    simp only [pathArcs_nil, List.not_mem_nil, false_iff, not_exists]
    intro l₁ l₂ h
    have := congrArg List.length h
    simp at this
  | cons a l ih =>
    cases l with
    | nil =>
      simp only [pathArcs_singleton, List.not_mem_nil, false_iff, not_exists]
      intro l₁ l₂ h
      have := congrArg List.length h
      simp only [List.length_cons, List.length_nil, List.length_append] at this
      omega
    | cons b l =>
      rw [pathArcs_cons_cons, List.mem_cons, ih, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨l₁, l₂, h⟩)
        · exact ⟨[], l, rfl⟩
        · exact ⟨a :: l₁, l₂, by rw [h, List.cons_append]⟩
      · rintro ⟨l₁, l₂, h⟩
        cases l₁ with
        | nil =>
          rw [List.nil_append, List.cons.injEq, List.cons.injEq] at h
          exact Or.inl ⟨h.1.symm, h.2.1.symm⟩
        | cons c l₁ =>
          rw [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨l₁, l₂, h.2⟩

end Arcs

/-! ### The Laplacian as a sum over a finite set -/

open Classical in
/-- **The Laplacian as a finite sum.** If `h` takes the value `h x` at every open neighbour of `x`
outside the finite set `s`, then `L h (x) = ∑_{y ∈ s, y ∼ x} (h x - h y)`. -/
theorem laplacian_eq_sum_ite_openAdj {G : Type*} [AddCommGroup G] (s : Finset (Site d))
    (h : Site d → G) {x : Site d} (hs : ∀ y, OpenAdj ω x y → y ∉ s → h x = h y) :
    laplacian ω h x = ∑ y ∈ s, if OpenAdj ω x y then h x - h y else 0 := by
  set N := (univ.filter fun p : Fin d × Bool => ω (neighbourBond x p) = true).image
    (neighbour x) with hN
  have hmemN : ∀ y, y ∈ N ↔ OpenAdj ω x y := by
    intro y
    simp only [hN, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨p, hp, hpy⟩ => hpy ▸ openAdj_neighbour hp, exists_neighbour_of_openAdj⟩
  have himg : ∑ y ∈ N, (h x - h y) =
      ∑ p ∈ univ.filter (fun p : Fin d × Bool => ω (neighbourBond x p) = true),
        (h x - h (neighbour x p)) :=
    sum_image fun p _ q _ hpq => neighbour_injective x hpq
  rw [laplacian_eq_sum_neighbour, ← sum_filter, ← sum_filter, ← himg]
  refine (sum_subset (fun y hy => (hmemN y).2 (mem_filter.1 hy).2) fun y hyN hy => ?_).symm
  have hxy := (hmemN y).1 hyN
  rw [hs y hxy fun hys => hy (mem_filter.2 ⟨hys, hxy⟩), sub_self]

/-! ### The heavy path of a current -/

/-- **A heavy path of the current.** Let `w` vanish off a finite set `D`, and let `(x, y)` be an
open bond between sites of `D ∪ ∂D` (`∂D = exitSet ω D`) with `w y < w x`. Then there is a simple
path `p` of open bonds of `D ∪ ∂D` through `(x, y)`, along which `w` strictly decreases, from a
site `s` with `L w (s) > 0` to a site `e` with `L w (e) < 0`, every bond `(a, b)` of which carries
a drop `w a - w b ≥ (w x - w y) / (4 d #D)`.

The path comes from the decomposition of the downhill current `(w a - w b)_+` of `w` along the
open bonds of `D ∪ ∂D`, whose net outflow is `L w`, into at most `4 d #D` paths. -/
theorem exists_heavy_currentPath {D : Finset (Site d)} {w : Site d → ℝ}
    (hw : ∀ x, x ∉ D → w x = 0) {x y : Site d} (hxy : OpenAdj ω x y)
    (hx : x ∈ D ∪ exitSet ω D) (hy : y ∈ D ∪ exitSet ω D) (hlt : w y < w x) :
    ∃ (p : List (Site d)) (s e : Site d), (∃ p₁ p₂, p = p₁ ++ x :: y :: p₂) ∧
      p.head? = some s ∧ p.getLast? = some e ∧ p.Nodup ∧ p.IsChain (OpenAdj ω) ∧
      p.IsChain (fun a b => w b < w a) ∧ (∀ v ∈ p, v ∈ D ∪ exitSet ω D) ∧
      0 < laplacian ω w s ∧ laplacian ω w e < 0 ∧
      ∀ a b, (a, b) ∈ pathArcs p → (w x - w y) / (4 * d * #D) ≤ w a - w b := by
  classical
  set W := D ∪ exitSet ω D with hW
  -- The downhill current along the open bonds of `W`.
  set φ : W → W → ℝ := fun a b => if OpenAdj ω a b then max (w a - w b) 0 else 0 with hφ
  have hφ0 : ∀ a b, 0 ≤ φ a b := fun a b => by
    simp only [hφ]
    split_ifs
    exacts [le_max_right _ _, le_rfl]
  have hφpos : ∀ a b, 0 < φ a b ↔ OpenAdj ω a b ∧ w b < w a := fun a b => by
    simp only [hφ]
    split_ifs with h
    · rw [lt_max_iff, sub_pos]
      simp only [h, true_and, lt_irrefl, or_false]
    · simp only [lt_irrefl, h, false_and]
  have hφeq : ∀ a b, 0 < φ a b → φ a b = w a - w b := fun a b hab => by
    obtain ⟨h, hlt'⟩ := (hφpos a b).1 hab
    simp only [hφ, h, ↓reduceIte]
    exact max_eq_left (by linarith)
  -- The net outflow of the current is the Laplacian of `w`.
  have hnet : ∀ a : W, netFlow φ a = laplacian ω w a := by
    intro a
    have hterm : ∀ b : W, φ a b - φ b a = if OpenAdj ω a b then w a - w b else 0 := by
      intro b
      by_cases h : OpenAdj ω (a : Site d) b
      · simp only [hφ, h, h.symm, ↓reduceIte]
        have := max_zero_sub_max_neg_zero_eq_self (w a - w b)
        rwa [neg_sub] at this
      · have h' : ¬ OpenAdj ω (b : Site d) a := fun h' => h h'.symm
        simp only [hφ, h, h', ↓reduceIte, sub_zero]
    have hlap := laplacian_eq_sum_ite_openAdj W w (x := a) fun b hab hbW => by
      have hbD : b ∉ D := fun h => hbW (mem_union_left _ h)
      have haD : (a : Site d) ∉ D := fun h =>
        hbW (mem_union_right _ (mem_exitSet_of_openAdj h hab hbD))
      rw [hw _ haD, hw _ hbD]
    rw [hlap, netFlow, ← sum_sub_distrib, ← sum_coe_sort W]
    exact sum_congr rfl fun b _ => hterm b
  -- At most `4 d #D` arcs carry positive current.
  have hsupp : #(flowSupport φ) ≤ 4 * d * #D := by
    set E : Finset (Site d × Site d) :=
      (D ×ˢ (univ : Finset (Fin d × Bool))).image (fun q => (q.1, neighbour q.1 q.2)) ∪
        (D ×ˢ (univ : Finset (Fin d × Bool))).image (fun q => (neighbour q.1 q.2, q.1)) with hE
    have hEcard : #E ≤ 4 * d * #D := by
      have h₁ := card_image_le (s := D ×ˢ (univ : Finset (Fin d × Bool)))
        (f := fun q => (q.1, neighbour q.1 q.2))
      have h₂ := card_image_le (s := D ×ˢ (univ : Finset (Fin d × Bool)))
        (f := fun q => (neighbour q.1 q.2, q.1))
      have h₃ : #(D ×ˢ (univ : Finset (Fin d × Bool))) = #D * (d * 2) := by
        rw [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
      rw [h₃] at h₁ h₂
      calc #E ≤ #D * (d * 2) + #D * (d * 2) := (card_union_le _ _).trans (add_le_add h₁ h₂)
        _ = 4 * d * #D := by ring
    refine (card_le_card_of_injOn (fun e : W × W => ((e.1 : Site d), (e.2 : Site d)))
      (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_)).trans hEcard
    · rw [mem_coe, mem_flowSupport, hφpos] at he
      obtain ⟨hadj, hlt'⟩ := he
      rw [mem_coe, hE, mem_union]
      by_cases h₁ : (e.1 : Site d) ∈ D
      · obtain ⟨p, -, hp⟩ := exists_neighbour_of_openAdj hadj
        exact Or.inl (mem_image.2 ⟨(e.1, p), mem_product.2 ⟨h₁, mem_univ _⟩, Prod.ext rfl hp⟩)
      · have h₂ : (e.2 : Site d) ∈ D := by
          by_contra h₂
          rw [hw _ h₁, hw _ h₂] at hlt'
          exact lt_irrefl _ hlt'
        obtain ⟨p, -, hp⟩ := exists_neighbour_of_openAdj hadj.symm
        exact Or.inr (mem_image.2 ⟨(e.2, p), mem_product.2 ⟨h₂, mem_univ _⟩, Prod.ext hp rfl⟩)
    · simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  -- The heavy path of the decomposition through `(x, y)`.
  have hxy' : 0 < φ ⟨x, hx⟩ ⟨y, hy⟩ := (hφpos _ _).2 ⟨hxy, hlt⟩
  obtain ⟨s, e, p, c, hp, hs, he, hxyp, hc, hpc⟩ := exists_heavy_flowPath hφ0
    (h := fun a : W => w a) (fun a b hab => ((hφpos a b).1 hab).2) hxy'
  refine ⟨p.map Subtype.val, s, e, mem_pathArcs_iff.1 ?_, ?_, ?_,
    List.Nodup.map Subtype.val_injective hp.nodup,
    (List.isChain_map _).2 (hp.isChain.imp fun a b hab => ((hφpos a b).1 hab).1),
    (List.isChain_map _).2 (hp.isChain.imp fun a b hab => ((hφpos a b).1 hab).2), ?_,
    (hnet s).symm ▸ hs, (hnet e).symm ▸ he, fun a b hab => ?_⟩
  · rw [pathArcs_map]
    exact List.mem_map_of_mem hxyp
  · rw [List.head?_map, hp.head?_eq]
    rfl
  · rw [List.getLast?_map, hp.getLast?_eq]
    rfl
  · intro v hv
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
    exact a.2
  · rw [pathArcs_map, List.mem_map] at hab
    obtain ⟨⟨a', b'⟩, hab', heq⟩ := hab
    simp only [Prod.map, Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have h₁ := hpc a' b' hab'
    rw [hφeq _ _ (hp.pos_of_mem_pathArcs hab')] at h₁
    rw [hφeq _ _ hxy'] at hc
    have hfs : (0 : ℝ) < #(flowSupport φ) := by
      exact_mod_cast card_pos.2
        ⟨((⟨x, hx⟩ : W), (⟨y, hy⟩ : W)), mem_flowSupport.2 hxy'⟩
    have hfs' : (#(flowSupport φ) : ℝ) ≤ 4 * d * #D := by exact_mod_cast hsupp
    calc (w x - w y) / (4 * d * #D) ≤ (w x - w y) / #(flowSupport φ) :=
          div_le_div_of_nonneg_left (by linarith) hfs hfs'
      _ ≤ c := hc
      _ ≤ w a' - w b' := h₁

/-! ### The heavy path in a failing layer -/

section Layer

variable {a C : ℝ} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-- **A large drop and a heavy flow path.** In dimension `d ≥ 2`, let `g` be the normalized Green
function with `a > 0` satisfying `(dg)`, and `u` the potential of a neutral charge `f` carried by
a finite set `S` of sites of the infinite cluster in `Q_t(z)`, the infinite cluster meeting
`Q_t(z)`. Let `t ≤ r < b` with `t + 2 (P + 1) ≤ b`, let `w` be the killed solution of `L w = f`
on `V ∩ Q_b(z)`, `A = max_{V ∩ (Q_b(z) ∖ Q_r(z))} |w|` and `M(s) = sup_{V ∖ Q_s(z)} |u|`. Assume
that the layer fails, `M(b) < δ M(r)` with `0 ≤ δ ≤ 1/12`, and that at every site `c` of the
lattice shell `{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be pre-good and
`T(c) ≤ P`. Write `L₀ = (2 (t + 2 (P + 1)) + 1)^d`. Then there are
* an open bond `(x, y)` within sup distance `2 (P + 1)` of the lattice shell, with
  `w x - w y ≥ A / (2 L₀)`;
* a simple open path `p = p₁ ++ x :: y :: p₂` of sites of the infinite cluster through it, along
  which `w` strictly decreases, from a site `s` with `L w (s) > 0` to a site `e` with
  `L w (e) < 0`, each of which lies in `S` or outside `Q_b(z)`;
* such that every bond `(v, v')` of `p` carries a drop `w v - w v' ≥ A / (8 d (2 b + 1)^d L₀)`.
-/
theorem exists_heavy_path_killedPotential_of_fail (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {t r b P : ℕ} (hSt : ∀ x ∈ S, x ∈ latticeCube z t) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀t : y₀ ∈ latticeCube z t) (htr : t ≤ r) (hrb : r < b)
    (htb : t + 2 * (P + 1) ≤ b) {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 12)
    (hfail : exteriorSup ω z b u < δ * exteriorSup ω z r u)
    (hT : ∀ c ∈ latticeShell z t,
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) :
    ∃ (x y : Site d) (p : List (Site d)) (s e : Site d),
      OpenAdj ω x y ∧ x ∈ shellNeighbourhood z t (2 * (P + 1)) ∧
      y ∈ shellNeighbourhood z t (2 * (P + 1)) ∧
      annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) /
          (2 * (2 * (t + 2 * (P + 1)) + 1) ^ d) ≤
        killedPotential ω (cubeSites ω z b) f x - killedPotential ω (cubeSites ω z b) f y ∧
      (∃ p₁ p₂, p = p₁ ++ x :: y :: p₂) ∧ p.head? = some s ∧ p.getLast? = some e ∧
      p.Nodup ∧ p.IsChain (OpenAdj ω) ∧
      p.IsChain (fun v v' => killedPotential ω (cubeSites ω z b) f v' <
        killedPotential ω (cubeSites ω z b) f v) ∧
      (∀ v ∈ p, v ∈ infiniteCluster ω) ∧
      0 < laplacian ω (killedPotential ω (cubeSites ω z b) f) s ∧
      laplacian ω (killedPotential ω (cubeSites ω z b) f) e < 0 ∧
      (s ∈ S ∨ s ∉ latticeCube z b) ∧ (e ∈ S ∨ e ∉ latticeCube z b) ∧
      ∀ v v', (v, v') ∈ pathArcs p →
        annulusMax ω z r b (killedPotential ω (cubeSites ω z b) f) /
            (8 * d * (2 * b + 1) ^ d * (2 * (t + 2 * (P + 1)) + 1) ^ d) ≤
          killedPotential ω (cubeSites ω z b) f v - killedPotential ω (cubeSites ω z b) f v' := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  set D := cubeSites ω z b with hD
  set A := annulusMax ω z r b w with hA
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_cubeSites_subset ω z b
  obtain ⟨hApos, x, y, hxy, hxV, hyV, hxQ, hyQ, hdrop⟩ :=
    exists_openAdj_killedPotential_le_sub_of_fail hd ha hg hasym hS hf hneutral hu hu0 hSt hy₀
      hy₀t htr hrb hδ₀ hδ hfail hT
  rw [← hw, ← hA] at hdrop
  rw [← hA] at hApos
  -- The bond lies in `V ∩ Q_b(z)`.
  have hmemD : ∀ v ∈ infiniteCluster ω, v ∈ shellNeighbourhood z t (2 * (P + 1)) → v ∈ D :=
    fun v hv hvQ => mem_cubeSites.2
      ⟨latticeCube_mono htb (shellNeighbourhood_subset_latticeCube z t _ hvQ), hv⟩
  have hxD := hmemD x hxV hxQ
  have hL : (0 : ℝ) < (2 * (t + 2 * (P + 1)) + 1) ^ d := by positivity
  have hdrop0 : 0 < A / (2 * (2 * (t + 2 * (P + 1)) + 1) ^ d) := by positivity
  obtain ⟨p, s, e, hsplit, hs, he, hnodup, hopen, hdec, hpW, hLs, hLe, hcur⟩ :=
    exists_heavy_currentPath (fun v hv => killedPotential_eq_zero_of_notMem f hv) hxy
      (mem_union_left _ hxD) (mem_union_left _ (hmemD y hyV hyQ)) (by linarith)
  have hWV : ∀ v ∈ D ∪ exitSet ω D, v ∈ infiniteCluster ω := fun v hv =>
    (mem_union.1 hv).elim (fun h => hDV h) fun h => coe_exitSet_subset_infiniteCluster hDV h
  -- The divergence vanishes on `V ∩ Q_b(z)` off `S`, and the exit set lies outside `Q_b(z)`.
  have hend : ∀ v ∈ D ∪ exitSet ω D, laplacian ω w v ≠ 0 → v ∈ S ∨ v ∉ latticeCube z b := by
    intro v hv hne
    rcases mem_union.1 hv with hvD | hvX
    · left
      rw [hw, laplacian_killedPotential hDV f hvD] at hne
      by_contra hvS
      exact hne (hf v (hDV hvD) hvS)
    · right
      intro hvb
      exact notMem_of_mem_exitSet hvX
        (mem_cubeSites.2 ⟨hvb, coe_exitSet_subset_infiniteCluster hDV hvX⟩)
  have hcard : (#D : ℝ) ≤ (2 * b + 1) ^ d := by
    have : #D ≤ (2 * b + 1) ^ d := by
      classical
      exact (card_filter_le _ _).trans (card_siteCubeAt z b).le
    exact_mod_cast this
  have hDpos : (0 : ℝ) < #D := by exact_mod_cast card_pos.2 ⟨x, hxD⟩
  refine ⟨x, y, p, s, e, hxy, hxQ, hyQ, hdrop, hsplit, hs, he, hnodup, hopen, hdec,
    fun v hv => hWV v (hpW v hv), hLs, hLe,
    hend s (hpW s (List.mem_of_mem_head? hs)) hLs.ne',
    hend e (hpW e (List.mem_of_mem_getLast? he)) hLe.ne, fun v v' hvv' => ?_⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  calc A / (8 * d * (2 * b + 1) ^ d * (2 * (t + 2 * (P + 1)) + 1) ^ d)
      = A / (2 * (2 * (t + 2 * (P + 1)) + 1) ^ d) / (4 * d * (2 * b + 1) ^ d) := by ring
    _ ≤ (w x - w y) / (4 * d * #D) :=
        div_le_div₀ (by linarith) hdrop (by positivity) (by gcongr)
    _ ≤ w v - w v' := hcur v v' hvv'

/-- **A heavy flow path in a failing layer.** The case of
`exists_heavy_path_killedPotential_of_fail` for the layer `(n, b]`, with `r = ⌊(n + b) / 2⌋` and
the shell at `t = n + ⌊(b - n) / 4⌋`, and with `f` carried by `S ⊆ Q_n(z)`. Assume
`16 (P + 1) ≤ b - n`, the layer fails, `M(b) < δ M(r)` with `0 ≤ δ ≤ 1/12`, and at every site
`c` of the lattice shell `{|c - z|_∞ = t}` only finitely many cubes of center `c` fail to be
pre-good and `T(c) ≤ P`. Then there are an open bond `(x, y)` in
the first half-layer `Q_r(z) ∖ Q_n(z)`, within sup distance `2 (P + 1)` of the lattice shell, with
`w x - w y ≥ A / (2 (2 b + 1)^d)`, and a simple open path through it along which `w` strictly
decreases, from a site of positive divergence to a site of negative divergence, both in `Q_n(z)`
or outside `Q_b(z)`, every bond `(v, v')` of which carries `w v - w v' ≥ A / (8 d (2 b + 1)^{2d})`.
In particular the path continues both ways out of the first half-layer. -/
theorem exists_heavy_path_killedPotential_of_fail_layer (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {f u : Site d → ℝ}
    (hf : ∀ x ∈ infiniteCluster ω, x ∉ S → f x = 0) (hneutral : ∑ x ∈ S, f x = 0)
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = f x)
    (hu0 : Tendsto (fun x : infiniteCluster ω => u x) cofinite (𝓝 0)) {z : Site d}
    {n b P : ℕ} (hSn : ∀ x ∈ S, x ∈ latticeCube z n) {y₀ : Site d}
    (hy₀ : y₀ ∈ infiniteCluster ω) (hy₀n : y₀ ∈ latticeCube z n) (hwidth : 16 * (P + 1) ≤ b - n)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 12)
    (hfail : exteriorSup ω z b u < δ * exteriorSup ω z ((n + b) / 2) u)
    (hT : ∀ c ∈ latticeShell z (n + (b - n) / 4),
      (∀ᶠ N in atTop, IsPreGoodCube ω c N) ∧ connThreshold ω c ≤ P) :
    ∃ (x y : Site d) (p : List (Site d)) (s e : Site d),
      OpenAdj ω x y ∧ x ∈ shellNeighbourhood z (n + (b - n) / 4) (2 * (P + 1)) ∧
      y ∈ shellNeighbourhood z (n + (b - n) / 4) (2 * (P + 1)) ∧
      x ∈ latticeCube z ((n + b) / 2) ∧ x ∉ latticeCube z n ∧
      y ∈ latticeCube z ((n + b) / 2) ∧ y ∉ latticeCube z n ∧
      annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) /
          (2 * (2 * b + 1) ^ d) ≤
        killedPotential ω (cubeSites ω z b) f x - killedPotential ω (cubeSites ω z b) f y ∧
      (∃ p₁ p₂, p = p₁ ++ x :: y :: p₂) ∧ p.head? = some s ∧ p.getLast? = some e ∧
      p.Nodup ∧ p.IsChain (OpenAdj ω) ∧
      p.IsChain (fun v v' => killedPotential ω (cubeSites ω z b) f v' <
        killedPotential ω (cubeSites ω z b) f v) ∧
      (∀ v ∈ p, v ∈ infiniteCluster ω) ∧
      0 < laplacian ω (killedPotential ω (cubeSites ω z b) f) s ∧
      laplacian ω (killedPotential ω (cubeSites ω z b) f) e < 0 ∧
      (s ∈ latticeCube z n ∨ s ∉ latticeCube z b) ∧ (e ∈ latticeCube z n ∨ e ∉ latticeCube z b) ∧
      ∀ v v', (v, v') ∈ pathArcs p →
        annulusMax ω z ((n + b) / 2) b (killedPotential ω (cubeSites ω z b) f) /
            (8 * d * (2 * b + 1) ^ (2 * d)) ≤
          killedPotential ω (cubeSites ω z b) f v - killedPotential ω (cubeSites ω z b) f v' := by
  set w := killedPotential ω (cubeSites ω z b) f with hw
  set t := n + (b - n) / 4 with ht
  set r := (n + b) / 2 with hr
  set A := annulusMax ω z r b w with hA
  have hnt : n ≤ t := Nat.le_add_right n _
  have htr : t ≤ r := by omega
  have hrb : r < b := by omega
  have htr' : t + 2 * (P + 1) ≤ r := by omega
  have hnt' : n + 2 * (P + 1) < t := by omega
  obtain ⟨x, y, p, s, e, hxy, hxQ, hyQ, hdrop, hsplit, hs, he, hnodup, hopen, hdec, hpV, hLs, hLe,
    hsS, heS, hcur⟩ := exists_heavy_path_killedPotential_of_fail hd ha hg hasym hS hf hneutral hu
      hu0 (fun x hx => latticeCube_mono hnt (hSn x hx)) hy₀ (latticeCube_mono hnt hy₀n) htr hrb
      (htr'.trans hrb.le) hδ₀ hδ hfail hT
  rw [← hw, ← hA] at hdrop hcur
  have hApos : 0 ≤ A := Real.iSup_nonneg fun _ => abs_nonneg _
  have hLb : ((2 * (t + 2 * (P + 1)) + 1 : ℕ) : ℝ) ≤ 2 * b + 1 := by
    have : 2 * (t + 2 * (P + 1)) + 1 ≤ 2 * b + 1 := by omega
    exact_mod_cast this
  push_cast at hLb
  have hL₀ : (0 : ℝ) < (2 * (t + 2 * (P + 1)) + 1) ^ d := by positivity
  have hLpow : ((2 * (t + 2 * (P + 1)) + 1) : ℝ) ^ d ≤ (2 * b + 1) ^ d :=
    pow_le_pow_left₀ (by positivity) hLb d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hloc : ∀ v ∈ shellNeighbourhood z t (2 * (P + 1)),
      v ∈ latticeCube z r ∧ v ∉ latticeCube z n := fun v hv =>
    ⟨latticeCube_mono htr' (shellNeighbourhood_subset_latticeCube z t _ hv),
      notMem_latticeCube_of_mem_shellNeighbourhood hv hnt'⟩
  have hSQ : ∀ v, v ∈ S ∨ v ∉ latticeCube z b → v ∈ latticeCube z n ∨ v ∉ latticeCube z b :=
    fun v hv => hv.imp_left (hSn v)
  refine ⟨x, y, p, s, e, hxy, hxQ, hyQ, (hloc x hxQ).1, (hloc x hxQ).2, (hloc y hyQ).1,
    (hloc y hyQ).2, le_trans ?_ hdrop, hsplit, hs, he, hnodup, hopen, hdec, hpV, hLs, hLe,
    hSQ s hsS, hSQ e heS, fun v v' hvv' => le_trans ?_ (hcur v v' hvv')⟩
  · exact div_le_div_of_nonneg_left hApos (by positivity) (by linarith)
  · refine div_le_div_of_nonneg_left hApos (by positivity) ?_
    rw [pow_mul', sq, ← mul_assoc]
    gcongr

end Layer

end SandpileBall
