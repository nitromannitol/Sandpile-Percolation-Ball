import SandpilePercolationBall.Combinatorics.ThinExtensionDefs
import SandpilePercolationBall.Combinatorics.ThinExtensionGeometry
import SandpilePercolationBall.Combinatorics.Isoperimetry

/-!
# Cutting off thin extensions: one radius

Tiles of side `l` are indexed by `ℤ^d`. Let `w` be a real function vanishing outside a finite set
`S` of sites of the infinite cluster, and let `x` be a nonzero tile of `w`. For a radius `r`, the
*chain component* `K_r = chainComponent l w S x r` is the set of nonzero tiles joined to `x` by
chains of nonzero tiles with gaps at most two (sup-distance adjacency of range two) inside the
index cube `Q_r(x)`; write `W_r = #K_r`. These counts are nondecreasing in `r`.

Suppose that `L w` vanishes on the tiles of `Q_r(x)`. Restrict `w` to the tiles of `K_r` and
extend by zero (`chainRestrict`). At a site whose tile lies in `Q_{r-1}(x)`, the values seen by
the Laplacian are all included or all excluded, since their tiles are nonzero tiles of `Q_r(x)`
at mutual sup distance at most two; hence the new poles lie in tiles of the layers `r, r + 1`
(`poleTiles_chainRestrict`). Each pole is at or next to a tile of `K_r` in the layers `r - 1, r`,
so the number `b₀` of pole tiles is at most `3^d (W_r - W_{r-2})`
(`card_poleTiles_chainRestrict_le`).

Mark the nonzero tiles of the restriction and the pole tiles, and let `C` be the component of
`x`. By the maximum principle `C` contains a pole tile, so the number `N` of boundary bonds of the
filled thickening `F` of `C` is at least `2 (r + 1)`. Since `F` stays in `Q_{r+2}(x)`, all pole
tiles of `C` lie within sup distance three of a boundary bond. The first line of (perim) gives
`N ≤ C₁ b₀`, and lattice isoperimetry gives `2d W_r^(1 - 1/d) ≤ 2d |F|^(1 - 1/d) ≤ N`. Hence
`2d W_r^(1 - 1/d) ≤ C₁ 3^d (W_r - W_{r-2})` (`two_mul_rpow_card_chainComponent_le`).

## Main definitions

* `chainComponent l w S x r`: the chain component `K_r(x)`.
* `chainRestrict l w S x r`: the restriction of `w` to the tiles of `K_r(x)`.
* `poleTiles ω l u S`: the tiles of the sites near `S` where `L u ≠ 0`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Chain components -/

section Chain

variable {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)} {x : Site d} {r r' : ℕ}

/-- The chain component `K_r(x)`: the nonzero tiles joined to `x` by chains of nonzero tiles with
gaps at most two (sup-distance adjacency of range two) inside the index cube of sup radius `r`
about `x`. Its cardinality is `W_r`. -/
noncomputable def chainComponent (l : ℕ) (w : Site d → ℝ) (S : Finset (Site d)) (x : Site d)
    (r : ℕ) : Finset (Site d) :=
  componentFor (supAdj 2) (nonzeroTiles l w S ∩ boxFinsetAt x r) x

theorem chainComponent_subset :
    chainComponent l w S x r ⊆ nonzeroTiles l w S ∩ boxFinsetAt x r :=
  componentFor_subset

theorem mem_boxFinsetAt_of_mem_chainComponent {a : Site d}
    (ha : a ∈ chainComponent l w S x r) : a ∈ boxFinsetAt x r :=
  (mem_inter.1 (chainComponent_subset ha)).2

theorem self_mem_chainComponent (hx : x ∈ nonzeroTiles l w S) :
    x ∈ chainComponent l w S x r :=
  self_mem_componentFor (mem_inter.2 ⟨hx, mem_boxFinsetAt.2 fun i => by simp⟩)

/-- The chain components increase with the radius. -/
theorem chainComponent_mono (h : r ≤ r') :
    chainComponent l w S x r ⊆ chainComponent l w S x r' :=
  componentFor_mono (inter_subset_inter (Subset.refl _) fun _ hy =>
    mem_boxFinsetAt.2 fun i => (mem_boxFinsetAt.1 hy i).trans (by exact_mod_cast h)) x

/-- Chain components are closed: a nonzero tile of the cube within sup distance two of a tile of
the chain component belongs to it. -/
theorem mem_chainComponent_of_abs_sub_le {a b : Site d} (ha : a ∈ chainComponent l w S x r)
    (hb : b ∈ nonzeroTiles l w S) (hbx : b ∈ boxFinsetAt x r) (hab : ∀ i, |a i - b i| ≤ 2) :
    b ∈ chainComponent l w S x r := by
  by_cases h : a = b
  · exact h ▸ ha
  · exact mem_componentFor_of_rel ha (mem_inter.2 ⟨hb, hbx⟩)
      ⟨h, fun i => by exact_mod_cast hab i⟩

theorem isConnectedFor_chainComponent :
    IsConnectedFor (supAdj 2) (chainComponent l w S x r) :=
  isConnectedFor_componentFor fun _ _ h => h.symm

/-- The restriction of `w` to the tiles of the chain component `K_r(x)`, extended by zero. -/
noncomputable def chainRestrict (l : ℕ) (w : Site d → ℝ) (S : Finset (Site d)) (x : Site d)
    (r : ℕ) : Site d → ℝ :=
  tileRestrict l ↑(chainComponent l w S x r) w

theorem chainRestrict_eq_zero_of_notMem (hS : ∀ y ∉ S, w y = 0) {y : Site d} (hy : y ∉ S) :
    chainRestrict l w S x r y = 0 := by
  by_cases h : tileIndex l y ∈ chainComponent l w S x r
  · rw [chainRestrict, tileRestrict_of_mem h, hS y hy]
  · exact tileRestrict_of_notMem h

end Chain

/-! ### Poles -/

section Poles

variable {ω : Config d} {l : ℕ} {S : Finset (Site d)}

open scoped Classical in
/-- The tiles of the sites within sup distance one of `S` at which `L u` does not vanish. -/
noncomputable def poleTiles (ω : Config d) (l : ℕ) (u : Site d → ℝ) (S : Finset (Site d)) :
    Finset (Site d) :=
  {y ∈ thicken S | laplacian ω u y ≠ 0}.image (tileIndex l)

theorem mem_poleTiles {u : Site d → ℝ} {τ : Site d} :
    τ ∈ poleTiles ω l u S ↔ ∃ y ∈ thicken S, laplacian ω u y ≠ 0 ∧ tileIndex l y = τ := by
  classical
  simp only [poleTiles, mem_image, mem_filter, and_assoc]

/-- A function vanishing outside `S` has vanishing Laplacian outside the thickening of `S`. -/
theorem laplacian_eq_zero_of_notMem_thicken {u : Site d → ℝ} (hu : ∀ y ∉ S, u y = 0)
    {y : Site d} (hy : y ∉ thicken S) : laplacian ω u y = 0 := by
  have h0 : ∀ v, (v = y ∨ OpenAdj ω y v) → u v = 0 := by
    intro v hv
    refine hu v fun hvS => hy (mem_thicken.2 ⟨v, hvS, fun i => ?_⟩)
    rcases hv with rfl | hv
    · simp
    · exact abs_sub_le_one_of_openAdj hv i
  rw [laplacian_congr (g := fun _ => (0 : ℝ)) (h0 y (.inl rfl)) fun v hv => h0 v (.inr hv),
    laplacian_const]

theorem tileIndex_mem_poleTiles {u : Site d → ℝ} (hu : ∀ y ∉ S, u y = 0) {y : Site d}
    (hy : laplacian ω u y ≠ 0) : tileIndex l y ∈ poleTiles ω l u S :=
  mem_poleTiles.2 ⟨y, by_contra fun h => hy (laplacian_eq_zero_of_notMem_thicken hu h), hy, rfl⟩

end Poles

/-! ### The poles of the restriction to a chain component -/

section ChainPoles

variable {ω : Config d} {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)} {x : Site d} {r : ℕ}

private theorem abs_tileIndex_sub_le_one_of_eq_or {y v : Site d} (hv : v = y ∨ OpenAdj ω y v)
    (i : Fin d) : |tileIndex l y i - tileIndex l v i| ≤ 1 := by
  rcases hv with rfl | hv
  · simp
  · exact abs_tileIndex_sub_le_one_of_openAdj hv l i

/-- At a site where the Laplacian of the restriction does not vanish, the site or one of its
open neighbours lies in a tile of the chain component. -/
theorem exists_tileIndex_mem_chainComponent {y : Site d}
    (hy : laplacian ω (chainRestrict l w S x r) y ≠ 0) :
    ∃ v, (v = y ∨ OpenAdj ω y v) ∧ tileIndex l v ∈ chainComponent l w S x r := by
  by_contra h
  push Not at h
  refine hy ?_
  rw [chainRestrict, laplacian_congr (g := fun _ => (0 : ℝ))
    (tileRestrict_of_notMem (h y (.inl rfl)))
    fun v hv => tileRestrict_of_notMem (h v (.inr hv)), laplacian_const]

/-- The restriction creates no pole more than one tile outside `Q_r(x)`. -/
theorem laplacian_chainRestrict_eq_zero_of_notMem {y : Site d}
    (hy : tileIndex l y ∉ boxFinsetAt x (r + 1)) :
    laplacian ω (chainRestrict l w S x r) y = 0 := by
  by_contra h
  obtain ⟨v, hv, hvK⟩ := exists_tileIndex_mem_chainComponent h
  refine hy (mem_boxFinsetAt.2 fun i => ?_)
  have h₁ := abs_tileIndex_sub_le_one_of_eq_or (l := l) hv i
  have h₂ := mem_boxFinsetAt.1 (mem_boxFinsetAt_of_mem_chainComponent hvK) i
  have h₃ := abs_sub_le (tileIndex l y i) (tileIndex l v i) (x i)
  push_cast
  linarith

/-- **No new poles inside.** If `L w` vanishes at a site whose tile lies in `Q_{r-1}(x)`, so
does the Laplacian of the restriction: all values seen there are included or all excluded. -/
theorem laplacian_chainRestrict_eq_zero_of_mem (hS : ∀ v ∉ S, w v = 0) (hr : 1 ≤ r)
    {y : Site d} (hfree : laplacian ω w y = 0) (hy : tileIndex l y ∈ boxFinsetAt x (r - 1)) :
    laplacian ω (chainRestrict l w S x r) y = 0 := by
  by_cases hex : ∃ v, (v = y ∨ OpenAdj ω y v) ∧ tileIndex l v ∈ chainComponent l w S x r
  · obtain ⟨v, hv, hvK⟩ := hex
    have hagree : ∀ v', (v' = y ∨ OpenAdj ω y v') → chainRestrict l w S x r v' = w v' := by
      intro v' hv'
      by_cases hv'K : tileIndex l v' ∈ chainComponent l w S x r
      · exact tileRestrict_of_mem hv'K
      · rw [chainRestrict, tileRestrict_of_notMem hv'K]
        by_contra hw
        have hw' : w v' ≠ 0 := Ne.symm hw
        have hv'S : v' ∈ S := by_contra fun h => hw' (hS v' h)
        refine hv'K (mem_chainComponent_of_abs_sub_le hvK
          (mem_nonzeroTiles.2 ⟨v', hv'S, hw', rfl⟩) (mem_boxFinsetAt.2 fun i => ?_) fun i => ?_)
        · have h₁ := abs_tileIndex_sub_le_one_of_eq_or (l := l) hv' i
          have h₂ := mem_boxFinsetAt.1 hy i
          have h₃ := abs_sub_le (tileIndex l v' i) (tileIndex l y i) (x i)
          rw [abs_sub_comm] at h₁
          push_cast [Nat.cast_sub hr] at h₂ ⊢
          linarith
        · have h₁ := abs_tileIndex_sub_le_one_of_eq_or (l := l) hv' i
          have h₂ := abs_tileIndex_sub_le_one_of_eq_or (l := l) hv i
          have h₃ := abs_sub_le (tileIndex l v i) (tileIndex l y i) (tileIndex l v' i)
          rw [abs_sub_comm] at h₂
          linarith
    rw [laplacian_congr (hagree y (.inl rfl)) fun v' hv' => hagree v' (.inr hv'), hfree]
  · by_contra h
    exact hex (exists_tileIndex_mem_chainComponent h)

/-- **The new poles lie in the layers `r, r + 1`.** If `L w` vanishes on the tiles of `Q_r(x)`,
every pole tile of the restriction to `K_r(x)` lies in `Q_{r+1}(x)` at sup distance at least `r`
from `x`. -/
theorem poleTiles_chainRestrict (hS : ∀ v ∉ S, w v = 0) (hr : 1 ≤ r)
    (hfree : ∀ y, tileIndex l y ∈ boxFinsetAt x r → laplacian ω w y = 0) {τ : Site d}
    (hτ : τ ∈ poleTiles ω l (chainRestrict l w S x r) S) :
    τ ∈ boxFinsetAt x (r + 1) ∧ ∃ i, (r : ℤ) ≤ |τ i - x i| := by
  obtain ⟨y, -, hy, rfl⟩ := mem_poleTiles.1 hτ
  refine ⟨by_contra fun h => hy (laplacian_chainRestrict_eq_zero_of_notMem h), ?_⟩
  by_contra h
  push Not at h
  have hbox : tileIndex l y ∈ boxFinsetAt x (r - 1) := mem_boxFinsetAt.2 fun i => by
    have := h i
    push_cast [Nat.cast_sub hr]
    linarith
  refine hy (laplacian_chainRestrict_eq_zero_of_mem hS hr (hfree y ?_) hbox)
  exact mem_boxFinsetAt.2 fun i => (mem_boxFinsetAt.1 hbox i).trans (by omega)

/-- **Counting the new poles.** If `L w` vanishes on the tiles of `Q_r(x)` with `r ≥ 2`, the
restriction to `K_r(x)` has at most `3^d (W_r - W_{r-2})` pole tiles. -/
theorem card_poleTiles_chainRestrict_le (hS : ∀ v ∉ S, w v = 0) (hr : 2 ≤ r)
    (hfree : ∀ y, tileIndex l y ∈ boxFinsetAt x r → laplacian ω w y = 0) :
    #(poleTiles ω l (chainRestrict l w S x r) S) ≤
      3 ^ d * (#(chainComponent l w S x r) - #(chainComponent l w S x (r - 2))) := by
  set K := chainComponent l w S x r
  set T := {a ∈ K | a ∉ boxFinsetAt x (r - 2)}
  have hsub : poleTiles ω l (chainRestrict l w S x r) S ⊆ thicken T := by
    intro τ hτ
    obtain ⟨-, i, hi⟩ := poleTiles_chainRestrict hS (by omega) hfree hτ
    obtain ⟨y, -, hy, rfl⟩ := mem_poleTiles.1 hτ
    obtain ⟨v, hv, hvK⟩ := exists_tileIndex_mem_chainComponent hy
    refine mem_thicken.2 ⟨tileIndex l v, mem_filter.2 ⟨hvK, fun hvb => ?_⟩,
      abs_tileIndex_sub_le_one_of_eq_or hv⟩
    have h₁ := abs_tileIndex_sub_le_one_of_eq_or (l := l) hv i
    have h₂ := mem_boxFinsetAt.1 hvb i
    have h₃ := abs_sub_le (tileIndex l y i) (tileIndex l v i) (x i)
    push_cast [Nat.cast_sub hr] at h₂
    linarith
  have hT : #T ≤ #K - #(chainComponent l w S x (r - 2)) := by
    have hK' : chainComponent l w S x (r - 2) ⊆ K := chainComponent_mono (by omega)
    rw [← card_sdiff_of_subset hK']
    refine card_le_card fun a ha => mem_sdiff.2 ⟨(mem_filter.1 ha).1, fun haK' => ?_⟩
    exact (mem_filter.1 ha).2 (mem_boxFinsetAt_of_mem_chainComponent haK')
  calc #(poleTiles ω l (chainRestrict l w S x r) S) ≤ #(thicken T) := card_le_card hsub
    _ ≤ 3 ^ d * #T := card_thicken_le T
    _ ≤ 3 ^ d * (#K - #(chainComponent l w S x (r - 2))) := by gcongr

end ChainPoles

/-! ### One radius of the growth argument -/

variable {ω : Config d} {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)} {x : Site d} {r : ℕ}

/-- **Thin extensions, one radius.** Let `d ≥ 2`, let `w` vanish outside a finite set `S` of
sites of the infinite cluster, let `x` be a nonzero tile of `w` and `r ≥ 2`, and suppose that
`L w` vanishes on the tiles of `Q_r(x)`. If the first line of (perim) holds at a root `ρ` with
threshold `n ≤ 2 (r + 1)` and range factor `C_* ≥ 0` such that `x` lies within sup distance
`2 C_* (r + 1)` of `ρ`, then `2d W_r^(1 - 1/d) ≤ C₁ 3^d (W_r - W_{r-2})`. -/
theorem two_mul_rpow_card_chainComponent_le (hd : 2 ≤ d)
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ y ∉ S, w y = 0)
    (hx : x ∈ nonzeroTiles l w S) (hr : 2 ≤ r)
    (hfree : ∀ y, tileIndex l y ∈ boxFinsetAt x r → laplacian ω w y = 0)
    {ρ : Site d} {n : ℕ} {C₁ Cstar : ℝ} (hP : PerimLineOne ω l ρ n C₁ Cstar) (hC₁ : 0 ≤ C₁)
    (hCstar : 0 ≤ Cstar) (hn : n ≤ 2 * (r + 1))
    (hρ : ∀ i, ((|x i - ρ i| : ℤ) : ℝ) ≤ Cstar * (2 * ((r : ℝ) + 1))) :
    2 * d * (#(chainComponent l w S x r) : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
      C₁ * 3 ^ d * ((#(chainComponent l w S x r) : ℝ) - #(chainComponent l w S x (r - 2))) := by
  classical
  set K := chainComponent l w S x r with hKdef
  set u := chainRestrict l w S x r with hudef
  set P := poleTiles ω l u S with hPdef
  set Γ := markedComponent l u S P x with hΓdef
  set F := filledThickening Γ with hFdef
  have hu0 : ∀ y ∉ S, u y = 0 := fun y hy => chainRestrict_eq_zero_of_notMem hS hy
  have hpoles : ∀ y, laplacian ω u y ≠ 0 → tileIndex l y ∈ P :=
    fun y hy => tileIndex_mem_poleTiles hu0 hy
  have hxK : x ∈ K := self_mem_chainComponent hx
  have hKmark : K ⊆ markedTiles l u S P := by
    intro a ha
    obtain ⟨y, -, hwy, rfl⟩ := mem_nonzeroTiles.1 (mem_inter.1 (chainComponent_subset ha)).1
    refine tileIndex_mem_markedTiles hu0 ?_
    rw [hudef, chainRestrict, tileRestrict_of_mem ha]
    exact hwy
  have hKΓ : K ⊆ Γ := by
    intro a ha
    have hconn := isConnectedFor_chainComponent (l := l) (w := w) (S := S) (x := x) (r := r)
      x hxK a ha
    exact mem_componentFor.2 ⟨hKmark ha,
      Relation.ReflTransGen.mono (fun b c h => ⟨hKmark h.1, hKmark h.2.1, h.2.2⟩) _ _ hconn⟩
  have hxΓ : x ∈ Γ := hKΓ hxK
  have hPloc : ∀ τ ∈ P, τ ∈ boxFinsetAt x (r + 1) ∧ ∃ i, (r : ℤ) ≤ |τ i - x i| :=
    fun τ hτ => poleTiles_chainRestrict hS (by omega) hfree hτ
  have hΓbox : Γ ⊆ boxFinsetAt x (r + 1) := by
    intro a ha
    rcases mem_markedTiles.1 (componentFor_subset ha) with ⟨y, -, huy, rfl⟩ | haP
    · have hyK : tileIndex l y ∈ K := by
        by_contra h
        exact huy (tileRestrict_of_notMem h)
      have h := mem_boxFinsetAt.1 (mem_boxFinsetAt_of_mem_chainComponent hyK)
      exact mem_boxFinsetAt.2 fun i => (h i).trans (by push_cast; linarith)
    · exact (hPloc a haP).1
  have hFbox : F ⊆ boxFinsetAt x (r + 1 + 1) :=
    filledThickening_subset_boxFinsetAt (thicken_subset_boxFinsetAt hΓbox)
  have hΓconn : IsConnectedFor (supAdj 2) Γ := isConnectedFor_componentFor fun _ _ h => h.symm
  have hFconn := isConnectedFor_supAdj_filledThickening (by omega) hΓconn
  -- By the maximum principle, the component of `x` contains a pole tile.
  obtain ⟨σ, hσΓ, hσP⟩ : ∃ σ ∈ Γ, σ ∈ P := by
    obtain ⟨y₀, -, hwy₀, hy₀x⟩ := mem_nonzeroTiles.1 hx
    refine exists_mem_allowed_of_tileRestrict_ne_zero hSV hu0 hpoles fun h0 => hwy₀ ?_
    have h1 := congrFun h0 y₀
    rw [tileRestrict_of_mem (by rw [hy₀x]; exact hxΓ), Pi.zero_apply, hudef, chainRestrict,
      tileRestrict_of_mem (by rw [hy₀x]; exact hxK)] at h1
    exact h1
  obtain ⟨-, i₀, hi₀⟩ := hPloc σ hσP
  have hN : 2 * (r + 1) ≤ #(edgeBoundary F) := by
    have h := hFconn.two_mul_abs_sub_add_one_le hd (subset_filledThickening Γ hσΓ)
      (subset_filledThickening Γ hxΓ) i₀
    have h' : ((2 * (r + 1) : ℕ) : ℤ) ≤ #(edgeBoundary F) := by
      push_cast
      linarith
    exact_mod_cast h'
  have hNreal : 2 * ((r : ℝ) + 1) ≤ #(edgeBoundary F) := by exact_mod_cast hN
  -- Every pole tile of the component is within three steps of the boundary.
  have hnear : ∀ a ∈ Γ, a ∈ P → ∃ b ∈ edgeBoundary F, ∀ i, |a i - b.1 i| ≤ 5 := by
    intro a haΓ haP
    obtain ⟨-, i, hi⟩ := hPloc a haP
    have haF : a ∈ F := subset_filledThickening Γ haΓ
    have hfar : ∀ z : Site d, (r : ℤ) + 3 ≤ |z i - x i| → z ∉ F := fun z hz hzF => by
      have := mem_boxFinsetAt.1 (hFbox hzF) i
      push_cast at this
      linarith
    have hcoord : ∀ s : ℤ, (a + s • unitVec i) i = a i + s := fun s => by
      simp [unitVec]
    have hcoord' : ∀ s : ℤ, (a - s • unitVec i) i = a i - s := fun s => by
      simp [unitVec]
    rcases le_abs'.1 hi with hneg | hpos
    · obtain ⟨b, hb, hab⟩ := exists_mem_edgeBoundary_of_sub_notMem haF i 3 (hfar _ (by
        rw [hcoord', abs_of_neg (by push_cast; linarith)]
        push_cast
        linarith))
      exact ⟨b, hb, fun j => by rw [abs_sub_comm]; exact (hab j).trans (by norm_num)⟩
    · obtain ⟨b, hb, hab⟩ := exists_mem_edgeBoundary_of_add_notMem haF i 3 (hfar _ (by
        rw [hcoord, abs_of_pos (by push_cast; linarith)]
        push_cast
        linarith))
      exact ⟨b, hb, fun j => by rw [abs_sub_comm]; exact (hab j).trans (by norm_num)⟩
  have hperim := hP u S P x hSV hu0 hpoles (hn.trans hN)
    ⟨x, hxΓ, fun i => (hρ i).trans (mul_le_mul_of_nonneg_left hNreal hCstar)⟩ hnear
  have hfilter : #{a ∈ Γ | a ∈ P} ≤ #P := card_le_card fun a ha => (mem_filter.1 ha).2
  have hPcard := card_poleTiles_chainRestrict_le hS hr hfree
  have hK'K : #(chainComponent l w S x (r - 2)) ≤ #K :=
    card_le_card (chainComponent_mono (by omega))
  have hiso : 2 * d * (#F : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ #(edgeBoundary F) :=
    card_pow_filledThickening_le hd Γ
  have hKF : (#K : ℝ) ≤ #F := by
    exact_mod_cast card_le_card (hKΓ.trans (subset_filledThickening Γ))
  have hexp : 0 ≤ 1 - 1 / (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    rw [sub_nonneg, div_le_one (by linarith)]
    exact h1
  have hPreal : (#P : ℝ) ≤ 3 ^ d * ((#K : ℝ) - #(chainComponent l w S x (r - 2))) := by
    have h : ((#P : ℕ) : ℝ) ≤ ((3 ^ d * (#K - #(chainComponent l w S x (r - 2))) : ℕ) : ℝ) := by
      exact_mod_cast hPcard
    rw [Nat.cast_mul, Nat.cast_sub hK'K, Nat.cast_pow] at h
    push_cast at h
    exact h
  calc 2 * d * (#K : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ 2 * d * (#F : ℝ) ^ (1 - 1 / (d : ℝ)) := by
        gcongr
    _ ≤ #(edgeBoundary F) := hiso
    _ ≤ C₁ * #{a ∈ Γ | a ∈ P} := hperim
    _ ≤ C₁ * #P := by gcongr
    _ ≤ C₁ * (3 ^ d * ((#K : ℝ) - #(chainComponent l w S x (r - 2)))) := by gcongr
    _ = _ := by ring

end SandpileBall
