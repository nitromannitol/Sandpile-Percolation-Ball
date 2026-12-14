import SandpilePercolationBall.Combinatorics.ThinExtensionGrowth
import SandpilePercolationBall.LocalDensity.SplittingProjection

/-!
# Confinement of the components of a row of cubes

Tiles of side `l` are indexed by `ℤ^d`, `d ≥ 2`. Let `Y` be a row of tile indices (they agree in
every coordinate but the first) at mutual distance at least `100 D₀ M` in the first coordinate,
and mark the index cubes `Q_M(y)`, `y ∈ Y`, as allowed tiles. Let `w` vanish outside a finite
set of sites of the infinite cluster, with `L w ≠ 0` only on tiles of the cubes. If (perim)
holds at every `y ∈ Y` with threshold `M`, constants `C₁ > 0`, `C₂ ≥ 0` and range factor
`C_* ≥ 2`, and `D₀` is large (`9 C₂ < 2 c₀^d D₀` with `c₀ = 2 / (C₁ 3^d)`), then the component of
the marked tiles containing `y` stays in `Q_{6 D₀ M}(y)` (`markedComponent_subset_boxFinsetAt`).
In particular it contains no other cube.

## Proof

Write `t = D₀ M` and let `Γ` be the component of `y₀`, which escapes `Q_{6t}(y₀)`. Let `J` be the
set of centres of the row lying in `Γ`. From each `y ∈ J` a chain in `Γ` reaches sup distance
`6t` (for `y ≠ y₀` it reaches `y₀`, at distance `≥ 100t`), so `Γ` contains a tile `x_y` at sup
distance between `6t` and `6t + 1` from `y`. It is far from all cubes, hence a nonzero tile, and
`L w` vanishes on the tiles of `Q_{4t}(x_y)`. The growth of thin extensions with radii
`2t ≤ r ≤ 4t` (first line of (perim) at the root `y`) gives at least `((t + 1) c₀)^d` nonzero
tiles of `Γ` in `Q_{4t}(x_y)`. Projecting these along the second coordinate gives
`2 #J ((t + 1) c₀)^d ≤ (8t + 1) N` for the filled thickening of `Γ` with `N` boundary bonds,
since the slabs about the `x_y` are disjoint in the first coordinate. The second line of (perim)
at the root `y₀` gives `N ≤ C₂ #J M^(d-1)`, and `D₀` large contradicts these two bounds.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-- The arithmetic of the confinement: with `t = D₀ M` and `9 C₂ < 2 c₀^(e+1) D₀`,
`(8t + 1) C₂ M^e < 2 ((t + 1) c₀)^(e+1)`. -/
private theorem confine_arith_split {e : ℕ} (he : 1 ≤ e) {c₀ C₂ : ℝ} (hc₀ : 0 < c₀)
    (hC₂ : 0 ≤ C₂) {D₀ M t : ℕ} (hD₀1 : 1 ≤ D₀) (hM : 1 ≤ M) (ht : t = D₀ * M)
    (hD₀ : 9 * C₂ < 2 * c₀ ^ (e + 1) * D₀) :
    (8 * (t : ℝ) + 1) * C₂ * (M : ℝ) ^ e < 2 * (((t : ℝ) + 1) * c₀) ^ (e + 1) := by
  have hD : (1 : ℝ) ≤ D₀ := by exact_mod_cast hD₀1
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have htr : (t : ℝ) = D₀ * M := by rw [ht]; push_cast; ring
  have ht1 : (1 : ℝ) ≤ t := by rw [htr]; nlinarith
  have hDe : (D₀ : ℝ) ≤ (D₀ : ℝ) ^ e := le_self_pow₀ hD (by omega)
  calc (8 * (t : ℝ) + 1) * C₂ * (M : ℝ) ^ e ≤ (9 * t) * C₂ * (M : ℝ) ^ e := by
        gcongr
        linarith
    _ = t * M ^ e * (9 * C₂) := by ring
    _ < t * M ^ e * (2 * c₀ ^ (e + 1) * D₀ ^ e) := by
        have h1 : 9 * C₂ < 2 * c₀ ^ (e + 1) * D₀ ^ e :=
          hD₀.trans_le (by gcongr)
        exact mul_lt_mul_of_pos_left h1 (by positivity)
    _ = 2 * ((t : ℝ) * c₀) ^ (e + 1) := by rw [htr]; ring
    _ ≤ 2 * (((t : ℝ) + 1) * c₀) ^ (e + 1) := by gcongr; linarith

variable {ω : Config d} {l : ℕ} {w : Site d → ℝ} {S : Finset (Site d)}

/-- **Confinement of the components** (the splitting step of G5.2). Let `d ≥ 2`, let `w` vanish
outside a finite set `S` of sites of the infinite cluster, and let `Y` be tile indices on a row
(agreeing in every coordinate but the first) at mutual distance at least `100 D₀ M` in the first
coordinate, `M ≥ 1`, `D₀ ≥ 1`, with `L w ≠ 0` only on tiles of the cubes `Q_M(y)`, `y ∈ Y`.
Suppose (perim) holds at every `y ∈ Y` with threshold `M`, constants `C₁ > 0`, `C₂ ≥ 0`, range
factor `C_* ≥ 2`, and `9 C₂ < 2 (2 / (C₁ 3^d))^d D₀`. Then the component of `y₀ ∈ Y` among the
marked tiles (nonzero tiles of `w` and all tiles of the cubes) lies in `Q_{6 D₀ M}(y₀)`. -/
theorem markedComponent_subset_boxFinsetAt (hd : 2 ≤ d)
    (hSV : (S : Set (Site d)) ⊆ infiniteCluster ω) (hS : ∀ y ∉ S, w y = 0)
    {Y : Finset (Site d)} {M D₀ : ℕ} (hM : 1 ≤ M) (hD₀1 : 1 ≤ D₀)
    {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar)
    (hD₀ : 9 * C₂ < 2 * (2 / (C₁ * 3 ^ d)) ^ d * D₀)
    (hrow : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i)
    (hgap : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      ((100 * (D₀ * M) : ℕ) : ℤ) ≤ |y ⟨0, by omega⟩ - y' ⟨0, by omega⟩|)
    (hA : ∀ v, laplacian ω w v ≠ 0 → tileIndex l v ∈ cubeTiles Y M)
    (hP : ∀ y ∈ Y, PerimAt ω l y M C₁ C₂ Cstar) {y₀ : Site d} (hy₀ : y₀ ∈ Y) :
    markedComponent l w S (cubeTiles Y M) y₀ ⊆ boxFinsetAt y₀ (6 * (D₀ * M)) := by
  set t := D₀ * M with ht
  set A := cubeTiles Y M with hAdef
  set Γ := markedComponent l w S A y₀ with hΓdef
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  have htM : M ≤ t := Nat.le_mul_of_pos_left M hD₀1
  have ht1 : 1 ≤ t := hM.trans htM
  intro b hb
  by_contra hbox
  have hcube : ∀ y ∈ Y, y ∈ A := fun y hy => mem_cubeTiles.2 ⟨y, hy, fun i => by simp⟩
  have hy₀Γ : y₀ ∈ Γ := self_mem_componentFor (subset_markedTiles (hcube y₀ hy₀))
  have hΓc : IsConnectedFor (supAdj 2) Γ := isConnectedFor_componentFor fun _ _ h => h.symm
  set J := {y ∈ Y | y ∈ Γ} with hJ
  have hy₀J : y₀ ∈ J := mem_filter.2 ⟨hy₀, hy₀Γ⟩
  -- Points near the layer at distance `6t` from a centre are far from all cubes.
  have hfar : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ x v : Site d, (∃ i, ((6 * t : ℕ) : ℤ) ≤ |x i - y i|) →
      (∀ i, |x i - y i| ≤ ((6 * t : ℕ) : ℤ) + 1) → (∀ i, |v i - x i| ≤ ((4 * t : ℕ) : ℤ)) →
      ¬∀ i, |v i - y' i| ≤ (M : ℤ) := by
    intro y hy y' hy' x v hxfar hxnear hv hvy'
    by_cases hyy : y = y'
    · subst hyy
      obtain ⟨i, hi⟩ := hxfar
      have h₁ := hv i
      have h₂ := hvy' i
      have h₃ := abs_sub_le (x i) (v i) (y i)
      rw [abs_sub_comm] at h₁
      push_cast at hi h₁
      have : (M : ℤ) ≤ t := by exact_mod_cast htM
      linarith
    · have h₀ := hgap y hy y' hy' hyy
      have h₁ := hv i₀
      have h₂ := hvy' i₀
      have h₃ := hxnear i₀
      have h₄ := abs_sub_le (y i₀) (x i₀) (y' i₀)
      have h₅ := abs_sub_le (x i₀) (v i₀) (y' i₀)
      rw [abs_sub_comm] at h₁ h₃
      push_cast at h₀ h₁ h₃
      have : (M : ℤ) ≤ t := by exact_mod_cast htM
      linarith
  -- Each centre of `Γ` has a point of `Γ` in the layer at distance `6t`.
  have hlayer : ∀ y ∈ J, ∃ x ∈ Γ, (∃ i, ((6 * t : ℕ) : ℤ) ≤ |x i - y i|) ∧
      ∀ i, |x i - y i| ≤ ((6 * t : ℕ) : ℤ) + 1 := by
    intro y hyJ
    obtain ⟨hyY, hyΓ⟩ := mem_filter.1 hyJ
    have hfarpt : ∃ b' ∈ Γ, ∃ i, ((6 * t : ℕ) : ℤ) ≤ |b' i - y i| := by
      by_cases hyy : y = y₀
      · rw [hyy]
        refine ⟨b, hb, ?_⟩
        by_contra h
        push Not at h
        exact hbox (mem_boxFinsetAt.2 fun i => (h i).le)
      · refine ⟨y₀, hy₀Γ, i₀, ?_⟩
        have h₀ := hgap y₀ hy₀ y hyY (Ne.symm hyy)
        push_cast at h₀ ⊢
        linarith
    obtain ⟨b', hb', hR⟩ := hfarpt
    exact hΓc.exists_mem_layer hyΓ hb' (by omega) hR
  choose! x hxΓ hxfar hxnear using hlayer
  have hxNZ : ∀ y ∈ J, x y ∈ nonzeroTiles l w S := by
    intro y hyJ
    rcases mem_nonzeroTiles_or_of_mem_markedTiles (componentFor_subset (hxΓ y hyJ)) with h | h
    · exact h
    · obtain ⟨y', hy', hy'x⟩ := mem_cubeTiles.1 h
      exact absurd hy'x (hfar y (mem_filter.1 hyJ).1 y' hy' (x y) (x y) (hxfar y hyJ)
        (hxnear y hyJ) fun i => by simp)
  have hfree : ∀ y ∈ J, ∀ v, tileIndex l v ∈ boxFinsetAt (x y) (4 * t) →
      laplacian ω w v = 0 := by
    intro y hyJ v hv
    by_contra hL
    obtain ⟨y', hy', hy'v⟩ := mem_cubeTiles.1 (hA v hL)
    exact hfar y (mem_filter.1 hyJ).1 y' hy' (x y) (tileIndex l v) (hxfar y hyJ) (hxnear y hyJ)
      (mem_boxFinsetAt.1 hv) hy'v
  set c₀ : ℝ := 2 / (C₁ * 3 ^ d) with hc₀
  -- Growth of thin extensions about each `x y`.
  have hgrowth : ∀ y ∈ J, (((t + 1 : ℕ) : ℝ) * c₀) ^ d ≤
      #(chainComponent l w S (x y) (4 * t)) := by
    intro y hyJ
    refine pow_le_card_chainComponent hd hSV hS (hxNZ y hyJ) (r₁ := 2 * t) (by omega)
      (hfree y hyJ) (hP y (mem_filter.1 hyJ).1).lineOne hC₁ (by linarith) (by omega)
      (fun i => ?_) (t + 1) (by omega)
    have h₁ : ((|x y i - y i| : ℤ) : ℝ) ≤ 6 * (t : ℝ) + 1 := by
      have := hxnear y hyJ i
      push_cast at this
      exact_mod_cast this
    have h₂ : ((2 * t : ℕ) : ℝ) + 1 = 2 * (t : ℝ) + 1 := by push_cast; ring
    calc ((|x y i - y i| : ℤ) : ℝ) ≤ 2 * (2 * (((2 * t : ℕ) : ℝ) + 1)) := by
          rw [h₂]
          linarith
      _ ≤ Cstar * (2 * (((2 * t : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hCstar (by positivity)
  -- The chains lie in `Γ`.
  have hTΓ : ∀ y ∈ J, chainComponent l w S (x y) (4 * t) ⊆ Γ := by
    intro y hyJ a ha
    have hNZ : nonzeroTiles l w S ⊆ markedTiles l w S A := nonzeroTiles_subset_markedTiles A
    have hmem : ∀ c ∈ chainComponent l w S (x y) (4 * t), c ∈ markedTiles l w S A :=
      fun c hc => hNZ (mem_inter.1 (chainComponent_subset hc)).1
    have hconn := isConnectedFor_chainComponent (x y) (self_mem_chainComponent (hxNZ y hyJ)) a ha
    exact mem_componentFor.2 ⟨hmem a ha, (mem_componentFor.1 (hxΓ y hyJ)).2.trans
      (Relation.ReflTransGen.mono (fun c c' h => ⟨hmem c h.1, hmem c' h.2.1, h.2.2⟩) _ _ hconn)⟩
  set F := filledThickening Γ with hF
  -- Transverse exits.
  have hproj := two_mul_sum_card_le_mul_card_edgeBoundary hd (J := J)
    (T := fun y => chainComponent l w S (x y) (4 * t)) (c := x) (h := 4 * t) (F := F)
    (fun y hy => (hTΓ y hy).trans (subset_filledThickening Γ))
    (fun y _ _ ha => mem_boxFinsetAt_of_mem_chainComponent ha)
    (fun y hy y' hy' hne => by
      have h₀ := hgap y (mem_filter.1 hy).1 y' (mem_filter.1 hy').1 hne
      have h₁ := hxnear y hy i₀
      have h₂ := hxnear y' hy' i₀
      have h₃ := abs_sub_le (y i₀) (x y i₀) (y' i₀)
      have h₄ := abs_sub_le (x y i₀) (x y' i₀) (y' i₀)
      rw [abs_sub_comm] at h₁
      push_cast at h₀ h₁ h₂ ⊢
      linarith)
  -- The second line of (perim) at `y₀`.
  obtain ⟨i₁, hi₁⟩ := hxfar y₀ hy₀J
  have hFconn := isConnectedFor_supAdj_filledThickening (by omega) hΓc
  have hNlow := hFconn.two_mul_abs_sub_add_one_le hd (subset_filledThickening Γ (hxΓ y₀ hy₀J))
    (subset_filledThickening Γ hy₀Γ) i₁
  have hMN : M ≤ #(edgeBoundary F) := by
    have h : (M : ℤ) ≤ #(edgeBoundary F) := by
      have : (M : ℤ) ≤ t := by exact_mod_cast htM
      push_cast at hi₁
      linarith
    exact_mod_cast h
  have hline := (hP y₀ hy₀).lineTwo w S Y M y₀ hSV hS hM hrow
    (fun y hy y' hy' hne => ⟨i₀, by
      have h₀ := hgap y hy y' hy' hne
      have : (M : ℤ) ≤ t := by exact_mod_cast htM
      push_cast at h₀ ⊢
      linarith⟩) hA hMN
    ⟨y₀, hy₀Γ, fun i => by
      simp only [sub_self, abs_zero, Int.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)⟩
  -- Combine.
  have hJpos : (0 : ℝ) < #J := by exact_mod_cast card_pos.2 ⟨y₀, hy₀J⟩
  have hsum : (#J : ℝ) * (((t + 1 : ℕ) : ℝ) * c₀) ^ d ≤
      ∑ y ∈ J, (#(chainComponent l w S (x y) (4 * t)) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hgrowth
  have hproj' : 2 * ∑ y ∈ J, (#(chainComponent l w S (x y) (4 * t)) : ℝ) ≤
      (8 * (t : ℝ) + 1) * #(edgeBoundary F) := by
    have h : ((2 * ∑ y ∈ J, #(chainComponent l w S (x y) (4 * t)) : ℕ) : ℝ) ≤
        (((2 * (4 * t) + 1) * #(edgeBoundary F) : ℕ) : ℝ) := by exact_mod_cast hproj
    push_cast at h
    linarith
  have hkey : (#J : ℝ) * (2 * (((t + 1 : ℕ) : ℝ) * c₀) ^ d) ≤
      (#J : ℝ) * ((8 * (t : ℝ) + 1) * C₂ * (M : ℝ) ^ (d - 1)) := by
    have h₁ := mul_le_mul_of_nonneg_left hline (by positivity : (0 : ℝ) ≤ 8 * (t : ℝ) + 1)
    nlinarith
  have hkey' := le_of_mul_le_mul_left hkey hJpos
  have harith := confine_arith_split (e := d - 1) (c₀ := c₀) (by omega) (by positivity) hC₂ hD₀1
    hM ht
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ d)]; exact hD₀)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at harith
  push_cast at hkey'
  linarith

end SandpileBall
