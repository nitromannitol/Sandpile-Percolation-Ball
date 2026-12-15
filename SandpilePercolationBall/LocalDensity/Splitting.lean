import SandpilePercolationBall.LocalDensity.SplittingConfine
import SandpilePercolationBall.LocalDensity.Interface

/-!
# Splitting a compact potential along a row

A form of Proposition 3.5. Fix the tile side `l ≥ 1`, the constants `C₁ > 0`, `C₂ ≥ 0` of
Definition 4.16 and a range factor `C_* ≥ 2`. For `m ≥ 1` the set `S_z = V ∩ Q_{m+1}(z)` lies in
the cube of tile indices of radius `M = ⌈(m + 1) / l⌉ + 1` about the tile of `z` (`splitRadius`).
Choose `D₀` large (`splitFactor`, with `9 C₂ < 2 (2 / (C₁ 3^d))^d D₀`), `A = 6 D₀ (2l + 1) + l`
(`splitA`) and `K = 200 D₀ (l + 1) + 4l + 17` (`splitK`). Then `4 (A + 4) < K`, and centers at
spacing `K m` have tiles at index distance at least `100 D₀ M`.
`split_of_perimAt`: let `Z` be a row of centers at spacing `K m` such that `PerimAt`, a form of
the event of Definition 4.16, holds at the tile of every `z ∈ Z` with threshold `M`. Let `f` be an
integer charge on `⋃ S_z` with a compact potential `w`, so `-Δ w = f`. Let `𝒞` be the set of tiles
integer charge on `⋃ S_z` with a compact potential `w`, so `-Δ w = f`. Let `𝒞` be the set of tiles
of the cubes. By `markedComponent_subset_boxFinsetAt` the component `Γ_z` of `𝒴(w, 𝒞)` that
contains the tile of `z` stays within index distance `6 D₀ M`, so `w_z = w · 1_{tiles of Γ_z}` is
supported in `Q_{Am}(z)`. Since `Γ_z` contains the cube of `z` and meets no other cube,
`-Δ w_z = f|_{S_z}`. Hence `f|_{S_z}` lies in `localLattice ω z m A`.

`goodRowEvent` is the event `E_m(0)`: `m ≥ 1` and `PerimAt` holds at the tile of the origin for
every shift of the tiling. The tiling shifted by `s` is the standard tiling of `shiftConfig s ω`,
in which the origin is the site `-s`. Then `shiftConfig z ω ∈ E_m(0)` gives `PerimAt` at the tile
of `z` (`perimAt_of_shiftConfig_mem_goodRowEvent`), and the splitting holds on every row where
these events hold (`split_goodRowEvent`). This is the field `split` of `RowProperty`.
-/

namespace SandpileBall

open Finset

variable {d : ℕ}

/-! ### Constants -/

/-- The radius `M = ⌈(m + 1) / l⌉ + 1`, in index units, of the cube of tiles that contains
`Q_{m+1}(z)`, about the tile of `z`. -/
def splitRadius (l m : ℕ) : ℕ := (m + l) / l + 1

/-- The factor `D₀ = ⌈9 C₂ / (2 c₀^d)⌉ + 1`, `c₀ = 2 / (C₁ 3^d)`, of the confinement radius. -/
noncomputable def splitFactor (d : ℕ) (C₁ C₂ : ℝ) : ℕ :=
  ⌈9 * C₂ / (2 * (2 / (C₁ * 3 ^ d)) ^ d)⌉₊ + 1

/-- The support factor `A = 6 D₀ (2l + 1) + l` of the splitting. -/
def splitA (l D₀ : ℕ) : ℕ := 6 * D₀ * (2 * l + 1) + l

/-- The spacing factor `K = 200 D₀ (l + 1) + 4l + 17` of the rows. -/
def splitK (l D₀ : ℕ) : ℕ := 200 * D₀ * (l + 1) + 4 * l + 17

theorem lt_splitK (l D₀ : ℕ) : 4 * (splitA l D₀ + 4) < splitK l D₀ := by
  unfold splitA splitK
  nlinarith [Nat.zero_le (D₀ * l), Nat.zero_le D₀]

theorem one_le_splitFactor (d : ℕ) (C₁ C₂ : ℝ) : 1 ≤ splitFactor d C₁ C₂ := by
  simp [splitFactor]

theorem lt_mul_splitFactor {C₁ : ℝ} (hC₁ : 0 < C₁) (C₂ : ℝ) :
    9 * C₂ < 2 * (2 / (C₁ * 3 ^ d)) ^ d * splitFactor d C₁ C₂ := by
  have hq : 0 < 2 * (2 / (C₁ * 3 ^ d)) ^ d := by positivity
  have h₁ := Nat.le_ceil (9 * C₂ / (2 * (2 / (C₁ * 3 ^ d)) ^ d))
  have h₂ : 9 * C₂ / (2 * (2 / (C₁ * 3 ^ d)) ^ d) < splitFactor d C₁ C₂ := by
    unfold splitFactor
    push_cast
    linarith
  rw [div_lt_iff₀ hq] at h₂
  linarith

theorem one_le_splitRadius (l m : ℕ) : 1 ≤ splitRadius l m := by
  simp [splitRadius]

theorem mul_splitRadius_le (l m : ℕ) : l * splitRadius l m ≤ m + 2 * l := by
  unfold splitRadius
  have := Nat.mul_div_le (m + l) l
  rw [mul_add, mul_one]
  omega

private theorem splitK_mul_gt (l D₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    100 * D₀ * (m + 2 * l) + l < splitK l D₀ * m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold splitK
  nlinarith [Nat.zero_le (D₀ * l * m'), Nat.zero_le (D₀ * m'), Nat.zero_le (l * m'),
    Nat.zero_le (D₀ * l)]

private theorem splitA_mul_ge (l D₀ : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    6 * D₀ * (m + 2 * l) + l ≤ splitA l D₀ * m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold splitA
  nlinarith [Nat.zero_le (D₀ * l * m'), Nat.zero_le (D₀ * m'), Nat.zero_le (l * m'),
    Nat.zero_le (D₀ * l)]

/-! ### Tiles of the cubes and of the centers -/

section Tiles

variable {l : ℕ}

/-- The tiles of `Q_{m+1}(z)` lie in the index cube of radius `M` about the tile of `z`. -/
theorem tileIndex_mem_boxFinsetAt_splitRadius (hl : 0 < l) {m : ℕ} {x z : Site d}
    (hx : x ∈ latticeCube z (m + 1)) :
    tileIndex l x ∈ boxFinsetAt (tileIndex l z) (splitRadius l m) := by
  refine mem_boxFinsetAt.2 fun i => ?_
  have h := abs_ediv_sub_ediv_le_of_abs_sub_le hl (hx i)
  rw [show m + 1 + l - 1 = m + l by omega] at h
  simp only [tileIndex_apply]
  refine h.trans ?_
  unfold splitRadius
  exact_mod_cast Nat.le_succ _

/-- Centers at distance at least `K m` in the first coordinate have tiles at index distance at
least `100 D₀ M`. -/
theorem le_abs_tileIndex_sub_of_le_abs_sub (hl : 0 < l) {D₀ m : ℕ} (hm : 1 ≤ m)
    {z z' : Site d} (i : Fin d) (h : ((splitK l D₀ * m : ℕ) : ℤ) ≤ |z i - z' i|) :
    ((100 * (D₀ * splitRadius l m) : ℕ) : ℤ) ≤ |tileIndex l z i - tileIndex l z' i| := by
  have h₁ := abs_sub_le_mul_abs_ediv_sub_ediv_add hl (z i) (z' i)
  have h₂ : ((l * splitRadius l m : ℕ) : ℤ) ≤ ((m + 2 * l : ℕ) : ℤ) := by
    exact_mod_cast mul_splitRadius_le l m
  have h₃ : ((100 * D₀ * (m + 2 * l) + l : ℕ) : ℤ) < ((splitK l D₀ * m : ℕ) : ℤ) := by
    exact_mod_cast splitK_mul_gt l D₀ hm
  simp only [tileIndex_apply]
  by_contra hlt
  push Not at hlt
  push_cast at h h₂ h₃ hlt ⊢
  have hlt' : |z i / (l : ℤ) - z' i / l| + 1 ≤ 100 * (D₀ * splitRadius l m) := by linarith
  have e₁ : (l : ℤ) * (|z i / (l : ℤ) - z' i / l| + 1) ≤ l * (100 * (D₀ * splitRadius l m)) :=
    mul_le_mul_of_nonneg_left hlt' (by positivity)
  have e₂ : (100 * D₀ : ℤ) * (l * splitRadius l m) ≤ 100 * D₀ * (m + 2 * l) :=
    mul_le_mul_of_nonneg_left h₂ (by positivity)
  linarith

/-- Tiles within index distance `6 D₀ M` of the tile of `z` consist of sites within sup distance
`A m` of `z`. -/
theorem abs_sub_le_splitA_mul (hl : 0 < l) {D₀ m : ℕ} (hm : 1 ≤ m) {x z : Site d} (i : Fin d)
    (h : |tileIndex l x i - tileIndex l z i| ≤ ((6 * (D₀ * splitRadius l m) : ℕ) : ℤ)) :
    |x i - z i| ≤ ((splitA l D₀ * m : ℕ) : ℤ) := by
  have h₁ := abs_sub_le_mul_abs_ediv_sub_ediv_add hl (x i) (z i)
  have h₂ : ((l * splitRadius l m : ℕ) : ℤ) ≤ ((m + 2 * l : ℕ) : ℤ) := by
    exact_mod_cast mul_splitRadius_le l m
  have h₃ : ((6 * D₀ * (m + 2 * l) + l : ℕ) : ℤ) ≤ ((splitA l D₀ * m : ℕ) : ℤ) := by
    exact_mod_cast splitA_mul_ge l D₀ hm
  simp only [tileIndex_apply] at h
  push_cast at h h₂ h₃ ⊢
  have e₁ : (l : ℤ) * |x i / (l : ℤ) - z i / l| ≤ l * (6 * (D₀ * splitRadius l m)) :=
    mul_le_mul_of_nonneg_left h (by positivity)
  have e₂ : (6 * D₀ : ℤ) * (l * splitRadius l m) ≤ 6 * D₀ * (m + 2 * l) :=
    mul_le_mul_of_nonneg_left h₂ (by positivity)
  linarith

end Tiles

/-! ### The splitting -/

variable {ω : Config d} {l : ℕ}

/-- **Splitting along a row.** Let `d ≥ 2`, `l ≥ 1`, `C₁ > 0`, `C₂ ≥ 0`, `C_* ≥ 2` and
`m ≥ 1`, and let `Z` be a row of centers at spacing `K m` such that `PerimAt` holds at the tile of
every `z ∈ Z` with `M = ⌈(m + 1) / l⌉ + 1`. Then for every integer charge `f` on
`⋃_{z ∈ Z} S_z`, `S_z = V ∩ Q_{m+1}(z)`, with a compact potential, each restriction `f|_{S_z}` is
`-Δ w_z` for a real `w_z` supported in `V ∩ Q_{A m}(z)`. -/
theorem split_of_perimAt (hd : 2 ≤ d) (hl : 0 < l) {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar) {m : ℕ} (hm : 0 < m) {Z : Finset (Site d)}
    (hZ : IsRow Z (splitK l (splitFactor d C₁ C₂) * m))
    (hP : ∀ z ∈ Z, PerimAt ω l (tileIndex l z) (splitRadius l m) C₁ C₂ Cstar)
    (f : Z.biUnion (fun z => cubeSites ω z (m + 1)) → ℤ)
    (hf : f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))
    (z : Site d) (hz : z ∈ Z) :
    (fun x : cubeSites ω z (m + 1) => f ⟨x, mem_biUnion.2 ⟨z, hz, x.2⟩⟩) ∈
      localLattice ω z m (splitA l (splitFactor d C₁ C₂)) := by
  set D₀ := splitFactor d C₁ C₂ with hD₀
  set M := splitRadius l m with hMdef
  set Y := Z.image (tileIndex l) with hY
  set i₀ : Fin d := ⟨0, by omega⟩ with hi₀
  obtain ⟨w, hwfin, hwV, hLw⟩ := mem_compactLattice.1 hf
  set S := hwfin.toFinset with hSdef
  have hS : ∀ y ∉ S, w y = 0 := fun y hy => by
    by_contra h
    exact hy (hwfin.mem_toFinset.2 h)
  have hSV : (S : Set (Site d)) ⊆ infiniteCluster ω := fun y hy => by
    by_contra h
    exact (hwfin.mem_toFinset.1 hy) (hwV y h)
  have hgapZ : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ →
      ((100 * (D₀ * M) : ℕ) : ℤ) ≤ |tileIndex l z₁ i₀ - tileIndex l z₂ i₀| :=
    fun z₁ hz₁ z₂ hz₂ hne => le_abs_tileIndex_sub_of_le_abs_sub hl hm i₀
      (hZ.le_abs_sub (by omega) hz₁ hz₂ hne)
  have hrowY : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ i : Fin d, (i : ℕ) ≠ 0 → y i = y' i := by
    intro y hy y' hy' i hi
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hy
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.1 hy'
    simp only [tileIndex_apply, hZ.1 z₁ hz₁ z₂ hz₂ i hi]
  have hgapY : ∀ y ∈ Y, ∀ y' ∈ Y, y ≠ y' →
      ((100 * (D₀ * M) : ℕ) : ℤ) ≤ |y ⟨0, by omega⟩ - y' ⟨0, by omega⟩| := by
    intro y hy y' hy' hne
    obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hy
    obtain ⟨z₂, hz₂, rfl⟩ := mem_image.1 hy'
    exact hgapZ z₁ hz₁ z₂ hz₂ fun h => hne (h ▸ rfl)
  have hcube : ∀ z' ∈ Z, ∀ v ∈ cubeSites ω z' (m + 1),
      tileIndex l v ∈ boxFinsetAt (tileIndex l z') M :=
    fun z' _ v hv => tileIndex_mem_boxFinsetAt_splitRadius hl (mem_cubeSites.1 hv).1
  have hA : ∀ v, laplacian ω w v ≠ 0 → tileIndex l v ∈ cubeTiles Y M := by
    intro v hv
    have hvU : v ∈ Z.biUnion fun z => cubeSites ω z (m + 1) := by
      by_contra h
      apply hv
      rw [hLw v, extendByZero_of_notMem _ h, Int.cast_zero]
    obtain ⟨z', hz', hvz'⟩ := mem_biUnion.1 hvU
    exact mem_cubeTiles.2 ⟨tileIndex l z', mem_image_of_mem _ hz',
      mem_boxFinsetAt.1 (hcube z' hz' v hvz')⟩
  have hPY : ∀ y ∈ Y, PerimAt ω l y M C₁ C₂ Cstar := by
    intro y hy
    obtain ⟨z', hz', rfl⟩ := mem_image.1 hy
    exact hP z' hz'
  have hconf := markedComponent_subset_boxFinsetAt hd hSV hS (one_le_splitRadius l m)
    (one_le_splitFactor d C₁ C₂) hC₁ hC₂ hCstar (lt_mul_splitFactor hC₁ C₂) hrowY hgapY hA hPY
    (mem_image_of_mem _ hz)
  set Γ := markedComponent l w S (cubeTiles Y M) (tileIndex l z) with hΓ
  have hL : laplacian ω (tileRestrict l ↑Γ w) = tileRestrict l ↑Γ (laplacian ω w) :=
    laplacian_tileRestrict_componentFor hS hA _
  have hcubeΓ : boxFinsetAt (tileIndex l z) M ⊆ Γ :=
    boxFinsetAt_subset_componentFor fun τ hτ => subset_markedTiles (mem_cubeTiles.2
      ⟨tileIndex l z, mem_image_of_mem _ hz, mem_boxFinsetAt.1 hτ⟩)
  refine ⟨tileRestrict l ↑Γ w, hwfin.subset fun v hv => ?_, fun v hv => ?_, fun v => ?_⟩
  · rw [Function.mem_support] at hv ⊢
    by_cases h' : tileIndex l v ∈ Γ
    · rwa [tileRestrict_of_mem h'] at hv
    · exact absurd (tileRestrict_of_notMem h') hv
  · have hvΓ : tileIndex l v ∈ Γ := by
      by_contra h
      exact hv (tileRestrict_of_notMem h)
    have hwv : w v ≠ 0 := by rwa [Function.mem_support, tileRestrict_of_mem hvΓ] at hv
    refine ⟨fun i => abs_sub_le_splitA_mul hl hm i (mem_boxFinsetAt.1 (hconf hvΓ) i), ?_⟩
    by_contra h
    exact hwv (hwV v h)
  · by_cases hvS : v ∈ cubeSites ω z (m + 1)
    · rw [extendByZero_of_mem _ hvS, hL, tileRestrict_of_mem (hcubeΓ (hcube z hz v hvS)), hLw v,
        extendByZero_of_mem _ (mem_biUnion.2 ⟨z, hz, hvS⟩)]
    · rw [extendByZero_of_notMem _ hvS, Int.cast_zero, hL]
      by_cases hvΓ : tileIndex l v ∈ Γ
      · rw [tileRestrict_of_mem hvΓ, hLw v]
        by_cases hvU : v ∈ Z.biUnion fun z => cubeSites ω z (m + 1)
        · exfalso
          obtain ⟨z', hz', hvz'⟩ := mem_biUnion.1 hvU
          have hne : z ≠ z' := fun h => hvS (h ▸ hvz')
          have h₀ := hgapZ z hz z' hz' hne
          have h₁ := mem_boxFinsetAt.1 (hconf hvΓ) i₀
          have h₂ := mem_boxFinsetAt.1 (hcube z' hz' v hvz') i₀
          have h₃ := abs_sub_le (tileIndex l z i₀) (tileIndex l v i₀) (tileIndex l z' i₀)
          have h₄ : (M : ℤ) ≤ D₀ * M := by
            exact_mod_cast Nat.le_mul_of_pos_left M (one_le_splitFactor d C₁ C₂)
          rw [abs_sub_comm] at h₁
          push_cast at h₀ h₁ h₄
          have h₅ : (0 : ℤ) < D₀ * M := by
            have := one_le_splitRadius l m
            have := one_le_splitFactor d C₁ C₂
            positivity
          linarith
        · rw [extendByZero_of_notMem _ hvU, Int.cast_zero]
      · exact tileRestrict_of_notMem hvΓ

/-! ### The good event -/

/-- **The good event `E_m(0)`**: `m ≥ 1`, and `PerimAt` holds at the tile of the origin, with
`M = ⌈(m + 1) / l⌉ + 1` and constants `C₁, C₂, C_*`, for every shift of the tiling.
The tiling shifted by `s` is the standard tiling of the configuration `shiftConfig s ω`, in which
the origin is the site `-s`. The event at a center `z` is `shiftConfig z ω ∈ goodRowEvent`. -/
def goodRowEvent (l : ℕ) (C₁ C₂ Cstar : ℝ) (m : ℕ) : Set (Config d) :=
  {ω | 0 < m ∧
    ∀ s : Site d, PerimAt (shiftConfig s ω) l (tileIndex l (-s)) (splitRadius l m) C₁ C₂ Cstar}

/-- On the event at the center `z`, `PerimAt` holds at the tile of `z`. -/
theorem perimAt_of_shiftConfig_mem_goodRowEvent {C₁ C₂ Cstar : ℝ} {m : ℕ} {z : Site d}
    (h : shiftConfig z ω ∈ goodRowEvent l C₁ C₂ Cstar m) :
    PerimAt ω l (tileIndex l z) (splitRadius l m) C₁ C₂ Cstar := by
  have h' := h.2 (-z)
  have hω : shiftConfig (-z) (shiftConfig z ω) = ω := by
    funext b
    simp only [shiftConfig, neg_add_cancel_right]
  rwa [hω, neg_neg] at h'

/-- **The splitting on good rows**, for every configuration: on a row of centers at spacing
`K m` where the events `E_m(z)` hold, every integer charge on `⋃_{z ∈ Z} S_z` with a compact
potential restricts on each `S_z` to an element of the local lattice with support factor `A`.
This is the field `split` of `RowProperty`, with `E = goodRowEvent l C₁ C₂ C_*`. -/
theorem split_goodRowEvent (hd : 2 ≤ d) (hl : 0 < l) {C₁ C₂ Cstar : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (hCstar : 2 ≤ Cstar) (ω : Config d) (m : ℕ) (Z : Finset (Site d))
    (hZ : IsRow Z (splitK l (splitFactor d C₁ C₂) * m))
    (hE : ∀ z ∈ Z, shiftConfig z ω ∈ goodRowEvent l C₁ C₂ Cstar m)
    (f : Z.biUnion (fun z => cubeSites ω z (m + 1)) → ℤ)
    (hf : f ∈ compactLattice ω (Z.biUnion fun z => cubeSites ω z (m + 1)))
    (z : Site d) (hz : z ∈ Z) :
    (fun x : cubeSites ω z (m + 1) => f ⟨x, mem_biUnion.2 ⟨z, hz, x.2⟩⟩) ∈
      localLattice ω z m (splitA l (splitFactor d C₁ C₂)) :=
  split_of_perimAt hd hl hC₁ hC₂ hCstar (hE z hz).1 hZ
    (fun z' hz' => perimAt_of_shiftConfig_mem_goodRowEvent (hE z' hz')) f hf z hz

end SandpileBall
