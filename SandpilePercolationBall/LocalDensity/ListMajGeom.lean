import SandpilePercolationBall.LocalDensity.ListCatchHit

/-!
# The geometry of the lists

Section 7 of the source. At the scale `n`, with `D = listD Θ n`, a list with start `o` consists of
copies of the pattern of size `s = 2^j s₀`, with left endpoints `o + 20 D u e₁`; the centres of a
copy lie on the segment of length `D / 4` to the right of its left endpoint, and distinct centres
are at least `K m` apart. The annuli `A_i` about the left endpoints lie at sup distance at least
`D` from the left endpoint of the copy and at least `18 D` from the others. Hence:

* the cubes `Q_ρ(z)` about the centres, for `ρ` small compared with `D`, avoid the
  neighbourhoods of the annuli, so the unrevealed bits are far from the centres;
* the annuli lie in `Q_{D²}(o)`, and every site of an annulus lies, with its cube of radius
  `D / 8`, in a band of sup radii `r ± D / 8` about a left endpoint, `D ≤ r ≤ 2 D`.

## Main definitions

* `listLocRadius`: the radius `R_loc = (4 d (A + 2) + A + 2) m + 2` of the local data of a centre.
* `ListMajHyp`: the standing hypotheses on a label and a configuration of its list event.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The radius `R_loc = (4 d (A + 2) + A + 2) m + 2` of the local data of a centre: the local
lattice, the local torsion function and the test event of `z` only depend on the labelled graph
in `Q_{R_loc}(z)`. -/
def listLocRadius (Γ : ListEnv d) (Θ : ListData d) : ℕ :=
  (torsionRadius d Γ.A + Γ.A + 2) * Θ.m + 2

/-- The standing hypotheses on a label `ℓ` at scale `n` and a configuration `ω₀` of its list
event: `d ≥ 2`, valid data, `K ≥ 5`, `A ≥ 1`, the scale `n` large, the local radius small
compared with `D`, `ℓ` admissible, and `ω₀` in the list event. -/
structure ListMajHyp (Γ : ListEnv d) (Θ : ListData d) (cstar c₁ : ℝ) (n : ℕ) (ℓ : ListLabel d)
    (ω₀ : Config d) : Prop where
  two_le_d : 2 ≤ d
  valid : Θ.IsValid Γ
  five_le_K : 5 ≤ Γ.K
  one_le_A : 1 ≤ Γ.A
  scale : ListScaleGood Θ n
  loc_le : 8 * (listLocRadius Γ Θ + Γ.B + 6) ≤ listD Θ n
  label : IsAdmissibleLabel Γ Θ cstar c₁ n ℓ
  good : ListGood Γ Θ ℓ n ω₀

variable {Γ : ListEnv d} {Θ : ListData d} {n : ℕ} {o : Site d}

/-! ### Helpers on the first axis -/

private theorem axisPoint_add (a b : ℤ) :
    (axisPoint (a + b) : Site d) = axisPoint a + axisPoint b := by
  funext i
  by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]

private theorem smul_axisPoint_one (q : ℤ) : q • (axisPoint 1 : Site d) = axisPoint q := by
  funext i
  by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]

private theorem abs_axisPoint_apply_le (q : ℤ) (i : Fin d) :
    |(axisPoint q : Site d) i| ≤ |q| := by
  by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]

private theorem axis_diff (hd : 0 < d) (a b : ℤ) :
    (o + axisPoint a : Site d) ⟨0, hd⟩ - (o + axisPoint b : Site d) ⟨0, hd⟩ = a - b := by
  simp [axisPoint]

private theorem pos_of_ne {x y : Site d} (h : x ≠ y) : 0 < d := by
  by_contra h0
  have : d = 0 := by omega
  subst this
  exact h (Subsingleton.elim _ _)

private theorem one_le_K_mul_m (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ) : 1 ≤ Γ.K * Θ.m := by
  simpa using Nat.mul_le_mul hK hΘ.one_le_m

private theorem sixteen_le_listD (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ) : 16 ≤ listD Θ n := by
  have hb := one_le_K_mul_m hK hΘ
  have h := sixteen_mul_le_listScale hb hΘ.largeBase (scale d n)
  calc 16 = 16 * 1 := rfl
    _ ≤ 16 * (Γ.K * Θ.m) := Nat.mul_le_mul_left 16 hb
    _ ≤ listD Θ n := h

private theorem exists_listPosAt_of_mem_listCentres {z : Site d}
    (hz : z ∈ listCentres Γ Θ n o) :
    ∃ t < listN Θ n, z = o + axisPoint (listPosAt Γ Θ n t) := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
  exact ⟨t, Finset.mem_range.1 ht, rfl⟩

private theorem listPosAt_mem {t : ℕ} (ht : t < listN Θ n) :
    listPosAt Γ Θ n t ∈ listPositionsOf (scale d n) Θ.s₀ (Γ.K * Θ.m) := by
  rw [listPositionsOf_eq_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.2 ht)

/-! ### Centres and copies -/

/-- Every centre of the list lies in a copy: it is `y + q e₁`, with `y = o + 20 D u e₁` a left
endpoint and `q` a position of the pattern of size `2^j s₀`, `0 ≤ q`, `4 q ≤ D`. -/
theorem exists_start_of_mem_listCentres (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    {z : Site d} (hz : z ∈ listCentres Γ Θ n o) :
    ∃ u < listCopies (scale d n) Θ.s₀, ∃ q ∈ patternPositions Θ.s₀ (Γ.K * Θ.m)
      (listExp (scale d n) Θ.s₀), 0 ≤ q ∧ 4 * q ≤ listD Θ n ∧
        z = o + axisPoint (20 * listD Θ n * (u : ℤ)) + q • (axisPoint 1 : Site d) := by
  obtain ⟨t, ht, rfl⟩ := exists_listPosAt_of_mem_listCentres hz
  have hb := one_le_K_mul_m hK hΘ
  obtain ⟨u, hu, q, hq, hp⟩ := (mem_listPositionsOf hb hΘ.largeBase).1 (listPosAt_mem ht)
  obtain ⟨h0, h4⟩ := patternPositions_listExp_fit hb hΘ.largeBase (scale d n) q hq
  refine ⟨u, hu, q, hq, h0, h4, ?_⟩
  rw [hp, axisPoint_add, smul_axisPoint_one]
  abel

/-- Conversely, every position of the pattern in a copy is a centre of the list. -/
theorem mem_listCentres_of_mem_patternPositions (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    {u : ℕ} (hu : u < listCopies (scale d n) Θ.s₀) {q : ℤ}
    (hq : q ∈ patternPositions Θ.s₀ (Γ.K * Θ.m) (listExp (scale d n) Θ.s₀)) :
    o + axisPoint (20 * listD Θ n * (u : ℤ)) + q • (axisPoint 1 : Site d) ∈
      listCentres Γ Θ n o := by
  have hb := one_le_K_mul_m hK hΘ
  have hp := (mem_listPositionsOf hb hΘ.largeBase).2 ⟨u, hu, q, hq, rfl⟩
  rw [listPositionsOf_eq_image, Finset.mem_image] at hp
  obtain ⟨t, ht, ht'⟩ := hp
  refine Finset.mem_image.2 ⟨t, ht, ?_⟩
  have h : listPosAt Γ Θ n t = q + 20 * listD Θ n * (u : ℤ) := ht'
  change o + axisPoint (listPosAt Γ Θ n t) = _
  rw [h, axisPoint_add, smul_axisPoint_one]
  abel

/-- The left endpoints of the copies lie in `Q_{D² / 4}(o)`, on the first axis. -/
theorem mem_listStarts_iff {y : Site d} :
    y ∈ listStarts Θ n o ↔ ∃ u < listCopies (scale d n) Θ.s₀,
      y = o + axisPoint (20 * listD Θ n * (u : ℤ)) := by
  simp only [listStarts, Finset.mem_image, Finset.mem_range]
  constructor <;> rintro ⟨u, hu, h⟩ <;> exact ⟨u, hu, h.symm⟩

/-- A left endpoint is `o + a e₁` with `0 ≤ a` and `4 a ≤ D²`. -/
private theorem exists_axis_of_mem_listStarts (hΘ : Θ.IsValid Γ) (hs : ListScaleGood Θ n)
    {y : Site d} (hy : y ∈ listStarts Θ n o) :
    ∃ a : ℤ, 0 ≤ a ∧ 4 * a ≤ (listD Θ n : ℤ) ^ 2 ∧ y = o + axisPoint a := by
  obtain ⟨u, hu, rfl⟩ := mem_listStarts_iff.1 hy
  have h80 : 80 * listCopies (scale d n) Θ.s₀ ≤ listD Θ n :=
    eighty_mul_listCopies_le hΘ.one_le_s₀ hs.large
  have h80' : (80 * listCopies (scale d n) Θ.s₀ : ℤ) ≤ listD Θ n := by exact_mod_cast h80
  have hu' : (u : ℤ) + 1 ≤ listCopies (scale d n) Θ.s₀ := by exact_mod_cast hu
  have hD0 : (0 : ℤ) ≤ listD Θ n := by positivity
  have h1 := mul_le_mul_of_nonneg_left hu' hD0
  have h2 := mul_le_mul_of_nonneg_left h80' hD0
  refine ⟨20 * listD Θ n * u, by positivity, ?_, rfl⟩
  rw [sq]
  linarith

/-- The left endpoints lie in `Q_{D²}(o)`. -/
theorem mem_latticeCube_of_mem_listStarts (hΘ : Θ.IsValid Γ)
    (hs : ListScaleGood Θ n) {y : Site d} (hy : y ∈ listStarts Θ n o) :
    y ∈ latticeCube o (listD Θ n ^ 2) := by
  obtain ⟨a, h0, h4, rfl⟩ := exists_axis_of_mem_listStarts hΘ hs hy
  refine fun i => ?_
  have h1 := abs_axisPoint_apply_le a i
  rw [abs_of_nonneg h0] at h1
  simp only [Pi.add_apply, add_sub_cancel_left]
  push_cast
  nlinarith [sq_nonneg ((listD Θ n : ℤ))]

/-- Distinct centres of the list are at least `K m` apart along the first axis, and agree in the
other coordinates. -/
theorem le_abs_sub_of_mem_listCentres (hd : 0 < d) (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    {z z' : Site d} (hz : z ∈ listCentres Γ Θ n o) (hz' : z' ∈ listCentres Γ Θ n o)
    (hzz' : z ≠ z') : ((Γ.K * Θ.m : ℕ) : ℤ) ≤ |z ⟨0, hd⟩ - z' ⟨0, hd⟩| := by
  obtain ⟨t, ht, rfl⟩ := exists_listPosAt_of_mem_listCentres hz
  obtain ⟨t', ht', rfl⟩ := exists_listPosAt_of_mem_listCentres hz'
  have hb := one_le_K_mul_m hK hΘ
  have hne : listPosAt Γ Θ n t ≠ listPosAt Γ Θ n t' := fun h => hzz' (by rw [h])
  have h := le_abs_sub_of_mem_listPositionsOf hb hΘ.largeBase (listPosAt_mem ht)
    (listPosAt_mem ht') hne
  rwa [axis_diff hd]

/-- For `K ≥ 5`, the sets `S_z` of distinct centres are disjoint. -/
theorem disjoint_cubeSites_of_mem_listCentres (hd : 0 < d) (hK : 5 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    (ω : Config d) {z z' : Site d} (hz : z ∈ listCentres Γ Θ n o)
    (hz' : z' ∈ listCentres Γ Θ n o) (hzz' : z ≠ z') :
    Disjoint (cubeSites ω z (Θ.m + 1)) (cubeSites ω z' (Θ.m + 1)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h := le_abs_sub_of_mem_listCentres hd (by omega) hΘ hz hz' hzz'
  rw [mem_cubeSites] at hx hx'
  have a1 := hx.1 ⟨0, hd⟩
  have a2 := hx'.1 ⟨0, hd⟩
  have h3 := abs_sub_le (z ⟨0, hd⟩) (x ⟨0, hd⟩) (z' ⟨0, hd⟩)
  rw [abs_sub_comm (z ⟨0, hd⟩) (x ⟨0, hd⟩)] at h3
  have hm : (1 : ℤ) ≤ Θ.m := by exact_mod_cast hΘ.one_le_m
  have h5 : (5 * Θ.m : ℤ) ≤ Γ.K * Θ.m := by exact_mod_cast Nat.mul_le_mul_right _ hK
  push_cast at a1 a2 h
  linarith

/-- For `m + 1 ≤ D`, the sets `S_z` of the centres lie in `Q_{D²}(o)`. -/
theorem mem_siteCubeAt_of_mem_cubeSites (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    (hs : ListScaleGood Θ n) (hm : Θ.m + 1 ≤ listD Θ n) {ω : Config d} {z x : Site d}
    (hz : z ∈ listCentres Γ Θ n o) (hx : x ∈ cubeSites ω z (Θ.m + 1)) :
    x ∈ siteCubeAt o (listD Θ n ^ 2) := by
  obtain ⟨t, ht, rfl⟩ := exists_listPosAt_of_mem_listCentres hz
  obtain ⟨h0, h4⟩ := listPosAt_bounds hK hΘ hs ht
  rw [mem_cubeSites] at hx
  refine mem_siteCubeAt.2 fun i => ?_
  have h1 := hx.1 i
  have h2 := abs_axisPoint_apply_le (listPosAt Γ Θ n t) i
  rw [abs_of_nonneg h0] at h2
  simp only [Pi.add_apply] at h1
  have h3 := abs_sub_le (x i) (o i + (axisPoint (listPosAt Γ Θ n t) : Site d) i) (o i)
  rw [add_sub_cancel_left] at h3
  have hD2 : (2 : ℤ) ≤ listD Θ n := by
    have := hΘ.one_le_m
    exact_mod_cast (by omega : 2 ≤ listD Θ n)
  have hD0 : (0 : ℤ) ≤ listD Θ n := by linarith
  have hm' : ((Θ.m + 1 : ℕ) : ℤ) ≤ listD Θ n := by exact_mod_cast hm
  have h5 := mul_le_mul_of_nonneg_left hD2 hD0
  have h6 : |(axisPoint (listPosAt Γ Θ n t) : Site d) i| ≤ listPosAt Γ Θ n t := h2
  push_cast
  nlinarith

/-- A centre of the copy with left endpoint `y` is in `Q_{D/4 + ρ}(y)` with its cube `Q_ρ`; the
cubes `Q_ρ` of the centres of the other copies avoid `Q_{2 D}(y)` when `ρ ≤ D`. -/
theorem notMem_latticeCube_of_mem_listCentres (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ) {u : ℕ}
    {ρ : ℕ} (hρ : ρ ≤ listD Θ n) {z x : Site d} (hz : z ∈ listCentres Γ Θ n o)
    (hzu : ∀ q : ℤ, 0 ≤ q → 4 * q ≤ listD Θ n →
      z ≠ o + axisPoint (20 * listD Θ n * (u : ℤ)) + q • (axisPoint 1 : Site d))
    (hx : x ∈ latticeCube z ρ) :
    x ∉ latticeCube (o + axisPoint (20 * listD Θ n * (u : ℤ))) (2 * listD Θ n) := by
  obtain ⟨u', hu', q, hq, hq0, hq4, hzeq⟩ := exists_start_of_mem_listCentres hK hΘ hz
  have hne : u' ≠ u := by
    rintro rfl
    exact hzu q hq0 hq4 hzeq
  have hd := pos_of_ne (hzu 0 le_rfl (by simp))
  intro hxc
  have c1 := hx ⟨0, hd⟩
  have c2 := hxc ⟨0, hd⟩
  have hD16 := sixteen_le_listD (n := n) hK hΘ
  have hD16' : (16 : ℤ) ≤ listD Θ n := by exact_mod_cast hD16
  have hρ' : (ρ : ℤ) ≤ listD Θ n := by exact_mod_cast hρ
  have hD0 : (0 : ℤ) ≤ 20 * listD Θ n := by positivity
  have hw : z ⟨0, hd⟩ - (o + axisPoint (20 * listD Θ n * (u : ℤ)) : Site d) ⟨0, hd⟩ =
      20 * listD Θ n * ((u' : ℤ) - u) + q := by
    rw [hzeq, smul_axisPoint_one]
    simp [axisPoint]
    ring
  have h3 := abs_sub_le (z ⟨0, hd⟩) (x ⟨0, hd⟩)
    ((o + axisPoint (20 * listD Θ n * (u : ℤ)) : Site d) ⟨0, hd⟩)
  rw [abs_sub_comm (z ⟨0, hd⟩) (x ⟨0, hd⟩)] at h3
  push_cast at c2
  rw [hw] at h3
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : (u' : ℤ) + 1 ≤ u := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hD0
    have h4 := neg_abs_le (20 * listD Θ n * ((u' : ℤ) - u) + q)
    nlinarith
  · have hk : (u : ℤ) + 1 ≤ u' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hD0
    have h4 := le_abs_self (20 * listD Θ n * ((u' : ℤ) - u) + q)
    nlinarith

/-! ### The annuli -/

/-- **The annuli avoid the centres.** If `4 (ρ + K') + D < 4 D`, the cube `Q_ρ(z)` about a centre
avoids the `K'`-neighbourhood of every annulus union `A_i`. -/
theorem notMem_annulusNbhd_of_mem_listCentres (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ) {ρ K' : ℕ}
    (h : 4 * (ρ + K') + listD Θ n < 4 * listD Θ n) {z y : Site d}
    (hz : z ∈ listCentres Γ Θ n o) (hy : y ∈ latticeCube z ρ) (L₀ i : ℕ) :
    y ∉ annulusNbhd (listStarts Θ n o) (listD Θ n) L₀ K' i := by
  obtain ⟨u, hu, q, hq, hq0, hq4, hzeq⟩ := exists_start_of_mem_listCentres hK hΘ hz
  refine notMem_annulusNbhd (ρ := ρ + listD Θ n / 4)
    (z₀ := o + axisPoint (20 * listD Θ n * (u : ℤ))) (by omega) ?_ ?_ i
  · intro z' hz' hne hc
    obtain ⟨u', hu', rfl⟩ := mem_listStarts_iff.1 hz'
    have hd := pos_of_ne hne
    have hne' : u' ≠ u := by
      rintro rfl
      exact hne rfl
    have h := hc ⟨0, hd⟩
    rw [axis_diff hd] at h
    have hlt : ((2 * listD Θ n + K' + (ρ + listD Θ n / 4) : ℕ) : ℤ) < 3 * listD Θ n := by
      exact_mod_cast (by omega : 2 * listD Θ n + K' + (ρ + listD Θ n / 4) < 3 * listD Θ n)
    have hD0 : (0 : ℤ) ≤ 20 * listD Θ n := by positivity
    rcases lt_or_gt_of_ne hne' with h' | h'
    · have hk : (u' : ℤ) + 1 ≤ u := by exact_mod_cast h'
      have := mul_le_mul_of_nonneg_left hk hD0
      have h4 := neg_abs_le (20 * (listD Θ n : ℤ) * u' - 20 * listD Θ n * u)
      have hD1 : (1 : ℤ) ≤ listD Θ n := by exact_mod_cast (by omega : 1 ≤ listD Θ n)
      nlinarith
    · have hk : (u : ℤ) + 1 ≤ u' := by exact_mod_cast h'
      have := mul_le_mul_of_nonneg_left hk hD0
      have h4 := le_abs_self (20 * (listD Θ n : ℤ) * u' - 20 * listD Θ n * u)
      have hD1 : (1 : ℤ) ≤ listD Θ n := by exact_mod_cast (by omega : 1 ≤ listD Θ n)
      nlinarith
  · refine fun j => ?_
    have h1 := hy j
    have h2 := abs_axisPoint_apply_le q j
    rw [abs_of_nonneg hq0] at h2
    have h3 := abs_sub_le (y j) (z j) ((o + axisPoint (20 * listD Θ n * (u : ℤ)) : Site d) j)
    have h4 : z j - (o + axisPoint (20 * listD Θ n * (u : ℤ)) : Site d) j =
        (axisPoint q : Site d) j := by
      rw [hzeq, smul_axisPoint_one]
      simp
    rw [h4] at h3
    have hq' : q ≤ ((listD Θ n / 4 : ℕ) : ℤ) := by omega
    push_cast at hq' ⊢
    linarith

/-- The `K'`-neighbourhoods of the annuli lie in `Q_{D²}(o)` when `K' ≤ D` and `D ≥ 8`. -/
theorem mem_siteCubeAt_of_mem_annulusNbhd (hΘ : Θ.IsValid Γ)
    (hs : ListScaleGood Θ n) {K' : ℕ} (hK' : K' ≤ listD Θ n) (hD : 8 ≤ listD Θ n) {L₀ i : ℕ}
    {x : Site d} (hx : x ∈ annulusNbhd (listStarts Θ n o) (listD Θ n) L₀ K' i) :
    x ∈ siteCubeAt o (listD Θ n ^ 2) := by
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (annulusNbhd_subset _ hx)
  obtain ⟨a, h0, h4, rfl⟩ := exists_axis_of_mem_listStarts hΘ hs hy
  refine mem_siteCubeAt.2 fun i => ?_
  have h1 := hxy i
  have h2 := abs_axisPoint_apply_le a i
  rw [abs_of_nonneg h0] at h2
  simp only [Pi.add_apply] at h1
  have h3 := abs_sub_le (x i) (o i + (axisPoint a : Site d) i) (o i)
  rw [add_sub_cancel_left] at h3
  have hD8 : (8 : ℤ) ≤ listD Θ n := by exact_mod_cast hD
  have hK'' : (K' : ℤ) ≤ listD Θ n := by exact_mod_cast hK'
  have hD0 : (0 : ℤ) ≤ listD Θ n := by linarith
  have h5 := mul_le_mul_of_nonneg_left hD8 hD0
  push_cast at h1 ⊢
  nlinarith

/-- **The bands about the left endpoints.** Every site `x` of an annulus union lies, with its cube
of radius `w`, in the band `cutBand y r w` about a left endpoint `y`, for some `D ≤ r ≤ 2 D`. -/
theorem exists_cutBand_of_mem_annulusUnion {L₀ i w : ℕ} {x : Site d}
    (hx : x ∈ annulusUnion (listStarts Θ n o) (listD Θ n) L₀ i) :
    ∃ y ∈ listStarts Θ n o, ∃ r : ℕ, listD Θ n ≤ r ∧ r ≤ 2 * listD Θ n ∧
      latticeCube x w ⊆ cutBand y r w := by
  obtain ⟨y, hy, hle, k, hk⟩ := hx
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun j => |x j - y j|)
    ⟨k, Finset.mem_univ k⟩
  have h0 : (0 : ℤ) ≤ i * L₀ := by positivity
  have hr : (((x k₀ - y k₀).natAbs : ℕ) : ℤ) = |x k₀ - y k₀| := Int.natCast_natAbs _
  have hk₁ := hk₀ k (Finset.mem_univ k)
  have hk₂ := hle k₀
  refine ⟨y, hy, (x k₀ - y k₀).natAbs, ?_, ?_, ?_⟩
  · have : (listD Θ n : ℤ) ≤ ((x k₀ - y k₀).natAbs : ℕ) := by linarith
    exact_mod_cast this
  · have : (((x k₀ - y k₀).natAbs : ℕ) : ℤ) ≤ ((2 * listD Θ n : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  · intro x' hx'
    refine ⟨fun j => ?_, k₀, ?_⟩
    · have h1 := abs_sub_le (x' j) (x j) (y j)
      have h2 := hx' j
      have h3 := hk₀ j (Finset.mem_univ j)
      push_cast
      linarith
    · have h1 := abs_sub_abs_le_abs_sub (x k₀ - y k₀) (x' k₀ - y k₀)
      have h2 := hx' k₀
      have h3 : x k₀ - y k₀ - (x' k₀ - y k₀) = -(x' k₀ - x k₀) := by ring
      rw [h3, abs_neg] at h1
      linarith

/-- The sites of the reveal set lie in the annulus union `A_i`. -/
theorem mem_annulusUnion_of_mem_listRevealSet {ℓ : ListLabel d} {x : Site d}
    (hx : x ∈ listRevealSet Θ n ℓ) :
    x ∈ annulusUnion (listStarts Θ n ℓ.o) (listD Θ n) (annulusStep (listD Θ n)) ℓ.i := by
  classical
  exact (Finset.mem_filter.1 hx).2

/-- The unrevealed bits are bonds `(x, e₁)` with `x` in the reveal set. -/
theorem fst_mem_listRevealSet_of_mem_listBits {ℓ : ListLabel d} {ω : Config d} {e : Bond d}
    (he : e ∈ listBits Γ Θ n ℓ ω) : e.1 ∈ listRevealSet Θ n ℓ := by
  have h1 := retainedBondsInCluster_subset he
  exact (Finset.mem_filter.1 (Finset.mem_product.1 h1).1).1

/-- **The bits avoid the centres.** If `4 (ρ + 1) + D < 4 D`, both endpoints of every unrevealed
bit lie outside the cube `Q_ρ(z)` of every centre `z`. -/
theorem notMem_latticeCube_of_mem_listBits (hK : 1 ≤ Γ.K) (hΘ : Θ.IsValid Γ)
    {ℓ : ListLabel d} {ρ : ℕ}
    (h : 4 * (ρ + 1) + listD Θ n < 4 * listD Θ n) {ω : Config d} {e : Bond d}
    (he : e ∈ listBits Γ Θ n ℓ ω) {z : Site d} (hz : z ∈ listCentres Γ Θ n ℓ.o) :
    e.1 ∉ latticeCube z ρ ∧ e.1 + unitVec e.2 ∉ latticeCube z ρ := by
  have h1 := mem_annulusUnion_of_mem_listRevealSet (fst_mem_listRevealSet_of_mem_listBits he)
  have h2 : e.1 + unitVec e.2 ∈
      annulusNbhd (listStarts Θ n ℓ.o) (listD Θ n) (annulusStep (listD Θ n)) 1 ℓ.i := by
    refine ⟨e.1, h1, fun j => ?_⟩
    rw [Pi.add_apply, add_sub_cancel_left, unitVec, Pi.single_apply]
    split_ifs <;> simp
  exact ⟨fun hc => notMem_annulusNbhd_of_mem_listCentres (K' := 1) hK hΘ h hz hc _ _
    (annulusUnion_subset_annulusNbhd _ h1), fun hc =>
    notMem_annulusNbhd_of_mem_listCentres (K' := 1) hK hΘ h hz hc _ _ h2⟩

end SandpileBall
