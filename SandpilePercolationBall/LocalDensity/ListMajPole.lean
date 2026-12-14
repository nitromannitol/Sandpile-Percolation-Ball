import SandpilePercolationBall.LocalDensity.ListMajConstruct
import SandpilePercolationBall.LocalDensity.ListMajGeom
import SandpilePercolationBall.LocalDensity.Protect

/-!
# The total pole of a choice of frequencies

Section 7 of the source (S3 of the blueprint). For a configuration `ω₀` of the list event of a
label and a choice `σ` of one frequency of the majorant per centre, the total pole
`F = ∑_z f_z`, `f_z = -σ_z`, is a real pole on `⋃_z S_z`, neutral on each `S_z` (the sets `S_z` of
distinct centres are disjoint), with entries at most `N(m, d)`, and vanishing near the annuli.

If some `σ_z` is nonzero, the copy containing `z` carries an admissible choice list of
(protect): the poles are pattern coefficients, and the nonzero ones are good choices (the events
`E_m` hold at the centres and the restrictions lie outside the local lattices). Since the centres
are unmarked and coordinate lifts are unique, (protect) gives the lower bound
`|∑_{x ∈ V ∩ Q_r(y₀)} F(x) Φ_i(x)| ≥ exp(-P₀ - s^{1.3})` on the moment of `F` in the cube of
radius `r = 3 D / 2` about the left endpoint `y₀` of the copy, where `F` is neutral.

## Main definitions

* `listTotalPole`: the total pole of a choice of frequencies.
-/

open MeasureTheory Finset

namespace SandpileBall

variable {d : ℕ}

/-- The total pole `F = ∑_z f_z`, `f_z = -σ_z`, of a choice `σ` of frequencies. -/
noncomputable def listTotalPole (Z : Finset (Site d)) (σ : ∀ z ∈ Z, Site d → ℤ) :
    Site d → ℝ :=
  fun x => ∑ z ∈ Z, ((-piExtend Z σ z x : ℤ) : ℝ)

variable {Γ : ListEnv d} {Θ : ListData d} {cstar c₁ : ℝ} {n : ℕ} {ℓ : ListLabel d}
  {ω₀ : Config d} {σ : ∀ z ∈ ℓ.Z, Site d → ℤ}

/-! ### The frequencies of a choice -/

/-- The chosen frequency at a centre is a frequency of the majorant. -/
theorem piExtend_mem_freq (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {z : Site d}
    (hz : z ∈ ℓ.Z) : piExtend ℓ.Z σ z ∈ (listMajorant Γ Θ ω₀).freq z := by
  rw [piExtend_of_mem σ hz]
  exact Finset.mem_pi.1 hσ z hz

/-- A nonzero entry of the chosen frequency at `z` lies in `S_z`, and `z ∈ Z`. -/
theorem mem_cubeSites_of_piExtend_ne_zero (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq)
    {z x : Site d} (hx : piExtend ℓ.Z σ z x ≠ 0) :
    z ∈ ℓ.Z ∧ x ∈ cubeSites ω₀ z (Θ.m + 1) := by
  by_cases hz : z ∈ ℓ.Z
  · exact ⟨hz, listMajorant_freq_support (piExtend_mem_freq hσ hz) hx⟩
  · exfalso
    apply hx
    simp only [piExtend, hz, ↓reduceDIte, Pi.zero_apply]

/-- The cubes `Q_{m+1}(z)` of the centres, `m + 1 ≤ D`. -/
theorem succ_m_le_listD (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀) : Θ.m + 1 ≤ listD Θ n := by
  have h := hH.loc_le
  have hm := hH.valid.one_le_m
  have h2 : Θ.m ≤ (torsionRadius d Γ.A + Γ.A + 2) * Θ.m :=
    Nat.le_mul_of_pos_left _ (by omega)
  unfold listLocRadius at h
  omega

/-- The entries of the chosen frequencies at a different centre vanish on `S_z`. -/
theorem piExtend_eq_zero_of_mem_cubeSites (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {z z' x : Site d} (hz : z ∈ ℓ.Z)
    (hzz' : z' ≠ z) (hx : x ∈ cubeSites ω₀ z (Θ.m + 1)) : piExtend ℓ.Z σ z' x = 0 := by
  by_contra h
  obtain ⟨hz', hx'⟩ := mem_cubeSites_of_piExtend_ne_zero hσ h
  have hdis := disjoint_cubeSites_of_mem_listCentres (by have := hH.two_le_d; omega)
    hH.five_le_K hH.valid ω₀ (hH.label.subset_centres hz') (hH.label.subset_centres hz) hzz'
  exact Finset.disjoint_left.1 hdis hx' hx

/-- At a point of `S_z`, `z ∈ Z`, the total pole is the pole `-σ_z`. -/
theorem listTotalPole_eq_of_mem (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {z x : Site d} (hz : z ∈ ℓ.Z)
    (hx : x ∈ cubeSites ω₀ z (Θ.m + 1)) :
    listTotalPole ℓ.Z σ x = ((-piExtend ℓ.Z σ z x : ℤ) : ℝ) := by
  refine Finset.sum_eq_single z (fun z' hz' hne => ?_) (fun h => absurd hz h)
  rw [piExtend_eq_zero_of_mem_cubeSites hH hσ hz hne hx]
  simp

/-- Off all the sets `S_z`, the total pole vanishes. -/
theorem listTotalPole_eq_zero_of_forall_notMem (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq)
    {x : Site d} (h : ∀ z ∈ ℓ.Z, x ∉ cubeSites ω₀ z (Θ.m + 1)) : listTotalPole ℓ.Z σ x = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  have : piExtend ℓ.Z σ z x = 0 := by
    by_contra hne
    exact h z hz (mem_cubeSites_of_piExtend_ne_zero hσ hne).2
  simp [this]

/-- The total pole lies in the space of poles of the list: it is supported on `⋃_z S_z` and
neutral on each `S_z`. -/
theorem listTotalPole_mem_poleSpace (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) :
    listTotalPole ℓ.Z σ ∈ poleSpace ω₀ ℓ.Z Θ.m := by
  refine ⟨fun y hy => ?_, fun z hz => ?_⟩
  · refine listTotalPole_eq_zero_of_forall_notMem hσ fun z hz hyz => hy ?_
    exact Finset.mem_biUnion.2 ⟨z, hz, hyz⟩
  · rw [Finset.sum_congr rfl fun x hx => listTotalPole_eq_of_mem hH hσ hz hx]
    push_cast
    rw [Finset.sum_neg_distrib]
    have := listMajorant_freq_sum (piExtend_mem_freq hσ hz)
    have h' : (∑ x ∈ cubeSites ω₀ z (Θ.m + 1), (piExtend ℓ.Z σ z x : ℝ)) = 0 := by
      exact_mod_cast this
    rw [h', neg_zero]

/-- The entries of the total pole are at most `N(m, d)`. -/
theorem abs_listTotalPole_le (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (x : Site d) :
    |listTotalPole ℓ.Z σ x| ≤ majorantDegree d Θ.m := by
  by_cases h : ∃ z ∈ ℓ.Z, x ∈ cubeSites ω₀ z (Θ.m + 1)
  · obtain ⟨z, hz, hx⟩ := h
    rw [listTotalPole_eq_of_mem hH hσ hz hx]
    have := listMajorant_freq_abs_le (piExtend_mem_freq hσ hz) x
    rw [← Int.cast_abs, abs_neg]
    exact_mod_cast this
  · push Not at h
    rw [listTotalPole_eq_zero_of_forall_notMem hσ h, abs_zero]
    positivity

/-- The total pole vanishes on the `K'`-neighbourhoods of the annuli. -/
theorem listTotalPole_eq_zero_of_mem_annulusNbhd (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {K' L₀ i : ℕ}
    (hK' : 4 * (Θ.m + 1 + K') + listD Θ n < 4 * listD Θ n) {x : Site d}
    (hx : x ∈ annulusNbhd (listStarts Θ n ℓ.o) (listD Θ n) L₀ K' i) :
    listTotalPole ℓ.Z σ x = 0 := by
  refine Finset.sum_eq_zero fun z hz => ?_
  have : piExtend ℓ.Z σ z x = 0 := by
    by_contra hne
    have hx' := (mem_cubeSites_of_piExtend_ne_zero hσ hne).2
    exact notMem_annulusNbhd_of_mem_listCentres (by have := hH.five_le_K; omega) hH.valid hK'
      (hH.label.subset_centres hz) ((mem_cubeSites.1 hx').1) L₀ i hx
  simp [this]

/-- The potential of the poles `f_z` over `Q_{D²}(o)` is the potential of the total pole over
`⋃_z S_z`. -/
theorem sum_sum_mul_eq_listTotalPole (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (g : Site d → Site d → ℝ) (x : Site d) :
    ∑ z ∈ ℓ.Z, ∑ y ∈ siteCubeAt ℓ.o (listD Θ n ^ 2), g x y * ((-piExtend ℓ.Z σ z y : ℤ) : ℝ) =
      ∑ y ∈ poleSites ω₀ ℓ.Z Θ.m, g x y * listTotalPole ℓ.Z σ y := by
  have hK : 1 ≤ Γ.K := by have := hH.five_le_K; omega
  have key : ∀ z ∈ ℓ.Z, ∀ S : Finset (Site d), cubeSites ω₀ z (Θ.m + 1) ⊆ S →
      ∑ y ∈ S, g x y * ((-piExtend ℓ.Z σ z y : ℤ) : ℝ) =
        ∑ y ∈ cubeSites ω₀ z (Θ.m + 1), g x y * ((-piExtend ℓ.Z σ z y : ℤ) : ℝ) := by
    intro z hz S hS
    refine (Finset.sum_subset hS fun y _ hy => ?_).symm
    have : piExtend ℓ.Z σ z y = 0 := by
      by_contra hne
      exact hy (mem_cubeSites_of_piExtend_ne_zero hσ hne).2
    simp [this]
  simp only [listTotalPole, Finset.mul_sum]
  rw [Finset.sum_comm (s := poleSites ω₀ ℓ.Z Θ.m)]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [key z hz _ (fun y hy => mem_siteCubeAt_of_mem_cubeSites hK hH.valid hH.scale
      (succ_m_le_listD hH) (hH.label.subset_centres hz) hy),
    key z hz (poleSites ω₀ ℓ.Z Θ.m) (fun y hy => Finset.mem_biUnion.2 ⟨z, hz, hy⟩)]

/-! ### The choice list of a copy -/

/-- The choice list `c p = -σ_{y + p e₁}` of the pattern with left endpoint `y`. -/
noncomputable def listChoice (Γ : ListEnv d) (m : ℕ) (Z : Finset (Site d))
    (σ : ∀ z ∈ Z, Site d → ℤ) (y : Site d) : ℤ → Site d → ℤ :=
  fun p x => -piExtend Z σ (patternCentre (listProtectSetup Γ m) y p) x

theorem listChoice_ne_zero (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {y x : Site d} {p : ℤ}
    (h : listChoice Γ Θ.m ℓ.Z σ y p x ≠ 0) :
    patternCentre (listProtectSetup Γ Θ.m) y p ∈ ℓ.Z ∧
      x ∈ cubeSites ω₀ (patternCentre (listProtectSetup Γ Θ.m) y p) (Θ.m + 1) :=
  mem_cubeSites_of_piExtend_ne_zero hσ (neg_ne_zero.1 h)

/-- A choice list is neutral on every finite set containing its support. -/
theorem sum_listChoice_eq_zero (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {y : Site d} {p : ℤ}
    {T : Finset (Site d)} (hT : ∀ x, listChoice Γ Θ.m ℓ.Z σ y p x ≠ 0 → x ∈ T) :
    ∑ x ∈ T, listChoice Γ Θ.m ℓ.Z σ y p x = 0 := by
  classical
  set z := patternCentre (listProtectSetup Γ Θ.m) y p with hz
  by_cases hzZ : z ∈ ℓ.Z
  · have hs : ∑ x ∈ cubeSites ω₀ z (Θ.m + 1), listChoice Γ Θ.m ℓ.Z σ y p x = 0 := by
      have := listMajorant_freq_sum (piExtend_mem_freq hσ hzZ)
      simp only [listChoice, Finset.sum_neg_distrib, ← hz, this, neg_zero]
    have h1 : ∑ x ∈ T, listChoice Γ Θ.m ℓ.Z σ y p x =
        ∑ x ∈ T ∩ cubeSites ω₀ z (Θ.m + 1), listChoice Γ Θ.m ℓ.Z σ y p x :=
      (Finset.sum_subset Finset.inter_subset_left fun x hxT hx =>
        of_not_not fun h => hx (Finset.mem_inter.2 ⟨hxT, (listChoice_ne_zero hσ h).2⟩)).symm
    have h2 : ∑ x ∈ cubeSites ω₀ z (Θ.m + 1), listChoice Γ Θ.m ℓ.Z σ y p x =
        ∑ x ∈ T ∩ cubeSites ω₀ z (Θ.m + 1), listChoice Γ Θ.m ℓ.Z σ y p x :=
      (Finset.sum_subset Finset.inter_subset_right fun x hxS hx =>
        of_not_not fun h => hx (Finset.mem_inter.2 ⟨hT x h, hxS⟩)).symm
    rw [h1, ← h2, hs]
  · exact Finset.sum_eq_zero fun x _ => of_not_not fun h => hzZ (listChoice_ne_zero hσ h).1

/-- The choice list of a copy is admissible: its poles are pattern coefficients, and the nonzero
ones are good choices. -/
theorem isAdmissibleList_listChoice (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (y : Site d) (j : ℕ) :
    IsAdmissibleList (listProtectSetup Γ Θ.m) Θ.s₀ ω₀ j y (listChoice Γ Θ.m ℓ.Z σ y) := by
  intro p _
  set z := patternCentre (listProtectSetup Γ Θ.m) y p with hz
  have hsupp := fun x (h : listChoice Γ Θ.m ℓ.Z σ y p x ≠ 0) =>
    mem_siteCubeAt.2 (mem_cubeSites.1 (listChoice_ne_zero hσ h).2).1
  refine ⟨⟨fun x hx => of_not_not fun h => hx (hsupp x h), fun x => ?_,
    sum_listChoice_eq_zero hσ hsupp⟩, fun hne => ?_⟩
  · by_cases h : listChoice Γ Θ.m ℓ.Z σ y p x = 0
    · rw [h, abs_zero]
      exact Int.natCast_nonneg _
    · have := listMajorant_freq_abs_le (piExtend_mem_freq hσ (listChoice_ne_zero hσ h).1) x
      change |-piExtend ℓ.Z σ z x| ≤ _
      rwa [abs_neg]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
    have hzZ := (listChoice_ne_zero hσ hx).1
    refine ⟨fun x hx => (mem_cubeSites.1 (listChoice_ne_zero hσ hx).2).2,
      (hH.good.centre z hzZ).2.1, fun hmem => ?_⟩
    have hpe : piExtend ℓ.Z σ z ≠ 0 := fun h0 => hx (by simp [listChoice, ← hz, h0])
    refine listMajorant_freq_notMem (piExtend_mem_freq hσ hzZ) hpe ?_
    have : (fun x : cubeSites ω₀ z (Θ.m + 1) => piExtend ℓ.Z σ z x) =
        -(fun x : cubeSites ω₀ z (Θ.m + 1) => listChoice Γ Θ.m ℓ.Z σ y p x) := by
      funext x
      simp [listChoice, ← hz]
    rw [this]
    exact neg_mem hmem

/-! ### Geometry of a copy -/

theorem abs_smul_axisPoint_le (p : ℤ) (i : Fin d) : |(p • (axisPoint 1 : Site d)) i| ≤ |p| := by
  by_cases h : (i : ℕ) = 0 <;> simp [axisPoint, h]

/-- The cubes `Q_ρ` of the centres of a copy lie in `Q_{D + D / 2}(y)`. -/
theorem mem_latticeCube_of_centre {y x : Site d} {p : ℤ} {ρ D : ℕ} (hp0 : 0 ≤ p)
    (hp4 : 4 * p ≤ D) (hρ : ρ ≤ D) (hx : x ∈ latticeCube (y + p • axisPoint 1) ρ) :
    x ∈ latticeCube y (D + D / 2) := by
  intro i
  have h1 := hx i
  rw [Pi.add_apply] at h1
  have h2 := abs_smul_axisPoint_le (d := d) p i
  rw [abs_of_nonneg hp0] at h2
  have h3 := abs_sub_le (x i) ((y + p • axisPoint 1 : Site d) i) (y i)
  rw [Pi.add_apply, add_sub_cancel_left] at h3
  have h4 : ((ρ + p : ℤ)) ≤ ((D + D / 2 : ℕ) : ℤ) := by omega
  linarith

/-- The cubes `Q_ρ` of the centres of another copy avoid `Q_{2 D}(y)`, when `ρ ≤ D`. -/
theorem notMem_latticeCube_of_ne {o x : Site d} {ρ D u u' : ℕ} {q : ℤ} (hd : 0 < d)
    (hq0 : 0 ≤ q) (hq4 : 4 * q ≤ D) (hne : u' ≠ u) (hρ : ρ ≤ D) (hD : 1 ≤ D)
    (hx : x ∈ latticeCube (o + axisPoint (20 * D * (u' : ℤ)) + q • axisPoint 1) ρ) :
    x ∉ latticeCube (o + axisPoint (20 * D * (u : ℤ))) (2 * D) := by
  intro hxc
  have c1 := hx ⟨0, hd⟩
  have c2 := hxc ⟨0, hd⟩
  have hD' : (1 : ℤ) ≤ D := by exact_mod_cast hD
  have hρ' : (ρ : ℤ) ≤ D := by exact_mod_cast hρ
  have hD0 : (0 : ℤ) ≤ 20 * D := by positivity
  have h3 := abs_sub_le ((o + axisPoint (20 * D * (u' : ℤ)) + q • axisPoint 1 : Site d) ⟨0, hd⟩)
    (x ⟨0, hd⟩) ((o + axisPoint (20 * D * (u : ℤ)) : Site d) ⟨0, hd⟩)
  rw [abs_sub_comm _ (x ⟨0, hd⟩)] at h3
  push_cast at c2
  have hw : (o + axisPoint (20 * D * (u' : ℤ)) + q • axisPoint 1 : Site d) ⟨0, hd⟩ -
      (o + axisPoint (20 * D * (u : ℤ)) : Site d) ⟨0, hd⟩ = 20 * D * ((u' : ℤ) - u) + q := by
    simp [axisPoint]
    ring
  rw [hw] at h3
  rcases lt_or_gt_of_ne hne with h | h
  · have hk : (u' : ℤ) + 1 ≤ u := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hD0
    have h4 := neg_abs_le (20 * (D : ℤ) * ((u' : ℤ) - u) + q)
    nlinarith
  · have hk : (u : ℤ) + 1 ≤ u' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left hk hD0
    have h4 := le_abs_self (20 * (D : ℤ) * ((u' : ℤ) - u) + q)
    nlinarith

/-- Near the left endpoint of a copy, the total pole is the sum of the choice list of the copy. -/
theorem listTotalPole_eq_listPole (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) {u : ℕ} {y x : Site d}
    (hy : y = ℓ.o + axisPoint (20 * listD Θ n * (u : ℤ)))
    (hx : x ∈ cubeSites ω₀ y (listD Θ n + listD Θ n / 2)) :
    listTotalPole ℓ.Z σ x = ((listPole (listProtectSetup Γ Θ.m) Θ.s₀ (listExp (scale d n) Θ.s₀)
      (listChoice Γ Θ.m ℓ.Z σ y) x : ℤ) : ℝ) := by
  classical
  have hd : 0 < d := by have := hH.two_le_d; omega
  have hK : 1 ≤ Γ.K := by have := hH.five_le_K; omega
  have hD := succ_m_le_listD hH
  have hinj : Function.Injective (patternCentre (listProtectSetup Γ Θ.m) y) := fun p p' h => by
    simpa [patternCentre, listProtectSetup, axisPoint] using congrFun h ⟨0, hd⟩
  set pos := patternPositions Θ.s₀ (listProtectSetup Γ Θ.m).b₀ (listExp (scale d n) Θ.s₀)
    with hpos
  have hlist : (((listPole (listProtectSetup Γ Θ.m) Θ.s₀ (listExp (scale d n) Θ.s₀)
      (listChoice Γ Θ.m ℓ.Z σ y) x : ℤ)) : ℝ) =
      ∑ p ∈ pos, ((-piExtend ℓ.Z σ (patternCentre (listProtectSetup Γ Θ.m) y p) x : ℤ) : ℝ) := by
    simp only [listPole, listChoice, Int.cast_sum, hpos]
  rw [hlist, ← Finset.sum_image (f := fun z => ((-piExtend ℓ.Z σ z x : ℤ) : ℝ))
    fun p _ p' _ h => hinj h]
  unfold listTotalPole
  have hzero : ∀ z, z ∉ ℓ.Z → ((-piExtend ℓ.Z σ z x : ℤ) : ℝ) = 0 := fun z hz => by
    simp [piExtend, hz]
  rw [Finset.sum_subset (Finset.subset_union_left
    (s₂ := pos.image (patternCentre (listProtectSetup Γ Θ.m) y))) fun z _ hz => hzero z hz]
  refine (Finset.sum_subset Finset.subset_union_right fun z hz hz' => ?_).symm
  have hzZ : z ∈ ℓ.Z := (Finset.mem_union.1 hz).resolve_right hz'
  by_contra hne
  have hpe : piExtend ℓ.Z σ z x ≠ 0 := fun h0 => hne (by simp [h0])
  have hxz := (mem_cubeSites_of_piExtend_ne_zero hσ hpe).2
  obtain ⟨u', hu', q, hq, hq0, hq4, hzeq⟩ :=
    exists_start_of_mem_listCentres hK hH.valid (hH.label.subset_centres hzZ)
  by_cases huu : u' = u
  · subst huu
    exact hz' (Finset.mem_image.2 ⟨q, hq, by simp only [patternCentre, hy, hzeq]; rfl⟩)
  · have hxl : x ∈ latticeCube z (Θ.m + 1) := (mem_cubeSites.1 hxz).1
    rw [hzeq] at hxl
    refine notMem_latticeCube_of_ne hd hq0 hq4 huu (by omega) (by omega) hxl ?_
    rw [← hy]
    intro i
    refine ((mem_cubeSites.1 hx).1 i).trans ?_
    exact_mod_cast (by omega : listD Θ n + listD Θ n / 2 ≤ 2 * listD Θ n)

/-- **The moment lower bound**, by (protect). If some frequency of the choice is nonzero, then
about the left endpoint `y₀` of its copy the total pole is neutral on `V ∩ Q_r(y₀)`,
`r = D + ⌊D / 2⌋`, with moment at least `exp(-P₀ - s^{1.3})` against the chosen lift. -/
theorem exists_listMoment (hH : ListMajHyp Γ Θ cstar c₁ n ℓ ω₀)
    (hσ : σ ∈ ℓ.Z.pi (listMajorant Γ Θ ω₀).freq) (hne : ∃ z, ∃ hz : z ∈ ℓ.Z, σ z hz ≠ 0) :
    ∃ y₀ ∈ listStarts Θ n ℓ.o,
      ∑ x ∈ cubeSites ω₀ y₀ (listD Θ n + listD Θ n / 2), listTotalPole ℓ.Z σ x = 0 ∧
      protectBound d Θ.s₀ (listExp (scale d n) Θ.s₀) ≤
        |∑ x ∈ cubeSites ω₀ y₀ (listD Θ n + listD Θ n / 2),
          listTotalPole ℓ.Z σ x * chosenLift ω₀ x Γ.coord| := by
  classical
  obtain ⟨z₁, hz₁, hne⟩ := hne
  have hK : 1 ≤ Γ.K := by have := hH.five_le_K; omega
  have hD := succ_m_le_listD hH
  have hb : 1 ≤ Γ.K * Θ.m := by simpa using Nat.mul_le_mul hK hH.valid.one_le_m
  have hfit := patternPositions_listExp_fit hb hH.valid.largeBase (scale d n)
  obtain ⟨u, hu, q₁, hq₁, -, -, hzeq⟩ :=
    exists_start_of_mem_listCentres hK hH.valid (hH.label.subset_centres hz₁)
  set y₀ := ℓ.o + axisPoint (20 * listD Θ n * (u : ℤ)) with hy₀
  refine ⟨y₀, mem_listStarts_iff.2 ⟨u, hu, rfl⟩, ?_⟩
  have hsupp : ∀ p ∈ patternPositions Θ.s₀ (listProtectSetup Γ Θ.m).b₀
      (listExp (scale d n) Θ.s₀), ∀ x, listChoice Γ Θ.m ℓ.Z σ y₀ p x ≠ 0 →
        x ∈ cubeSites ω₀ y₀ (listD Θ n + listD Θ n / 2) := fun p hp x h => by
    obtain ⟨hp0, hp4⟩ := hfit p hp
    have hx := (listChoice_ne_zero hσ h).2
    exact mem_cubeSites.2 ⟨mem_latticeCube_of_centre hp0 hp4 (by omega) (mem_cubeSites.1 hx).1,
      (mem_cubeSites.1 hx).2⟩
  have hcast := fun x (hx : x ∈ cubeSites ω₀ y₀ (listD Θ n + listD Θ n / 2)) =>
    listTotalPole_eq_listPole hH hσ hy₀ hx
  have hcoord := hH.good.lifts (fun b => ω₀ b)
  rw [overwrite_restrict] at hcoord
  have hne' : ∃ p ∈ patternPositions Θ.s₀ (listProtectSetup Γ Θ.m).b₀
      (listExp (scale d n) Θ.s₀), listChoice Γ Θ.m ℓ.Z σ y₀ p ≠ 0 := by
    refine ⟨q₁, hq₁, fun h0 => hne ?_⟩
    have hc1 : patternCentre (listProtectSetup Γ Θ.m) y₀ q₁ = z₁ := by rw [hzeq]; rfl
    funext x
    have := congrFun h0 x
    simp only [listChoice, hc1, Pi.zero_apply, neg_eq_zero] at this
    rwa [piExtend_of_mem σ hz₁] at this
  have hun : ∀ p ∈ patternPositions Θ.s₀ (listProtectSetup Γ Θ.m).b₀
      (listExp (scale d n) Θ.s₀), listChoice Γ Θ.m ℓ.Z σ y₀ p ≠ 0 →
      ¬ IsMarkedSite (listProtectSetup Γ Θ.m) (liftMoment Γ.coord) Θ.s₀ ω₀
        (patternCentre (listProtectSetup Γ Θ.m) y₀ p) := fun p _ hp => by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
    exact (hH.good.centre _ (listChoice_ne_zero hσ hx).1).2.2.1
  have hTz : ∀ x, x ∉ cubeSites ω₀ y₀ (listD Θ n + listD Θ n / 2) →
      listPole (listProtectSetup Γ Θ.m) Θ.s₀ (listExp (scale d n) Θ.s₀)
        (listChoice Γ Θ.m ℓ.Z σ y₀) x = 0 := fun x hx =>
    Finset.sum_eq_zero fun p hp => of_not_not fun h => hx (hsupp p hp x h)
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_congr rfl hcast, ← Int.cast_sum]
    norm_cast
    simp only [listPole]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun p hp => sum_listChoice_eq_zero hσ (hsupp p hp)
  · refine (protect_coordinateLift hcoord.1 hcoord.2 Γ.coord
      (isAdmissibleList_listChoice hH hσ y₀ _) hne' hun hTz).trans (le_of_eq ?_)
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hcast x hx]

end SandpileBall
