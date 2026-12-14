import SandpilePercolationBall.LocalDensity.Interface
import SandpilePercolationBall.LocalDensity.StationaryThresholdShift
import SandpilePercolationBall.Percolation.ConnectivityThreshold

/-!
# Translation covariance of the functions `v_D(r)` and of the Haar laws

The configuration `shiftConfig v ω` is `ω` seen from `v`: its bond at `x` is the bond of `ω` at
`x + v`. We show that the cubes of the infinite cluster, stability, forbidden subconfigurations,
the functions `v_D(r)`, the lattices of charges with compact potentials and the Haar laws of
Section 3.3 are transported by the translation.

## Main statements

* `map_reindex_haarAnnihilator`: a bijection of the index sets transports the Haar laws.
* `phasePotential_shiftConfig`: covariance of `v_D(r)`.
* `map_haarAnnihilator_compactLattice_shiftConfig`, `map_localHaar_shiftConfig`: covariance of
  the Haar laws.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ}

/-! ### Reindexing the Haar laws of annihilators -/

section Reindex

variable {S S' : Type*}

/-- The map `r ↦ r ∘ e`, for a bijection `e : S' ≃ S` of index sets, as a measurable equivalence
`𝕋^S ≃ 𝕋^{S'}`. -/
def torusReindex (e : S' ≃ S) : (S → UnitAddCircle) ≃ᵐ (S' → UnitAddCircle) where
  toFun r s' := r (e s')
  invFun r s := r (e.symm s)
  left_inv r := funext fun s => by simp only [Equiv.apply_symm_apply]
  right_inv r := funext fun s' => by simp only [Equiv.symm_apply_apply]
  measurable_toFun := Measurable.of_eval fun s' => measurable_pi_apply (e s')
  measurable_invFun := Measurable.of_eval fun s => measurable_pi_apply (e.symm s)

@[simp]
theorem coe_torusReindex (e : S' ≃ S) : ⇑(torusReindex e) = fun r s' => r (e s') :=
  rfl

/-- Along a bijection `e : S' ≃ S`, the extension of a charge `f` on `S'` is `f ∘ e⁻¹`. -/
theorem extendByZero_hom_equiv (e : S' ≃ S) (f : S' → ℤ) :
    Function.ExtendByZero.hom ℤ e f = fun s => f (e.symm s) := by
  funext s
  conv_lhs => rw [← e.apply_symm_apply s]
  exact e.injective.extend_apply f 0 (e.symm s)

variable [Fintype S] [Fintype S'] (Λ : AddSubgroup (S → ℤ))

/-- **Haar laws under a bijection.** For a bijection `e : S' ≃ S` of finite index sets, the image of
the Haar law on `Λ^⊥ ⊆ 𝕋^S` under `r ↦ r ∘ e` is the Haar law on the annihilator of
`{f | f ∘ e⁻¹ ∈ Λ}`. -/
theorem map_reindex_haarAnnihilator (e : S' ≃ S) :
    (haarAnnihilator Λ).map (fun r s' => r (e s')) =
      haarAnnihilator (Λ.comap (Function.ExtendByZero.hom ℤ e)) :=
  map_restrict_haarAnnihilator Λ e.injective

/-- For a bijection `e : S' ≃ S`, the Haar probability of `B ⊆ 𝕋^{S'}` for the pulled back lattice
is the Haar probability, for `Λ`, of the `r` with `r ∘ e ∈ B`. -/
theorem haarAnnihilator_comap_reindex_apply (e : S' ≃ S) (B : Set (S' → UnitAddCircle)) :
    haarAnnihilator (Λ.comap (Function.ExtendByZero.hom ℤ e)) B =
      haarAnnihilator Λ ((fun r s' => r (e s')) ⁻¹' B) := by
  rw [← map_reindex_haarAnnihilator, ← coe_torusReindex, MeasurableEquiv.map_apply]

end Reindex

/-! ### Cubes of the infinite cluster -/

section Cubes

variable {v z x : Site d} {n : ℕ} {ω : Config d}

/-- A site `x` lies in the cube `V ∩ Q_n(z)` of the shifted configuration `shiftConfig v ω` if
and only if `x + v` lies in the cube `V ∩ Q_n(z + v)` of `ω`. -/
theorem mem_cubeSites_shiftConfig :
    x ∈ cubeSites (shiftConfig v ω) z n ↔ x + v ∈ cubeSites ω (z + v) n := by
  rw [mem_cubeSites, mem_cubeSites, mem_infiniteCluster_shiftConfig, ← preimage_add_latticeCube v,
    Set.mem_preimage]

/-- The cube `V ∩ Q_n(z)` of the shifted configuration `shiftConfig v ω` is the cube
`V ∩ Q_n(z + v)` of `ω`, translated by `-v`. -/
theorem cubeSites_shiftConfig (v z : Site d) (n : ℕ) (ω : Config d) :
    cubeSites (shiftConfig v ω) z n =
      (cubeSites ω (z + v) n).map (Equiv.subRight v).toEmbedding := by
  ext x
  rw [Finset.mem_map_equiv, Equiv.subRight_symm_apply, mem_cubeSites_shiftConfig]

/-- The translation `x ↦ x + v` as a bijection from the cube `V ∩ Q_n(z)` of the shifted
configuration `shiftConfig v ω` onto the cube `V ∩ Q_n(z + v)` of `ω`. -/
def cubeSitesShiftEquiv (v z : Site d) (n : ℕ) (ω : Config d) :
    cubeSites (shiftConfig v ω) z n ≃ cubeSites ω (z + v) n :=
  (Equiv.addRight v).subtypeEquiv fun _ => mem_cubeSites_shiftConfig

@[simp]
theorem coe_cubeSitesShiftEquiv_apply (s : cubeSites (shiftConfig v ω) z n) :
    (cubeSitesShiftEquiv v z n ω s : Site d) = s + v :=
  rfl

end Cubes

/-! ### Degrees, stability and burnability -/

section Degree

variable {v : Site d} {ω : Config d}

/-- The degree of `x` for the shifted configuration `shiftConfig v ω` is the degree of `x + v`
for `ω`. -/
theorem degree_shiftConfig (v : Site d) (ω : Config d) (x : Site d) :
    degree (shiftConfig v ω) x = degree ω (x + v) := by
  unfold degree bondIndicator shiftConfig
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sub_add_eq_add_sub]

/-- The number of open neighbors of `x` in `E` for the shifted configuration `shiftConfig v ω` is
the number of open neighbors of `x + v` in the translate `E + v` for `ω`. -/
theorem degreeIn_shiftConfig (v : Site d) (ω : Config d) (E : Finset (Site d)) (x : Site d) :
    degreeIn (shiftConfig v ω) E x =
      degreeIn ω (E.map (Equiv.addRight v).toEmbedding) (x + v) := by
  classical
  rw [degreeIn_eq_card_filter, degreeIn_eq_card_filter, Finset.filter_map, Finset.card_map]
  exact congrArg Finset.card (Finset.filter_congr fun y _ => openAdj_shiftConfig)

/-- If `s` is stable on `F` for `ω`, then its translate `x ↦ s (x + v)` is stable on the
translate `F - v` for the shifted configuration `shiftConfig v ω`. -/
theorem IsStableOn.shiftConfig {s : Site d → ℤ} {F : Set (Site d)} (h : IsStableOn ω s F) :
    IsStableOn (shiftConfig v ω) (fun x => s (x + v)) ((· + v) ⁻¹' F) := fun x hx => by
  rw [degree_shiftConfig]
  exact h (x + v) hx

/-- If `s` is burnable on `F` for `ω`, then its translate `x ↦ s (x + v)` is burnable on the
translate `F - v` for the shifted configuration `shiftConfig v ω`. -/
theorem IsBurnable.shiftConfig {s : Site d → ℤ} {F : Set (Site d)} (h : IsBurnable ω s F) :
    IsBurnable (shiftConfig v ω) (fun x => s (x + v)) ((· + v) ⁻¹' F) := by
  intro E hE hEF
  have hsub : ((E.map (Equiv.addRight v).toEmbedding : Finset (Site d)) : Set (Site d)) ⊆ F := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hy)
    exact hEF (Finset.mem_coe.2 hx)
  obtain ⟨y, hy, hle⟩ := h _ (hE.map (f := (Equiv.addRight v).toEmbedding)) hsub
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
  refine ⟨x, hx, ?_⟩
  rw [degreeIn_shiftConfig]
  exact hle

end Degree

/-! ### The functions `v_D(r)` -/

section PhasePotential

/-- **Translation covariance of `v_D(r)`.** Let `D' = D - v`. The function `v_{D'}` of `y ↦ R (y +
v)`
for `shiftConfig v ω` is the translate of `v_D(R)` for `ω`. -/
theorem phasePotential_shiftConfig (v : Site d) (ω : Config d) {D D' : Finset (Site d)}
    (hD : ∀ x, x ∈ D' ↔ x + v ∈ D) (R : Site d → UnitAddCircle) (x : Site d) :
    phasePotential (shiftConfig v ω) D' (fun y => R (y + v)) x = phasePotential ω D R (x + v) := by
  by_cases hyp : (D : Set (Site d)) ⊆ infiniteCluster ω ∧ ∀ y ∈ D, laplacian ω R y = 0
  · obtain ⟨hDV, hR⟩ := hyp
    obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hDV hR
    have hD'V : (D' : Set (Site d)) ⊆ infiniteCluster (shiftConfig v ω) := fun y hy =>
      mem_infiniteCluster_shiftConfig.2 (hDV ((hD y).1 hy))
    have hsub : (D' : Set (Site d)) ⊆ (· + v) ⁻¹' (D : Set (Site d)) := fun y hy => (hD y).1 hy
    have h := phasePotential_eq_of (ω := shiftConfig v ω) (D := D') (r := fun y => R (y + v))
      hD'V (v := fun y => phasePotential ω D R (y + v)) (s := fun y => s (y + v))
      (fun y _ => coe_phasePotential ω D R (y + v))
      (fun y hy => phasePotential_of_notMem (mt (hD y).2 hy))
      (fun y hy => by
        rw [laplacian_shiftConfig v ω (phasePotential ω D R) y]
        exact hs (y + v) ((hD y).1 hy))
      (fun y hy => hst.shiftConfig y (hsub hy)) ((hb.shiftConfig (v := v)).mono hsub)
    exact (congrFun h x).symm
  · have hyp' : ¬((D' : Set (Site d)) ⊆ infiniteCluster (shiftConfig v ω) ∧
        ∀ y ∈ D', laplacian (shiftConfig v ω) (fun y => R (y + v)) y = 0) := by
      rintro ⟨hD'V, hR'⟩
      refine hyp ⟨fun y hy => ?_, fun y hy => ?_⟩
      · have h := hD'V (show y - v ∈ D' from (hD _).2 (by rwa [sub_add_cancel]))
        rwa [mem_infiniteCluster_shiftConfig, sub_add_cancel] at h
      · have h := hR' (y - v) ((hD _).2 (by rwa [sub_add_cancel]))
        rwa [laplacian_shiftConfig, sub_add_cancel] at h
    rw [phasePotential_of_not hyp, phasePotential_of_not hyp']

end PhasePotential

/-! ### Charges with compact potentials and the Haar laws -/

section Lattice

variable {S S' : Finset (Site d)} {v : Site d} {e : S' → S}

/-- A map of finite sets of sites that translates every site by `v` is injective. -/
theorem injective_of_coe_eq_add (he : ∀ s, (e s : Site d) = s + v) : Function.Injective e :=
  fun a b hab => Subtype.ext (add_right_cancel (by rw [← he, ← he, hab]))

/-- Transporting a charge `f` on `S'` along the translation `e : S' → S`, `s ↦ s + v`, and
extending it by zero gives at `y + v` the value at `y` of the extension of `f` by zero. -/
theorem extendByZero_extend_of_coe_eq_add (he : ∀ s, (e s : Site d) = s + v) (f : S' → ℤ)
    (y : Site d) : extendByZero S (Function.extend e f 0) (y + v) = extendByZero S' f y := by
  by_cases hy : y ∈ S'
  · have hyS : y + v ∈ S := by
      have h := (e ⟨y, hy⟩).2
      rwa [he] at h
    have hey : (⟨y + v, hyS⟩ : S) = e ⟨y, hy⟩ := Subtype.ext (he ⟨y, hy⟩).symm
    rw [extendByZero_of_mem _ hyS, extendByZero_of_mem _ hy, hey,
      (injective_of_coe_eq_add he).extend_apply]
  · rw [extendByZero_of_notMem _ hy]
    by_cases hyS : y + v ∈ S
    · rw [extendByZero_of_mem _ hyS, Function.extend_apply', Pi.zero_apply]
      rintro ⟨s, hs⟩
      have h : (s : Site d) + v = y + v := by rw [← he, hs]
      exact hy (by rw [← add_right_cancel h]; exact s.2)
    · rw [extendByZero_of_notMem _ hyS]

/-- **Translation covariance of the representable lattices.** For the translation `e : s ↦ s + v`,
a charge `f` on `S'` is representable for `shiftConfig v ω` with potential supported in `P - v` if
and only if its transport along `e` is representable for `ω` with potential supported in `P`. -/
theorem comap_representableLattice_shiftConfig (ω : Config d) (he : ∀ s, (e s : Site d) = s + v)
    (P : Set (Site d)) :
    (representableLattice ω S P).comap (Function.ExtendByZero.hom ℤ e) =
      representableLattice (shiftConfig v ω) S' ((· + v) ⁻¹' P) := by
  ext f
  rw [AddSubgroup.mem_comap, mem_representableLattice, mem_representableLattice]
  have hext : Function.ExtendByZero.hom ℤ e f = Function.extend e f 0 := rfl
  rw [hext]
  constructor
  · rintro ⟨w, hwf, hwP, hw⟩
    refine ⟨fun y => w (y + v), hwf.preimage (add_left_injective v).injOn, fun y hy => ?_,
      fun x => ?_⟩
    · have h := hwP (show y + v ∈ Function.support w from hy)
      exact ⟨h.1, mem_infiniteCluster_shiftConfig.2 h.2⟩
    · rw [laplacian_shiftConfig, hw, extendByZero_extend_of_coe_eq_add he]
  · rintro ⟨w, hwf, hwP, hw⟩
    refine ⟨fun y => w (y - v), hwf.preimage (sub_left_injective (b := v)).injOn,
      fun y hy => ?_, fun x => ?_⟩
    · have h := hwP (show y - v ∈ Function.support w from hy)
      have h₁ : y - v + v ∈ P := h.1
      have h₂ := mem_infiniteCluster_shiftConfig.1 h.2
      rw [sub_add_cancel] at h₁ h₂
      exact ⟨h₁, h₂⟩
    · have h := laplacian_shiftConfig v ω (fun y => w (y - v)) (x - v)
      simp only [add_sub_cancel_right, sub_add_cancel] at h
      rw [← h, hw, ← extendByZero_extend_of_coe_eq_add he, sub_add_cancel]

/-- **Translation covariance of `LL(S)`.** A charge on `S'` has a compact potential for
`shiftConfig v ω` if and only if its transport along `e` has one for `ω`. -/
theorem comap_compactLattice_shiftConfig (ω : Config d) (he : ∀ s, (e s : Site d) = s + v) :
    (compactLattice ω S).comap (Function.ExtendByZero.hom ℤ e) =
      compactLattice (shiftConfig v ω) S' := by
  rw [compactLattice, compactLattice, comap_representableLattice_shiftConfig ω he,
    Set.preimage_univ]

/-- **Translation covariance of the Haar laws.** The image of the Haar law on `LL(S)^⊥` for `ω`
under
`r ↦ r ∘ e` is the Haar law on `LL(S')^⊥` for `shiftConfig v ω`. -/
theorem map_haarAnnihilator_compactLattice_shiftConfig (ω : Config d)
    (he : ∀ s, (e s : Site d) = s + v) :
    (haarAnnihilator (compactLattice ω S)).map (fun r s' => r (e s')) =
      haarAnnihilator (compactLattice (shiftConfig v ω) S') := by
  rw [map_restrict_haarAnnihilator _ (injective_of_coe_eq_add he),
    comap_compactLattice_shiftConfig ω he]

/-- **Translation covariance of the local lattices** `L_z`: a charge on `S_z` lies in the lattice
for
`shiftConfig v ω` if and only if its transport along `e` lies in the lattice at `z + v` for `ω`. -/
theorem comap_localLattice_shiftConfig (ω : Config d) {z : Site d} {m A : ℕ}
    {e : cubeSites (shiftConfig v ω) z (m + 1) → cubeSites ω (z + v) (m + 1)}
    (he : ∀ s, (e s : Site d) = s + v) :
    (localLattice ω (z + v) m A).comap (Function.ExtendByZero.hom ℤ e) =
      localLattice (shiftConfig v ω) z m A := by
  rw [localLattice, localLattice, comap_representableLattice_shiftConfig ω he,
    preimage_add_latticeCube]

/-- **Translation covariance of the local Haar laws.** The image of `localHaar ω (z + v) m A`
under `r ↦ r ∘ e`, for the translation `e` from `S_z` for `shiftConfig v ω` onto `S_{z + v}` for
`ω`, is `localHaar (shiftConfig v ω) z m A`. -/
theorem map_localHaar_shiftConfig (ω : Config d) {z : Site d} {m A : ℕ}
    {e : cubeSites (shiftConfig v ω) z (m + 1) → cubeSites ω (z + v) (m + 1)}
    (he : ∀ s, (e s : Site d) = s + v) :
    (localHaar ω (z + v) m A).map (fun r s' => r (e s')) = localHaar (shiftConfig v ω) z m A := by
  rw [localHaar, localHaar, map_restrict_haarAnnihilator _ (injective_of_coe_eq_add he),
    comap_localLattice_shiftConfig ω he]

end Lattice

end SandpileBall
