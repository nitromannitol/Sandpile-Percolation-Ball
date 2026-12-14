import SandpilePercolationBall.LocalDensity.PhaseStationarityCovariance

/-!
# Translation covariance of the sets `B_z(η)`

The configuration `shiftConfig v ω` is `ω` seen from `v`. The sets `B_z(η)` of Proposition 3.6
(`testEvent`) and the Haar laws of Lemma 3.2 are transported by the translation, so their Haar
probabilities are covariant: the probability of `B_0(η)` for `shiftConfig z ω` is that of `B_z(η)`
for `ω`.

## Main statements

* `comp_mem_testEvent_shiftConfig_iff`: covariance of the sets.
* `haarAnnihilator_compactLattice_testEvent_shiftConfig`, `localHaar_testEvent_shiftConfig`:
  stationarity of the probabilities.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### The sets `B_z(η)` -/

section TestEvent

variable {S S' : Finset (Site d)} {v : Site d} {e : S' → S}

/-- Let `e : S' → S` be the translation `s ↦ s + v`, with every site of `S` the translate of a site
of `S'`. The extension by zero of `r ∘ e` is the translate of the extension of `r` by zero. -/
theorem extendPhase_comp_of_coe_eq_add (he : ∀ s, (e s : Site d) = s + v)
    (hS : ∀ x, x + v ∈ S → x ∈ S') (r : S → UnitAddCircle) (y : Site d) :
    extendPhase (fun s' => r (e s')) y = extendPhase r (y + v) := by
  by_cases hy : y ∈ S'
  · have hyS : y + v ∈ S := by
      have h := (e ⟨y, hy⟩).2
      rwa [he] at h
    rw [extendPhase_of_mem _ hy, extendPhase_of_mem _ hyS]
    change r (e ⟨y, hy⟩) = r ⟨y + v, hyS⟩
    rw [show e ⟨y, hy⟩ = ⟨y + v, hyS⟩ from Subtype.ext (he ⟨y, hy⟩)]
  · rw [extendPhase_of_notMem _ hy, extendPhase_of_notMem _ fun h => hy (hS y h)]

/-- **Translation covariance of `B_z(η)`.** For the translation `e : s ↦ s + v`, a function `r` on
`S_{z + v}` lies in `B_{z + v}(η)` for `ω` if and only if `r ∘ e` lies in `B_z(η)` for
`shiftConfig v ω`. -/
theorem comp_mem_testEvent_shiftConfig_iff {z : Site d} {m : ℕ} {lam η : ℝ} {ω : Config d}
    {e : cubeSites (shiftConfig v ω) z (m + 1) → cubeSites ω (z + v) (m + 1)}
    (he : ∀ s, (e s : Site d) = s + v) (r : cubeSites ω (z + v) (m + 1) → UnitAddCircle) :
    (fun s => r (e s)) ∈ testEvent (shiftConfig v ω) z m lam η ↔
      r ∈ testEvent ω (z + v) m lam η := by
  have hext : extendPhase (fun s => r (e s)) = fun y => extendPhase r (y + v) :=
    funext (extendPhase_comp_of_coe_eq_add he (fun _ hx => mem_cubeSites_shiftConfig.2 hx) r)
  have key : ∀ x, phasePotential (shiftConfig v ω) (clusterBall (shiftConfig v ω) z m)
        (extendPhase fun s => r (e s)) x -
          lam * torsion (shiftConfig v ω) (clusterBall (shiftConfig v ω) z m) x =
      phasePotential ω (clusterBall ω (z + v) m) (extendPhase r) (x + v) -
        lam * torsion ω (clusterBall ω (z + v) m) (x + v) := fun x => by
    rw [hext, phasePotential_shiftConfig v ω (fun _ => mem_clusterBall_shiftConfig),
      torsion_shiftConfig]
  simp only [testEvent, Set.mem_ofPred_eq, key]
  constructor
  · rintro ⟨x, hx, hlt⟩
    exact ⟨x + v, mem_clusterBall_shiftConfig.1 hx, hlt⟩
  · rintro ⟨y, hy, hlt⟩
    refine ⟨y - v, mem_clusterBall_shiftConfig.2 (by rwa [sub_add_cancel]), ?_⟩
    rwa [sub_add_cancel]

end TestEvent

/-! ### Stationarity of the probabilities -/

section Stationarity

/-- **Covariance of the Haar probabilities on `LL(S_z)^⊥`.** The probability of `B_z(η)` for
`shiftConfig v ω` equals that of `B_{z + v}(η)` for `ω`. -/
theorem haarAnnihilator_compactLattice_testEvent_shiftConfig' (v z : Site d) (m : ℕ)
    (lam η : ℝ) (ω : Config d) :
    haarAnnihilator (compactLattice (shiftConfig v ω) (cubeSites (shiftConfig v ω) z (m + 1)))
        (testEvent (shiftConfig v ω) z m lam η) =
      haarAnnihilator (compactLattice ω (cubeSites ω (z + v) (m + 1)))
        (testEvent ω (z + v) m lam η) := by
  have he : ∀ s, (cubeSitesShiftEquiv v z (m + 1) ω s : Site d) = s + v := fun _ => rfl
  rw [← comap_compactLattice_shiftConfig ω he, haarAnnihilator_comap_reindex_apply]
  congr 1
  ext r
  exact comp_mem_testEvent_shiftConfig_iff he r

/-- **Covariance of the local Haar probabilities.** The `localHaar` probability of `B_z(η)` for
`shiftConfig v ω` equals that of `B_{z + v}(η)` for `ω`. -/
theorem localHaar_testEvent_shiftConfig' (v z : Site d) (m A : ℕ) (lam η : ℝ) (ω : Config d) :
    localHaar (shiftConfig v ω) z m A (testEvent (shiftConfig v ω) z m lam η) =
      localHaar ω (z + v) m A (testEvent ω (z + v) m lam η) := by
  have he : ∀ s, (cubeSitesShiftEquiv v z (m + 1) ω s : Site d) = s + v := fun _ => rfl
  rw [localHaar, localHaar, ← comap_localLattice_shiftConfig ω he,
    haarAnnihilator_comap_reindex_apply]
  congr 1
  ext r
  exact comp_mem_testEvent_shiftConfig_iff he r

/-- **Stationarity of the Haar probabilities.** The probability of `B_0(η)` for `shiftConfig z ω`,
on `LL(S_0)^⊥`, equals that of `B_z(η)` for `ω`, on `LL(S_z)^⊥`. -/
theorem haarAnnihilator_compactLattice_testEvent_shiftConfig (z : Site d) (m : ℕ) (lam η : ℝ)
    (ω : Config d) :
    haarAnnihilator (compactLattice (shiftConfig z ω) (cubeSites (shiftConfig z ω) 0 (m + 1)))
        (testEvent (shiftConfig z ω) 0 m lam η) =
      haarAnnihilator (compactLattice ω (cubeSites ω z (m + 1))) (testEvent ω z m lam η) := by
  have h := haarAnnihilator_compactLattice_testEvent_shiftConfig' z 0 m lam η ω
  rw [zero_add] at h
  exact h

/-- **Stationarity of the local Haar probabilities.** The `localHaar` probability of `B_0(η)` for
`shiftConfig z ω` equals that of `B_z(η)` for `ω`. -/
theorem localHaar_testEvent_shiftConfig (z : Site d) (m A : ℕ) (lam η : ℝ) (ω : Config d) :
    localHaar (shiftConfig z ω) 0 m A (testEvent (shiftConfig z ω) 0 m lam η) =
      localHaar ω z m A (testEvent ω z m lam η) := by
  have h := localHaar_testEvent_shiftConfig' z 0 m A lam η ω
  rw [zero_add] at h
  exact h

end Stationarity

end SandpileBall
