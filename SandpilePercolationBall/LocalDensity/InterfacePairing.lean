import SandpilePercolationBall.LocalDensity.Interface

/-!
# Pairing integer charges with phases

For a finitely supported `w` on the lattice, the graph Laplacian is symmetric:
`∑_y (L w)(y) • u(y) = ∑_y w(y) • (L u)(y)` (summation by parts). Two consequences for phases on
a finite set `S`, both obtained by pairing a phase with a representable charge `L w`:

* A phase `r` in the annihilator of `LL(S)` (or of a lattice of charges represented by witnesses
  supported in `P`) satisfies `L r = 0` in `𝕋` at every site `x` of `V ∩ P` that lies in `S` with
  all its open neighbours: test `r` against the charge `L δ_x`. In particular the phase potentials
  `v_{D_m(z)}(r)` of the test events are defined by their characterization for every phase in the
  annihilator of `LL(S_z)` or of `localLattice ω z m A` with `A ≥ 1`.
* The reduction modulo one of a real function harmonic on `V ∩ P` lies in the annihilator of
  every lattice of charges represented by witnesses supported in `P`, so the Haar law of the
  annihilator is invariant under the corresponding shift.

## Main statements

* `sum_laplacian_single_smul`, `sum_laplacian_smul_eq_sum_smul_laplacian`: summation by parts.
* `laplacian_extendPhase_eq_zero`, `laplacian_extendPhase_eq_zero_of_compactLattice`,
  `laplacian_extendPhase_eq_zero_of_localLattice`: phases in the annihilators are harmonic modulo
  one; `phasePotential_spec_of_compactLattice`, `phasePotential_spec_of_localLattice`: hence the
  phase potentials read by the test events satisfy their characterization.
* `coe_mem_torusAnnihilator_of_laplacian_eq_zero`, `map_add_haarAnnihilator`,
  `map_add_coe_haarAnnihilator`: invariance of the Haar laws under harmonic shifts.
-/

open MeasureTheory UnitAddTorus

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Summation by parts -/

section SummationByParts

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Pairing the charge `L δ_x` with `u` over a finite set containing `x` and its open neighbours
gives `(L u)(x)`. -/
theorem sum_laplacian_single_smul {x : Site d} {B : Finset (Site d)} (hx : x ∈ B)
    (hB : ∀ y, OpenAdj ω x y → y ∈ B) (u : Site d → M) :
    ∑ y ∈ B, laplacian ω (Pi.single x (1 : R)) y • u y = laplacian ω u x := by
  classical
  have key : ∀ y, laplacian ω (Pi.single x (1 : R)) y • u y = ∑ i : Fin d,
      (((if ω (y, i) ∧ y = x then u y else 0) -
          (if ω (y, i) ∧ y = x - unitVec i then u y else 0)) +
        ((if ω (y - unitVec i, i) ∧ y = x then u y else 0) -
          (if ω (y - unitVec i, i) ∧ y = x + unitVec i then u y else 0))) := by
    intro y
    unfold laplacian
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h₁ : y + unitVec i = x ↔ y = x - unitVec i := eq_sub_iff_add_eq.symm
    have h₂ : y - unitVec i = x ↔ y = x + unitVec i := sub_eq_iff_eq_add
    simp only [Pi.single_apply, h₁, h₂]
    by_cases hω : ω (y, i) <;> by_cases hω' : ω (y - unitVec i, i) <;>
      simp only [hω, hω', true_and, false_and, ite_true, ite_false, add_smul, sub_smul, ite_smul,
        one_smul, zero_smul, Bool.false_eq_true, add_zero, zero_add, sub_self]
  simp only [key]
  rw [Finset.sum_comm]
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Each of the four sums has at most one nonzero term.
  have hsingle : ∀ (Q : Site d → Prop) [DecidablePred Q] (a : Site d),
      (Q a → a ∈ B) → ∑ y ∈ B, (if Q y ∧ y = a then u y else 0) = if Q a then u a else 0 := by
    intro Q _ a ha
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [hba]) fun haB => by
      simp only [and_true]
      split_ifs with hQa
      · exact absurd (ha hQa) haB
      · rfl]
    simp
  rw [hsingle (fun y => ω (y, i) = true) x fun _ => hx,
    hsingle (fun y => ω (y, i) = true) (x - unitVec i) fun h => hB _ (openAdj_sub_unitVec h),
    hsingle (fun y => ω (y - unitVec i, i) = true) x fun _ => hx,
    hsingle (fun y => ω (y - unitVec i, i) = true) (x + unitVec i) fun h => hB _
      (openAdj_add_unitVec (by simpa using h))]
  simp only [add_sub_cancel_right]
  split_ifs <;> abel

/-- **Summation by parts.** Let `w` vanish off a finite set `A`, and let `B` contain `A` and every
open neighbour of a site of `A`. Then `∑_{y ∈ B} (L w)(y) • u(y) = ∑_{y ∈ B} w(y) • (L u)(y)`. -/
theorem sum_laplacian_smul_eq_sum_smul_laplacian {A B : Finset (Site d)} {w : Site d → R}
    (hw : ∀ y, y ∉ A → w y = 0) (hAB : A ⊆ B) (hB : ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∈ B)
    (u : Site d → M) :
    ∑ y ∈ B, laplacian ω w y • u y = ∑ y ∈ B, w y • laplacian ω u y := by
  classical
  have hw' : w = fun z => ∑ x ∈ A, w x * (Pi.single x (1 : R) : Site d → R) z := by
    funext z
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs with hz
    · rfl
    · exact hw z hz
  have hL : ∀ y, laplacian ω w y = ∑ x ∈ A, w x * laplacian ω (Pi.single x (1 : R)) y := by
    intro y
    conv_lhs => rw [hw']
    rw [laplacian_finset_sum_apply]
    exact Finset.sum_congr rfl fun x _ => laplacian_const_mul_apply ω (w x) _ y
  simp only [hL, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum]
  rw [← Finset.sum_subset hAB fun y _ hy => by rw [hw y hy, zero_smul]]
  exact Finset.sum_congr rfl fun x hx => by
    rw [sum_laplacian_single_smul (hAB hx) (hB x hx)]

end SummationByParts

/-- Every finite set of sites is contained in a finite set that also contains the open neighbours
of its sites. -/
theorem exists_finset_superset_openAdj (A : Finset (Site d)) :
    ∃ B : Finset (Site d), A ⊆ B ∧ ∀ x ∈ A, ∀ y, OpenAdj ω x y → y ∈ B := by
  classical
  refine ⟨A ∪ A.biUnion fun x => Finset.univ.image (fun i => x + unitVec i) ∪
    Finset.univ.image (fun i => x - unitVec i), Finset.subset_union_left, fun x hx y hxy => ?_⟩
  obtain ⟨i, hi⟩ := hxy.exists_eq_add_or_eq_sub
  refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, ?_⟩)
  rcases hi with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-! ### Phases in the annihilators are harmonic modulo one -/

section Harmonic

variable {S : Finset (Site d)} {P : Set (Site d)}

/-- The charge `L δ_x`, restricted to `S`, is represented by `δ_x` as soon as `x` lies in
`V ∩ P` and in `S` together with its open neighbours. -/
theorem laplacian_single_mem_representableLattice {x : Site d} (hxS : x ∈ S) (hxP : x ∈ P)
    (hxV : x ∈ infiniteCluster ω) (hnb : ∀ y, OpenAdj ω x y → y ∈ S) :
    (fun s : S => laplacian ω (Pi.single x (1 : ℤ)) s) ∈ representableLattice ω S P := by
  classical
  have hcast :
      (fun y => (((Pi.single x (1 : ℤ) : Site d → ℤ) y : ℤ) : ℝ)) = Pi.single x (1 : ℝ) := by
    funext y
    simp only [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨Pi.single x 1, (Set.finite_singleton x).subset (Pi.support_single_subset),
    Pi.support_single_subset.trans (Set.singleton_subset_iff.2 ⟨hxP, hxV⟩), fun y => ?_⟩
  by_cases hy : y ∈ S
  · rw [extendByZero_of_mem _ hy, ← laplacian_intCast, hcast]
  · rw [extendByZero_of_notMem _ hy, Int.cast_zero]
    have hyx : y ≠ x := fun h => hy (h ▸ hxS)
    refine laplacian_apply_eq_zero (by simp [hyx]) fun z hyz => ?_
    have hzx : z ≠ x := fun h => hy (hnb y (h ▸ hyz.symm))
    simp [hzx]

/-- **Phases are harmonic modulo one.** Let `r` be a phase on `S` in the annihilator of the
charges represented by witnesses supported in `P`. Then `L r = 0` in `𝕋` at every site `x` of
`V ∩ P` that lies in `S` together with its open neighbours. -/
theorem laplacian_extendPhase_eq_zero {r : S → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (representableLattice ω S P)) {x : Site d} (hxS : x ∈ S)
    (hxP : x ∈ P) (hxV : x ∈ infiniteCluster ω) (hnb : ∀ y, OpenAdj ω x y → y ∈ S) :
    laplacian ω (extendPhase r) x = 0 := by
  have h := hr _ (laplacian_single_mem_representableLattice hxS hxP hxV hnb)
  rw [← sum_laplacian_single_smul (R := ℤ) hxS hnb, ← h]
  exact (Finset.sum_coe_sort S fun y => laplacian ω (Pi.single x (1 : ℤ)) y • extendPhase r y).symm
    |>.trans (Finset.sum_congr rfl fun s _ => by rw [extendPhase_coe])

/-- An open neighbour of a site of the cluster ball `D_m(z)` lies in `S_z = V ∩ Q_{m+1}(z)`. -/
theorem mem_cubeSites_of_openAdj_of_mem_clusterBall {z x y : Site d} {m : ℕ}
    (hx : x ∈ clusterBall ω z m) (hxy : OpenAdj ω x y) : y ∈ cubeSites ω z (m + 1) := by
  rcases mem_or_mem_stencil_of_openAdj hx hxy with hy | hy
  · exact clusterBall_subset_cubeSites ω z m hy
  · exact stencil_clusterBall_subset_cubeSites ω z m hy

/-- A phase on `S_z` in the annihilator of `LL(S_z)` is harmonic modulo one on `D_m(z)`. -/
theorem laplacian_extendPhase_eq_zero_of_compactLattice {z : Site d} {m : ℕ}
    {r : cubeSites ω z (m + 1) → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (compactLattice ω (cubeSites ω z (m + 1)))) :
    ∀ x ∈ clusterBall ω z m, laplacian ω (extendPhase r) x = 0 := fun x hx =>
  laplacian_extendPhase_eq_zero hr (clusterBall_subset_cubeSites ω z m hx) (Set.mem_univ x)
    (mem_clusterBall.1 hx).1 fun _ hxy => mem_cubeSites_of_openAdj_of_mem_clusterBall hx hxy

/-- A phase on `S_z` in the local group `𝒯_z`, the annihilator of `localLattice ω z m A` with
`A ≥ 1`, is harmonic modulo one on `D_m(z)`. -/
theorem laplacian_extendPhase_eq_zero_of_localLattice {z : Site d} {m A : ℕ} (hA : 1 ≤ A)
    {r : cubeSites ω z (m + 1) → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (localLattice ω z m A)) :
    ∀ x ∈ clusterBall ω z m, laplacian ω (extendPhase r) x = 0 := by
  intro x hx
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  refine laplacian_extendPhase_eq_zero hr (clusterBall_subset_cubeSites ω z m hx) (fun i => ?_)
    hxV fun _ hxy => mem_cubeSites_of_openAdj_of_mem_clusterBall hx hxy
  have h₁ : |x i - z i| < (m : ℤ) := by
    exact_mod_cast abs_sub_lt_of_dist_toEuclidean_lt hxz i
  have h₂ : (m : ℤ) ≤ ((A * m : ℕ) : ℤ) := by
    exact_mod_cast Nat.le_mul_of_pos_left m hA
  exact h₁.le.trans h₂

/-- For a phase `r` on `S_z` in the annihilator of `LL(S_z)`, the phase potential
`v_{D_m(z)}(r)` read by the test events satisfies its characterization. -/
theorem phasePotential_spec_of_compactLattice {z : Site d} {m : ℕ}
    {r : cubeSites ω z (m + 1) → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (compactLattice ω (cubeSites ω z (m + 1)))) :
    let D := clusterBall ω z m
    (∀ x, ((phasePotential ω D (extendPhase r) x : ℝ) : UnitAddCircle) = extendPhase r x) ∧
      (∀ x, x ∉ D → phasePotential ω D (extendPhase r) x = fracRep (extendPhase r x)) ∧
      ∃ s : Site d → ℤ, (∀ x ∈ D, laplacian ω (phasePotential ω D (extendPhase r)) x = s x) ∧
        IsStableOn ω s D ∧ IsBurnable ω s D :=
  phasePotential_spec (coe_clusterBall_subset z m)
    (laplacian_extendPhase_eq_zero_of_compactLattice hr)

/-- For a phase `r` on `S_z` in the local group `𝒯_z` with `A ≥ 1`, the phase potential
`v_{D_m(z)}(r)` read by the test events satisfies its characterization. -/
theorem phasePotential_spec_of_localLattice {z : Site d} {m A : ℕ} (hA : 1 ≤ A)
    {r : cubeSites ω z (m + 1) → UnitAddCircle}
    (hr : r ∈ torusAnnihilator (localLattice ω z m A)) :
    let D := clusterBall ω z m
    (∀ x, ((phasePotential ω D (extendPhase r) x : ℝ) : UnitAddCircle) = extendPhase r x) ∧
      (∀ x, x ∉ D → phasePotential ω D (extendPhase r) x = fracRep (extendPhase r x)) ∧
      ∃ s : Site d → ℤ, (∀ x ∈ D, laplacian ω (phasePotential ω D (extendPhase r)) x = s x) ∧
        IsStableOn ω s D ∧ IsBurnable ω s D :=
  phasePotential_spec (coe_clusterBall_subset z m)
    (laplacian_extendPhase_eq_zero_of_localLattice hA hr)

end Harmonic

/-! ### Invariance under harmonic shifts -/

section Shift

variable {S : Finset (Site d)} {P : Set (Site d)}

/-- **Harmonic shifts.** If the real function `u` is harmonic at every site of `V ∩ P`, then its
reduction modulo one, restricted to `S`, lies in the annihilator of the charges on `S` represented
by witnesses supported in `P`: pair a charge `L w` with `u` and sum by parts. -/
theorem coe_mem_torusAnnihilator_of_laplacian_eq_zero {u : Site d → ℝ}
    (hu : ∀ x ∈ P, x ∈ infiniteCluster ω → laplacian ω u x = 0) :
    (fun s : S => (u s : UnitAddCircle)) ∈ torusAnnihilator (representableLattice ω S P) := by
  classical
  rintro f ⟨w, hwf, hwP, hw⟩
  obtain ⟨B, hAB, hB⟩ := exists_finset_superset_openAdj (ω := ω) hwf.toFinset
  have hwA : ∀ y, y ∉ hwf.toFinset → w y = 0 := fun y hy => by
    simpa only [Set.Finite.mem_toFinset, Function.mem_support, not_not] using hy
  have hsum : ∑ s : S, (f s : ℝ) * u s = 0 := by
    calc ∑ s : S, (f s : ℝ) * u s = ∑ y ∈ S, (extendByZero S f y : ℝ) * u y := by
          rw [← Finset.sum_coe_sort S]
          exact Finset.sum_congr rfl fun s _ => by rw [extendByZero_of_mem f s.2]
      _ = ∑ y ∈ S ∪ B, (extendByZero S f y : ℝ) * u y :=
          Finset.sum_subset Finset.subset_union_left fun y _ hy => by
            rw [extendByZero_of_notMem f hy, Int.cast_zero, zero_mul]
      _ = ∑ y ∈ S ∪ B, laplacian ω w y • u y :=
          Finset.sum_congr rfl fun y _ => by rw [hw y, smul_eq_mul]
      _ = ∑ y ∈ S ∪ B, w y • laplacian ω u y :=
          sum_laplacian_smul_eq_sum_smul_laplacian hwA (hAB.trans Finset.subset_union_right)
            (fun x hx y hxy => Finset.subset_union_right (hB x hx y hxy)) u
      _ = 0 := Finset.sum_eq_zero fun y _ => by
          by_cases hwy : w y = 0
          · rw [hwy, zero_smul]
          · obtain ⟨hyP, hyV⟩ := hwP hwy
            rw [hu y hyP hyV, smul_zero]
  have hcoe : ((∑ s : S, (f s : ℝ) * u s : ℝ) : UnitAddCircle) =
      ∑ s : S, f s • (u s : UnitAddCircle) := by
    simp only [← zsmul_eq_mul, ← AddCircle.coe_zsmul]
    exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
  rw [← hcoe, hsum, AddCircle.coe_zero]

/-- **Translation invariance of the Haar laws.** Translating by a point of the annihilator
`Λ^⊥` preserves the Haar probability measure of `Λ^⊥`. -/
theorem map_add_haarAnnihilator {ι : Type*} [Fintype ι] {Λ : AddSubgroup (ι → ℤ)}
    {c : ι → UnitAddCircle} (hc : c ∈ torusAnnihilator Λ) :
    (haarAnnihilator Λ).map (· + c) = haarAnnihilator Λ := by
  classical
  have hmeas : Measurable fun r : ι → UnitAddCircle => r + c :=
    (continuous_id.add continuous_const).measurable
  refine eq_haarAnnihilator_of_integral_mFourier fun f => ?_
  rw [integral_map hmeas.aemeasurable (mFourier f).continuous.aestronglyMeasurable]
  simp only [mFourier_add_apply, integral_mul_const, integral_mFourier_haarAnnihilator]
  split_ifs with hf
  · rw [one_mul, (mFourier_eq_one_iff f c).2 (hc f hf)]
  · rw [zero_mul]

/-- **Invariance under harmonic shifts.** If the real function `u` is harmonic at every site of
`V ∩ P`, shifting a phase on `S` by `u` modulo one preserves the Haar law of the annihilator of
the charges represented by witnesses supported in `P`. -/
theorem map_add_coe_haarAnnihilator {u : Site d → ℝ}
    (hu : ∀ x ∈ P, x ∈ infiniteCluster ω → laplacian ω u x = 0) :
    (haarAnnihilator (representableLattice ω S P)).map
        (· + fun s : S => (u s : UnitAddCircle)) =
      haarAnnihilator (representableLattice ω S P) :=
  map_add_haarAnnihilator (coe_mem_torusAnnihilator_of_laplacian_eq_zero hu)

/-- **Invariance of the local Haar law under harmonic shifts.** Shifting a phase on `S_z` by a
real function harmonic on `V ∩ Q_{Am}(z)`, reduced modulo one, preserves the Haar law of the local
group `𝒯_z`. -/
theorem map_add_coe_localHaar {z : Site d} {m A : ℕ} {u : Site d → ℝ}
    (hu : ∀ x ∈ latticeCube z (A * m), x ∈ infiniteCluster ω → laplacian ω u x = 0) :
    (localHaar ω z m A).map (· + fun s : cubeSites ω z (m + 1) => (u s : UnitAddCircle)) =
      localHaar ω z m A :=
  map_add_coe_haarAnnihilator hu

/-- **Invariance of the Haar law of phases under harmonic shifts.** Shifting a phase on `S` by a
real function harmonic on the infinite cluster, reduced modulo one, preserves the Haar law of the
annihilator of `LL(S)`. -/
theorem map_add_coe_haarAnnihilator_compactLattice {u : Site d → ℝ}
    (hu : ∀ x ∈ infiniteCluster ω, laplacian ω u x = 0) :
    (haarAnnihilator (compactLattice ω S)).map (· + fun s : S => (u s : UnitAddCircle)) =
      haarAnnihilator (compactLattice ω S) :=
  map_add_coe_haarAnnihilator fun x _ hx => hu x hx

end Shift

end SandpileBall
