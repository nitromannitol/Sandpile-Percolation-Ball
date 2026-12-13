import SandpilePercolationBall.Percolation.DarioGu

/-!
# Local events and translation invariance of bond percolation

An event is *local* when it is determined by the states of the bonds of a finite set. Local
events are measurable for the product σ-algebra on `Config d`. Whether a lattice cube is
pre-good only depends on the bonds inside the cube, and whether it is good only depends on the
bonds inside the cube with the same center and three times the size; hence both events are
measurable. With the estimate of Dario and Gu on good cubes and the Borel–Cantelli lemma, almost
surely all large cubes of a fixed center are good.

The shift `shiftConfig v` of configurations along `v ∈ ℤ^d` preserves the percolation measure,
and `x ∈ C∞(shiftConfig v ω) ↔ x + v ∈ C∞(ω)`. Hence `ℙ_p(x ∈ C∞) = θ(p)` for every site `x`.

## Main statements

* `measurableSet_of_local`: an event determined by finitely many bonds is measurable.
* `measurableSet_isPreGoodCube`, `measurableSet_isGoodCube`.
* `ae_eventually_isGoodCube`: under `GoodCubeEstimate d p`, almost surely the cube of center `z`
  and size `N` is good for all large `N`.
* `measurePreserving_shiftConfig`, `mem_infiniteCluster_shiftConfig`,
  `measureReal_mem_infiniteCluster`.
-/

open MeasureTheory ProbabilityTheory Filter

namespace SandpileBall

variable {d : ℕ}

instance isProbabilityMeasure_percolation (p : unitInterval) :
    IsProbabilityMeasure (percolation d p) := by
  unfold percolation
  infer_instance

/-! ### Local events -/

/-- An event determined by the states of the bonds of a finite set `S` is measurable. -/
theorem measurableSet_of_local {A : Set (Config d)} {S : Set (Bond d)} (hS : S.Finite)
    (hA : ∀ ω ω' : Config d, (∀ b ∈ S, ω b = ω' b) → (ω ∈ A ↔ ω' ∈ A)) :
    MeasurableSet A := by
  have hA' : A = hS.toFinset.restrict ⁻¹' (hS.toFinset.restrict '' A) := by
    refine Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_
    rintro ω ⟨ω', hω', heq⟩
    refine (hA ω' ω fun b hb => ?_).1 hω'
    simpa using congrFun heq ⟨b, hS.mem_toFinset.2 hb⟩
  rw [hA']
  exact Finset.measurable_restrict _ (Set.toFinite _).measurableSet

lemma latticeCube_eq_pi (z : Site d) (N : ℕ) :
    latticeCube z N = Set.univ.pi fun i => Set.Icc (z i - N) (z i + N) := by
  ext x
  simp only [latticeCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc,
    abs_le]
  exact forall_congr' fun i => by constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

lemma finite_latticeCube (z : Site d) (N : ℕ) : (latticeCube z N).Finite := by
  rw [latticeCube_eq_pi]
  exact Set.Finite.pi fun i => Set.finite_Icc _ _

lemma center_mem_latticeCube (z : Site d) (N : ℕ) : z ∈ latticeCube z N := fun i => by simp

lemma latticeCube_mono {z : Site d} {N N' : ℕ} (h : N ≤ N') :
    latticeCube z N ⊆ latticeCube z N' :=
  fun _ hx i => (hx i).trans (by exact_mod_cast h)

/-- A cube of size `N' ≤ N` meeting the cube of center `z` and size `N` lies in the cube of
center `z` and size `3N`. -/
lemma latticeCube_subset_of_inter_nonempty {z z' : Site d} {N N' : ℕ} (hN : N' ≤ N)
    (h : (latticeCube z' N' ∩ latticeCube z N).Nonempty) :
    latticeCube z' N' ⊆ latticeCube z (3 * N) := by
  obtain ⟨w, hw', hw⟩ := h
  intro x hx i
  have h₁ := hx i
  have h₂ := hw' i
  have h₃ := hw i
  rw [abs_le] at h₁ h₂ h₃ ⊢
  push_cast
  omega

lemma openGraphIn_le_openGraph (ω : Config d) (Q : Set (Site d)) :
    openGraphIn ω Q ≤ openGraph ω :=
  fun _ _ h => h.1

lemma openGraphIn_mono (ω : Config d) {Q Q' : Set (Site d)} (h : Q ⊆ Q') :
    openGraphIn ω Q ≤ openGraphIn ω Q' :=
  fun _ _ hxy => ⟨hxy.1, h hxy.2.1, h hxy.2.2⟩

/-- The graph `openGraphIn ω Q` only depends on the states of the bonds with lower endpoint
in `Q`. -/
lemma openGraphIn_congr {ω ω' : Config d} {Q : Set (Site d)}
    (h : ∀ x ∈ Q, ∀ i, ω (x, i) = ω' (x, i)) : openGraphIn ω Q = openGraphIn ω' Q := by
  have key : ∀ x ∈ Q, ∀ y ∈ Q, (OpenAdj ω x y ↔ OpenAdj ω' x y) := fun x hx y hy =>
    exists_congr fun i => or_congr (and_congr_right fun _ => by rw [h x hx i])
      (and_congr_right fun _ => by rw [h y hy i])
  ext x y
  exact ⟨fun ⟨hxy, hx, hy⟩ => ⟨(key x hx y hy).1 hxy, hx, hy⟩,
    fun ⟨hxy, hx, hy⟩ => ⟨(key x hx y hy).2 hxy, hx, hy⟩⟩

lemma isPreGoodCube_congr {ω ω' : Config d} {z : Site d} {N : ℕ}
    (h : ∀ x ∈ latticeCube z N, ∀ i, ω (x, i) = ω' (x, i)) :
    IsPreGoodCube ω z N ↔ IsPreGoodCube ω' z N := by
  rw [IsPreGoodCube, IsPreGoodCube, openGraphIn_congr h]

lemma isGoodCube_congr {ω ω' : Config d} {z : Site d} {N : ℕ}
    (h : ∀ x ∈ latticeCube z (3 * N), ∀ i, ω (x, i) = ω' (x, i)) :
    IsGoodCube ω z N ↔ IsGoodCube ω' z N := by
  have key : ∀ (z' : Site d) (N' : ℕ), N' ≤ N → (latticeCube z' N' ∩ latticeCube z N).Nonempty →
      (IsPreGoodCube ω z' N' ↔ IsPreGoodCube ω' z' N') := fun z' N' hN hne =>
    isPreGoodCube_congr fun x hx => h x (latticeCube_subset_of_inter_nonempty hN hne hx)
  have hself : (latticeCube z N ∩ latticeCube z N).Nonempty :=
    ⟨z, center_mem_latticeCube z N, center_mem_latticeCube z N⟩
  rw [IsGoodCube, IsGoodCube]
  refine and_congr (key z N le_rfl hself) (forall₂_congr fun z' N' => ?_)
  exact ⟨fun H h₁ h₂ h₃ => (key z' N' h₂ h₃).1 (H h₁ h₂ h₃),
    fun H h₁ h₂ h₃ => (key z' N' h₂ h₃).2 (H h₁ h₂ h₃)⟩

theorem measurableSet_isPreGoodCube (z : Site d) (N : ℕ) :
    MeasurableSet {ω : Config d | IsPreGoodCube ω z N} :=
  measurableSet_of_local ((finite_latticeCube z N).prod Set.finite_univ) fun _ _ h =>
    isPreGoodCube_congr fun x hx i => h (x, i) ⟨hx, Set.mem_univ i⟩

theorem measurableSet_isGoodCube (z : Site d) (N : ℕ) :
    MeasurableSet {ω : Config d | IsGoodCube ω z N} :=
  measurableSet_of_local ((finite_latticeCube z (3 * N)).prod Set.finite_univ) fun _ _ h =>
    isGoodCube_congr fun x hx i => h (x, i) ⟨hx, Set.mem_univ i⟩

/-! ### Borel–Cantelli for good cubes -/

/-- Under the good-cube estimate, almost surely the cube of center `z` and size `N` is good for
all large `N`. -/
theorem ae_eventually_isGoodCube {p : unitInterval} (hp : GoodCubeEstimate d p) (z : Site d) :
    ∀ᵐ ω ∂(percolation d p), ∀ᶠ N in atTop, IsGoodCube ω z N := by
  obtain ⟨C, hC, hest⟩ := hp
  have hbound : ∀ N : ℕ, percolation d p {ω | IsGoodCube ω z N}ᶜ ≤
      ENNReal.ofReal (C * Real.exp (-(N : ℝ) / C)) := by
    intro N
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← measureReal_def,
      probReal_compl_eq_one_sub (measurableSet_isGoodCube z N)]
    linarith [hest z N]
  have hsum : Summable fun N : ℕ => C * Real.exp (-(N : ℝ) / C) := by
    refine ((Real.summable_exp_nat_mul_iff.2 (?_ : -1 / C < 0)).mul_left C).congr fun N => ?_
    · exact div_neg_of_neg_of_pos (by norm_num) hC
    · simp only [mul_div_assoc', mul_neg_one]
  have hfin : ∑' N, percolation d p {ω | IsGoodCube ω z N}ᶜ ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (ENNReal.ofReal_ne_top (r := ∑' N : ℕ, C * Real.exp (-(N : ℝ) / C))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun N => by positivity) hsum]
    exact ENNReal.tsum_le_tsum hbound
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with N hN
  simpa using hN

/-! ### Translation invariance -/

/-- The configuration `ω` shifted by `-v`: the bond `(x, i)` has the state of the bond
`(x + v, i)` of `ω`. -/
def shiftConfig (v : Site d) (ω : Config d) : Config d := fun b => ω (b.1 + v, b.2)

/-- `shiftConfig v` as a measurable equivalence, obtained by reindexing the bonds along
`(x, i) ↦ (x - v, i)`. -/
def shiftConfigEquiv (v : Site d) : Config d ≃ᵐ Config d :=
  MeasurableEquiv.piCongrLeft (fun _ => Bool) ((Equiv.subRight v).prodCongr (Equiv.refl _))

@[simp]
lemma coe_shiftConfigEquiv (v : Site d) : ⇑(shiftConfigEquiv v) = shiftConfig v := by
  funext ω b
  rw [shiftConfigEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
  rfl

/-- The shift of configurations preserves bond percolation. -/
theorem measurePreserving_shiftConfig (p : unitInterval) (v : Site d) :
    MeasurePreserving (shiftConfig v) (percolation d p) (percolation d p) := by
  rw [← coe_shiftConfigEquiv]
  exact ⟨(shiftConfigEquiv v).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : Bond d => bernoulliMeasure true false p) ((Equiv.subRight v).prodCongr (Equiv.refl _))⟩

lemma openAdj_shiftConfig {v x y : Site d} {ω : Config d} :
    OpenAdj (shiftConfig v ω) x y ↔ OpenAdj ω (x + v) (y + v) := by
  refine exists_congr fun i => ?_
  simp only [shiftConfig, add_right_comm x v (unitVec i), add_right_comm y v (unitVec i),
    add_left_inj]

/-- Translation by `v` is an isomorphism from the open graph of `shiftConfig v ω` onto the open
graph of `ω`. -/
def openGraphShiftIso (v : Site d) (ω : Config d) :
    openGraph (shiftConfig v ω) ≃g openGraph ω where
  toEquiv := Equiv.addRight v
  map_rel_iff' := openAdj_shiftConfig.symm

lemma reachable_shiftConfig {v x y : Site d} {ω : Config d} :
    (openGraph (shiftConfig v ω)).Reachable x y ↔ (openGraph ω).Reachable (x + v) (y + v) :=
  (SimpleGraph.Iso.reachable_iff (φ := openGraphShiftIso v ω)).symm

lemma cluster_shiftConfig (v x : Site d) (ω : Config d) :
    cluster (shiftConfig v ω) x = (· + v) ⁻¹' cluster ω (x + v) := by
  ext y
  exact reachable_shiftConfig

theorem mem_infiniteCluster_shiftConfig {v x : Site d} {ω : Config d} :
    x ∈ infiniteCluster (shiftConfig v ω) ↔ x + v ∈ infiniteCluster ω := by
  change (cluster _ x).Infinite ↔ (cluster ω (x + v)).Infinite
  rw [cluster_shiftConfig]
  exact not_congr ⟨fun h => h.of_preimage (Equiv.addRight v).surjective,
    fun h => h.preimage (add_left_injective v).injOn⟩

/-- `ℙ_p(x ∈ C∞) = θ(p)` for every site `x`. -/
theorem measureReal_mem_infiniteCluster (p : unitInterval) (x : Site d) :
    (percolation d p).real {ω | x ∈ infiniteCluster ω} = percolationProbability d p := by
  have hpre : {ω : Config d | x ∈ infiniteCluster ω} =
      shiftConfigEquiv x ⁻¹' {ω | (0 : Site d) ∈ infiniteCluster ω} := by
    ext ω
    simp [mem_infiniteCluster_shiftConfig]
  have hmp : MeasurePreserving (shiftConfigEquiv x) (percolation d p) (percolation d p) := by
    simpa using measurePreserving_shiftConfig p x
  rw [hpre, percolationProbability, measureReal_def, measureReal_def,
    hmp.measure_preimage_equiv]

end SandpileBall
