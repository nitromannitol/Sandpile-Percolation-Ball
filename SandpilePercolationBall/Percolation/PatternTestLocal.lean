import SandpilePercolationBall.Percolation.PatternTestLabel

/-!
# The test `patternTest`

Fix a set `G` of configurations, a center `c` and sizes `r ≤ R`. The test `patternTest G c r R`
asks for a configuration `ω' ∈ G` with the same bonds as `ω` in `bondsNear c R`, whose infinite
cluster meets the inner cube `Q_r(c)` exactly in the sites with a local label at `Q_R(c)`.
It is determined by the bonds of `bondsNear c R`, hence it is an event, with no measurability
assumption on `G`.

Closing one bond, `closeBond b ω`, preserves the agreement of configurations on every set of
bonds, so the test after closing a bond is again determined by `bondsNear c R`, and closing a
bond outside this set does not change the test. The test `patternTestWithDeletions` asks that
the test passes for `ω` and after closing any one bond.

The test at the center `c` for `shiftConfig v ω` is the test at the center `c + v` for `ω` with
the set `shiftConfig v ⁻¹' G`. When `G` is invariant under shifts, the tests at all centers
have the same probability.

If the tests pass at unbounded sizes whose labels agree from each size to the next on `Q_r(c)`,
then the configuration `ω'` at the first size has the same infinite cluster as `ω` on `Q_r(c)`.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {G : Set (Config d)} {c : Site d} {r R : ℕ} {ω : Config d}

/-! ### The test -/

/-- The test at the cube of center `c` and size `R`, with inner size `r`: some `ω' ∈ G` agrees
with `ω` on the bonds of `bondsNear c R`, and the sites of the cube of center `c` and size `r`
in the infinite cluster of `ω'` are exactly those labeled by `ω` at the cube of size `R`. -/
def patternTest (G : Set (Config d)) (c : Site d) (r R : ℕ) (ω : Config d) : Prop :=
  ∃ ω' ∈ G, (∀ b ∈ bondsNear c R, ω' b = ω b) ∧
    ∀ x ∈ latticeCube c r, (localLabel ω c R x ↔ x ∈ infiniteCluster ω')

/-- `patternTest` at the cube of center `c` and size `R` only depends on the bonds of
`bondsNear c R`. -/
theorem dependsOn_patternTest (G : Set (Config d)) (c : Site d) (r R : ℕ) :
    DependsOn (patternTest G c r R) (bondsNear c R) := by
  intro ω₁ ω₂ h
  refine propext (exists_congr fun ω' => and_congr_right fun _ => and_congr ?_ ?_)
  · exact forall₂_congr fun b hb => by rw [h b hb]
  · exact forall₂_congr fun x _ => by rw [localLabel_congr h x]

/-- `patternTest` is an event. -/
theorem measurableSet_patternTest (G : Set (Config d)) (c : Site d) (r R : ℕ) :
    MeasurableSet {ω | patternTest G c r R ω} :=
  measurableSet_of_local (finite_bondsNear_natCast c R) fun _ _ h =>
    (dependsOn_patternTest G c r R h).to_iff

/-- A configuration in `G` passes `patternTest`, with `ω' = ω`, as soon as every labeled site of
the inner cube is in its infinite cluster. -/
theorem patternTest_of_mem (hω : ω ∈ G)
    (h : ∀ x ∈ latticeCube c r, localLabel ω c R x → x ∈ infiniteCluster ω) :
    patternTest G c r R ω :=
  ⟨ω, hω, fun _ _ => rfl, fun x hx => ⟨h x hx, localLabel_of_mem_infiniteCluster⟩⟩

/-! ### Closing one bond -/

/-- The configuration `ω` with the bond `b` closed. -/
def closeBond (b : Bond d) (ω : Config d) : Config d := Function.update ω b false

lemma closeBond_apply_of_ne {b b' : Bond d} (h : b' ≠ b) (ω : Config d) :
    closeBond b ω b' = ω b' :=
  Function.update_of_ne h _ _

/-- Closing a bond preserves the agreement of two configurations on a set of bonds. -/
lemma closeBond_apply_eq_of_forall {S : Set (Bond d)} {ω₁ ω₂ : Config d}
    (h : ∀ b' ∈ S, ω₁ b' = ω₂ b') (b : Bond d) :
    ∀ b' ∈ S, closeBond b ω₁ b' = closeBond b ω₂ b' := by
  intro b' hb'
  by_cases hbb : b' = b
  · subst hbb
    simp only [closeBond, Function.update_self]
  · rw [closeBond_apply_of_ne hbb, closeBond_apply_of_ne hbb, h b' hb']

/-- `patternTest` after closing a bond only depends on the bonds of `bondsNear c R`. -/
theorem dependsOn_patternTest_closeBond (G : Set (Config d)) (c : Site d) (r R : ℕ) (b : Bond d) :
    DependsOn (fun ω => patternTest G c r R (closeBond b ω)) (bondsNear c R) :=
  fun _ _ h => dependsOn_patternTest G c r R (closeBond_apply_eq_of_forall h b)

theorem measurableSet_patternTest_closeBond (G : Set (Config d)) (c : Site d) (r R : ℕ)
    (b : Bond d) : MeasurableSet {ω | patternTest G c r R (closeBond b ω)} :=
  measurableSet_of_local (finite_bondsNear_natCast c R) fun _ _ h =>
    (dependsOn_patternTest_closeBond G c r R b h).to_iff

/-- Closing a bond outside `bondsNear c R` does not change `patternTest`. -/
theorem patternTest_closeBond_iff_of_notMem {b : Bond d} (hb : b ∉ bondsNear c R) :
    patternTest G c r R (closeBond b ω) ↔ patternTest G c r R ω :=
  (dependsOn_patternTest G c r R fun b' hb' =>
    closeBond_apply_of_ne (by rintro rfl; exact hb hb') ω).to_iff

/-- `patternTest` passes for `ω` and for every configuration obtained from `ω` by closing one
bond. -/
def patternTestWithDeletions (G : Set (Config d)) (c : Site d) (r R : ℕ) (ω : Config d) : Prop :=
  patternTest G c r R ω ∧ ∀ b, patternTest G c r R (closeBond b ω)

/-- `patternTestWithDeletions` only depends on the bonds of `bondsNear c R`. -/
theorem dependsOn_patternTestWithDeletions (G : Set (Config d)) (c : Site d) (r R : ℕ) :
    DependsOn (patternTestWithDeletions G c r R) (bondsNear c R) := fun _ _ h =>
  propext (and_congr (dependsOn_patternTest G c r R h).to_iff
    (forall_congr' fun b => (dependsOn_patternTest_closeBond G c r R b h).to_iff))

theorem measurableSet_patternTestWithDeletions (G : Set (Config d)) (c : Site d) (r R : ℕ) :
    MeasurableSet {ω | patternTestWithDeletions G c r R ω} :=
  measurableSet_of_local (finite_bondsNear_natCast c R) fun _ _ h =>
    (dependsOn_patternTestWithDeletions G c r R h).to_iff

/-! ### Agreement of labels at unbounded sizes -/

/-- Let `R_j` be unbounded sizes such that the labels at the sizes `R_j` and `R_{j+1}` agree on
the cube of center `c` and size `r` for every `j`. If `patternTest` passes at the size `R_0`,
then `ω'` has the same infinite cluster as `ω` on the cube of size `r`. -/
theorem patternTest.exists_mem_infiniteCluster_iff {R : ℕ → ℕ} (htest : patternTest G c r (R 0) ω)
    (hR : ∀ N, ∃ j, N ≤ R j) (h : ∀ j, labelsAgree c r (R j) (R (j + 1)) ω) :
    ∃ ω' ∈ G, (∀ b ∈ bondsNear c (R 0), ω' b = ω b) ∧
      ∀ x ∈ latticeCube c r, (x ∈ infiniteCluster ω' ↔ x ∈ infiniteCluster ω) := by
  obtain ⟨ω', hω', hagree, hlab⟩ := htest
  exact ⟨ω', hω', hagree, fun x hx =>
    (hlab x hx).symm.trans (localLabel_iff_mem_infiniteCluster_of_labelsAgree hR h hx)⟩

/-! ### Translation covariance -/

/-- `patternTest` at the center `c` for `shiftConfig v ω` is `patternTest` at the center `c + v`
for `ω` with the set `shiftConfig v ⁻¹' G`. -/
theorem patternTest_shiftConfig (G : Set (Config d)) (v c : Site d) (r R : ℕ) (ω : Config d) :
    patternTest G c r R (shiftConfig v ω) ↔ patternTest (shiftConfig v ⁻¹' G) (c + v) r R ω := by
  have hcube : ∀ y : Site d, ∀ N : ℕ, y + v ∈ latticeCube (c + v) N ↔ y ∈ latticeCube c N :=
    fun y N => Set.ext_iff.1 (preimage_add_latticeCube v c N) y
  constructor
  · rintro ⟨ω', hω'G, hagree, hlab⟩
    have hinv : shiftConfig v (shiftConfig (-v) ω') = ω' := by
      have := shiftConfig_neg_shiftConfig (-v) ω'
      rwa [neg_neg] at this
    refine ⟨shiftConfig (-v) ω', by rwa [Set.mem_preimage, hinv], fun b hb => ?_, fun y hy => ?_⟩
    · obtain ⟨x, i⟩ := b
      have hb' : (x + -v, i) ∈ bondsNear c R :=
        add_mem_bondsNear_add_iff.1 (by rwa [neg_add_cancel_right])
      have := hagree _ hb'
      simp only [shiftConfig, neg_add_cancel_right] at this ⊢
      exact this
    · have hy' : y + -v ∈ latticeCube c r := (hcube _ r).1 (by rwa [neg_add_cancel_right])
      have := hlab _ hy'
      rwa [localLabel_shiftConfig, neg_add_cancel_right, ← mem_infiniteCluster_shiftConfig] at this
  · rintro ⟨ω'', hω''G, hagree, hlab⟩
    refine ⟨shiftConfig v ω'', hω''G, fun b hb => ?_, fun x hx => ?_⟩
    · obtain ⟨x, i⟩ := b
      exact hagree (x + v, i) (add_mem_bondsNear_add_iff.2 hb)
    · rw [localLabel_shiftConfig, mem_infiniteCluster_shiftConfig]
      exact hlab _ ((hcube x r).2 hx)

lemma closeBond_shiftConfig (v : Site d) (b : Bond d) (ω : Config d) :
    closeBond b (shiftConfig v ω) = shiftConfig v (closeBond (b.1 + v, b.2) ω) := by
  funext b'
  by_cases h : b' = b
  · subst h
    simp only [closeBond, shiftConfig, Function.update_self]
  · have h' : (b'.1 + v, b'.2) ≠ (b.1 + v, b.2) := fun e => by
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
      exact h (Prod.ext (add_right_cancel h₁) h₂)
    rw [closeBond_apply_of_ne h]
    change ω (b'.1 + v, b'.2) = closeBond (b.1 + v, b.2) ω (b'.1 + v, b'.2)
    rw [closeBond_apply_of_ne h']

/-- The same for `patternTestWithDeletions`. -/
theorem patternTestWithDeletions_shiftConfig (G : Set (Config d)) (v c : Site d) (r R : ℕ)
    (ω : Config d) :
    patternTestWithDeletions G c r R (shiftConfig v ω) ↔
      patternTestWithDeletions (shiftConfig v ⁻¹' G) (c + v) r R ω := by
  simp only [patternTestWithDeletions, closeBond_shiftConfig, patternTest_shiftConfig]
  refine and_congr_right fun _ => ⟨fun h b => ?_, fun h b => h _⟩
  have := h (b.1 - v, b.2)
  rwa [sub_add_cancel] at this

/-- For `G` invariant under the shift by `v`, `patternTest` at the center `c + v` is
`patternTest` at the center `c` for the shifted configuration. -/
theorem patternTest_add_iff {v : Site d} (hG : shiftConfig v ⁻¹' G = G) :
    patternTest G (c + v) r R ω ↔ patternTest G c r R (shiftConfig v ω) := by
  rw [patternTest_shiftConfig, hG]

/-- For `G` invariant under all shifts, `patternTest` at all centers has the same probability. -/
theorem measure_not_patternTest_eq (p : unitInterval) (hG : ∀ v, shiftConfig v ⁻¹' G = G)
    (c : Site d) (r R : ℕ) :
    percolation d p {ω | ¬ patternTest G c r R ω} =
      percolation d p {ω | ¬ patternTest G 0 r R ω} := by
  have hpre : {ω | ¬ patternTest G c r R ω} =
      shiftConfig c ⁻¹' {ω | ¬ patternTest G 0 r R ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [← patternTest_add_iff (hG c), zero_add]
  have hm : MeasurableSet {ω | ¬ patternTest G 0 r R ω} := (measurableSet_patternTest G 0 r R).compl
  rw [hpre, (measurePreserving_shiftConfig p c).measure_preimage hm.nullMeasurableSet]

end SandpileBall
