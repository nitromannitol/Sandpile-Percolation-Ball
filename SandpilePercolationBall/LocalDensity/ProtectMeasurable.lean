import SandpilePercolationBall.LocalDensity.ProtectNeutral
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas

/-!
# Measurability of exceptional patterns and of the marking

The admissibility of a fixed choice list is a measurable event: it involves finitely many events
`{x ∈ V}`, the events `{shiftConfig z ω ∈ E}` and the membership of fixed charges in the local
lattices. An exceptional pattern is a union over the choice lists, and only the values of a list
at the positions of the pattern matter, where admissible lists take finitely supported values; so
the union may be taken over the countable set `ℤ →₀ (ℤ^d →₀ ℤ)`. The marking is a countable union
of exceptional patterns.

The moment enters through the events `{ω | f is neutral on V and |β ω f| < t}`. They are assumed
measurable for a σ-algebra `M` containing the Borel sets of configurations; the conclusion is
measurability for `M`. With `M` the Borel σ-algebra this gives measurable events, and with `M`
the σ-algebra of null measurable sets for a measure `μ` it gives null measurable events, which is
the relevant case when the moment is only almost everywhere equal to a random variable.

## Main statements

* `SandpileBall.measurableSet_isAdmissibleList`: admissibility is measurable.
* `SandpileBall.measurableSet_isExceptionalPattern_of_le`,
  `SandpileBall.measurableSet_isMarkedSite_of_le`: measurability for a σ-algebra `M`.
* `SandpileBall.measurableSet_isMarkedSite`, `SandpileBall.nullMeasurableSet_isMarkedSite`: the
  marking is measurable, resp. null measurable.
-/

namespace SandpileBall

open MeasureTheory Finset

variable {d : ℕ}

/-! ### Borel events of the configuration -/

section Borel

theorem measurableSet_shiftConfig_mem {E : Set (Config d)} (hE : MeasurableSet E) (z : Site d) :
    MeasurableSet {ω : Config d | shiftConfig z ω ∈ E} := by
  have h := (shiftConfigEquiv z).measurable hE
  rw [coe_shiftConfigEquiv] at h
  exact h

/-- The membership of the restriction of a fixed ambient charge to `S_z` in the local lattice of
`z` is a measurable event. -/
theorem measurableSet_restrict_mem_localLattice (z : Site d) (m A : ℕ) (g : Site d → ℤ) :
    MeasurableSet {ω : Config d |
      (fun x : cubeSites ω z (m + 1) => g x) ∈ localLattice ω z m A} := by
  have heq : {ω : Config d | (fun x : cubeSites ω z (m + 1) => g x) ∈ localLattice ω z m A} =
      ⋃ T ∈ (siteCubeAt z (m + 1)).powerset, {ω | cubeSites ω z (m + 1) = T} ∩
        {ω | (fun y : T => g y) ∈ representableLattice ω T (latticeCube z (A * m))} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, mem_powerset]
    constructor
    · intro h
      exact ⟨cubeSites ω z (m + 1), fun x hx =>
        mem_siteCubeAt_iff_mem_latticeCube.2 (mem_cubeSites.1 hx).1, rfl, h⟩
    · rintro ⟨T, -, hT, h⟩
      subst hT
      exact h
  rw [heq]
  exact MeasurableSet.biUnion (countable_toSet _) fun T _ =>
    (measurableSet_cubeSites_eq z (m + 1) T).inter
      (measurableSet_mem_representableLattice T _ _)

/-- Neutrality of a fixed pole on the infinite cluster is a measurable event. -/
theorem measurableSet_isNeutralPoleOn (f : Site d → ℤ) :
    MeasurableSet {ω : Config d | IsNeutralPoleOn ω f} := by
  have heq : {ω : Config d | IsNeutralPoleOn ω f} = ⋃ S : Finset (Site d),
      (⋂ x ∈ S, {ω | x ∈ infiniteCluster ω}) ∩
        {_ω | (∀ x, x ∉ S → f x = 0) ∧ ∑ x ∈ S, f x = 0} := by
    ext ω
    simp only [IsNeutralPoleOn, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_iInter, Set.subset_def, mem_coe]
  rw [heq]
  exact MeasurableSet.iUnion fun S => (MeasurableSet.biInter (countable_toSet S)
    fun x _ => measurableSet_mem_infiniteCluster x).inter (MeasurableSet.const _)

variable {P : ProtectSetup d}

/-- Good choices at a fixed centre form a measurable event. -/
theorem measurableSet_isGoodChoice (hE : MeasurableSet P.E) (z : Site d) (g : Site d → ℤ) :
    MeasurableSet {ω : Config d | IsGoodChoice P ω z g} := by
  have heq : {ω : Config d | IsGoodChoice P ω z g} =
      (⋂ x, {ω | g x ≠ 0 → x ∈ infiniteCluster ω}) ∩ {ω | shiftConfig z ω ∈ P.E} ∩
        {ω | (fun x : cubeSites ω z (P.m + 1) => g x) ∈ localLattice ω z P.m P.A}ᶜ := by
    ext ω
    simp only [IsGoodChoice, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff, and_assoc]
  rw [heq]
  refine ((MeasurableSet.iInter fun x => ?_).inter (measurableSet_shiftConfig_mem hE z)).inter
    (measurableSet_restrict_mem_localLattice z P.m P.A g).compl
  by_cases hx : g x = 0
  · convert MeasurableSet.univ using 1
    exact Set.eq_univ_of_forall fun ω h => absurd hx h
  · convert measurableSet_mem_infiniteCluster x using 1
    ext ω
    exact ⟨fun h => h hx, fun h _ => h⟩

/-- Admissibility of a fixed choice list is a measurable event. -/
theorem measurableSet_isAdmissibleList (hE : MeasurableSet P.E) (s₀ j : ℕ) (start : Site d)
    (c : ℤ → Site d → ℤ) : MeasurableSet {ω : Config d | IsAdmissibleList P s₀ ω j start c} := by
  have heq : {ω : Config d | IsAdmissibleList P s₀ ω j start c} =
      ⋂ p ∈ patternPositions s₀ P.b₀ j, {ω | IsPatternCoeff P (patternCentre P start p) (c p) ∧
        (c p ≠ 0 → IsGoodChoice P ω (patternCentre P start p) (c p))} := by
    ext ω
    simp only [IsAdmissibleList, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  refine MeasurableSet.biInter (countable_toSet _) fun p _ => ?_
  by_cases hco : IsPatternCoeff P (patternCentre P start p) (c p)
  · by_cases hc : c p = 0
    · convert MeasurableSet.univ using 1
      exact Set.eq_univ_of_forall fun ω => ⟨hco, fun h => absurd hc h⟩
    · convert measurableSet_isGoodChoice hE (patternCentre P start p) (c p) using 1
      ext ω
      exact ⟨fun h => h.2 hc, fun h => ⟨hco, fun _ => h⟩⟩
  · convert MeasurableSet.empty using 1
    exact Set.eq_empty_of_forall_notMem fun ω h => hco h.1

end Borel

/-! ### Reduction to finitely supported lists -/

section Truncation

variable {P : ProtectSetup d} {s₀ j : ℕ} {start : Site d}

/-- The truncation of a choice list to the positions of the pattern and to the cubes `Q_{m+1}` of
their centres, as a finitely supported list of finitely supported poles. -/
noncomputable def truncList (P : ProtectSetup d) (s₀ j : ℕ) (start : Site d)
    (c : ℤ → Site d → ℤ) : ℤ →₀ (Site d →₀ ℤ) :=
  Finsupp.onFinset (patternPositions s₀ P.b₀ j)
    (fun p => if p ∈ patternPositions s₀ P.b₀ j then
      Finsupp.onFinset (siteCubeAt (patternCentre P start p) (P.m + 1))
        (fun x => if x ∈ siteCubeAt (patternCentre P start p) (P.m + 1) then c p x else 0)
        (fun x hx => by
          by_contra h
          simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hx)
      else 0)
    (fun p hp => by
      by_contra h
      simp only [h, ↓reduceIte, ne_eq, not_true_eq_false] at hp)

theorem truncList_apply {c : ℤ → Site d → ℤ} {p : ℤ} (hp : p ∈ patternPositions s₀ P.b₀ j)
    (hc : IsPatternCoeff P (patternCentre P start p) (c p)) :
    (fun x => truncList P s₀ j start c p x) = c p := by
  funext x
  simp only [truncList, Finsupp.onFinset_apply, hp, ↓reduceIte]
  by_cases hx : x ∈ siteCubeAt (patternCentre P start p) (P.m + 1)
  · simp only [hx, ↓reduceIte]
  · simp only [hx, ↓reduceIte]
    exact (hc.1 x hx).symm

/-- A property of lists which only depends on their values at the positions of the pattern, and
which forces coefficients there, holds for some list if and only if it holds for some finitely
supported list. -/
theorem exists_list_iff_exists_finsupp {Q : (ℤ → Site d → ℤ) → Prop}
    (hQ : ∀ c c', (∀ p ∈ patternPositions s₀ P.b₀ j, c p = c' p) → Q c → Q c')
    (hco : ∀ c, Q c → ∀ p ∈ patternPositions s₀ P.b₀ j,
      IsPatternCoeff P (patternCentre P start p) (c p)) :
    (∃ c, Q c) ↔ ∃ L : ℤ →₀ (Site d →₀ ℤ), Q fun p x => L p x := by
  refine ⟨fun ⟨c, hc⟩ => ⟨truncList P s₀ j start c, hQ c _ (fun p hp => ?_) hc⟩,
    fun ⟨L, hL⟩ => ⟨_, hL⟩⟩
  exact (truncList_apply hp (hco c hc p hp)).symm

variable {ω : Config d} {c c' : ℤ → Site d → ℤ}

theorem isAdmissibleList_congr (h : ∀ p ∈ patternPositions s₀ P.b₀ j, c p = c' p) :
    IsAdmissibleList P s₀ ω j start c ↔ IsAdmissibleList P s₀ ω j start c' :=
  forall₂_congr fun p hp => by rw [h p hp]

theorem listPole_congr (h : ∀ p ∈ patternPositions s₀ P.b₀ j, c p = c' p) :
    listPole P s₀ j c = listPole P s₀ j c' :=
  funext fun x => sum_congr rfl fun p hp => by rw [h p hp]

end Truncation

/-! ### Measurability for a σ-algebra containing the Borel sets -/

section Generic

variable {P : ProtectSetup d} {β : Config d → (Site d → ℤ) → ℝ}

/-- The events `{f neutral on V, |β ω f| ≥ t}` are measurable along with the events
`{f neutral on V, |β ω f| < t}`. -/
theorem measurableSet_isNeutralPoleOn_le_of_le {M : MeasurableSpace (Config d)}
    (hM : MeasurableSpace.pi ≤ M)
    (hβ : ∀ f t, MeasurableSet[M] {ω | IsNeutralPoleOn ω f ∧ |β ω f| < t}) (f : Site d → ℤ)
    (t : ℝ) : MeasurableSet[M] {ω | IsNeutralPoleOn ω f ∧ t ≤ |β ω f|} := by
  have heq : {ω | IsNeutralPoleOn ω f ∧ t ≤ |β ω f|} =
      {ω | IsNeutralPoleOn ω f} \ {ω | IsNeutralPoleOn ω f ∧ |β ω f| < t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_lt]
    exact ⟨fun h => ⟨h.1, fun _ => h.2⟩, fun h => ⟨h.1, h.2 h.1⟩⟩
  rw [heq]
  exact (hM _ (measurableSet_isNeutralPoleOn f)).diff (hβ f t)

/-- **Measurability of exceptional patterns.** If the events `{f neutral on V, |β ω f| < t}` are
measurable for a σ-algebra `M` containing the Borel sets, so are the exceptional patterns. -/
theorem measurableSet_isExceptionalPattern_of_le (hE : MeasurableSet P.E)
    {M : MeasurableSpace (Config d)} (hM : MeasurableSpace.pi ≤ M)
    (hβ : ∀ f t, MeasurableSet[M] {ω | IsNeutralPoleOn ω f ∧ |β ω f| < t}) (s₀ j : ℕ)
    (start : Site d) : MeasurableSet[M] {ω | IsExceptionalPattern P β s₀ ω j start} := by
  have hadm := fun j c => hM _ (measurableSet_isAdmissibleList hE s₀ j start c)
  cases j with
  | zero =>
    have heq : {ω | IsExceptionalPattern P β s₀ ω 0 start} = ⋃ L : ℤ →₀ (Site d →₀ ℤ),
        {ω | IsAdmissibleList P s₀ ω 0 start (fun p x => L p x)} ∩
          {_ω | ∃ p ∈ patternPositions s₀ P.b₀ 0, (fun x => L p x) ≠ 0} ∩
          {ω | IsNeutralPoleOn ω (listPole P s₀ 0 fun p x => L p x) ∧
            |β ω (listPole P s₀ 0 fun p x => L p x)| < protectBound d s₀ 0} := by
      ext ω
      simp only [IsExceptionalPattern, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      rw [exists_list_iff_exists_finsupp (j := 0) (start := start) (fun c c' h hc => ?_)
        fun c hc => fun p hp => (hc.1 p hp).1]
      · refine exists_congr fun L => ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.1.isNeutralPoleOn, h.2.2⟩,
          fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
      · rw [← isAdmissibleList_congr h, ← listPole_congr h]
        obtain ⟨p, hp, hp'⟩ := hc.2.1
        exact ⟨hc.1, ⟨p, hp, by rwa [← h p hp]⟩, hc.2.2⟩
    rw [heq]
    exact MeasurableSet.iUnion fun L =>
      ((hadm 0 _).inter (MeasurableSet.const _)).inter (hβ _ _)
  | succ j =>
    have hsh := fun p (hp : p ∈ patternPositions s₀ P.b₀ j) =>
      mem_patternPositions_succ_right (P := P) hp
    have heq : {ω | IsExceptionalPattern P β s₀ ω (j + 1) start} = ⋃ L : ℤ →₀ (Site d →₀ ℤ),
        {ω | IsAdmissibleList P s₀ ω (j + 1) start (fun p x => L p x)} ∩
          ({ω | IsNeutralPoleOn ω (listPole P s₀ j fun p x => L p x) ∧
              protectBound d s₀ j ≤ |β ω (listPole P s₀ j fun p x => L p x)|} ∪
            {ω | IsNeutralPoleOn ω
                (listPole P s₀ j fun p x => L (p + patternShift s₀ P.b₀ j) x) ∧
              protectBound d s₀ j ≤
                |β ω (listPole P s₀ j fun p x => L (p + patternShift s₀ P.b₀ j) x)|}) ∩
          {ω | IsNeutralPoleOn ω (listPole P s₀ (j + 1) fun p x => L p x) ∧
            |β ω (listPole P s₀ (j + 1) fun p x => L p x)| < protectBound d s₀ (j + 1)} := by
      ext ω
      simp only [IsExceptionalPattern, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_union]
      rw [exists_list_iff_exists_finsupp (j := j + 1) (start := start) (fun c c' h hc => ?_)
        fun c hc => fun p hp => (hc.1 p hp).1]
      · refine exists_congr fun L => ⟨fun h => ⟨⟨h.1, ?_⟩, h.1.isNeutralPoleOn, h.2.2⟩,
          fun h => ⟨h.1.1, ?_, h.2.2⟩⟩
        · rcases h.2.1 with hl | hr
          · exact Or.inl ⟨h.1.left.isNeutralPoleOn, hl⟩
          · exact Or.inr ⟨h.1.isNeutralPoleOn_right, hr⟩
        · rcases h.1.2 with hl | hr
          · exact Or.inl hl.2
          · exact Or.inr hr.2
      · have hl : ∀ p ∈ patternPositions s₀ P.b₀ j, c p = c' p := fun p hp =>
          h p (mem_patternPositions_succ_left hp)
        have hr : ∀ p ∈ patternPositions s₀ P.b₀ j,
            c (p + patternShift s₀ P.b₀ j) = c' (p + patternShift s₀ P.b₀ j) :=
          fun p hp => h _ (hsh p hp)
        rw [← isAdmissibleList_congr h, ← listPole_congr h, ← listPole_congr hl,
          ← listPole_congr (c := fun p => c (p + patternShift s₀ P.b₀ j)) hr]
        exact hc
    rw [heq]
    exact MeasurableSet.iUnion fun L => ((hadm (j + 1) _).inter
      ((measurableSet_isNeutralPoleOn_le_of_le hM hβ _ _).union
        (measurableSet_isNeutralPoleOn_le_of_le hM hβ _ _))).inter (hβ _ _)

/-- The marked sites are the centres of the exceptional translates of the patterns. -/
theorem setOf_isMarkedSite_eq (s₀ : ℕ) (x : Site d) :
    {ω | IsMarkedSite P β s₀ ω x} = ⋃ j, ⋃ p ∈ patternPositions s₀ P.b₀ j,
      {ω | IsExceptionalPattern P β s₀ ω j (x - p • P.e)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨j, start, hex, p, hp, rfl⟩
    refine ⟨j, p, hp, ?_⟩
    simpa [patternCentre] using hex
  · rintro ⟨j, p, hp, hex⟩
    exact ⟨j, _, hex, p, hp, by simp [patternCentre]⟩

/-- **Measurability of the marking**, for a σ-algebra `M` containing the Borel sets. -/
theorem measurableSet_isMarkedSite_of_le (hE : MeasurableSet P.E)
    {M : MeasurableSpace (Config d)} (hM : MeasurableSpace.pi ≤ M)
    (hβ : ∀ f t, MeasurableSet[M] {ω | IsNeutralPoleOn ω f ∧ |β ω f| < t}) (s₀ : ℕ)
    (x : Site d) : MeasurableSet[M] {ω | IsMarkedSite P β s₀ ω x} := by
  rw [setOf_isMarkedSite_eq]
  exact MeasurableSet.iUnion fun j => MeasurableSet.biUnion (countable_toSet _) fun p _ =>
    measurableSet_isExceptionalPattern_of_le hE hM hβ s₀ j _

end Generic

/-! ### Measurable and null measurable marking -/

variable {P : ProtectSetup d} {β : Config d → (Site d → ℤ) → ℝ}

/-- **The marking is measurable** when the moments of neutral poles are measurable. -/
theorem measurableSet_isMarkedSite (hE : MeasurableSet P.E)
    (hβ : ∀ f t, MeasurableSet {ω : Config d | IsNeutralPoleOn ω f ∧ |β ω f| < t}) (s₀ : ℕ)
    (x : Site d) : MeasurableSet {ω | IsMarkedSite P β s₀ ω x} :=
  measurableSet_isMarkedSite_of_le hE le_rfl hβ s₀ x

/-- **The marking is null measurable** when the moments of neutral poles are null measurable,
e.g. almost everywhere equal to random variables. -/
theorem nullMeasurableSet_isMarkedSite (μ : Measure (Config d)) (hE : MeasurableSet P.E)
    (hβ : ∀ f t, NullMeasurableSet {ω : Config d | IsNeutralPoleOn ω f ∧ |β ω f| < t} μ)
    (s₀ : ℕ) (x : Site d) : NullMeasurableSet {ω | IsMarkedSite P β s₀ ω x} μ :=
  measurableSet_isMarkedSite_of_le (M := NullMeasurableSpace.instMeasurableSpace (μ := μ)) hE
    (fun _ ht => MeasurableSet.nullMeasurableSet (μ := μ) ht) hβ s₀ x

/-- **Exceptional patterns are null measurable** when the moments of neutral poles are. -/
theorem nullMeasurableSet_isExceptionalPattern (μ : Measure (Config d))
    (hE : MeasurableSet P.E)
    (hβ : ∀ f t, NullMeasurableSet {ω : Config d | IsNeutralPoleOn ω f ∧ |β ω f| < t} μ)
    (s₀ j : ℕ) (start : Site d) :
    NullMeasurableSet {ω | IsExceptionalPattern P β s₀ ω j start} μ :=
  measurableSet_isExceptionalPattern_of_le (M := NullMeasurableSpace.instMeasurableSpace (μ := μ))
    hE (fun _ ht => MeasurableSet.nullMeasurableSet (μ := μ) ht) hβ s₀ j start

end SandpileBall
