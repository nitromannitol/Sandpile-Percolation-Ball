import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import SandpilePercolationBall.LocalDensity.Interface

/-!
# Measurability of the test events

For a fixed bond configuration `ω` and a finite set `D`, the phase potential `v_D(r)` is a Borel
function of the phase `r`. Indeed `v_D(r) = fracRep ∘ r + k` for an integer function `k` vanishing
off `D`, and by the characterization of the phase potential, `k` is the integer function for which
`fracRep ∘ r + k` has an integer, stable and burnable Laplacian on `D` (or `k = 0` when `L r ≠ 0`
somewhere on `D`). For each of the countably many candidates `k`, this is a Borel condition on
`r`: the stability and burnability of an integer function on `D` only depend on its values on
`D`, which range over a countable set. Hence the test events `B_z(η)` are Borel sets of phases.

## Main statements

* `measurable_fracRep`: the representative in `[0, 1)` is a Borel function on `𝕋`.
* `measurable_laplacian`: the Laplacian of a measurable family of functions is measurable.
* `phasePotential_eq_fracRep_add_iff`: the integer part of the phase potential, characterized
  through the Laplacian of the candidates.
* `measurable_phasePotential`: the phase potential of a measurable family of phases is
  measurable.
* `measurableSet_testEvent`: the test events are Borel sets of phases.
-/

open MeasureTheory

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- The representative in `[0, 1)` is a Borel function on `𝕋`. -/
theorem measurable_fracRep : Measurable fracRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

/-- The Laplacian of a measurable family of functions is measurable. -/
theorem measurable_laplacian {X G : Type*} [MeasurableSpace X] [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSub₂ G] {F : X → Site d → G}
    (hF : ∀ y, Measurable fun a => F a y) (x : Site d) :
    Measurable fun a => laplacian ω (F a) x := by
  unfold laplacian
  refine Finset.measurable_sum _ fun i _ => Measurable.add ?_ ?_
  · by_cases h : ω (x, i) = true
    · simp only [h, ↓reduceIte]
      exact (hF x).sub (hF _)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact measurable_const
  · by_cases h : ω (x - unitVec i, i) = true
    · simp only [h, ↓reduceIte]
      exact (hF x).sub (hF _)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact measurable_const

/-- Stability on `D` only depends on the values on `D`. -/
theorem isStableOn_congr {s s' : Site d → ℤ} {D : Set (Site d)} (h : Set.EqOn s s' D) :
    IsStableOn ω s D ↔ IsStableOn ω s' D :=
  forall₂_congr fun x hx => by rw [h hx]

/-- Burnability on `D` only depends on the values on `D`. -/
private theorem isBurnable_iff_of_eqOn {s s' : Site d → ℤ} {D : Set (Site d)}
    (h : Set.EqOn s s' D) : IsBurnable ω s D ↔ IsBurnable ω s' D := by
  refine forall_congr' fun E => forall_congr' fun _ => forall_congr' fun hED => ?_
  exact exists_congr fun x => and_congr_right fun hx => by rw [h (hED hx)]

/-- **The integer part of the phase potential.** Let `D` be a finite set of sites of the infinite
cluster, `ρ` a phase and `k` an integer function on `D`. Then `v_D(ρ) = fracRep ∘ ρ + k` on `D`
exactly when either `L ρ = 0` on `D` and the Laplacian of `fracRep ∘ ρ + k` is, on `D`, an
integer, stable and burnable function, or `L ρ ≠ 0` somewhere on `D` and `k = 0`. -/
theorem phasePotential_eq_fracRep_add_iff {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (ρ : Site d → UnitAddCircle) (k : D → ℤ) :
    (∀ y ∈ D, phasePotential ω D ρ y = fracRep (ρ y) + extendByZero D k y) ↔
      ((∀ y ∈ D, laplacian ω ρ y = 0) ∧ ∃ σ : D → ℤ, IsStableOn ω (extendByZero D σ) D ∧
          IsBurnable ω (extendByZero D σ) D ∧
          ∀ y ∈ D, laplacian ω (fun y' => fracRep (ρ y') + extendByZero D k y') y =
            extendByZero D σ y) ∨
        (¬(∀ y ∈ D, laplacian ω ρ y = 0) ∧ k = 0) := by
  set v : Site d → ℝ := fun y' => fracRep (ρ y') + extendByZero D k y' with hv_def
  have hvD : ∀ y, y ∉ D → v y = fracRep (ρ y) := fun y hy => by
    simp only [hv_def, extendByZero_of_notMem k hy, Int.cast_zero, add_zero]
  by_cases hr : ∀ y ∈ D, laplacian ω ρ y = 0
  · rw [or_iff_left fun h => h.1 hr, and_iff_right hr]
    constructor
    · intro h
      have hv : v = phasePotential ω D ρ := funext fun y => by
        by_cases hy : y ∈ D
        · exact (h y hy).symm
        · rw [hvD y hy, phasePotential_of_notMem hy]
      obtain ⟨s, hs, hst, hb⟩ := exists_laplacian_phasePotential hD hr
      have hσ : Set.EqOn (extendByZero D (fun y : D => s y)) s D :=
        fun y hy => extendByZero_of_mem _ hy
      refine ⟨fun y => s y, (isStableOn_congr hσ).2 hst, (isBurnable_iff_of_eqOn hσ).2 hb,
        fun y hy => ?_⟩
      rw [hv, hs y hy, hσ hy]
    · rintro ⟨σ, hst, hb, hs⟩
      have hcoe : ∀ y ∈ D, ((v y : ℝ) : UnitAddCircle) = ρ y := fun y _ => by
        simp only [hv_def, AddCircle.coe_add, coe_fracRep, add_eq_left]
        exact (AddCircle.coe_eq_zero_iff 1).2 ⟨extendByZero D k y, by simp⟩
      have h := phasePotential_eq_of hD hcoe hvD hs hst hb
      intro y _
      rw [← h]
  · rw [or_iff_right fun h => hr h.1, and_iff_right hr, phasePotential_of_not fun h => hr h.2]
    constructor
    · intro h
      funext y
      have hy := h y y.2
      rw [extendByZero_of_mem k y.2, left_eq_add] at hy
      exact_mod_cast hy
    · rintro rfl y _
      rw [extendByZero_zero, Pi.zero_apply, Int.cast_zero, add_zero]

/-- **Measurability of the phase potential.** For a measurable family of phases `ρ`, the phase
potential `v_D(ρ a)` at a site `x` is a measurable function of `a`. -/
theorem measurable_phasePotential {X : Type*} [MeasurableSpace X] {ρ : X → Site d → UnitAddCircle}
    (hρ : ∀ y, Measurable fun a => ρ a y) (D : Finset (Site d)) (x : Site d) :
    Measurable fun a => phasePotential ω D (ρ a) x := by
  have hfr : ∀ y, Measurable fun a => fracRep (ρ a y) := fun y => measurable_fracRep.comp (hρ y)
  by_cases hD : (D : Set (Site d)) ⊆ infiniteCluster ω
  swap
  · simpa only [phasePotential_of_not fun h => hD h.1] using hfr x
  have hforall : ∀ P : Site d → X → Prop, (∀ y, MeasurableSet {a | P y a}) →
      MeasurableSet {a | ∀ y ∈ D, P y a} := fun P hP => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun y => MeasurableSet.iInter fun _ => hP y
  have hL : MeasurableSet {a | ∀ y ∈ D, laplacian ω (ρ a) y = 0} :=
    hforall _ fun y => measurable_laplacian hρ y (measurableSet_singleton 0)
  have hfib : ∀ k : D → ℤ, MeasurableSet
      {a | ∀ y ∈ D, phasePotential ω D (ρ a) y = fracRep (ρ a y) + extendByZero D k y} := by
    intro k
    simp only [phasePotential_eq_fracRep_add_iff hD, Set.ofPred_or, Set.ofPred_and,
      Set.ofPred_exists]
    refine (hL.inter (MeasurableSet.iUnion fun σ => ?_)).union
      (hL.compl.inter (MeasurableSet.const _))
    refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hforall _ fun y => ?_))
    exact measurable_laplacian (fun y' => (hfr y').add measurable_const) y
      (measurableSet_singleton _)
  -- On the fiber of `k`, the phase potential is `fracRep ∘ ρ + k` everywhere.
  have heq : ∀ (k : D → ℤ) (a : X),
      (∀ y ∈ D, phasePotential ω D (ρ a) y = fracRep (ρ a y) + extendByZero D k y) →
        phasePotential ω D (ρ a) x = fracRep (ρ a x) + extendByZero D k x := fun k a h => by
    by_cases hx : x ∈ D
    · exact h x hx
    · rw [phasePotential_of_notMem hx, extendByZero_of_notMem k hx, Int.cast_zero, add_zero]
  intro U hU
  have hpre : (fun a => phasePotential ω D (ρ a) x) ⁻¹' U = ⋃ k : D → ℤ,
      {a | ∀ y ∈ D, phasePotential ω D (ρ a) y = fracRep (ρ a y) + extendByZero D k y} ∩
        (fun a => fracRep (ρ a x) + extendByZero D k x) ⁻¹' U := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro ha
      choose k hk using fun y : D => exists_int_phasePotential_sub_fracRep ω D (ρ a) y
      have hfib : ∀ y ∈ D, phasePotential ω D (ρ a) y = fracRep (ρ a y) + extendByZero D k y :=
        fun y hy => by rw [extendByZero_of_mem k hy, ← hk ⟨y, hy⟩, add_sub_cancel]
      exact ⟨k, hfib, by rwa [← heq k a hfib]⟩
    · rintro ⟨k, hk, hU⟩
      rwa [heq k a hk]
  rw [hpre]
  exact MeasurableSet.iUnion fun k => (hfib k).inter (((hfr x).add measurable_const) hU)

/-- The extension by zero of a phase on `S` is a measurable function of the phase. -/
theorem measurable_extendPhase_apply {S : Finset (Site d)} (y : Site d) :
    Measurable fun r : S → UnitAddCircle => extendPhase r y := by
  by_cases hy : y ∈ S
  · simpa only [extendPhase_of_mem _ hy] using measurable_pi_apply (⟨y, hy⟩ : S)
  · simpa only [extendPhase_of_notMem _ hy] using measurable_const

/-- The phase potential of the extension by zero of a phase on `S` is a measurable function of
the phase. -/
theorem measurable_phasePotential_extendPhase {S : Finset (Site d)} (D : Finset (Site d))
    (x : Site d) :
    Measurable fun r : S → UnitAddCircle => phasePotential ω D (extendPhase r) x :=
  measurable_phasePotential measurable_extendPhase_apply D x

/-- **The test events are Borel sets of phases.** -/
theorem measurableSet_testEvent (ω : Config d) (z : Site d) (m : ℕ) (lam η : ℝ) :
    MeasurableSet (testEvent ω z m lam η) := by
  unfold testEvent
  simp only [Set.ofPred_exists, Set.ofPred_and]
  refine MeasurableSet.iUnion fun x => (MeasurableSet.const _).inter ?_
  exact measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      ((measurable_phasePotential_extendPhase _ x).sub measurable_const))

end SandpileBall
