import SandpilePercolationBall.LocalDensity.AssemblyMeasurable
import SandpilePercolationBall.LocalDensity.PhaseShift
import SandpilePercolationBall.LocalDensity.Props

/-!
# The test event up to a constant, for real phases

Fix a configuration `ω`, a centre `z` and a radius `m`, and write `D = D_m(z)` for the cluster
ball and `S = S_z = V ∩ Q_{m+1}(z)`. For a real function `φ` and a real shift `c`, let `r_c` be the
phase `y ↦ φ y + c` on `S`, extended by `0` off `S`. The condition `PhaseShiftTest ω φ z m lam η c`
says that some `x ∈ D` has `|v_D(r_c)(x) - lam τ_D(x)| > η m²`. For the phase
`φ = -H - b · Φ + t T_z`, this is membership of the shifted phase `r_z + c` in the test event
`B_z(η)`.

The condition only depends on `φ` up to constants on `S`, which are absorbed in the shift. Since
`D` and its stencil lie in `S`, for `c ≥ c₀` close to `c₀` the representatives in `[0, 1)` of
`r_c` are those of `r_{c₀}` plus `c - c₀` on `D` and its stencil, and the translation by the
harmonic constant `c - c₀` gives `v_D(r_c) = v_D(r_{c₀}) + (c - c₀)` on `D`. Hence the condition is
open on the right in `c`, and some real shift satisfies it exactly when some rational shift does.
For a fixed shift, the condition is a measurable set of pairs `(ω, φ)`.

## Main definitions

* `PhaseShiftTest ω φ z m lam η c`: the test event at the shift `c` for the real phase `φ`.

## Main statements

* `testPhase_add_mem_testEvent_iff`: the shifted phase `r_z + c` lies in `B_z(η)` exactly when the
  test holds at the shift `c` for `-H - b · Φ + t T_z`.
* `phaseShiftTest_iff_of_eq_add`: invariance under constants on `S_z`.
* `phasePotential_shift_eq_add`: small nonnegative shifts translate the phase potential.
* `PhaseShiftTest.eventually_nhdsGE`, `exists_rat_phaseShiftTest_iff`: right openness in the
  shift and reduction to rational shifts.
* `measurableSet_phaseShiftTest`: joint measurability in the configuration and the phase.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

open Classical in
/-- The test event at the shift `c` for a real phase `φ`: with `D = D_m(z)` and the phase `r_c`
equal to `φ + c` on `S_z = V ∩ Q_{m+1}(z)` and to `0` off `S_z`, some `x ∈ D` has
`|v_D(r_c)(x) - lam τ_D(x)| > η m²`. -/
def PhaseShiftTest (ω : Config d) (φ : Site d → ℝ) (z : Site d) (m : ℕ) (lam η c : ℝ) : Prop :=
  ∃ x ∈ clusterBall ω z m, η * (m : ℝ) ^ 2 <
    |phasePotential ω (clusterBall ω z m)
        (fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c : ℝ) : UnitAddCircle) else 0) x -
      lam * torsion ω (clusterBall ω z m) x|

/-- The phase `r_z = {-H - b · Φ + t T_z}` translated by `c` lies in the test event `B_z(η)`
exactly when the test holds at the shift `c` for the real phase `-H - b · Φ + t T_z`. -/
theorem testPhase_add_mem_testEvent_iff (ω : Config d) (H : Site d → ℝ) (Φ : Site d → Space d)
    (t : ℝ) (A m : ℕ) (z : Site d) (b : Space d) (lam η c : ℝ) :
    (fun x => testPhase ω H Φ t A m z b x + (c : UnitAddCircle)) ∈ testEvent ω z m lam η ↔
      PhaseShiftTest ω (fun y => -H y - ⟪b, Φ y⟫ + t * localTorsion ω A m z y) z m lam η c := by
  have h : extendPhase (fun x => testPhase ω H Φ t A m z b x + (c : UnitAddCircle)) =
      fun y => if y ∈ cubeSites ω z (m + 1) then
        ((-H y - ⟪b, Φ y⟫ + t * localTorsion ω A m z y + c : ℝ) : UnitAddCircle) else 0 := by
    funext y
    by_cases hy : y ∈ cubeSites ω z (m + 1)
    · rw [extendPhase_of_mem _ hy]
      simp only [hy, ↓reduceIte, testPhase, AddCircle.coe_add]
    · rw [extendPhase_of_notMem _ hy]
      simp only [hy, ↓reduceIte]
  simp only [testEvent, PhaseShiftTest, Set.mem_ofPred_eq, h]

/-- **Constants on `S_z`.** If `φ = φ' + k` on `S_z = V ∩ Q_{m+1}(z)`, the test for `φ` at the
shift `c` is the test for `φ'` at the shift `k + c`. -/
theorem phaseShiftTest_iff_of_eq_add {ω : Config d} {φ φ' : Site d → ℝ} {z : Site d} {m : ℕ}
    {k : ℝ} (h : ∀ y ∈ cubeSites ω z (m + 1), φ y = φ' y + k) (lam η c : ℝ) :
    PhaseShiftTest ω φ z m lam η c ↔ PhaseShiftTest ω φ' z m lam η (k + c) := by
  have hr : (fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c : ℝ) : UnitAddCircle) else 0) =
      fun y => if y ∈ cubeSites ω z (m + 1) then ((φ' y + (k + c) : ℝ) : UnitAddCircle) else 0 :=
    funext fun y => by
      by_cases hy : y ∈ cubeSites ω z (m + 1)
      · simp only [hy, ↓reduceIte, h y hy, add_assoc]
      · simp only [hy, ↓reduceIte]
  unfold PhaseShiftTest
  rw [hr]

/-- **Small shifts translate the phase potential.** Let `r_c` be the phase `φ + c` on
`S_z = V ∩ Q_{m+1}(z)`, extended by `0`. If `{φ + c} = {φ + c₀} + (c - c₀)` on `S_z`, then
`v_D(r_c) = v_D(r_{c₀}) + (c - c₀)` on `D = D_m(z)`. -/
theorem phasePotential_shift_eq_add {ω : Config d} {φ : Site d → ℝ} {z : Site d} {m : ℕ}
    {c₀ c : ℝ}
    (hc : ∀ y ∈ cubeSites ω z (m + 1), Int.fract (φ y + c) = Int.fract (φ y + c₀) + (c - c₀)) :
    ∀ x ∈ clusterBall ω z m,
      phasePotential ω (clusterBall ω z m)
        (fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c : ℝ) : UnitAddCircle) else 0) x =
      phasePotential ω (clusterBall ω z m)
        (fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c₀ : ℝ) : UnitAddCircle) else 0) x +
        (c - c₀) := by
  intro x hx
  have hS : ∀ y, (y ∈ clusterBall ω z m ∨ y ∈ stencil ω (clusterBall ω z m)) →
      y ∈ cubeSites ω z (m + 1) := fun y hy =>
    hy.elim (fun h => clusterBall_subset_cubeSites ω z m h)
      fun h => stencil_clusterBall_subset_cubeSites ω z m h
  have key := phasePotential_add_harmonic (h := fun _ => c - c₀) (a := 0) (b := 0)
    (r := fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c₀ : ℝ) : UnitAddCircle) else 0)
    (r' := fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c : ℝ) : UnitAddCircle) else 0)
    (fun x _ => laplacian_const ω (c - c₀) x) (fun y hy => ?_) (fun y hy => ?_) x hx
  · linarith [key.1, key.2]
  · simp only [hS y hy, ↓reduceIte]
    rw [← AddCircle.coe_add]
    ring_nf
  · simp only [hS y hy, ↓reduceIte, fracRep_coe, hc y (hS y hy)]
    constructor <;> linarith

/-- **Right openness in the shift.** If the test holds at the shift `c₀`, it holds at every shift
`c ≥ c₀` close enough to `c₀`. -/
theorem PhaseShiftTest.eventually_nhdsGE {ω : Config d} {φ : Site d → ℝ} {z : Site d} {m : ℕ}
    {lam η c₀ : ℝ} (h : PhaseShiftTest ω φ z m lam η c₀) :
    ∀ᶠ c in 𝓝[≥] c₀, PhaseShiftTest ω φ z m lam η c := by
  obtain ⟨x, hx, hlt⟩ := h
  have hfract : ∀ᶠ c in 𝓝[≥] c₀, ∀ y ∈ cubeSites ω z (m + 1),
      Int.fract (φ y + c) = Int.fract (φ y + c₀) + (c - c₀) := by
    refine (Filter.eventually_all_finset _).2 fun y _ => ?_
    have hpos : c₀ < c₀ + (1 - Int.fract (φ y + c₀)) := by
      linarith [Int.fract_lt_one (φ y + c₀)]
    filter_upwards [Ico_mem_nhdsGE hpos] with c hc
    rw [Int.fract_eq_iff]
    refine ⟨by linarith [Int.fract_nonneg (φ y + c₀), hc.1], by linarith [hc.2], ⌊φ y + c₀⌋, ?_⟩
    rw [← Int.self_sub_floor]
    ring
  have hcont : ∀ᶠ c in 𝓝[≥] c₀, η * (m : ℝ) ^ 2 <
      |phasePotential ω (clusterBall ω z m)
        (fun y => if y ∈ cubeSites ω z (m + 1) then ((φ y + c₀ : ℝ) : UnitAddCircle) else 0) x +
        (c - c₀) - lam * torsion ω (clusterBall ω z m) x| := by
    refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt continuousAt_const (by fun_prop) ?_)
    simpa using hlt
  filter_upwards [hfract, hcont] with c hc hc'
  refine ⟨x, hx, ?_⟩
  rw [phasePotential_shift_eq_add hc x hx]
  exact hc'

/-- **Rational shifts.** The test holds at some real shift exactly when it holds at some rational
shift. -/
theorem exists_rat_phaseShiftTest_iff {ω : Config d} {φ : Site d → ℝ} {z : Site d} {m : ℕ}
    {lam η : ℝ} :
    (∃ c : ℝ, PhaseShiftTest ω φ z m lam η c) ↔ ∃ c : ℚ, PhaseShiftTest ω φ z m lam η c := by
  refine ⟨fun ⟨c₀, h⟩ => ?_, fun ⟨q, h⟩ => ⟨q, h⟩⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h.eventually_nhdsGE
  obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (show c₀ < u from hu)
  exact ⟨q, hsub ⟨hq₁.le, hq₂⟩⟩

/-- **Measurability of the test at a fixed shift**, jointly in the configuration and the real
phase. -/
theorem measurableSet_phaseShiftTest (z : Site d) (m : ℕ) (lam η c : ℝ) :
    MeasurableSet {q : Config d × (Site d → ℝ) | PhaseShiftTest q.1 q.2 z m lam η c} := by
  have hρ : ∀ y, Measurable fun q : Config d × (Site d → ℝ) =>
      if y ∈ cubeSites q.1 z (m + 1) then ((q.2 y + c : ℝ) : UnitAddCircle) else 0 := by
    intro y
    refine Measurable.ite ?_ ?_ measurable_const
    · simp only [mem_cubeSites]
      exact measurableSet_setOfPred.2
        (measurable_const.and ((measurable_mem_infiniteCluster y).comp measurable_fst))
    · exact (AddCircle.continuous_mk' 1).measurable.comp (by fun_prop)
  refine measurableSet_setOfPred.2 (measurable_apply_of_measurableSet_fiber
    (key := fun q : Config d × (Site d → ℝ) => clusterBall q.1 z m)
    (F := fun D q => ∃ x ∈ D, η * (m : ℝ) ^ 2 <
      |phasePotential q.1 D (fun y => if y ∈ cubeSites q.1 z (m + 1) then
        ((q.2 y + c : ℝ) : UnitAddCircle) else 0) x - lam * torsion q.1 D x|)
    (fun D => measurable_fst (measurableSet_clusterBall_eq z m D)) fun D => ?_)
  refine Measurable.exists fun x => measurable_const.and (measurableSet_setOfPred.1 ?_)
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (((measurable_phasePotential_prod hρ D x).comp (measurable_fst.prodMk measurable_id)).sub
      (((measurable_torsion D x).comp measurable_fst).const_mul lam)))

end SandpileBall
