import SandpilePercolationBall.LocalDensity.ListCatchDefs
import SandpilePercolationBall.LocalDensity.CompactLatticeMeas

/-!
# Measurability of the comparison of norms

Fix centers `Z`, a radius `m`, a floor `κ`, a constant `C` and two finite sets of bonds `E₁ ω`,
`E₂ ω` depending measurably on the configuration `ω`, with countably many values. The set of pairs
`(ω, g)` such that

`N_{E₁ ω}(f) ≤ C N_{E₂ ω}(f)` for every charge `f ∈ poleSpace ω Z m`

is measurable (`measurableSet_simulComparison`). The condition depends on `ω` only through the
sets `S_z` and the sets of bonds, and for fixed `ω` it is closed in `g`.
-/

open MeasureTheory
open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### Splitting along a countable-valued function -/

/-- **Splitting along a countable-valued function.** Let `key : α → ι` take countably many values,
with measurable fibers. If the condition `R a y` depends on `a` only through `key a` and is
measurable in `y` for each `a`, then the set `{(a, y) | R a y}` is measurable. -/
theorem measurableSet_prod_of_key {α Y ι : Type*} [MeasurableSpace α] [MeasurableSpace Y]
    [Countable ι] {key : α → ι} (hkey : ∀ i, MeasurableSet {a | key a = i})
    {R : α → Y → Prop} (hR : ∀ a a', key a = key a' → ∀ y, R a y ↔ R a' y)
    (hRm : ∀ a, MeasurableSet {y | R a y}) : MeasurableSet {q : α × Y | R q.1 q.2} := by
  have h : {q : α × Y | R q.1 q.2} =
      ⋃ i, {a | key a = i} ×ˢ {y | ∃ a, key a = i ∧ R a y} := by
    ext ⟨a, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod]
    exact ⟨fun h => ⟨key a, rfl, a, rfl, h⟩,
      fun ⟨_, hi, a', ha', h⟩ => (hR a a' (hi.trans ha'.symm) y).2 h⟩
  rw [h]
  refine MeasurableSet.iUnion fun i => (hkey i).prod ?_
  by_cases hi : ∃ a, key a = i
  · obtain ⟨a₀, ha₀⟩ := hi
    convert hRm a₀ using 1
    ext y
    exact ⟨fun ⟨a, ha, h⟩ => (hR a a₀ (ha.trans ha₀.symm) y).1 h, fun h => ⟨a₀, ha₀, h⟩⟩
  · convert MeasurableSet.empty
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ⟨a, ha, _⟩ => hi ⟨a, ha⟩

/-! ### The bonds of the annuli -/

/-- The event that the bonds `E_i = annulusBonds ω Z D L₀ K i` of the annuli form a given finite
set is measurable. -/
theorem measurableSet_annulusBonds_eq (Z : Finset (Site d)) (D L₀ K i : ℕ)
    (T : Finset (Bond d)) : MeasurableSet {ω : Config d | annulusBonds ω Z D L₀ K i = T} := by
  simp only [Finset.ext_iff, mem_annulusBonds]
  refine Measurable.setOf (Measurable.forall fun e => Measurable.iff ?_ measurable_const)
  exact (measurableSet_setOfPred.1 (measurable_pi_apply e (measurableSet_singleton true))).and
    ((measurable_mem_infiniteCluster e.1).and measurable_const)

/-! ### Dependence of the norms on the Green function -/

/-- `N_E = simulNorm S g κ E` only reads `g (x, y)` for `y ∈ S` and `x` an endpoint of a bond
of `E`. -/
theorem simulNorm_congr_green {S : Finset (Site d)} {g g' : Site d → Site d → ℝ} {κ : ℝ≥0}
    {E : Finset (Bond d)}
    (h : ∀ e ∈ E, ∀ y ∈ S,
      g e.1 y = g' e.1 y ∧ g (e.1 + unitVec e.2) y = g' (e.1 + unitVec e.2) y)
    (f : Site d → ℝ) : simulNorm S g κ E f = simulNorm S g' κ E f := by
  have hE : E.sup (bondDropSeminorm S g) = E.sup (bondDropSeminorm S g') :=
    Finset.sup_congr rfl fun e he => Seminorm.ext fun f => by
      have h₁ : ∑ y ∈ S, g e.1 y * f y = ∑ y ∈ S, g' e.1 y * f y :=
        Finset.sum_congr rfl fun y hy => by rw [(h e he y hy).1]
      have h₂ : ∑ y ∈ S, g (e.1 + unitVec e.2) y * f y =
          ∑ y ∈ S, g' (e.1 + unitVec e.2) y * f y :=
        Finset.sum_congr rfl fun y hy => by rw [(h e he y hy).2]
      simp only [bondDropSeminorm_apply, bondDiff, h₁, h₂]
  simp only [simulNorm, hE]

/-- For a fixed charge `f`, the norm `N_E(f) = simulNorm S g κ E f` is continuous in the Green
function `g`, for the product topology. -/
theorem continuous_simulNorm_green (S : Finset (Site d)) (κ : ℝ≥0) (E : Finset (Bond d))
    (f : Site d → ℝ) : Continuous fun g : Site d → Site d → ℝ => simulNorm S g κ E f := by
  simp only [simulNorm_apply, Seminorm.finset_sup_apply]
  refine continuous_const.max (NNReal.continuous_coe.comp
    (Continuous.finset_sup_apply fun e _ => Continuous.subtype_mk ?_ _))
  simp only [bondDropSeminorm_apply, bondDiff]
  fun_prop

/-! ### Dependence of the charges on the configuration -/

/-- The sites `⋃_{z ∈ Z} S_z` of the charges depend only on the sets `S_z = V ∩ Q_{m+1}(z)`. -/
theorem poleSites_congr {ω ω' : Config d} {Z : Finset (Site d)} {m : ℕ}
    (h : ∀ z ∈ Z, cubeSites ω z (m + 1) = cubeSites ω' z (m + 1)) :
    poleSites ω Z m = poleSites ω' Z m :=
  Finset.biUnion_congr rfl h

/-- The space of charges depends only on the sets `S_z = V ∩ Q_{m+1}(z)`. -/
theorem poleSpace_congr {ω ω' : Config d} {Z : Finset (Site d)} {m : ℕ}
    (h : ∀ z ∈ Z, cubeSites ω z (m + 1) = cubeSites ω' z (m + 1)) :
    poleSpace ω Z m = poleSpace ω' Z m := by
  ext f
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [poleSites_congr h]
  exact and_congr Iff.rfl (forall₂_congr fun z hz => by rw [h z hz])

/-! ### Measurability of the comparison -/

/-- **Measurability of the comparison of norms.** Let `E₁ ω`, `E₂ ω` be finite sets of bonds with
measurable level sets. The set of pairs `(ω, g)` such that `N_{E₁ ω}(f) ≤ C N_{E₂ ω}(f)` for every
charge `f ∈ poleSpace ω Z m`, where `N_E = simulNorm (poleSites ω Z m) g κ E`, is measurable. -/
theorem measurableSet_simulComparison (Z : Finset (Site d)) (m : ℕ) (κ : ℝ≥0) (C : ℝ)
    {E₁ E₂ : Config d → Finset (Bond d)} (hE₁ : ∀ T, MeasurableSet {ω | E₁ ω = T})
    (hE₂ : ∀ T, MeasurableSet {ω | E₂ ω = T}) :
    MeasurableSet {q : Config d × (Site d → Site d → ℝ) | ∀ f ∈ poleSpace q.1 Z m,
      simulNorm (poleSites q.1 Z m) q.2 κ (E₁ q.1) f ≤
        C * simulNorm (poleSites q.1 Z m) q.2 κ (E₂ q.1) f} := by
  refine measurableSet_prod_of_key (Y := Site d → Site d → ℝ)
    (key := fun ω : Config d => ((fun z : Z => cubeSites ω z (m + 1)), E₁ ω, E₂ ω))
    (R := fun ω g => ∀ f ∈ poleSpace ω Z m,
      simulNorm (poleSites ω Z m) g κ (E₁ ω) f ≤ C * simulNorm (poleSites ω Z m) g κ (E₂ ω) f)
    ?_ ?_ ?_
  · rintro ⟨c, T₁, T₂⟩
    simp only [Prod.mk.injEq, funext_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (MeasurableSet.iInter fun z : Z => measurableSet_cubeSites_eq (z : Site d) (m + 1)
      (c z)).inter ((hE₁ T₁).inter (hE₂ T₂))
  · intro ω ω' hk g
    simp only [Prod.mk.injEq, funext_iff] at hk
    obtain ⟨hc, h₁, h₂⟩ := hk
    have hc' : ∀ z ∈ Z, cubeSites ω z (m + 1) = cubeSites ω' z (m + 1) :=
      fun z hz => hc ⟨z, hz⟩
    rw [poleSites_congr hc', poleSpace_congr hc', h₁, h₂]
  · intro ω
    refine IsClosed.measurableSet ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun f => isClosed_iInter fun _ =>
      isClosed_le (continuous_simulNorm_green _ κ _ f)
        (continuous_const.mul (continuous_simulNorm_green _ κ _ f))

end SandpileBall
