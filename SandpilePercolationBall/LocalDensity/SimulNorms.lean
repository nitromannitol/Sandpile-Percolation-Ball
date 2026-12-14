import SandpilePercolationBall.Probability.NormDoubling
import SandpilePercolationBall.Green.KilledComparison

/-!
# The norms of a finite family of poles and a common comparable scale

Let `S` be a finite set of sites, `g` a Green function, `κ > 0`, and for a charge `f` carried by
`S` write `G f = ∑_{y ∈ S} g(·, y) f(y)` and `‖f‖_∞ = max_{y ∈ S} |f y|`. For a finite set `E` of
bonds put
`N_E(f) = max (κ ‖f‖_∞) (max_{e ∈ E} |D_e G f|)`,
a seminorm on functions on the sites (an empty maximum is zero).

* `N_E` is monotone in `E`, `κ ‖f‖_∞ ≤ N_E(f)` and `|D_e G f| ≤ N_E(f)` for `e ∈ E`; in
  particular `N_E` is a norm on the functions vanishing off `S`.
* *Unit current bound.* If `S` lies in the infinite cluster `V` and the endpoints of every
  `e ∈ E` are joined by an open walk of length at most `B` from a site of `V`, then
  `N_E(f) ≤ (κ + B #S) ‖f‖_∞`; for open bonds `B = 1`.
* *The comparable scale `(simul)`.* Let `𝒱` be a real vector space of charges carried by `S`,
  `finrank 𝒱 ≤ r`, and `E_0 ⊇ E_1 ⊇ ⋯ ⊇ E_I` with `E_0` made of open bonds of `V`. Then
  `N_{E_0} ≤ c N_{E_I}` on `𝒱` with `c = (κ + #S) / κ`, so if `r log₂ c < I`, some `i < I`
  satisfies `N_{E_i}(f) ≤ 32 (r + 1) N_{E_{i+1}}(f)` for every `f ∈ 𝒱`
  (`exists_simul_index_of_finrank_le`).
* *Attainment.* If the floor is dominated, `κ ‖f‖_∞ < N_E(f)`, then `N_E(f) = |D_{e₀} G f|` for
  some `e₀ ∈ E`.

## Main definitions

* `siteSupSeminorm S`: `f ↦ max_{y ∈ S} |f y|`.
* `bondDropSeminorm S g e`: `f ↦ |D_e G f|`.
* `simulNorm S g κ E`: `N_E`.

## Main statements

* `simulNorm_le_of_walk`, `simulNorm_le_of_open`: the unit current bound for `N_E`.
* `finiteDimensional_of_forall_notMem_eq_zero`, `finrank_le_card_of_forall_notMem_eq_zero`:
  charges carried by `S` form a space of dimension at most `#S`.
* `exists_simul_index_simulNorm`: the comparable scale `(simul)`.
* `exists_bond_abs_bondDiff_eq_simulNorm`: attainment of `N_E` at a bond.
-/

open Module
open scoped NNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The seminorms -/

section Seminorms

variable {S : Finset (Site d)} {g : Site d → Site d → ℝ} {κ : ℝ≥0} {E E' : Finset (Bond d)}
  {f : Site d → ℝ}

/-- The sup norm `max_{y ∈ S} |f y|` on a finite set `S`, as a seminorm on functions on the
sites (zero for empty `S`). -/
noncomputable def siteSupSeminorm (S : Finset (Site d)) : Seminorm ℝ (Site d → ℝ) :=
  S.sup fun y => (normSeminorm ℝ ℝ).comp (LinearMap.proj y)

theorem abs_le_siteSupSeminorm {y : Site d} (hy : y ∈ S) : |f y| ≤ siteSupSeminorm S f :=
  Seminorm.le_finset_sup_apply (p := fun y => (normSeminorm ℝ ℝ).comp (LinearMap.proj y)) hy

theorem siteSupSeminorm_le {a : ℝ} (ha : 0 ≤ a) (h : ∀ y ∈ S, |f y| ≤ a) :
    siteSupSeminorm S f ≤ a :=
  Seminorm.finset_sup_apply_le ha h

/-- `∑_{y ∈ S} |f y| ≤ #S ‖f‖_∞`. -/
theorem sum_abs_le_card_mul_siteSupSeminorm :
    ∑ y ∈ S, |f y| ≤ S.card * siteSupSeminorm S f := by
  calc ∑ y ∈ S, |f y| ≤ ∑ _y ∈ S, siteSupSeminorm S f :=
        Finset.sum_le_sum fun y hy => abs_le_siteSupSeminorm hy
    _ = S.card * siteSupSeminorm S f := by rw [Finset.sum_const, nsmul_eq_mul]

/-- The drop `f ↦ D_e (G f)` of the potential `G f = ∑_{y ∈ S} g(·, y) f(y)` across a bond `e`,
as a linear functional. -/
noncomputable def bondDropFunctional (S : Finset (Site d)) (g : Site d → Site d → ℝ)
    (e : Bond d) : (Site d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := bondDiff (fun x => ∑ y ∈ S, g x y * f y) e
  map_add' f f' := by
    simp only [bondDiff, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [bondDiff, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring

/-- The seminorm `f ↦ |D_e G f|`. -/
noncomputable def bondDropSeminorm (S : Finset (Site d)) (g : Site d → Site d → ℝ)
    (e : Bond d) : Seminorm ℝ (Site d → ℝ) :=
  (normSeminorm ℝ ℝ).comp (bondDropFunctional S g e)

theorem bondDropSeminorm_apply (e : Bond d) (f : Site d → ℝ) :
    bondDropSeminorm S g e f = |bondDiff (fun x => ∑ y ∈ S, g x y * f y) e| :=
  rfl

/-- The norm `N_E f = max (κ ‖f‖_∞) (max_{e ∈ E} |D_e G f|)`, with `G f = ∑_{y ∈ S} g(·, y) f(y)`
and `‖f‖_∞ = max_{y ∈ S} |f y|`. -/
noncomputable def simulNorm (S : Finset (Site d)) (g : Site d → Site d → ℝ) (κ : ℝ≥0)
    (E : Finset (Bond d)) : Seminorm ℝ (Site d → ℝ) :=
  κ • siteSupSeminorm S ⊔ E.sup (bondDropSeminorm S g)

theorem simulNorm_apply (f : Site d → ℝ) :
    simulNorm S g κ E f = max (κ * siteSupSeminorm S f) (E.sup (bondDropSeminorm S g) f) :=
  rfl

/-- The floor: `κ ‖f‖_∞ ≤ N_E f`. -/
theorem mul_siteSupSeminorm_le_simulNorm : κ * siteSupSeminorm S f ≤ simulNorm S g κ E f := by
  rw [simulNorm_apply]
  exact le_max_left _ _

/-- `|D_e G f| ≤ N_E f` for `e ∈ E`. -/
theorem abs_bondDiff_le_simulNorm {e : Bond d} (he : e ∈ E) :
    |bondDiff (fun x => ∑ y ∈ S, g x y * f y) e| ≤ simulNorm S g κ E f := by
  rw [simulNorm_apply, ← bondDropSeminorm_apply]
  exact (Seminorm.le_finset_sup_apply he).trans (le_max_right _ _)

/-- `N_E` is monotone in `E`. -/
theorem simulNorm_mono (h : E ⊆ E') (f : Site d → ℝ) :
    simulNorm S g κ E f ≤ simulNorm S g κ E' f := by
  rw [simulNorm_apply, simulNorm_apply]
  exact max_le_max le_rfl
    ((Finset.sup_mono h : E.sup (bondDropSeminorm S g) ≤ E'.sup (bondDropSeminorm S g)) f)

/-- An upper bound for `N_E f` from bounds on the floor and on the drops. -/
theorem simulNorm_le {a : ℝ} (ha : 0 ≤ a) (h₁ : κ * siteSupSeminorm S f ≤ a)
    (h₂ : ∀ e ∈ E, |bondDiff (fun x => ∑ y ∈ S, g x y * f y) e| ≤ a) :
    simulNorm S g κ E f ≤ a := by
  rw [simulNorm_apply]
  exact max_le h₁ (Seminorm.finset_sup_apply_le ha h₂)

/-- `N_E` is definite on the functions vanishing off `S` when `κ > 0`. -/
theorem eq_zero_of_simulNorm_eq_zero (hκ : 0 < κ) (hf : ∀ y ∉ S, f y = 0)
    (h0 : simulNorm S g κ E f = 0) : f = 0 := by
  have h₁ : (κ : ℝ) * siteSupSeminorm S f ≤ 0 := h0 ▸ mul_siteSupSeminorm_le_simulNorm
  have h₂ : siteSupSeminorm S f ≤ 0 := by
    by_contra h
    push Not at h
    have : 0 < (κ : ℝ) * siteSupSeminorm S f := mul_pos (by exact_mod_cast hκ) h
    linarith
  funext y
  by_cases hy : y ∈ S
  · exact abs_nonpos_iff.1 ((abs_le_siteSupSeminorm hy).trans h₂)
  · exact hf y hy

/-- **Attainment.** If `κ ‖f‖_∞ < N_E f`, then `N_E f = |D_{e₀} G f|` for some `e₀ ∈ E`. -/
theorem exists_bond_abs_bondDiff_eq_simulNorm
    (hf : κ * siteSupSeminorm S f < simulNorm S g κ E f) :
    ∃ e₀ ∈ E, |bondDiff (fun x => ∑ y ∈ S, g x y * f y) e₀| = simulNorm S g κ E f := by
  have hfl : 0 ≤ (κ : ℝ) * siteSupSeminorm S f := by positivity
  rw [simulNorm_apply] at hf ⊢
  have hlt : (κ : ℝ) * siteSupSeminorm S f < E.sup (bondDropSeminorm S g) f := by
    rcases le_total ((κ : ℝ) * siteSupSeminorm S f) (E.sup (bondDropSeminorm S g) f) with h | h
    · rw [max_eq_right h] at hf
      exact hf
    · rw [max_eq_left h] at hf
      exact absurd hf (lt_irrefl _)
  rw [max_eq_right hlt.le]
  rcases Seminorm.zero_or_exists_apply_eq_finset_sup (bondDropSeminorm S g) E f with h | h
  · rw [h] at hlt
    linarith
  · obtain ⟨e₀, he₀, h⟩ := h
    exact ⟨e₀, he₀, by rw [h, bondDropSeminorm_apply]⟩

end Seminorms

/-! ### The unit current bound -/

section Current

variable {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {S : Finset (Site d)} {κ : ℝ≥0}
  {E : Finset (Bond d)}

/-- **The unit current bound for `N_E`.** For `d ≥ 2`, `a > 0`, the normalized Green function
`g`, `S ⊆ V` and `B ≥ 0`: if the endpoints of every bond of `E` are joined by an open walk of
length at most `B` from a site of `V`, then `N_E f ≤ (κ + B #S) ‖f‖_∞`. -/
theorem simulNorm_le_of_walk (hd : 2 ≤ d) (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g)
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {B : ℝ} (hB : 0 ≤ B)
    (hE : ∀ e ∈ E, e.1 ∈ infiniteCluster ω ∧
      ∃ p : (openGraph ω).Walk e.1 (e.1 + unitVec e.2), (p.length : ℝ) ≤ B)
    (f : Site d → ℝ) : simulNorm S g κ E f ≤ (κ + B * S.card) * siteSupSeminorm S f := by
  have hs : 0 ≤ siteSupSeminorm S f := apply_nonneg _ _
  refine simulNorm_le (by positivity) ?_ fun e he => ?_
  · have : 0 ≤ B * S.card * siteSupSeminorm S f := by positivity
    linarith [add_mul (κ : ℝ) (B * S.card) (siteSupSeminorm S f)]
  · obtain ⟨heV, p, hp⟩ := hE e he
    have key := hg.sum_abs_bondDiff_sum_mul_le hd ha p heV hp {()} (fun _ => S)
      (fun _ _ => hS) (fun _ => f)
    simp only [Finset.sum_singleton] at key
    have h₁ := mul_le_mul_of_nonneg_left (sum_abs_le_card_mul_siteSupSeminorm (S := S) (f := f)) hB
    have : 0 ≤ (κ : ℝ) * siteSupSeminorm S f := by positivity
    linarith [add_mul (κ : ℝ) (B * S.card) (siteSupSeminorm S f)]

/-- **The unit current bound at open bonds.** If every bond of `E` is open with initial site in
`V`, then `N_E f ≤ (κ + #S) ‖f‖_∞`. -/
theorem simulNorm_le_of_open (hd : 2 ≤ d) (ha : 0 < a) (hg : IsNormalizedGreenFunction d a ω g)
    (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    (hE : ∀ e ∈ E, ω e = true ∧ e.1 ∈ infiniteCluster ω) (f : Site d → ℝ) :
    simulNorm S g κ E f ≤ (κ + S.card) * siteSupSeminorm S f := by
  have hadj : ∀ e ∈ E, (openGraph ω).Adj e.1 (e.1 + unitVec e.2) := fun e he =>
    openAdj_add_unitVec (hE e he).1
  have h := simulNorm_le_of_walk (κ := κ) hd ha hg hS zero_le_one (fun e he =>
    ⟨(hE e he).2, (hadj e he).toWalk, by simp⟩) f
  rwa [one_mul] at h

end Current

/-! ### Charges carried by a finite set -/

section Charges

variable {S : Finset (Site d)} {𝒱 : Submodule ℝ (Site d → ℝ)}

/-- Restriction of the charges of `𝒱` to `S`; injective when they vanish off `S`. -/
private theorem injective_restrict (h𝒱 : ∀ f ∈ 𝒱, ∀ y ∉ S, f y = 0) :
    Function.Injective (LinearMap.funLeft ℝ ℝ ((↑) : S → Site d) ∘ₗ 𝒱.subtype) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  funext y
  by_cases hy : y ∈ S
  · exact congr_fun hf ⟨y, hy⟩
  · exact h𝒱 f f.2 y hy

/-- A space of charges vanishing off a finite set `S` is finite-dimensional. -/
theorem finiteDimensional_of_forall_notMem_eq_zero (h𝒱 : ∀ f ∈ 𝒱, ∀ y ∉ S, f y = 0) :
    FiniteDimensional ℝ 𝒱 :=
  FiniteDimensional.of_injective _ (injective_restrict h𝒱)

/-- A space of charges vanishing off a finite set `S` has dimension at most `#S`. -/
theorem finrank_le_card_of_forall_notMem_eq_zero (h𝒱 : ∀ f ∈ 𝒱, ∀ y ∉ S, f y = 0) :
    finrank ℝ 𝒱 ≤ S.card := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective_restrict h𝒱)
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h

end Charges

/-! ### The comparable scale -/

section Simul

variable {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {S : Finset (Site d)} {κ : ℝ≥0}

/-- **The comparable scale `(simul)`.** Let `d ≥ 2`, `a > 0`, `g` the normalized Green function,
`S` a finite set of sites of the infinite cluster `V`, `𝒱` a real vector space of charges
vanishing off `S` with `finrank 𝒱 ≤ r`, and `κ > 0`. Let `E_0 ⊇ E_1 ⊇ ⋯ ⊇ E_I` be finite sets
of bonds, those of `E_0` open with initial site in `V`. If `r log₂ ((κ + #S) / κ) < I`, then some
`i < I` satisfies `N_{E_i} f ≤ 32 (r + 1) N_{E_{i+1}} f` for every `f ∈ 𝒱`. -/
theorem exists_simul_index_simulNorm (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hS : (S : Set (Site d)) ⊆ infiniteCluster ω)
    {𝒱 : Submodule ℝ (Site d → ℝ)} (h𝒱 : ∀ f ∈ 𝒱, ∀ y ∉ S, f y = 0) (hκ : 0 < κ)
    {E : ℕ → Finset (Bond d)} {I r : ℕ} (hE : ∀ i < I, E (i + 1) ⊆ E i)
    (hE0 : ∀ e ∈ E 0, ω e = true ∧ e.1 ∈ infiniteCluster ω) (hr : finrank ℝ 𝒱 ≤ r)
    (hI : r * Real.logb 2 ((κ + S.card) / κ) < I) :
    ∃ i < I, ∀ f ∈ 𝒱,
      simulNorm S g κ (E i) f ≤ 32 * (r + 1) * simulNorm S g κ (E (i + 1)) f := by
  have := finiteDimensional_of_forall_notMem_eq_zero h𝒱
  have hκ' : (0 : ℝ) < κ := by exact_mod_cast hκ
  set N : ℕ → Seminorm ℝ 𝒱 := fun i => (simulNorm S g κ (E i)).comp 𝒱.subtype with hN
  have hNapp : ∀ i (f : 𝒱), N i f = simulNorm S g κ (E i) f := fun _ _ => rfl
  have hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f := fun i hi f => by
    rw [hNapp, hNapp]
    exact simulNorm_mono (hE i hi) _
  have hEI : E I ⊆ E 0 := by
    have key : ∀ j ≤ I, E j ⊆ E 0 := by
      intro j hj
      induction j with
      | zero => exact subset_rfl
      | succ j ih => exact (hE j (by omega)).trans (ih (by omega))
    exact key I le_rfl
  have hdef : ∀ f, N I f = 0 → f = 0 := fun f hf => by
    rw [hNapp] at hf
    exact Subtype.ext (eq_zero_of_simulNorm_eq_zero hκ (h𝒱 f f.2) hf)
  have hc1 : 1 ≤ ((κ : ℝ) + S.card) / κ := by
    rw [le_div_iff₀ hκ']
    linarith [(Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
  have hc : ∀ f, N 0 f ≤ ((κ : ℝ) + S.card) / κ * N I f := fun f => by
    rw [hNapp, hNapp]
    have h₁ := simulNorm_le_of_open hd ha hg hS hE0 (κ := κ) (f : Site d → ℝ)
    have h₂ : (κ : ℝ) * siteSupSeminorm S f ≤ simulNorm S g κ (E I) f :=
      mul_siteSupSeminorm_le_simulNorm
    calc simulNorm S g κ (E 0) f ≤ (κ + S.card) * siteSupSeminorm S f := h₁
      _ = ((κ : ℝ) + S.card) / κ * (κ * siteSupSeminorm S f) := by field_simp
      _ ≤ ((κ : ℝ) + S.card) / κ * simulNorm S g κ (E I) f := by
          gcongr
  obtain ⟨i, hi, h⟩ := exists_simul_index_of_finrank_le N hmono hdef hc1 hc hr hI
  exact ⟨i, hi, fun f hf => h ⟨f, hf⟩⟩

end Simul

end SandpileBall
