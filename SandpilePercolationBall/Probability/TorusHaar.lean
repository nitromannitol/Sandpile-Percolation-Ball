import Mathlib.Algebra.Module.CharacterModule
import Mathlib.MeasureTheory.Measure.Haar.Basic
import SandpilePercolationBall.Probability.TorusFourier

/-!
# Haar measures on annihilators in finite-dimensional tori

Let `S` be a finite set, `𝕋 = ℝ / ℤ`, and let `Λ ⊆ ℤ^S` be a subgroup. Its annihilator
`Λ^⊥ = {r ∈ 𝕋^S | ∑_s f_s r_s = 0 for all f ∈ Λ}` is a closed, hence compact, subgroup of `𝕋^S`.
We define `haarAnnihilator Λ` as the normalized Haar measure of `Λ^⊥`, viewed as a probability
measure on `𝕋^S`, and compute its Fourier coefficients: the integral of the character
`mFourier f` is `1` if `f ∈ Λ` and `0` otherwise.

The key algebraic input is the duality `(Λ^⊥)^⊥ = Λ`: if `f ∉ Λ`, then some `r ∈ Λ^⊥` satisfies
`∑_s f_s r_s ≠ 0`. This follows from the fact that the characters `A → ℚ / ℤ` of an abelian
group `A` separate its points, applied to `A = ℤ^S / Λ`.

By Fourier uniqueness, these Haar measures are consistent under restriction: the image of
`haarAnnihilator Λ` under the restriction `𝕋^S → 𝕋^{S'}` along an injection `S' → S` is
`haarAnnihilator Λ'`, where `Λ' ⊆ ℤ^{S'}` consists of the vectors whose extension by zero lies
in `Λ`.

## Main statements

* `torusAnnihilator Λ`: the annihilator `Λ^⊥` of `Λ` in `𝕋^S`.
* `mem_iff_forall_mem_torusAnnihilator`: the duality `(Λ^⊥)^⊥ = Λ`.
* `haarAnnihilator Λ`: the Haar probability measure of `Λ^⊥`, as a measure on `𝕋^S`;
  `haarAnnihilatorProbabilityMeasure Λ` is the same measure as a `ProbabilityMeasure`.
* `ae_mem_torusAnnihilator`: `haarAnnihilator Λ` is supported on `Λ^⊥`.
* `integral_mFourier_haarAnnihilator`: its Fourier coefficients are the indicator of `Λ`.
* `eq_haarAnnihilator_of_integral_mFourier`: it is the unique finite measure with these Fourier
  coefficients.
* `map_restrict_haarAnnihilator`: consistency under restriction.
-/

open MeasureTheory Measure Set TopologicalSpace UnitAddTorus

namespace SandpileBall

variable {S : Type*} [Fintype S]

/-- The annihilator `Λ^⊥ = {r ∈ 𝕋^S | ∑_s f_s r_s = 0 for all f ∈ Λ}` of a subgroup `Λ ⊆ ℤ^S`. -/
def torusAnnihilator (Λ : AddSubgroup (S → ℤ)) : AddSubgroup (S → UnitAddCircle) where
  carrier := {r | ∀ f ∈ Λ, ∑ s, f s • r s = 0}
  add_mem' {r r'} hr hr' f hf := by
    simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hr f hf, hr' f hf, add_zero]
  zero_mem' f _ := by simp
  neg_mem' {r} hr f hf := by
    simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hr f hf, neg_zero]

variable {Λ : AddSubgroup (S → ℤ)}

lemma mem_torusAnnihilator {r : S → UnitAddCircle} :
    r ∈ torusAnnihilator Λ ↔ ∀ f ∈ Λ, ∑ s, f s • r s = 0 :=
  Iff.rfl

variable (Λ) in
lemma isClosed_torusAnnihilator : IsClosed (torusAnnihilator Λ : Set (S → UnitAddCircle)) := by
  have : (torusAnnihilator Λ : Set (S → UnitAddCircle)) =
      ⋂ f ∈ Λ, {r | ∑ s, f s • r s = 0} := by
    ext r
    simp [mem_torusAnnihilator]
  rw [this]
  exact isClosed_biInter fun f _ ↦ isClosed_eq (by fun_prop) continuous_const

instance : CompactSpace (torusAnnihilator Λ) :=
  isCompact_iff_compactSpace.mp (isClosed_torusAnnihilator Λ).isCompact

/-- The embedding `ℚ / ℤ → ℝ / ℤ`. -/
private noncomputable def ratCircleToUnitAddCircle : AddCircle (1 : ℚ) →+ UnitAddCircle :=
  QuotientAddGroup.map _ _ (Rat.castHom ℝ).toAddMonoidHom <| by
    rintro _ ⟨n, rfl⟩
    exact ⟨n, by simp⟩

private lemma ratCircleToUnitAddCircle_eq_zero {x : AddCircle (1 : ℚ)}
    (hx : ratCircleToUnitAddCircle x = 0) : x = 0 := by
  induction x using QuotientAddGroup.induction_on with
  | H q =>
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hx
    have hn' : ((n : ℚ) : ℝ) = (q : ℝ) := by simpa [ratCircleToUnitAddCircle] using hn
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨n, Rat.cast_injective (α := ℝ) ?_⟩
    simpa using hn'

/-- **Duality for annihilators**: if `f ∉ Λ`, then some `r ∈ Λ^⊥` pairs nontrivially with `f`. -/
theorem exists_mem_torusAnnihilator_sum_ne_zero {f : S → ℤ} (hf : f ∉ Λ) :
    ∃ r ∈ torusAnnihilator Λ, ∑ s, f s • r s ≠ 0 := by
  classical
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (f : (S → ℤ) ⧸ Λ)) (by rwa [Ne, QuotientAddGroup.eq_zero_iff])
  let ψ : (S → ℤ) →+ UnitAddCircle :=
    (ratCircleToUnitAddCircle.comp c).comp (QuotientAddGroup.mk' Λ)
  have hψ (g : S → ℤ) : ψ g = ∑ s, g s • ψ (Pi.single s 1) := by
    conv_lhs => rw [← Finset.univ_sum_single g]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← map_zsmul, ← Pi.single_smul, smul_eq_mul, mul_one]
  refine ⟨fun s ↦ ψ (Pi.single s 1), fun g hg ↦ ?_, ?_⟩
  · rw [← hψ]
    simp [ψ, (QuotientAddGroup.eq_zero_iff g).mpr hg]
  · rw [← hψ]
    exact fun h ↦ hc (ratCircleToUnitAddCircle_eq_zero h)

/-- **Duality for annihilators**: `(Λ^⊥)^⊥ = Λ`, i.e. the characters of `𝕋^S` that are trivial on
`Λ^⊥` are exactly those indexed by `Λ`. -/
theorem mem_iff_forall_mem_torusAnnihilator {f : S → ℤ} :
    f ∈ Λ ↔ ∀ r ∈ torusAnnihilator Λ, ∑ s, f s • r s = 0 := by
  refine ⟨fun hf r hr ↦ hr f hf, fun h ↦ ?_⟩
  by_contra hf
  obtain ⟨r, hr, hfr⟩ := exists_mem_torusAnnihilator_sum_ne_zero hf
  exact hfr (h r hr)

variable (Λ) in
/-- The Haar probability measure of the annihilator `Λ^⊥ ⊆ 𝕋^S`, as a measure on `𝕋^S`. -/
noncomputable def haarAnnihilator : Measure (S → UnitAddCircle) :=
  (addHaarMeasure (⊤ : PositiveCompacts (torusAnnihilator Λ))).map Subtype.val

instance : IsProbabilityMeasure (addHaarMeasure (⊤ : PositiveCompacts (torusAnnihilator Λ))) :=
  ⟨by simpa only [PositiveCompacts.coe_top] using
    addHaarMeasure_self (K₀ := (⊤ : PositiveCompacts (torusAnnihilator Λ)))⟩

instance : IsProbabilityMeasure (haarAnnihilator Λ) := by
  rw [haarAnnihilator]
  infer_instance

variable (Λ) in
/-- `haarAnnihilator Λ` as a probability measure. -/
noncomputable def haarAnnihilatorProbabilityMeasure : ProbabilityMeasure (S → UnitAddCircle) :=
  ⟨haarAnnihilator Λ, inferInstance⟩

variable (Λ) in
@[simp]
lemma coe_haarAnnihilatorProbabilityMeasure :
    (haarAnnihilatorProbabilityMeasure Λ : Measure (S → UnitAddCircle)) = haarAnnihilator Λ :=
  rfl

variable (Λ) in
lemma haarAnnihilator_compl :
    haarAnnihilator Λ (torusAnnihilator Λ : Set (S → UnitAddCircle))ᶜ = 0 := by
  rw [haarAnnihilator, map_apply measurable_subtype_coe
    (isClosed_torusAnnihilator Λ).measurableSet.compl]
  convert measure_empty (μ := addHaarMeasure (⊤ : PositiveCompacts (torusAnnihilator Λ)))
  ext x
  simp

variable (Λ) in
/-- `haarAnnihilator Λ` is supported on `Λ^⊥`. -/
lemma ae_mem_torusAnnihilator : ∀ᵐ r ∂haarAnnihilator Λ, r ∈ torusAnnihilator Λ :=
  haarAnnihilator_compl Λ

variable (Λ) in
/-- The Fourier coefficients of `haarAnnihilator Λ` are the indicator function of `Λ`. -/
theorem integral_mFourier_haarAnnihilator [DecidablePred (· ∈ Λ)] (f : S → ℤ) :
    ∫ r, mFourier f r ∂haarAnnihilator Λ = if f ∈ Λ then 1 else 0 := by
  set m := addHaarMeasure (⊤ : PositiveCompacts (torusAnnihilator Λ))
  rw [haarAnnihilator, integral_map measurable_subtype_coe.aemeasurable
    (mFourier f).continuous.aestronglyMeasurable]
  split_ifs with hf
  · have h1 (x : torusAnnihilator Λ) : mFourier f x = 1 :=
      (mFourier_eq_one_iff f x).mpr (x.2 f hf)
    simp [h1]
  · obtain ⟨r, hr, hfr⟩ := exists_mem_torusAnnihilator_sum_ne_zero hf
    have h1 : mFourier f r - 1 ≠ 0 := sub_ne_zero.mpr ((mFourier_eq_one_iff f r).not.mpr hfr)
    have h2 := integral_add_left_eq_self (μ := m)
      (fun x : torusAnnihilator Λ ↦ mFourier f (x : S → UnitAddCircle)) ⟨r, hr⟩
    simp only [AddSubgroup.coe_add, mFourier_add_apply, integral_const_mul] at h2
    have h3 : (mFourier f r - 1) * ∫ x : torusAnnihilator Λ, mFourier f x ∂m = 0 := by
      rw [sub_mul, h2, one_mul, sub_self]
    exact (mul_eq_zero.mp h3).resolve_left h1

/-- `haarAnnihilator Λ` is the unique finite measure on `𝕋^S` whose Fourier coefficients are the
indicator function of `Λ`. -/
theorem eq_haarAnnihilator_of_integral_mFourier [DecidablePred (· ∈ Λ)]
    {μ : Measure (S → UnitAddCircle)} [IsFiniteMeasure μ]
    (h : ∀ f : S → ℤ, ∫ r, mFourier f r ∂μ = if f ∈ Λ then 1 else 0) :
    μ = haarAnnihilator Λ :=
  ext_of_integral_mFourier_eq fun f ↦ by rw [h, integral_mFourier_haarAnnihilator]

section Restriction

variable {S' : Type*} [Fintype S'] {e : S' → S}

/-- Restricting a point of `𝕋^S` along an injection `e : S' → S` corresponds, on characters, to
extending integer vectors by zero. -/
lemma mFourier_comp_eq_mFourier_extend (he : Function.Injective e) (f : S' → ℤ)
    (r : S → UnitAddCircle) :
    mFourier f (fun s' ↦ r (e s')) = mFourier (Function.extend e f 0) r := by
  rw [mFourier_apply_eq_toCircle, mFourier_apply_eq_toCircle,
    Fintype.sum_of_injective e he _ (fun s ↦ Function.extend e f 0 s • r s)]
  · intro s hs
    rw [Function.extend_apply' _ _ _ (by simpa using hs), Pi.zero_apply, zero_smul]
  · intro s'
    rw [he.extend_apply]

variable (Λ) in
/-- **Consistency under restriction**: the image of `haarAnnihilator Λ` under the restriction
`𝕋^S → 𝕋^{S'}` along an injection `e : S' → S` is `haarAnnihilator Λ'`, where `Λ'` consists of
the vectors whose extension by zero lies in `Λ`. -/
theorem map_restrict_haarAnnihilator (he : Function.Injective e) :
    (haarAnnihilator Λ).map (fun r s' ↦ r (e s')) =
      haarAnnihilator (Λ.comap (Function.ExtendByZero.hom ℤ e)) := by
  have hmeas : Measurable fun (r : S → UnitAddCircle) (s' : S') ↦ r (e s') :=
    (by fun_prop : Continuous fun (r : S → UnitAddCircle) (s' : S') ↦ r (e s')).measurable
  classical
  refine eq_haarAnnihilator_of_integral_mFourier fun f ↦ ?_
  rw [integral_map hmeas.aemeasurable (mFourier f).continuous.aestronglyMeasurable]
  have hext (f : S' → ℤ) : Function.ExtendByZero.hom ℤ e f = Function.extend e f 0 := rfl
  simp only [mFourier_comp_eq_mFourier_extend he, integral_mFourier_haarAnnihilator,
    AddSubgroup.mem_comap, hext]

end Restriction

end SandpileBall
