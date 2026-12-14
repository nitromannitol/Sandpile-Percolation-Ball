import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Averages over adjacent cells and rounding with a random offset

*Averages over translated cells.* Let `v` be `C¹` on an open set `U`, let `C` be compact and
`e` a vector such that all the segments `[X, X + e]`, `X ∈ C`, lie in a compact set `S ⊆ U`.
Then
`|⨍_{C + e} v - ⨍_C v| ≤ |C|⁻¹ ∫_S |Dv(Y) e| dY`.
Indeed `v (X + e) - v X = ∫_0^1 Dv(X + t e) e dt`, and after exchanging the integrals each
translate `C + t e` lies in `S`. For two adjacent cubes `C` and `C' = C + k⁻¹ eᵢ` of side `1/k`
and `S = C ∪ C'` this is the bound `|⨍_C v - ⨍_{C'} v| ≤ k⁻¹ |C|⁻¹ ∫_{C ∪ C'} |∂ᵢ v|`.

*Rounding with a random offset.* For real `x`, `y`,
`∫_0^1 (⌊x + u⌋ - ⌊y + u⌋) du = x - y`, and since the integrand has the sign of `x - y`,
`∫_0^1 |⌊x + u⌋ - ⌊y + u⌋| du = |x - y|`. Consequently, for finitely many pairs of vectors, one
common offset `U ∈ [0, 1)^ι` rounds all the vectors coordinatewise so that the total `ℓ¹`
variation of the rounded vectors over the pairs is at most that of the original vectors.

## Main statements

* `SandpileBall.abs_setAverage_sub_le`: averages over a cell and its translate.
* `SandpileBall.abs_setAverage_cube_sub_le`: averages over two adjacent closed cubes of
  `EuclideanSpace ℝ ι`.
* `SandpileBall.integral_floor_add`, `SandpileBall.integral_floor_add_sub_floor_add`,
  `SandpileBall.integral_abs_floor_add_sub`: the rounding identities.
* `SandpileBall.exists_offset_rounding`: a common offset with small rounded variation.
-/

namespace SandpileBall

open MeasureTheory Set

/-! ### Rounding with a random offset -/

section Rounding

/-- `∫_0^1 frac(x + u) du = 1/2`. -/
theorem integral_fract_add (x : ℝ) : ∫ u in (0 : ℝ)..1, Int.fract (x + u) = 1 / 2 := by
  rw [intervalIntegral.integral_comp_add_left (fun s => Int.fract s) x, add_zero,
    (Int.fract_periodic ℝ).intervalIntegral_add_eq x 0, zero_add]
  have h : ∫ u in (0 : ℝ)..1, Int.fract u = ∫ u in (0 : ℝ)..1, u := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 1] with u hu1 hu
    rw [Set.uIoc_of_le zero_le_one] at hu
    exact Int.fract_eq_self.2 ⟨hu.1.le, lt_of_le_of_ne hu.2 hu1⟩
  rw [h, integral_id]
  norm_num

theorem intervalIntegrable_floor_add (x : ℝ) (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => (⌊x + u⌋ : ℝ)) volume a b :=
  Monotone.intervalIntegrable fun _ _ h =>
    Int.cast_le.2 (Int.floor_mono (by linarith))

/-- `∫_0^1 ⌊x + u⌋ du = x`. -/
theorem integral_floor_add (x : ℝ) : ∫ u in (0 : ℝ)..1, (⌊x + u⌋ : ℝ) = x := by
  have h₁ : IntervalIntegrable (fun u : ℝ => x + u) volume 0 1 :=
    (continuous_const.add continuous_id).intervalIntegrable 0 1
  have hfract : IntervalIntegrable (fun u : ℝ => Int.fract (x + u)) volume 0 1 :=
    show IntervalIntegrable (fun u : ℝ => (x + u) - (⌊x + u⌋ : ℝ)) volume 0 1 from
      h₁.sub (intervalIntegrable_floor_add x 0 1)
  have h₂ : ∫ u in (0 : ℝ)..1, (x + u) = x + 1 / 2 := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const (c := x))
      intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
    norm_num
  have h : (fun u : ℝ => (⌊x + u⌋ : ℝ)) = fun u => (x + u) - Int.fract (x + u) := by
    funext u
    rw [Int.fract, sub_sub_cancel]
  rw [h, intervalIntegral.integral_sub h₁ hfract, integral_fract_add, h₂]
  ring

/-- **Rounding identity.** `∫_0^1 (⌊x + u⌋ - ⌊y + u⌋) du = x - y`. -/
theorem integral_floor_add_sub_floor_add (x y : ℝ) :
    ∫ u in (0 : ℝ)..1, ((⌊x + u⌋ : ℝ) - ⌊y + u⌋) = x - y := by
  rw [intervalIntegral.integral_sub (intervalIntegrable_floor_add x 0 1)
    (intervalIntegrable_floor_add y 0 1), integral_floor_add, integral_floor_add]

theorem intervalIntegrable_abs_floor_add_sub (x y a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => |(⌊x + u⌋ : ℝ) - ⌊y + u⌋|) volume a b :=
  ((intervalIntegrable_floor_add x a b).sub (intervalIntegrable_floor_add y a b)).abs

/-- **Rounding identity.** `∫_0^1 |⌊x + u⌋ - ⌊y + u⌋| du = |x - y|`: averaging over the offset
preserves the absolute differences. -/
theorem integral_abs_floor_add_sub (x y : ℝ) :
    ∫ u in (0 : ℝ)..1, |(⌊x + u⌋ : ℝ) - ⌊y + u⌋| = |x - y| := by
  wlog hxy : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hxy)
    simp_rw [abs_sub_comm] at h
    exact h
  have h : ∀ u : ℝ, |(⌊x + u⌋ : ℝ) - ⌊y + u⌋| = (⌊x + u⌋ : ℝ) - ⌊y + u⌋ := fun u =>
    abs_of_nonneg (sub_nonneg.2 (Int.cast_le.2 (Int.floor_mono (by linarith))))
  simp_rw [h]
  rw [integral_floor_add_sub_floor_add, abs_of_nonneg (sub_nonneg.2 hxy)]

/-- For finitely many pairs of reals, some offset `u ∈ [0, 1)` makes the total variation of the
rounded values at most the total variation of the values. -/
theorem exists_offset_rounding_one {κ : Type*} (P : Finset (κ × κ)) (a : κ → ℝ) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∑ p ∈ P, |(⌊a p.1 + u⌋ : ℝ) - ⌊a p.2 + u⌋| ≤
      ∑ p ∈ P, |a p.1 - a p.2| := by
  set F : ℝ → ℝ := fun u => ∑ p ∈ P, |(⌊a p.1 + u⌋ : ℝ) - ⌊a p.2 + u⌋|
  have hint : IntervalIntegrable F volume 0 1 := by
    convert IntervalIntegrable.sum P fun p _ =>
      intervalIntegrable_abs_floor_add_sub (a p.1) (a p.2) 0 1 using 1
    funext u
    simp [F]
  have hF : ∫ u in (0 : ℝ)..1, F u = ∑ p ∈ P, |a p.1 - a p.2| := by
    rw [intervalIntegral.integral_finsetSum fun p _ =>
      intervalIntegrable_abs_floor_add_sub _ _ _ _]
    exact Finset.sum_congr rfl fun p _ => integral_abs_floor_add_sub _ _
  have hvol : volume (Ico (0 : ℝ) 1) = 1 := by simp
  have hIco : IntegrableOn F (Ico (0 : ℝ) 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 hint).mono_set
      Ico_subset_Icc_self
  obtain ⟨u, hu, hle⟩ := exists_le_setAverage (by simp [hvol]) (by simp [hvol]) hIco
  refine ⟨u, hu, hle.trans_eq ?_⟩
  rw [setAverage_eq, measureReal_def, hvol, ENNReal.toReal_one, inv_one, one_smul,
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hF]

/-- **Rounding with a common offset.** For finitely many pairs `(c, c')` of indices and vectors
`a c ∈ ℝ^ι`, there is an offset `U ∈ [0, 1)^ι` such that the coordinatewise roundings
`⌊a c + U⌋` have total `ℓ¹` variation over the pairs at most that of the vectors `a c`. -/
theorem exists_offset_rounding_unscaled {κ ι : Type*} [Fintype ι] (P : Finset (κ × κ))
    (a : κ → ι → ℝ) :
    ∃ U : ι → ℝ, (∀ j, U j ∈ Ico (0 : ℝ) 1) ∧
      (∑ p ∈ P, ∑ j, (⌊a p.1 j + U j⌋ - ⌊a p.2 j + U j⌋).natAbs : ℝ) ≤
        ∑ p ∈ P, ∑ j, |a p.1 j - a p.2 j| := by
  choose U hU hle using fun j : ι => exists_offset_rounding_one P fun c => a c j
  refine ⟨U, hU, ?_⟩
  simp_rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  rw [Finset.sum_comm, Finset.sum_comm (s := P)]
  exact Finset.sum_le_sum fun j _ => hle j

/-- **Rounding with a common offset**, scaled form: for `s > 0` there is an offset
`U ∈ [0, 1)^ι` such that the integer vectors `σ c = ⌊a c / s + U⌋` satisfy
`∑_{(c, c')} ‖σ c - σ c'‖₁ ≤ (∑_{(c, c')} ‖a c - a c'‖₁) / s`. -/
theorem exists_offset_rounding {κ ι : Type*} [Fintype ι] (P : Finset (κ × κ))
    (a : κ → ι → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ U : ι → ℝ, (∀ j, U j ∈ Ico (0 : ℝ) 1) ∧
      (∑ p ∈ P, ∑ j, (⌊a p.1 j / s + U j⌋ - ⌊a p.2 j / s + U j⌋).natAbs : ℝ) ≤
        (∑ p ∈ P, ∑ j, |a p.1 j - a p.2 j|) / s := by
  obtain ⟨U, hU, hle⟩ := exists_offset_rounding_unscaled P fun c j => a c j / s
  refine ⟨U, hU, hle.trans_eq ?_⟩
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_div, abs_div, abs_of_pos hs]

end Rounding

/-! ### Averages over a cell and its translate -/

section CellAverage

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **Averages over a cell and its translate.** Let `v` be `C¹` on an open set `U`, `C` compact,
and assume that the segments `[X, X + e]`, `X ∈ C`, lie in a compact set `S ⊆ U`. Then
`|⨍_{C + e} v - ⨍_C v| ≤ |C|⁻¹ ∫_S |Dv(Y) e| dY`. -/
theorem abs_setAverage_sub_le {v : E → ℝ} {U C S : Set E} {e : E} (hU : IsOpen U)
    (hv : ContDiffOn ℝ 1 v U) (hC : IsCompact C) (hS : IsCompact S) (hSU : S ⊆ U)
    (hseg : ∀ X ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, X + t • e ∈ S) :
    |⨍ Y in (· + e) '' C, v Y ∂μ - ⨍ X in C, v X ∂μ| ≤
      (μ.real C)⁻¹ * ∫ Y in S, |fderiv ℝ v Y e| ∂μ := by
  set h : E → ℝ := fun Y => fderiv ℝ v Y e
  have hvc : ContinuousOn v U := hv.continuousOn
  have hhc : ContinuousOn h U :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.comp_continuousOn
      (hv.continuousOn_fderiv_of_isOpen hU le_rfl)
  have hCS : C ⊆ S := fun X hX => by
    simpa using hseg X hX 0 ⟨le_rfl, zero_le_one⟩
  have hCe : ∀ X ∈ C, X + e ∈ S := fun X hX => by
    simpa using hseg X hX 1 ⟨zero_le_one, le_rfl⟩
  -- the fundamental theorem of calculus along the segments
  have hftc : ∀ X ∈ C, v (X + e) - v X = ∫ t in Ioc (0 : ℝ) 1, h (X + t • e) := by
    intro X hX
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => v (X + t • e)) (h (X + t • e)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hU' : X + t • e ∈ U := hSU (hseg X hX t ht)
      have hd : HasFDerivAt v (fderiv ℝ v (X + t • e)) (X + t • e) :=
        ((hv.differentiableOn one_ne_zero _ hU').differentiableAt (hU.mem_nhds hU')).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => X + t • e) e t := by
        simpa using ((hasDerivAt_id t).smul_const e).const_add X
      exact hd.comp_hasDerivAt t hline
    have hint : IntervalIntegrable (fun t : ℝ => h (X + t • e)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact hhc.comp (by fun_prop) fun t ht => hSU (hseg X hX t ht)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  -- integrability on the product
  set f : E → ℝ → ℝ := fun X t => |h (X + t • e)|
  have hfc : ContinuousOn (Function.uncurry f) (C ×ˢ Icc (0 : ℝ) 1) := by
    refine (hhc.comp (by fun_prop) ?_).abs
    rintro ⟨X, t⟩ ⟨hX, ht⟩
    exact hSU (hseg X hX t ht)
  have hfi : Integrable (Function.uncurry f)
      ((μ.restrict C).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hfc.integrableOn_compact (hC.prod isCompact_Icc)).mono_set
      (prod_mono le_rfl Ioc_subset_Icc_self)
  have hSi : IntegrableOn (fun Y => |h Y|) S μ :=
    (hhc.mono hSU).abs.integrableOn_compact hS
  -- the main estimate
  have key : |∫ X in C, (v (X + e) - v X) ∂μ| ≤ ∫ Y in S, |h Y| ∂μ := by
    calc |∫ X in C, (v (X + e) - v X) ∂μ|
        = |∫ X in C, (∫ t in Ioc (0 : ℝ) 1, h (X + t • e)) ∂μ| := by
          rw [setIntegral_congr_fun hC.measurableSet fun X hX => hftc X hX]
      _ ≤ ∫ X in C, (∫ t in Ioc (0 : ℝ) 1, f X t) ∂μ := by
          refine abs_integral_le_integral_abs.trans
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun X => abs_nonneg _)
              hfi.integral_prod_left (Filter.Eventually.of_forall fun X => ?_))
          exact abs_integral_le_integral_abs
      _ = ∫ t in Ioc (0 : ℝ) 1, ∫ X in C, f X t ∂μ := integral_integral_swap hfi
      _ ≤ ∫ t in Ioc (0 : ℝ) 1, ∫ Y in S, |h Y| ∂μ := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun t => integral_nonneg fun X => abs_nonneg _)
            (integrable_const _) ?_
          refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
            fun t ht => ?_)
          change ∫ X in C, f X t ∂μ ≤ ∫ Y in S, |h Y| ∂μ
          have himg : ∫ X in C, f X t ∂μ = ∫ Y in (· + t • e) '' C, |h Y| ∂μ :=
            ((measurePreserving_add_right μ (t • e)).setIntegral_image_emb
              (measurableEmbedding_addRight (t • e)) (fun Y => |h Y|) C).symm
          rw [himg]
          refine setIntegral_mono_set hSi (Filter.Eventually.of_forall fun Y => abs_nonneg _)
            (LE.le.eventuallySubset ?_)
          rintro _ ⟨X, hX, rfl⟩
          exact hseg X hX t ⟨ht.1.le, ht.2⟩
      _ = ∫ Y in S, |h Y| ∂μ := by simp
  -- conclusion
  have hmeas : μ.real ((· + e) '' C) = μ.real C := by
    rw [image_add_right, measureReal_def, measureReal_def, measure_preimage_add_right]
  have himg : ∫ Y in (· + e) '' C, v Y ∂μ = ∫ X in C, v (X + e) ∂μ :=
    (measurePreserving_add_right μ e).setIntegral_image_emb (measurableEmbedding_addRight e) v C
  have hvC : IntegrableOn v C μ := (hvc.mono (hCS.trans hSU)).integrableOn_compact hC
  have hveC : IntegrableOn (fun X => v (X + e)) C μ :=
    (hvc.comp (continuous_id.add continuous_const).continuousOn fun X hX =>
      hSU (hCe X hX)).integrableOn_compact hC
  have hinv : 0 ≤ (μ.real C)⁻¹ := inv_nonneg.2 measureReal_nonneg
  rw [setAverage_eq, setAverage_eq, hmeas, himg, smul_eq_mul, smul_eq_mul, ← mul_sub,
    ← integral_sub hveC hvC, abs_mul, abs_of_nonneg hinv]
  exact mul_le_mul_of_nonneg_left key hinv

end CellAverage

/-! ### Averages over adjacent cubes -/

section Cubes

theorem isCompact_ofLp_preimage_pi_Icc {ι : Type*} (a b : ι → ℝ) :
    IsCompact (WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (b j)) :
      Set (EuclideanSpace ℝ ι)) := by
  rw [← Set.image_eq_preimage_of_inverse (f := WithLp.toLp 2) (WithLp.ofLp_toLp 2)
    (WithLp.toLp_ofLp 2)]
  exact (isCompact_univ_pi fun j => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Averages over adjacent cubes.** Let `C = ∏ j, [a j, a j + r]` be a closed cube of side
`r ≥ 0` and `C' = C + r eᵢ` the adjacent cube in the direction `i`. If `v` is `C¹` on an open
set containing `C ∪ C'`, then `|⨍_{C'} v - ⨍_C v| ≤ r |C|⁻¹ ∫_{C ∪ C'} |∂ᵢ v|`. -/
theorem abs_setAverage_cube_sub_le {v : EuclideanSpace ℝ ι → ℝ} {U : Set (EuclideanSpace ℝ ι)}
    (hU : IsOpen U) (hv : ContDiffOn ℝ 1 v U) (a : ι → ℝ) {r : ℝ} (hr : 0 ≤ r) (i : ι)
    (hCU : WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (a j + r)) ∪
      WithLp.ofLp ⁻¹' (univ.pi fun j =>
        Icc ((a + Pi.single i r : ι → ℝ) j) ((a + Pi.single i r : ι → ℝ) j + r)) ⊆ U) :
    |(⨍ (X : EuclideanSpace ℝ ι) in WithLp.ofLp ⁻¹' (univ.pi fun j =>
        Icc ((a + Pi.single i r : ι → ℝ) j) ((a + Pi.single i r : ι → ℝ) j + r)), v X) -
      ⨍ (X : EuclideanSpace ℝ ι) in WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (a j + r)),
        v X| ≤
      r * (volume.real (WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (a j + r)) :
        Set (EuclideanSpace ℝ ι)))⁻¹ *
        ∫ (Y : EuclideanSpace ℝ ι) in WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (a j + r)) ∪
          WithLp.ofLp ⁻¹' (univ.pi fun j => Icc ((a + Pi.single i r : ι → ℝ) j)
            ((a + Pi.single i r : ι → ℝ) j + r)),
          |fderiv ℝ v Y (EuclideanSpace.single i 1)| := by
  set C : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹' (univ.pi fun j => Icc (a j) (a j + r))
  set C' : Set (EuclideanSpace ℝ ι) := WithLp.ofLp ⁻¹'
    (univ.pi fun j => Icc ((a + Pi.single i r : ι → ℝ) j) ((a + Pi.single i r : ι → ℝ) j + r))
  set e : EuclideanSpace ℝ ι := r • EuclideanSpace.single i 1
  have he : ∀ j, e j = if j = i then r else 0 := fun j => by
    by_cases hj : j = i <;> simp [e, hj]
  have hC' : (· + e) '' C = C' := by
    rw [image_add_right]
    ext Y
    simp only [C, C', mem_preimage, mem_univ_pi, mem_Icc, PiLp.add_apply, PiLp.neg_apply, he,
      Pi.add_apply, Pi.single_apply]
    refine forall_congr' fun j => ?_
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
      constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
    · simp [hj]
  have hseg : ∀ X ∈ C, ∀ t ∈ Icc (0 : ℝ) 1, X + t • e ∈ C ∪ C' := by
    intro X hX t ht
    simp only [C, mem_preimage, mem_univ_pi, mem_Icc] at hX
    have htr : 0 ≤ t * r := mul_nonneg ht.1 hr
    have htr' : 0 ≤ (1 - t) * r := mul_nonneg (sub_nonneg.2 ht.2) hr
    by_cases hti : X i + t * r ≤ a i + r
    · left
      simp only [C, mem_preimage, mem_univ_pi, mem_Icc, PiLp.add_apply, PiLp.smul_apply, he,
        smul_eq_mul]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte]
        constructor <;> linarith [hX j]
      · simp [hj, hX j]
    · right
      rw [← hC']
      refine ⟨X + (t - 1) • e, ?_, by beta_reduce; module⟩
      simp only [C, mem_preimage, mem_univ_pi, mem_Icc, PiLp.add_apply, PiLp.smul_apply, he,
        smul_eq_mul]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [↓reduceIte]
        constructor <;> linarith [hX j]
      · simp [hj, hX j]
  have hCc : IsCompact C := isCompact_ofLp_preimage_pi_Icc _ _
  have hC'c : IsCompact C' := isCompact_ofLp_preimage_pi_Icc _ _
  have h := abs_setAverage_sub_le (μ := volume) hU hv hCc (hCc.union hC'c) hCU hseg
  rw [hC'] at h
  refine h.trans_eq ?_
  have hfe : ∀ Y, |fderiv ℝ v Y e| = r * |fderiv ℝ v Y (EuclideanSpace.single i 1)| :=
    fun Y => by rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr]
  simp_rw [hfe]
  rw [integral_const_mul]
  ring

end Cubes

end SandpileBall
