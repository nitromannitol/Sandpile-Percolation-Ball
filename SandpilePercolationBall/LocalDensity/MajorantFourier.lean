import SandpilePercolationBall.LocalDensity.Majorant

/-!
# The majorant as a trigonometric polynomial

We expand the majorant `p_z` of `Majorant.lean` in characters of the local group `𝒯_z`.
For `r ∈ 𝒯_z` and `c ∈ ℝ`, the point `t = r + c 𝟙` lies in `𝒯_z`, so by translation
invariance of the Haar measure `μ_z`,
```
  ∫ 1_B(t + h) K_N(h) dμ_z(h) = ∫ 1_B(h) K_N(h - t) dμ_z(h)
    = ∑_n c_n β(n) e(-⟨n, r⟩) e(-c ∑_x n_x),
```
where `K_N = ∑_n c_n e(⟨n, ·⟩)` and `β(n) = ∫ 1_B e(⟨n, ·⟩) dμ_z`. Integrating over
`c ∈ [0, 1]` keeps exactly the neutral frequencies `∑_x n_x = 0`. The frequencies `n` of the local
lattice are neutral, their characters equal `1` on `𝒯_z`, and `β(n) = μ_z(B)` for them; since
`∑_{n ∈ Λ} c_n = ∫ K_N dμ_z = Z`, they contribute the constant `2 μ_z(B)`. Writing `g = -n`,
```
  p_z(r) = 2 μ_z(B) + ∑_{g ∈ 𝒢_z} c_g e(⟨g, r⟩),   c_g = (2 / Z) c_{-g} β(-g),
```
where `𝒢_z` consists of the neutral `g` with `|g|_∞ ≤ N` outside the local lattice, and
`∑_g |c_g| ≤ (2 / Z) ∑_n c_n = 2 / Z`.

## Main definitions

* `indicatorFourier μ B n`: the Fourier coefficient `∫ 1_B e(⟨n, ·⟩) dμ`.
* `majorantFreq ω z m A N`: the frequencies `𝒢_z`.
* `majorantCoeff ω z m A N lam η g`: the coefficients `c_g`.

## Main statements

* `integral_Icc_mFourier_const`: `∫_0^1 e(c ∑_x n_x) dc` is the indicator of `∑_x n_x = 0`.
* `integral_indicator_add_mul_cosKernel_eq`: the expansion of the inner integral.
* `majorant_eq_trigPoly`: the majorant is a trigonometric polynomial on `𝒯_z`.
* `mem_majorantFreq`, `sum_norm_majorantCoeff_le`: its frequencies and coefficients.
-/

open MeasureTheory UnitAddTorus
open scoped Real

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Characters -/

section Character

variable {S : Type*} [Fintype S]

/-- The character `e(⟨n, ·⟩)` is continuous along the constant phases. -/
theorem continuous_mFourier_const (n : S → ℤ) :
    Continuous fun c : ℝ => mFourier n (fun _ => (c : UnitAddCircle)) :=
  (mFourier n).continuous.comp (by fun_prop)

/-- The characters of the torus take values in the unit circle. -/
theorem norm_mFourier_apply (n : S → ℤ) (r : S → UnitAddCircle) : ‖mFourier n r‖ = 1 := by
  rw [mFourier_apply_eq_toCircle, Circle.norm_coe]

/-- `e(⟨n, -r⟩) = e(⟨-n, r⟩)`. -/
theorem mFourier_apply_neg (n : S → ℤ) (r : S → UnitAddCircle) :
    mFourier n (-r) = mFourier (-n) r := by
  simp only [mFourier_apply_eq_toCircle, Pi.neg_apply, smul_neg, neg_smul]

/-- The character `e(⟨n, ·⟩)` at the constant phase `c 𝟙` is `e(c ∑_x n_x)`. -/
theorem mFourier_const_apply (n : S → ℤ) (c : ℝ) :
    mFourier n (fun _ => (c : UnitAddCircle)) =
      Complex.exp (2 * π * Complex.I * ((∑ s, n s : ℤ) : ℝ) * c) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one,
    ← Complex.exp_sum]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- **Averaging over constant phases.** `∫_0^1 e(c ∑_x n_x) dc` is `1` if `n` is neutral and `0`
otherwise. -/
theorem integral_Icc_mFourier_const (n : S → ℤ) :
    ∫ c in Set.Icc (0 : ℝ) 1, mFourier n (fun _ => (c : UnitAddCircle)) =
      if ∑ s, n s = 0 then 1 else 0 := by
  simp only [mFourier_const_apply]
  split_ifs with hn
  · simp [hn]
  · have hn' : (((∑ s, n s : ℤ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    have hc : (2 * π * Complex.I * ((∑ s, n s : ℤ) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)) Complex.I_ne_zero) hn'
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * π * Complex.I * ((∑ s, n s : ℤ) : ℝ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I (∑ s, n s)]
      push_cast
      ring_nf
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero] at h1 ⊢
    rw [h1, sub_self, zero_div]

end Character

/-! ### Fourier coefficients of indicators -/

section IndicatorFourier

variable {S : Type*} [Fintype S]

/-- The Fourier coefficient `∫ 1_B e(⟨n, ·⟩) dμ` of the indicator of `B`. -/
noncomputable def indicatorFourier (μ : Measure (S → UnitAddCircle)) (B : Set (S → UnitAddCircle))
    (n : S → ℤ) : ℂ :=
  ∫ h, ((B.indicator 1 h : ℝ) : ℂ) * mFourier n h ∂μ

/-- The integrand of `indicatorFourier` is integrable. -/
theorem integrable_indicator_mul_mFourier {B : Set (S → UnitAddCircle)} (hB : MeasurableSet B)
    (μ : Measure (S → UnitAddCircle)) [IsFiniteMeasure μ] (n : S → ℤ) :
    Integrable (fun h => ((B.indicator 1 h : ℝ) : ℂ) * mFourier n h) μ := by
  refine Integrable.of_bound ((Complex.measurable_ofReal.comp
    (measurable_one.indicator hB)).mul (mFourier n).continuous.measurable).aestronglyMeasurable
    1 (ae_of_all _ fun h => ?_)
  obtain ⟨h0, h1⟩ := indicator_one_mem_Icc B h
  rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

/-- The Fourier coefficients of an indicator against a probability measure are at most one in
absolute value. -/
theorem norm_indicatorFourier_le (μ : Measure (S → UnitAddCircle)) [IsProbabilityMeasure μ]
    (B : Set (S → UnitAddCircle)) (n : S → ℤ) : ‖indicatorFourier μ B n‖ ≤ 1 := by
  refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun h => ?_)).trans ?_
  · obtain ⟨h0, h1⟩ := indicator_one_mem_Icc B h
    rw [norm_mul, norm_mFourier_apply, mul_one, Complex.norm_real, Real.norm_of_nonneg h0]
    exact h1
  · rw [probReal_univ, one_mul]

/-- On an annihilator `Λ^⊥`, the characters indexed by `Λ` are trivial, so the corresponding
Fourier coefficients of an indicator are its mass. -/
theorem indicatorFourier_haarAnnihilator_of_mem {Λ : AddSubgroup (S → ℤ)}
    {B : Set (S → UnitAddCircle)} (hB : MeasurableSet B) {n : S → ℤ} (hn : n ∈ Λ) :
    indicatorFourier (haarAnnihilator Λ) B n = ((haarAnnihilator Λ).real B : ℂ) := by
  unfold indicatorFourier
  rw [← integral_indicator_one hB, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_torusAnnihilator Λ] with h hh
  rw [(mFourier_eq_one_iff n h).2 (hh n hn), mul_one]

end IndicatorFourier

/-! ### Expansion of the inner integral -/

section Expansion

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Reindexing a sum over the box `|n|_∞ ≤ N` by `n ↦ -n`. -/
theorem sum_cosKernelSupport_neg {M : Type*} [AddCommMonoid M] (N : ℕ) (f : (S → ℤ) → M) :
    ∑ n ∈ cosKernelSupport S N, f (-n) = ∑ n ∈ cosKernelSupport S N, f n := by
  refine Finset.sum_nbij' (fun n => -n) (fun n => -n) ?_ ?_ (fun n _ => neg_neg n)
    (fun n _ => neg_neg n) fun n _ => rfl
  all_goals
    intro n hn
    rw [mem_cosKernelSupport] at hn ⊢
    intro x
    simpa only [Pi.neg_apply, abs_neg] using hn x

/-- **Expansion of the inner integral.** For `t` in the annihilator `Λ^⊥` and a Borel set `B`,
`∫ 1_B(t + h) K_N(h) dμ(h) = ∑_n c_n β(n) e(⟨-n, t⟩)`, where `μ` is the Haar measure of `Λ^⊥`,
`c_n` are the Fourier coefficients of `K_N` and `β(n) = ∫ 1_B e(⟨n, ·⟩) dμ`. -/
theorem integral_indicator_add_mul_cosKernel_eq {Λ : AddSubgroup (S → ℤ)}
    {B : Set (S → UnitAddCircle)} (hB : MeasurableSet B) (N : ℕ) {t : S → UnitAddCircle}
    (ht : t ∈ torusAnnihilator Λ) :
    ((∫ h, B.indicator 1 (t + h) * cosKernel N h ∂haarAnnihilator Λ : ℝ) : ℂ) =
      ∑ n ∈ cosKernelSupport S N, (cosKernelCoeff N n : ℂ) *
        indicatorFourier (haarAnnihilator Λ) B n * mFourier (-n) t := by
  have hmap := map_add_haarAnnihilator ht
  have hGm : Measurable fun h => B.indicator (1 : (S → UnitAddCircle) → ℝ) h *
      cosKernel N (h - t) :=
    (measurable_one.indicator hB).mul
      ((continuous_cosKernel N).measurable.comp (measurable_id.sub_const t))
  -- Translation invariance: substitute `h ↦ h - t`.
  have step1 : ∫ h, B.indicator 1 (t + h) * cosKernel N h ∂haarAnnihilator Λ =
      ∫ h, B.indicator 1 h * cosKernel N (h - t) ∂haarAnnihilator Λ := by
    conv_rhs => rw [← hmap]
    rw [integral_map (measurable_add_const t).aemeasurable hGm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only [add_sub_cancel_right, add_comm t h]
  -- Expand the kernel in characters and integrate term by term.
  have hexp : ∀ h, (((B.indicator 1 h * cosKernel N (h - t) : ℝ)) : ℂ) =
      ∑ n ∈ cosKernelSupport S N, ((cosKernelCoeff N n : ℂ) * mFourier (-n) t) *
        (((B.indicator 1 h : ℝ) : ℂ) * mFourier n h) := by
    intro h
    rw [Complex.ofReal_mul, cosKernel_eq_sum_mFourier, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [sub_eq_add_neg, mFourier_add_apply, mFourier_apply_neg]
    ring
  rw [step1, ← integral_complex_ofReal, integral_congr_ae (ae_of_all _ hexp),
    integral_finsetSum _ fun n _ => (integrable_indicator_mul_mFourier hB _ n).const_mul _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, indicatorFourier]
  ring

end Expansion

/-! ### The majorant as a trigonometric polynomial -/

open Classical in
/-- The frequencies `𝒢_z` of the majorant: the neutral `g` with `|g|_∞ ≤ N` outside the local
lattice. -/
noncomputable def majorantFreq (ω : Config d) (z : Site d) (m A N : ℕ) :
    Finset (cubeSites ω z (m + 1) → ℤ) :=
  (cosKernelSupport (cubeSites ω z (m + 1)) N).filter fun g =>
    ∑ x, g x = 0 ∧ g ∉ localLattice ω z m A

/-- The coefficients `c_g = (2 / Z) c_{-g} β(-g)` of the majorant, where `c_n` are the Fourier
coefficients of the kernel `K_N`, `β(n) = ∫ 1_{B_z(η/2)} e(⟨n, ·⟩) dμ_z` and
`Z = ∫ K_N dμ_z`. -/
noncomputable def majorantCoeff (ω : Config d) (z : Site d) (m A N : ℕ) (lam η : ℝ)
    (g : cubeSites ω z (m + 1) → ℤ) : ℂ :=
  ((2 / ∫ h, cosKernel N h ∂localHaar ω z m A : ℝ) : ℂ) * cosKernelCoeff N (-g) *
    indicatorFourier (localHaar ω z m A) (testEvent ω z m lam (η / 2)) (-g)

/-- **The frequencies of the majorant** are neutral, bounded by `N`, and lie outside the local
lattice. -/
theorem mem_majorantFreq {z : Site d} {m A N : ℕ} {g : cubeSites ω z (m + 1) → ℤ} :
    g ∈ majorantFreq ω z m A N ↔
      (∀ x, |g x| ≤ N) ∧ ∑ x, g x = 0 ∧ g ∉ localLattice ω z m A := by
  simp only [majorantFreq, Finset.mem_filter, mem_cosKernelSupport]

/-- The frequencies of the majorant lie in the box `|g|_∞ ≤ N`. -/
theorem majorantFreq_subset (ω : Config d) (z : Site d) (m A N : ℕ) :
    majorantFreq ω z m A N ⊆ cosKernelSupport (cubeSites ω z (m + 1)) N :=
  fun _ hg => mem_cosKernelSupport.2 (mem_majorantFreq.1 hg).1

/-- **The coefficients of the majorant** have total size at most `2 / Z`, where
`Z = ∫ K_N dμ_z`. -/
theorem sum_norm_majorantCoeff_le (ω : Config d) (z : Site d) (m A N : ℕ) (lam η : ℝ) :
    ∑ g ∈ majorantFreq ω z m A N, ‖majorantCoeff ω z m A N lam η g‖ ≤
      2 / ∫ h, cosKernel N h ∂localHaar ω z m A := by
  set Z := ∫ h, cosKernel N h ∂localHaar ω z m A with hZ_def
  have hZ : 0 ≤ 2 / Z := div_nonneg zero_le_two (integral_cosKernel_localHaar_pos ω z m A N).le
  have hterm : ∀ g, ‖majorantCoeff ω z m A N lam η g‖ ≤ 2 / Z * cosKernelCoeff N (-g) := by
    intro g
    rw [majorantCoeff, norm_mul, norm_mul, Complex.norm_of_nonneg hZ,
      Complex.norm_of_nonneg (cosKernelCoeff_nonneg N _)]
    have h1 := norm_indicatorFourier_le (localHaar ω z m A) (testEvent ω z m lam (η / 2)) (-g)
    calc 2 / Z * cosKernelCoeff N (-g) *
          ‖indicatorFourier (localHaar ω z m A) (testEvent ω z m lam (η / 2)) (-g)‖
        ≤ 2 / Z * cosKernelCoeff N (-g) * 1 := by
          gcongr
          exact mul_nonneg hZ (cosKernelCoeff_nonneg N _)
      _ = 2 / Z * cosKernelCoeff N (-g) := mul_one _
  calc ∑ g ∈ majorantFreq ω z m A N, ‖majorantCoeff ω z m A N lam η g‖
      ≤ ∑ g ∈ majorantFreq ω z m A N, 2 / Z * cosKernelCoeff N (-g) :=
        Finset.sum_le_sum fun g _ => hterm g
    _ ≤ ∑ g ∈ cosKernelSupport (cubeSites ω z (m + 1)) N, 2 / Z * cosKernelCoeff N (-g) :=
        Finset.sum_le_sum_of_subset_of_nonneg (majorantFreq_subset ω z m A N)
          fun g _ _ => mul_nonneg hZ (cosKernelCoeff_nonneg N _)
    _ = 2 / Z := by
        rw [← Finset.mul_sum, sum_cosKernelSupport_neg N (cosKernelCoeff N), sum_cosKernelCoeff,
          mul_one]

/-- **The majorant is a trigonometric polynomial on the local group.** For `r ∈ 𝒯_z`,
`p_z(r) = 2 μ_z(B_z(η/2)) + ∑_{g ∈ 𝒢_z} c_g e(⟨g, r⟩)`. -/
theorem majorant_eq_trigPoly {z : Site d} {m A N : ℕ} {lam η : ℝ}
    {r : cubeSites ω z (m + 1) → UnitAddCircle} (hr : r ∈ torusAnnihilator (localLattice ω z m A)) :
    (majorant ω z m A N lam η r : ℂ) =
      ((2 * (localHaar ω z m A).real (testEvent ω z m lam (η / 2)) : ℝ) : ℂ) +
        ∑ g ∈ majorantFreq ω z m A N, majorantCoeff ω z m A N lam η g * mFourier g r := by
  classical
  set Λ := localLattice ω z m A with hΛ
  set μ := localHaar ω z m A with hμ
  set B := testEvent ω z m lam (η / 2) with hB_def
  have hB : MeasurableSet B := measurableSet_testEvent ω z m lam (η / 2)
  set Z := ∫ h, cosKernel N h ∂μ with hZ_def
  have hZ : Z ≠ 0 := (integral_cosKernel_localHaar_pos ω z m A N).ne'
  set box := cosKernelSupport (cubeSites ω z (m + 1)) N with hbox
  set T : (cubeSites ω z (m + 1) → ℤ) → ℂ := fun g =>
    (cosKernelCoeff N (-g) : ℂ) * indicatorFourier μ B (-g) * mFourier g r with hT
  -- The inner integral, for each `c`.
  have hc : ∀ c : ℝ, ((∫ h, B.indicator 1 (r + (fun _ => (c : UnitAddCircle)) + h) *
      cosKernel N h ∂μ : ℝ) : ℂ) =
        ∑ n ∈ box, ((cosKernelCoeff N n : ℂ) * indicatorFourier μ B n * mFourier (-n) r) *
          mFourier (-n) (fun _ => (c : UnitAddCircle)) := by
    intro c
    have ht : r + (fun _ => (c : UnitAddCircle)) ∈ torusAnnihilator Λ :=
      add_mem hr (const_mem_torusAnnihilator_localLattice z m A _)
    have h : ((∫ h, B.indicator 1 (r + (fun _ => (c : UnitAddCircle)) + h) *
        cosKernel N h ∂μ : ℝ) : ℂ) = ∑ n ∈ box, (cosKernelCoeff N n : ℂ) *
          indicatorFourier μ B n * mFourier (-n) (r + fun _ => (c : UnitAddCircle)) :=
      integral_indicator_add_mul_cosKernel_eq hB N ht
    rw [h]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [mFourier_add_apply]
    ring
  -- Integrating over `c ∈ [0, 1]` keeps the neutral frequencies.
  have hmaj : (majorant ω z m A N lam η r : ℂ) =
      ((2 / Z : ℝ) : ℂ) * ∑ g ∈ box with ∑ x, g x = 0, T g := by
    rw [majorant, ← hμ, ← hB_def, ← hZ_def, Complex.ofReal_mul, ← integral_complex_ofReal,
      integral_congr_ae (ae_of_all _ hc), integral_finsetSum _ fun n _ =>
        (continuous_mFourier_const (-n)).integrableOn_Icc.const_mul _]
    simp only [integral_const_mul, integral_Icc_mFourier_const]
    congr 1
    rw [← sum_cosKernelSupport_neg, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [neg_neg, hT, mul_ite, mul_one, mul_zero]
  -- The frequencies of the local lattice give the constant term.
  have hΛpart : ∑ g ∈ box with g ∈ Λ, T g = (μ.real B : ℂ) * Z := by
    have hZΛ : Z = ∑ n ∈ box with n ∈ Λ, cosKernelCoeff N n :=
      integral_cosKernel_haarAnnihilator N
    have hterm : ∀ g ∈ box.filter (· ∈ Λ), T g = (μ.real B : ℂ) * cosKernelCoeff N (-g) := by
      intro g hg
      have hgΛ : g ∈ Λ := (Finset.mem_filter.1 hg).2
      have hβ : indicatorFourier μ B (-g) = (μ.real B : ℂ) :=
        indicatorFourier_haarAnnihilator_of_mem hB (neg_mem hgΛ)
      simp only [hT]
      rw [hβ, (mFourier_eq_one_iff g r).2 (hr g hgΛ)]
      ring
    have hsum : ∑ g ∈ box with g ∈ Λ, (cosKernelCoeff N (-g) : ℂ) =
        ∑ n ∈ box with n ∈ Λ, (cosKernelCoeff N n : ℂ) := by
      rw [Finset.sum_filter, Finset.sum_filter, ← sum_cosKernelSupport_neg]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp only [neg_mem_iff, neg_neg]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum, hZΛ, Complex.ofReal_sum]
  -- Split the neutral frequencies according to the local lattice.
  have hsplit : ∑ g ∈ box with ∑ x, g x = 0, T g =
      ∑ g ∈ box with g ∈ Λ, T g + ∑ g ∈ majorantFreq ω z m A N, T g := by
    have h1 : (box.filter fun g => ∑ x, g x = 0).filter (· ∈ Λ) = box.filter (· ∈ Λ) := by
      ext g
      simp only [Finset.mem_filter, and_assoc]
      exact and_congr_right fun _ =>
        ⟨fun h => h.2, fun h => ⟨sum_eq_zero_of_mem_localLattice h, h⟩⟩
    have h2 : (box.filter fun g => ∑ x, g x = 0).filter (· ∉ Λ) = majorantFreq ω z m A N := by
      ext g
      simp only [Finset.mem_filter, majorantFreq, and_assoc]
      exact Iff.rfl
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ Λ)]
    exact congrArg₂ (· + ·) (Finset.sum_congr h1 fun _ _ => rfl)
      (Finset.sum_congr h2 fun _ _ => rfl)
  have e1 : ((2 / Z : ℝ) : ℂ) * ((μ.real B : ℂ) * Z) = ((2 * μ.real B : ℝ) : ℂ) := by
    have hZc : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hZ
    push_cast
    field_simp
  have e2 : ∀ g ∈ majorantFreq ω z m A N,
      ((2 / Z : ℝ) : ℂ) * T g = majorantCoeff ω z m A N lam η g * mFourier g r := by
    intro g _
    simp only [majorantCoeff, hT]
    rw [← hμ, ← hB_def, ← hZ_def]
    ring
  rw [hmaj, hsplit, hΛpart, mul_add, Finset.mul_sum, e1, Finset.sum_congr rfl e2]

end SandpileBall
