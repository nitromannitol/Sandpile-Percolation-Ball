import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Central
import SandpilePercolationBall.Probability.TorusHaar

/-!
# The cosine-power kernel on a finite-dimensional torus

For `N : ℕ` and a finite set `S`, the cosine-power kernel on the torus `𝕋^S`, `𝕋 = ℝ / ℤ`, is
`K_N(h) = ∏_{x ∈ S} cos^{2N}(π h̃_x)`, where `h̃_x` is any real representative of `h_x`; the value
does not depend on the choice, since `t ↦ cos^{2N}(π t)` is `1`-periodic. It is a nonnegative
trigonometric polynomial peaked at `0`, used to smooth indicator functions on closed subgroups of
`𝕋^S`.

By the binomial theorem, `cos^{2N}(π t) = 4^{-N} ∑_{|k| ≤ N} binom(2N, N + k) e(k t)` with
`e(t) = exp(2πi t)`, so that `K_N = ∑_n c_n e(n ⬝ h)`, where `n` runs over the integer vectors
with `|n_x| ≤ N` for all `x`, and `c_n = ∏_x binom(2N, N + n_x) / 4^N`. The coefficients are
nonnegative and sum to `K_N(0) = 1`.

Integrating against the Haar probability measure of the annihilator `Λ^⊥` of a subgroup
`Λ ⊆ ℤ^S` keeps exactly the frequencies in `Λ`, so that `∫ K_N = ∑_{n ∈ Λ} c_n ≥ c_0`, and the
central binomial estimate `4^N ≤ (2N + 1) binom(2N, N)` gives `∫ K_N ≥ (2N + 1)^{-|S|}`.

Away from `0` the kernel is small: if some coordinate of `h` is at distance at least `ε` from `0`
in `𝕋`, then `K_N(h) ≤ cos^{2N}(π ε)`. Hence, once `N` is so large that `cos^{2N}(π ε)` is at
most half of `∫ K_N`, at least half of the mass of `K_N` lies on the points all of whose
coordinates are within distance `ε` of `0`.

## Main definitions

* `cosPow N`: the function `t ↦ cos^{2N}(π t)` on `𝕋`.
* `cosPowCoeff N k = binom(2N, N + k) / 4^N`: its Fourier coefficients, for `|k| ≤ N`.
* `cosKernel N`: the kernel `h ↦ ∏_x cos^{2N}(π h_x)` on `𝕋^S`.
* `cosKernelSupport S N`: the box `{n : S → ℤ | ∀ x, |n x| ≤ N}`.
* `cosKernelCoeff N n = ∏_x cosPowCoeff N (n x)`: the Fourier coefficients of `cosKernel N`.

## Main statements

* `cos_pow_two_mul_eq_sum`: the binomial expansion of `cos^{2N}(π t)` in characters of `𝕋`.
* `cosKernel_eq_sum_mFourier`: the expansion of `cosKernel N` in characters of `𝕋^S`.
* `cosKernelCoeff_nonneg`, `sum_cosKernelCoeff`: the coefficients are nonnegative and sum to `1`.
* `integral_cosKernel_haarAnnihilator`: `∫ K_N d(haarAnnihilator Λ) = ∑_{n ∈ Λ} c_n`.
* `integral_cosKernel_haarAnnihilator_ge`: `(2N + 1)^{-|S|} ≤ ∫ K_N d(haarAnnihilator Λ)`.
* `cosKernel_le_of_le_norm`: `K_N(h) ≤ cos^{2N}(π ε)` if `ε ≤ ‖h x‖` for some `x`.
* `cosKernel_mass_outside_le`: the integral of `K_N` against a probability measure over the points
  with some coordinate at distance at least `ε` from `0` is at most `cos^{2N}(π ε)`.
* `eventually_cos_pow_le`: for `0 < ε < 1` and `k : ℕ`, eventually
  `cos^{2N}(π ε) ≤ (2N + 1)^{-k} / 2`.
* `integral_cosKernel_haarAnnihilator_le_two_mul_setIntegral`: under the previous condition with
  `k = |S|`, at least half of `∫ K_N d(haarAnnihilator Λ)` comes from the points all of whose
  coordinates are at distance less than `ε` from `0`.
-/

open MeasureTheory Filter Topology Set UnitAddTorus

open scoped Real

namespace SandpileBall

section OneVariable

/-- The function `t ↦ cos^{2N}(π t)` is `1`-periodic. -/
lemma periodic_cos_pi_mul_pow_two_mul (N : ℕ) :
    Function.Periodic (fun t : ℝ ↦ Real.cos (π * t) ^ (2 * N)) 1 := by
  intro t
  simp only [mul_add, mul_one, Real.cos_add_pi, pow_mul, neg_sq]

/-- The function `t ↦ cos^{2N}(π t)` on the circle `𝕋 = ℝ / ℤ`. -/
noncomputable def cosPow (N : ℕ) : UnitAddCircle → ℝ :=
  (periodic_cos_pi_mul_pow_two_mul N).lift

@[simp]
lemma cosPow_coe (N : ℕ) (t : ℝ) : cosPow N t = Real.cos (π * t) ^ (2 * N) :=
  (periodic_cos_pi_mul_pow_two_mul N).lift_coe t

lemma cosPow_zero (N : ℕ) : cosPow N 0 = 1 := by
  simpa using cosPow_coe N 0

lemma continuous_cosPow (N : ℕ) : Continuous (cosPow N) :=
  (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (π * t) ^ (2 * N)).quotient_liftOn' _

lemma cosPow_nonneg (N : ℕ) (r : UnitAddCircle) : 0 ≤ cosPow N r := by
  induction r using QuotientAddGroup.induction_on with
  | H t => rw [cosPow_coe, pow_mul]; positivity

lemma cosPow_le_one (N : ℕ) (r : UnitAddCircle) : cosPow N r ≤ 1 := by
  induction r using QuotientAddGroup.induction_on with
  | H t => rw [cosPow_coe, pow_mul]; exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)

/-- If `r ∈ 𝕋` is at distance at least `ε ≥ 0` from `0`, then `cos^{2N}(π r) ≤ cos^{2N}(π ε)`. -/
lemma cosPow_le_of_le_norm (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {r : UnitAddCircle} (hr : ε ≤ ‖r‖) :
    cosPow N r ≤ Real.cos (π * ε) ^ (2 * N) := by
  induction r using QuotientAddGroup.induction_on with
  | H t =>
    have hr' : ε ≤ |t - round t| := by rwa [← UnitAddCircle.norm_eq]
    have hs : |t - round t| ≤ 1 / 2 := abs_sub_round t
    have hper := (periodic_cos_pi_mul_pow_two_mul N).sub_int_mul_eq (x := t) (round t)
    simp only [mul_one] at hper
    have hcos : Real.cos (π * (t - round t)) = Real.cos (π * |t - round t|) := by
      rw [← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
    have h0 : 0 ≤ π * |t - round t| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have h1 : π * |t - round t| ≤ π / 2 := by
      calc π * |t - round t| ≤ π * (1 / 2) := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
        _ = π / 2 := by ring
    rw [cosPow_coe, ← hper, hcos]
    refine pow_le_pow_left₀ (Real.cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩) ?_ _
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (mul_le_mul_of_nonneg_left hr' Real.pi_pos.le)

/-- Every `r ∈ 𝕋` has a real representative of absolute value `‖r‖ ≤ 1 / 2`. -/
lemma exists_coe_eq_and_abs_eq_norm (r : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = r ∧ |t| = ‖r‖ := by
  induction r using QuotientAddGroup.induction_on with
  | H t =>
    refine ⟨t - round t, ?_, by rw [UnitAddCircle.norm_eq]⟩
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round t, by simp⟩

/-- The Fourier coefficients `binom(2N, N + k) / 4^N` of `cos^{2N}(π t)`. Only the values with
`|k| ≤ N` are meaningful: all sums below run over `-N ≤ k ≤ N`. -/
noncomputable def cosPowCoeff (N : ℕ) (k : ℤ) : ℝ :=
  ((2 * N).choose ((N : ℤ) + k).toNat : ℝ) / 4 ^ N

lemma cosPowCoeff_nonneg (N : ℕ) (k : ℤ) : 0 ≤ cosPowCoeff N k := by
  unfold cosPowCoeff
  positivity

/-- The central coefficient `binom(2N, N) / 4^N` is at least `1 / (2N + 1)`. -/
lemma inv_two_mul_add_one_le_cosPowCoeff_zero (N : ℕ) :
    (2 * N + 1 : ℝ)⁻¹ ≤ cosPowCoeff N 0 := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom N
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  rw [cosPowCoeff, add_zero, Int.toNat_natCast, le_div_iff₀ (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  exact_mod_cast h

/-- **Binomial expansion of `cos^{2N}`**:
`cos^{2N}(π t) = ∑_{|k| ≤ N} binom(2N, N + k) e(k t) / 4^N`
in terms of the characters `e(k t) = exp(2πi k t)` of `𝕋`. -/
theorem cos_pow_two_mul_eq_sum (N : ℕ) (t : ℝ) :
    ((Real.cos (π * t) ^ (2 * N) : ℝ) : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (cosPowCoeff N k : ℂ) * fourier k (t : UnitAddCircle) := by
  set a : ℂ := ((π * t : ℝ) : ℂ)
  have hcos : ((Real.cos (π * t) : ℝ) : ℂ) =
      (Complex.exp (a * Complex.I) + Complex.exp (-a * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, ← Complex.two_cos]
    ring
  have h4 : (2 : ℂ) ^ (2 * N) = 4 ^ N := by
    rw [pow_mul]
    norm_num
  rw [Complex.ofReal_pow, hcos, div_pow, add_pow, Finset.sum_div, h4]
  refine Finset.sum_nbij' (fun j ↦ (j : ℤ) - N) (fun k ↦ ((N : ℤ) + k).toNat) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
    omega
  · intro k hk
    simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
    omega
  · intro j hj
    simp
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    omega
  · intro j hj
    have hj' : j ≤ 2 * N := by
      simp only [Finset.mem_range] at hj
      omega
    have hk : ((N : ℤ) + ((j : ℤ) - N)).toNat = j := by omega
    rw [cosPowCoeff, hk, fourier_coe_apply, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    have hexp : (j : ℂ) * (a * Complex.I) + ((2 * N - j : ℕ) : ℂ) * (-a * Complex.I) =
        2 * π * Complex.I * (((j : ℤ) - N : ℤ) : ℂ) * t / 1 := by
      rw [Nat.cast_sub hj']
      simp only [a]
      push_cast
      ring
    rw [hexp]
    push_cast
    ring

/-- The binomial expansion of `cosPow N` in characters of `𝕋`. -/
theorem cosPow_eq_sum_fourier (N : ℕ) (r : UnitAddCircle) :
    (cosPow N r : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, (cosPowCoeff N k : ℂ) * fourier k r := by
  induction r using QuotientAddGroup.induction_on with
  | H t => rw [cosPow_coe]; exact cos_pow_two_mul_eq_sum N t

/-- The coefficients `binom(2N, N + k) / 4^N`, `|k| ≤ N`, sum to `1`. -/
lemma sum_cosPowCoeff (N : ℕ) : ∑ k ∈ Finset.Icc (-(N : ℤ)) N, cosPowCoeff N k = 1 := by
  have h := cosPow_eq_sum_fourier N 0
  simp only [cosPow_zero, fourier_eval_zero, mul_one] at h
  exact_mod_cast h.symm

end OneVariable

lemma measurableSet_forall_norm_lt {S : Type*} [Countable S] (ε : ℝ) :
    MeasurableSet {h : S → UnitAddCircle | ∀ x, ‖h x‖ < ε} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun x ↦ measurableSet_lt (by fun_prop) measurable_const

section Kernel

variable {S : Type*} [Fintype S]

/-- The cosine-power kernel `K_N(h) = ∏_x cos^{2N}(π h_x)` on the torus `𝕋^S`. -/
noncomputable def cosKernel (N : ℕ) (h : S → UnitAddCircle) : ℝ :=
  ∏ x, cosPow N (h x)

/-- The Fourier coefficients `c_n = ∏_x binom(2N, N + n_x) / 4^N` of `cosKernel N`. -/
noncomputable def cosKernelCoeff (N : ℕ) (n : S → ℤ) : ℝ :=
  ∏ x, cosPowCoeff N (n x)

variable (S) in
/-- The box `{n : S → ℤ | ∀ x, |n x| ≤ N}`, which contains the frequencies of `cosKernel N`. -/
def cosKernelSupport [DecidableEq S] (N : ℕ) : Finset (S → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ)) N

lemma mem_cosKernelSupport [DecidableEq S] {N : ℕ} {n : S → ℤ} :
    n ∈ cosKernelSupport S N ↔ ∀ x, |n x| ≤ N := by
  simp [cosKernelSupport, abs_le]

@[simp]
lemma cosKernel_coe (N : ℕ) (t : S → ℝ) :
    cosKernel N (fun x ↦ (t x : UnitAddCircle)) = ∏ x, Real.cos (π * t x) ^ (2 * N) := by
  simp [cosKernel]

lemma cosKernel_zero (N : ℕ) : cosKernel N (0 : S → UnitAddCircle) = 1 := by
  simp [cosKernel, cosPow_zero]

lemma continuous_cosKernel (N : ℕ) : Continuous (cosKernel N : (S → UnitAddCircle) → ℝ) :=
  continuous_finsetProd _ fun x _ ↦ (continuous_cosPow N).comp (continuous_apply x)

lemma cosKernel_nonneg (N : ℕ) (h : S → UnitAddCircle) : 0 ≤ cosKernel N h :=
  Finset.prod_nonneg fun x _ ↦ cosPow_nonneg N (h x)

lemma cosKernel_le_one (N : ℕ) (h : S → UnitAddCircle) : cosKernel N h ≤ 1 :=
  Finset.prod_le_one₀ (fun x _ ↦ cosPow_nonneg N (h x)) fun x _ ↦ cosPow_le_one N (h x)

lemma cosKernelCoeff_nonneg (N : ℕ) (n : S → ℤ) : 0 ≤ cosKernelCoeff N n :=
  Finset.prod_nonneg fun x _ ↦ cosPowCoeff_nonneg N (n x)

/-- **Fourier expansion of the cosine-power kernel**: `K_N(h) = ∑_n c_n e(n ⬝ h)`, the sum running
over the box `|n_x| ≤ N`. -/
theorem cosKernel_eq_sum_mFourier [DecidableEq S] (N : ℕ) (h : S → UnitAddCircle) :
    (cosKernel N h : ℂ) =
      ∑ n ∈ cosKernelSupport S N, (cosKernelCoeff N n : ℂ) * mFourier n h := by
  simp only [cosKernel, cosKernelCoeff, Complex.ofReal_prod, cosPow_eq_sum_fourier,
    Finset.prod_univ_sum, cosKernelSupport]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  rfl

/-- The Fourier coefficients of the cosine-power kernel sum to `1`. -/
theorem sum_cosKernelCoeff [DecidableEq S] (N : ℕ) :
    ∑ n ∈ cosKernelSupport S N, cosKernelCoeff N n = 1 := by
  simp only [cosKernelSupport, cosKernelCoeff]
  rw [← Finset.prod_univ_sum (fun _ : S ↦ Finset.Icc (-(N : ℤ)) N) fun _ k ↦ cosPowCoeff N k]
  simp [sum_cosPowCoeff]

/-- The central Fourier coefficient of `cosKernel N` is at least `(2N + 1)^{-|S|}`. -/
lemma inv_le_cosKernelCoeff_zero (N : ℕ) :
    ((2 * N + 1 : ℝ) ^ Fintype.card S)⁻¹ ≤ cosKernelCoeff N (0 : S → ℤ) := by
  rw [cosKernelCoeff, ← inv_pow]
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ]
  exact pow_le_pow_left₀ (by positivity) (inv_two_mul_add_one_le_cosPowCoeff_zero N) _

/-- The integral of `cosKernel N` against a finite measure, in terms of its Fourier
coefficients. -/
theorem integral_cosKernel [DecidableEq S] (N : ℕ) (μ : Measure (S → UnitAddCircle))
    [IsFiniteMeasure μ] :
    ((∫ h, cosKernel N h ∂μ : ℝ) : ℂ) =
      ∑ n ∈ cosKernelSupport S N, (cosKernelCoeff N n : ℂ) * ∫ h, mFourier n h ∂μ := by
  rw [← integral_complex_ofReal]
  simp_rw [cosKernel_eq_sum_mFourier]
  rw [integral_finsetSum _ fun n _ ↦ (integrable_continuousMap μ (mFourier n)).const_mul _]
  simp_rw [integral_const_mul]

variable {Λ : AddSubgroup (S → ℤ)}

/-- Integrating `cosKernel N` against the Haar probability measure of `Λ^⊥` keeps exactly the
Fourier coefficients indexed by `Λ`. -/
theorem integral_cosKernel_haarAnnihilator [DecidableEq S] [DecidablePred (· ∈ Λ)] (N : ℕ) :
    ∫ h, cosKernel N h ∂haarAnnihilator Λ =
      ∑ n ∈ cosKernelSupport S N with n ∈ Λ, cosKernelCoeff N n := by
  have h := integral_cosKernel N (haarAnnihilator Λ)
  simp only [integral_mFourier_haarAnnihilator, mul_ite, mul_one, mul_zero] at h
  rw [← Finset.sum_filter] at h
  exact_mod_cast h

/-- **Lower bound for the mass of the cosine-power kernel** on an annihilator:
`(2N + 1)^{-|S|} ≤ ∫ K_N d(haarAnnihilator Λ)`. -/
theorem integral_cosKernel_haarAnnihilator_ge (N : ℕ) :
    ((2 * N + 1 : ℝ) ^ Fintype.card S)⁻¹ ≤ ∫ h, cosKernel N h ∂haarAnnihilator Λ := by
  classical
  rw [integral_cosKernel_haarAnnihilator]
  refine (inv_le_cosKernelCoeff_zero N).trans ?_
  refine Finset.single_le_sum (f := cosKernelCoeff N) (fun n _ ↦ cosKernelCoeff_nonneg N n) ?_
  simp [mem_cosKernelSupport, Λ.zero_mem]

/-- **The cosine-power kernel is small away from `0`**: if some coordinate of `h` is at distance
at least `ε ≥ 0` from `0` in `𝕋`, then `K_N(h) ≤ cos^{2N}(π ε)`. -/
theorem cosKernel_le_of_le_norm (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {h : S → UnitAddCircle} {x : S}
    (hx : ε ≤ ‖h x‖) : cosKernel N h ≤ Real.cos (π * ε) ^ (2 * N) := by
  classical
  rw [cosKernel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  refine (mul_le_of_le_one_right (cosPow_nonneg N (h x)) ?_).trans
    (cosPow_le_of_le_norm N hε hx)
  exact Finset.prod_le_one₀ (fun y _ ↦ cosPow_nonneg N (h y)) fun y _ ↦ cosPow_le_one N (h y)

/-- **Mass of the cosine-power kernel away from `0`**: for a probability measure `μ` on `𝕋^S`, the
integral of `K_N` over the points with some coordinate at distance at least `ε ≥ 0` from `0` is
at most `cos^{2N}(π ε)`. -/
theorem cosKernel_mass_outside_le (N : ℕ) (μ : Measure (S → UnitAddCircle))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ h in {h | ∀ x, ‖h x‖ < ε}ᶜ, cosKernel N h ∂μ ≤ Real.cos (π * ε) ^ (2 * N) := by
  have hc : 0 ≤ Real.cos (π * ε) ^ (2 * N) := by rw [pow_mul]; positivity
  have hint : Integrable (cosKernel N) μ :=
    .of_bound (continuous_cosKernel N).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (cosKernel_nonneg N h)]
        exact cosKernel_le_one N h)
  calc ∫ h in {h | ∀ x, ‖h x‖ < ε}ᶜ, cosKernel N h ∂μ
      ≤ ∫ _ in {h : S → UnitAddCircle | ∀ x, ‖h x‖ < ε}ᶜ, Real.cos (π * ε) ^ (2 * N) ∂μ := by
        refine setIntegral_mono_on hint.integrableOn (integrableOn_const ..)
          (measurableSet_forall_norm_lt ε).compl fun h hh ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt] at hh
        obtain ⟨x, hx⟩ := hh
        exact cosKernel_le_of_le_norm N hε hx
    _ = μ.real {h : S → UnitAddCircle | ∀ x, ‖h x‖ < ε}ᶜ * Real.cos (π * ε) ^ (2 * N) := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * Real.cos (π * ε) ^ (2 * N) :=
        mul_le_mul_of_nonneg_right measureReal_le_one hc
    _ = Real.cos (π * ε) ^ (2 * N) := one_mul _

/-- If `cos^{2N}(π ε)` is at most half of `∫ K_N dμ`, then at least half of `∫ K_N dμ` comes from
the points all of whose coordinates are at distance less than `ε` from `0`. -/
theorem integral_cosKernel_le_two_mul_setIntegral (N : ℕ) (μ : Measure (S → UnitAddCircle))
    [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε)
    (hN : 2 * Real.cos (π * ε) ^ (2 * N) ≤ ∫ h, cosKernel N h ∂μ) :
    ∫ h, cosKernel N h ∂μ ≤ 2 * ∫ h in {h | ∀ x, ‖h x‖ < ε}, cosKernel N h ∂μ := by
  have hint : Integrable (cosKernel N) μ :=
    .of_bound (continuous_cosKernel N).aestronglyMeasurable 1
      (ae_of_all _ fun h ↦ by
        rw [Real.norm_of_nonneg (cosKernel_nonneg N h)]
        exact cosKernel_le_one N h)
  have h := integral_add_compl (measurableSet_forall_norm_lt (S := S) ε) hint
  have h' := cosKernel_mass_outside_le N μ hε
  linarith

/-- **Choice of the degree**: for `0 < ε < 1` and `k : ℕ`, eventually in `N`,
`cos^{2N}(π ε) ≤ (2N + 1)^{-k} / 2`. -/
theorem eventually_cos_pow_le {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, Real.cos (π * ε) ^ (2 * N) ≤ ((2 * N + 1 : ℝ) ^ k)⁻¹ / 2 := by
  set r := Real.cos (π * ε) ^ 2 with hr_def
  have hsin : 0 < Real.sin (π * ε) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by simpa using mul_lt_mul_of_pos_left hε₁ Real.pi_pos)
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    have := Real.sin_sq_add_cos_sq (π * ε)
    have := pow_pos hsin 2
    linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (by rwa [abs_of_nonneg hr0] : |r| < 1)
  have hpos : (0 : ℝ) < 1 / (2 * 3 ^ k) := by positivity
  filter_upwards [hlim.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with N hN hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have ha : (0 : ℝ) < (2 * N + 1) ^ k := by positivity
  have h1 : ((2 : ℝ) * N + 1) ^ k ≤ 3 ^ k * (N : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h2 : ((2 : ℝ) * N + 1) ^ k * r ^ N ≤ 1 / 2 := by
    calc ((2 : ℝ) * N + 1) ^ k * r ^ N ≤ 3 ^ k * ((N : ℝ) ^ k * r ^ N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hr0 N)
      _ ≤ 3 ^ k * (1 / (2 * 3 ^ k)) := by gcongr
      _ = 1 / 2 := by field_simp
  rw [pow_mul, ← hr_def]
  calc r ^ N = ((2 * N + 1 : ℝ) ^ k)⁻¹ * ((2 * N + 1 : ℝ) ^ k * r ^ N) := by
        rw [inv_mul_cancel_left₀ ha.ne']
    _ ≤ ((2 * N + 1 : ℝ) ^ k)⁻¹ * (1 / 2) := by gcongr
    _ = ((2 * N + 1 : ℝ) ^ k)⁻¹ / 2 := by ring

/-- **At least half of the mass of the cosine-power kernel on an annihilator is near `0`**: if
`cos^{2N}(π ε) ≤ (2N + 1)^{-|S|} / 2`, then at least half of `∫ K_N d(haarAnnihilator Λ)` comes
from the points all of whose coordinates are at distance less than `ε` from `0`. -/
theorem integral_cosKernel_haarAnnihilator_le_two_mul_setIntegral (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (hN : Real.cos (π * ε) ^ (2 * N) ≤ ((2 * N + 1 : ℝ) ^ Fintype.card S)⁻¹ / 2) :
    ∫ h, cosKernel N h ∂haarAnnihilator Λ ≤
      2 * ∫ h in {h | ∀ x, ‖h x‖ < ε}, cosKernel N h ∂haarAnnihilator Λ :=
  integral_cosKernel_le_two_mul_setIntegral N _ hε <| by
    linarith [integral_cosKernel_haarAnnihilator_ge (Λ := Λ) N]

end Kernel

end SandpileBall
