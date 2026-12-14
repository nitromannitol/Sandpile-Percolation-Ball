import SandpilePercolationBall.Continuum.HarmonicEstimatesTaylor
import SandpilePercolationBall.Continuum.ProfileLemmas
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Dipole and Hessian kernels of the fundamental solution are not polynomial

Fix `d ≥ 2`, a conductivity `a ≠ 0`, a pole `z ∈ ℝ^d`, a vector `A ∈ ℝ^d` and a symmetric
matrix `B`. Write `Y = X - z` and `κ = 1 / (d ω_d a)`. Since the radial derivative of the
fundamental solution is `Γ'(r) = -κ r^{1-d}` (`hasDerivAt_fundamentalSolution`), the derivatives
of `z ↦ Γ(|X - z|)` with respect to the pole are
`∇_z Γ(|X - z|) = κ Y / |Y|^d` and `D_z² Γ(|X - z|) = κ (d Y ⊗ Y / |Y|^{d+2} - I / |Y|^d)`.
Hence, for `B` trace-free,
`A · ∇_z Γ(|X - z|) + B : D_z² Γ(|X - z|) = κ (⟪A, Y⟫ / |Y|^d + d ⟪Y, B Y⟫ / |Y|^{d+2})`.
The right-hand side is `dipoleHessianKernel d a z A B X`: a dipole of order `|Y|^{1-d}` plus a
Hessian term of order `|Y|^{-d}`.

## Main results

* `analyticOnNhd_dipoleHessianKernel`: the kernel is real-analytic away from the pole.
* `dipoleHessianKernel_eq_zero_of_eventually_abs_le`: if the kernel is bounded on a punctured
  neighbourhood of its pole, then `A = 0` and `B = 0`.
* `dipoleHessianKernel_eq_zero_of_eqOn`: if the kernel agrees on a nonempty open set `U ∌ z`
  with a function `P` that is analytic on `ℝ^d \ {z}` and continuous at `z`, then `A = 0` and
  `B = 0`.
* `not_exists_analyticOnNhd_eqOn_dipoleHessianKernel`,
  `not_exists_mvPolynomial_eqOn_dipoleHessianKernel`, `not_eqOn_taylorPoly_dipoleHessianKernel`:
  for `(A, B) ≠ 0`, the kernel does not agree on any nonempty open set `U ∌ z` with an entire
  analytic function, with a polynomial in the coordinates, or with a Taylor polynomial
  `taylorPoly W x₀ j` (in particular with any harmonic polynomial).
* `sum_dipoleHessianKernel_eq_zero_of_eqOn` and the corresponding `not_…_sum_dipoleHessianKernel`
  statements: the same for a finite sum of kernels with distinct poles; if the sum agrees on a
  nonempty open set containing no pole with a function analytic off the poles and continuous at
  each of them, then all coefficients vanish.
* `dipoleHessianKernel_add`, `dipoleHessianKernel_smul`: the kernel is linear in `(A, B)`;
  `continuousOn_dipoleHessianKernel`: it is jointly continuous in `(z, A, B, X)` for `X ≠ z`;
  `tendstoUniformlyOn_dipoleHessianKernel`: it depends continuously on `(z, A, B)`, uniformly on
  compact sets avoiding the pole.

The identification of the kernel with derivatives of `Γ` in the pole is
`dipoleHessianKernel_eq_fderiv` (in `DipoleHessianDeriv`).

## Proof

Both the kernel and `P` are analytic on the punctured space `ℝ^d \ {z}`, which is connected for
`d ≥ 2`. Agreement on `U` therefore propagates to all of `ℝ^d \ {z}`, so the kernel is bounded
near the pole. (With several poles, the complement of the poles is still connected, and near each
pole the other kernels are continuous.) On a ray `X = z + t e` with `|e| = 1` and `t > 0`,
`t^d F(z + t e) = κ (t ⟪A, e⟫ + d ⟪e, B e⟫)`, and the bound `|F| ≤ M` near `z` forces
`⟪e, B e⟫ = 0` (letting `t → 0`) and then `⟪A, e⟫ = 0` (using `d ≥ 2`). Thus `A = 0`, and
`B = 0` because a symmetric matrix with vanishing quadratic form is zero.
-/

open Set Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-- The dipole-plus-Hessian kernel with pole `z`:
`κ (⟪A, X - z⟫ / |X - z|^d + d ⟪X - z, B (X - z)⟫ / |X - z|^{d+2})` with `κ = 1 / (d ω_d a)`.
For `B` trace-free it equals `A · ∇_z Γ(|X - z|) + B : D_z² Γ(|X - z|)`
(`dipoleHessianKernel_eq_fderiv`). -/
noncomputable def dipoleHessianKernel (d : ℕ) (a : ℝ) (z A : Space d)
    (B : Matrix (Fin d) (Fin d) ℝ) (X : Space d) : ℝ :=
  (d * unitBallVolume d * a)⁻¹ * (⟪A, X - z⟫_ℝ / ‖X - z‖ ^ d +
    d * ⟪X - z, B.toEuclideanLin (X - z)⟫_ℝ / ‖X - z‖ ^ (d + 2))

/-! ### Linearity and continuity -/

theorem dipoleHessianKernel_add (z A A' : Space d) (B B' : Matrix (Fin d) (Fin d) ℝ)
    (X : Space d) :
    dipoleHessianKernel d a z (A + A') (B + B') X =
      dipoleHessianKernel d a z A B X + dipoleHessianKernel d a z A' B' X := by
  simp only [dipoleHessianKernel, map_add, LinearMap.add_apply, inner_add_left, inner_add_right]
  ring

theorem dipoleHessianKernel_smul (c : ℝ) (z A : Space d) (B : Matrix (Fin d) (Fin d) ℝ)
    (X : Space d) :
    dipoleHessianKernel d a z (c • A) (c • B) X = c * dipoleHessianKernel d a z A B X := by
  simp only [dipoleHessianKernel, map_smul, LinearMap.smul_apply, real_inner_smul_left,
    real_inner_smul_right]
  ring

@[simp]
theorem dipoleHessianKernel_zero (z X : Space d) : dipoleHessianKernel d a z 0 0 X = 0 := by
  simp [dipoleHessianKernel]

/-! ### Analyticity away from the pole -/

theorem contDiffAt_dipoleHessianKernel {n : WithTop ℕ∞} (z A : Space d)
    (B : Matrix (Fin d) (Fin d) ℝ) {X : Space d} (hX : X ≠ z) :
    ContDiffAt ℝ n (dipoleHessianKernel d a z A B) X := by
  have hY : X - z ≠ 0 := sub_ne_zero.mpr hX
  have hN : ‖X - z‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  have hsub : ContDiffAt ℝ n (fun X : Space d => X - z) X := contDiffAt_id.sub contDiffAt_const
  have hnorm : ContDiffAt ℝ n (fun X : Space d => ‖X - z‖) X := hsub.norm ℝ hY
  have hT : ContDiffAt ℝ n (fun X : Space d => B.toEuclideanLin (X - z)) X :=
    (LinearMap.toContinuousLinearMap B.toEuclideanLin).contDiff.contDiffAt.comp X hsub
  exact contDiffAt_const.mul
    (((contDiffAt_const.inner ℝ hsub).div (hnorm.pow d) (pow_ne_zero _ hN)).add
      ((contDiffAt_const.mul (hsub.inner ℝ hT)).div (hnorm.pow _) (pow_ne_zero _ hN)))

/-- The dipole-plus-Hessian kernel is real-analytic away from its pole. -/
theorem analyticOnNhd_dipoleHessianKernel (z A : Space d) (B : Matrix (Fin d) (Fin d) ℝ) :
    AnalyticOnNhd ℝ (dipoleHessianKernel d a z A B) {z}ᶜ := fun _ hX =>
  (contDiffAt_dipoleHessianKernel (n := ⊤) z A B hX).analyticAt

/-- For `d ≥ 2`, the complement of a countable subset of `ℝ^d` is connected. -/
theorem isPreconnected_compl_space_of_countable (hd : 2 ≤ d) {S : Set (Space d)}
    (hS : S.Countable) : IsPreconnected Sᶜ := by
  refine (hS.isConnected_compl_of_one_lt_rank ?_).isPreconnected
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast hd

/-- For `d ≥ 2`, the punctured space `ℝ^d \ {z}` is connected. -/
theorem isPreconnected_compl_singleton_space (hd : 2 ≤ d) (z : Space d) :
    IsPreconnected ({z}ᶜ : Set (Space d)) :=
  isPreconnected_compl_space_of_countable hd (countable_singleton z)

/-! ### Behaviour on rays from the pole -/

/-- On the ray `z + t e` with `|e| = 1`,
`t^d F(z + t e) = κ (t ⟪A, e⟫ + d ⟪e, B e⟫)`. -/
theorem pow_mul_dipoleHessianKernel_add_smul (z A : Space d) (B : Matrix (Fin d) (Fin d) ℝ)
    {e : Space d} (he : ‖e‖ = 1) {t : ℝ} (ht : 0 < t) :
    t ^ d * dipoleHessianKernel d a z A B (z + t • e) =
      (d * unitBallVolume d * a)⁻¹ * (t * ⟪A, e⟫_ℝ + d * ⟪e, B.toEuclideanLin e⟫_ℝ) := by
  have hn : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.le]
  simp only [dipoleHessianKernel, add_sub_cancel_left, hn, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  field_simp
  ring

/-- If `|c| ≤ f t` for `t ∈ (0, δ)` and `f t → 0` as `t → 0⁺`, then `c = 0`. -/
private lemma eq_zero_of_abs_le_of_tendsto {f : ℝ → ℝ} {c δ : ℝ} (hδ : 0 < δ)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) (h : ∀ t ∈ Ioo 0 δ, |c| ≤ f t) : c = 0 :=
  abs_nonpos_iff.mp (ge_of_tendsto hf (eventually_of_mem (Ioo_mem_nhdsGT hδ) h))

/-- A continuous function vanishing at `0` tends to `0` as `t → 0⁺`. -/
private lemma tendsto_nhdsGT_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) :
    Tendsto f (𝓝[>] 0) (𝓝 0) :=
  (h0 ▸ hf.tendsto 0).mono_left nhdsWithin_le_nhds

/-- If `|κ (t α + d β)| ≤ M t^d` for all small `t > 0`, with `κ ≠ 0` and `d ≥ 2`, then
`α = β = 0`. -/
private lemma eq_zero_of_abs_mul_add_le {κ α β M δ : ℝ} (hd : 2 ≤ d) (hκ : κ ≠ 0) (hδ : 0 < δ)
    (h : ∀ t ∈ Ioo 0 δ, |κ * (t * α + d * β)| ≤ M * t ^ d) : α = 0 ∧ β = 0 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hβ : κ * d * β = 0 := by
    refine eq_zero_of_abs_le_of_tendsto (f := fun t => M * t ^ d + |κ * α| * t) hδ
      (tendsto_nhdsGT_zero (by fun_prop) (by simp [zero_pow (by omega : d ≠ 0)]))
      fun t ht => ?_
    calc |κ * d * β| = |κ * (t * α + d * β) - t * (κ * α)| := by ring_nf
      _ ≤ |κ * (t * α + d * β)| + |t * (κ * α)| := abs_sub _ _
      _ ≤ M * t ^ d + |κ * α| * t := by
        rw [abs_mul t, abs_of_pos ht.1, mul_comm t |κ * α|]
        exact add_le_add_left (h t ht) _
  have hβ0 : β = 0 := by simpa [hκ, hd0] using hβ
  have hα : κ * α = 0 := by
    refine eq_zero_of_abs_le_of_tendsto (f := fun t => M * t ^ (d - 1)) hδ
      (tendsto_nhdsGT_zero (by fun_prop) (by simp [zero_pow (by omega : d - 1 ≠ 0)]))
      fun t ht => ?_
    have h1 := h t ht
    have hpow : t ^ d = t * t ^ (d - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [hβ0, mul_zero, add_zero, mul_left_comm, abs_mul, abs_of_pos ht.1, hpow,
      mul_left_comm] at h1
    exact le_of_mul_le_mul_left h1 ht.1
  exact ⟨by simpa [hκ] using hα, hβ0⟩

/-! ### The main theorems -/

/-- **Local form.** If the kernel is bounded on a punctured neighbourhood of its pole, then
`A = 0` and `B = 0`. -/
theorem dipoleHessianKernel_eq_zero_of_eventually_abs_le (hd : 2 ≤ d) (ha : a ≠ 0)
    {z A : Space d} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {M : ℝ}
    (hM : ∀ᶠ X in 𝓝[≠] z, |dipoleHessianKernel d a z A B X| ≤ M) : A = 0 ∧ B = 0 := by
  obtain ⟨δ, hδ, hMδ⟩ := Metric.mem_nhdsWithin_iff.mp hM
  have hκ : (d * unitBallVolume d * a)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (unitBallVolume_pos d).ne') ha)
  -- The behaviour on rays.
  have hray : ∀ e : Space d, ‖e‖ = 1 →
      ⟪A, e⟫_ℝ = 0 ∧ ⟪e, B.toEuclideanLin e⟫_ℝ = 0 := by
    intro e he
    refine eq_zero_of_abs_mul_add_le (M := M) hd hκ hδ fun t ht => ?_
    have hte : ‖t • e‖ = t := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg ht.1.le]
    have hX : z + t • e ∈ ({z}ᶜ : Set (Space d)) := by
      intro h
      have h' : t • e = 0 := by simpa using h
      rw [h', norm_zero] at hte
      exact ht.1.ne hte
    have hdist : z + t • e ∈ ball z δ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hte]
      exact ht.2
    have hbound : |dipoleHessianKernel d a z A B (z + t • e)| ≤ M := hMδ ⟨hdist, hX⟩
    rw [← pow_mul_dipoleHessianKernel_add_smul z A B he ht.1, abs_mul,
      abs_of_pos (pow_pos ht.1 d), mul_comm]
    exact mul_le_mul_of_nonneg_right hbound (pow_nonneg ht.1.le d)
  -- Conclusion.
  have hunit : ∀ x : Space d, x ≠ 0 → ‖‖x‖⁻¹ • x‖ = 1 := fun x hx => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  refine ⟨?_, ?_⟩
  · by_contra hA
    have h1 := (hray _ (hunit A hA)).1
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hA), one_mul] at h1
    exact hA (norm_eq_zero.mp h1)
  · have hsymm : B.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hB)
    have hT : B.toEuclideanLin = 0 := by
      refine hsymm.inner_map_self_eq_zero.mp fun x => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · simp
      · have h1 := (hray _ (hunit x hx)).2
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_comm] at h1
        have hx' : ‖x‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hx)
        simpa [hx'] using h1
    exact Matrix.toEuclideanLin.map_eq_zero_iff.mp hT

/-- A function continuous at `z` is bounded on a neighbourhood of `z`. -/
private lemma eventually_abs_le_of_continuousAt {f : Space d → ℝ} {z : Space d}
    (hf : ContinuousAt f z) : ∀ᶠ X in 𝓝 z, |f X| ≤ |f z| + 1 :=
  ((continuous_abs.tendsto _).comp hf).eventually (eventually_le_nhds (lt_add_one _))

/-- **The dipole-plus-Hessian kernel is not analytic across its pole.** If the kernel agrees on a
nonempty open set `U` not containing `z` with a function `P` that is analytic on `ℝ^d \ {z}` and
continuous at `z`, then `A = 0` and `B = 0`. -/
theorem dipoleHessianKernel_eq_zero_of_eqOn (hd : 2 ≤ d) (ha : a ≠ 0) {z A : Space d}
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) {P : Space d → ℝ}
    (hP : AnalyticOnNhd ℝ P {z}ᶜ) (hPz : ContinuousAt P z) {U : Set (Space d)}
    (hU : IsOpen U) (hne : U.Nonempty) (hzU : z ∉ U)
    (hFP : EqOn (dipoleHessianKernel d a z A B) P U) : A = 0 ∧ B = 0 := by
  obtain ⟨X₀, hX₀⟩ := hne
  have hX₀z : X₀ ∈ ({z}ᶜ : Set (Space d)) := by
    rintro rfl
    exact hzU hX₀
  have hEq : EqOn (dipoleHessianKernel d a z A B) P {z}ᶜ :=
    (analyticOnNhd_dipoleHessianKernel z A B).eqOn_of_preconnected_of_eventuallyEq hP
      (isPreconnected_compl_singleton_space hd z) hX₀z
      (eventuallyEq_of_mem (hU.mem_nhds hX₀) hFP)
  refine dipoleHessianKernel_eq_zero_of_eventually_abs_le hd ha hB (z := z) (M := |P z| + 1) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_abs_le_of_continuousAt hPz),
    self_mem_nhdsWithin] with X hX hXz
  rw [hEq hXz]
  exact hX

/-! ### Agreement with analytic functions and polynomials -/

/-- For `(A, B) ≠ 0`, the kernel agrees on no nonempty open set `U ∌ z` with a function that is
analytic on the whole space. -/
theorem not_exists_analyticOnNhd_eqOn_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {z A : Space d} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (h : (A, B) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : z ∉ U) :
    ¬ ∃ P : Space d → ℝ, AnalyticOnNhd ℝ P univ ∧ EqOn (dipoleHessianKernel d a z A B) P U := by
  rintro ⟨P, hP, hFP⟩
  obtain ⟨rfl, rfl⟩ := dipoleHessianKernel_eq_zero_of_eqOn hd ha hB (hP.mono (subset_univ _))
    (hP z (mem_univ z)).continuousAt hU hne hzU hFP
  exact h rfl

/-- Polynomial functions of the coordinates are analytic. -/
theorem analyticOnNhd_mvPolynomial_eval (p : MvPolynomial (Fin d) ℝ) :
    AnalyticOnNhd ℝ (fun X : Space d => MvPolynomial.eval (fun i => X i) p) univ :=
  AnalyticOnNhd.aeval_mvPolynomial (f := fun X : Space d => fun i => X i)
    (fun i => (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).analyticOnNhd univ) p

/-- For `(A, B) ≠ 0`, the kernel agrees on no nonempty open set `U ∌ z` with a polynomial in the
coordinates. -/
theorem not_exists_mvPolynomial_eqOn_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {z A : Space d} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (h : (A, B) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : z ∉ U) :
    ¬ ∃ p : MvPolynomial (Fin d) ℝ,
      EqOn (dipoleHessianKernel d a z A B) (fun X => MvPolynomial.eval (fun i => X i) p) U :=
  fun ⟨p, hp⟩ => not_exists_analyticOnNhd_eqOn_dipoleHessianKernel hd ha hB h hU hne hzU
    ⟨_, analyticOnNhd_mvPolynomial_eval p, hp⟩

/-- Taylor polynomials are analytic on the whole space. -/
theorem analyticOnNhd_taylorPoly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : E → ℝ) (x₀ : E) (j : ℕ) : AnalyticOnNhd ℝ (taylorPoly W x₀ j) univ := by
  have h : ContDiff ℝ ⊤ (taylorPoly W x₀ j) :=
    ContDiff.sum fun _ _ => contDiff_const.mul ((ContinuousMultilinearMap.contDiff _).comp
      (contDiff_pi.2 fun _ => contDiff_id.sub contDiff_const))
  exact fun X _ => h.contDiffAt.analyticAt

/-- For `(A, B) ≠ 0`, the kernel agrees on no nonempty open set `U ∌ z` with a Taylor polynomial
`taylorPoly W x₀ j`; in particular it agrees there with no harmonic polynomial. -/
theorem not_eqOn_taylorPoly_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {z A : Space d} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsSymm) (h : (A, B) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : z ∉ U)
    (W : Space d → ℝ) (x₀ : Space d) (j : ℕ) :
    ¬ EqOn (dipoleHessianKernel d a z A B) (taylorPoly W x₀ j) U := fun hW =>
  not_exists_analyticOnNhd_eqOn_dipoleHessianKernel hd ha hB h hU hne hzU
    ⟨_, analyticOnNhd_taylorPoly W x₀ j, hW⟩

/-! ### Several poles -/

/-- **Several poles.** Let `z` be injective on a finite index set `s`. If the sum of the kernels
with poles `z k` and coefficients `(A k, B k)`, `k ∈ s`, agrees on a nonempty open set `U`
containing no pole with a function `P` that is analytic off the poles and continuous at each
pole, then `A k = 0` and `B k = 0` for every `k ∈ s`. -/
theorem sum_dipoleHessianKernel_eq_zero_of_eqOn (hd : 2 ≤ d) (ha : a ≠ 0) {ι : Type*}
    {s : Finset ι} {z A : ι → Space d} {B : ι → Matrix (Fin d) (Fin d) ℝ} (hz : InjOn z s)
    (hB : ∀ k ∈ s, (B k).IsSymm) {P : Space d → ℝ} (hP : AnalyticOnNhd ℝ P (z '' s)ᶜ)
    (hPz : ∀ k ∈ s, ContinuousAt P (z k)) {U : Set (Space d)} (hU : IsOpen U)
    (hne : U.Nonempty) (hzU : ∀ k ∈ s, z k ∉ U)
    (hFP : EqOn (fun X => ∑ k ∈ s, dipoleHessianKernel d a (z k) (A k) (B k) X) P U) :
    ∀ k ∈ s, A k = 0 ∧ B k = 0 := by
  classical
  set F : ι → Space d → ℝ := fun k => dipoleHessianKernel d a (z k) (A k) (B k) 
  -- Analytic continuation to the complement of the poles.
  have hF : AnalyticOnNhd ℝ (fun X => ∑ k ∈ s, F k X) (z '' s)ᶜ := by
    intro X hX
    have h := s.analyticAt_sum (f := F) (c := X) fun k hk =>
      analyticOnNhd_dipoleHessianKernel (z k) (A k) (B k) X fun h => hX ⟨k, hk, h.symm⟩
    rwa [Finset.sum_fn] at h
  obtain ⟨X₀, hX₀⟩ := hne
  have hX₀S : X₀ ∈ (z '' s)ᶜ := by
    rintro ⟨k, hk, rfl⟩
    exact hzU k hk hX₀
  have hEq : EqOn (fun X => ∑ k ∈ s, F k X) P (z '' s)ᶜ :=
    hF.eqOn_of_preconnected_of_eventuallyEq hP
      (isPreconnected_compl_space_of_countable hd (s.finite_toSet.image z).countable) hX₀S
      (eventuallyEq_of_mem (hU.mem_nhds hX₀) hFP)
  -- Near the pole `z k`, the other kernels are continuous.
  intro k hk
  have hne' : ∀ j ∈ s.erase k, z k ≠ z j := fun j hj h =>
    (Finset.mem_erase.mp hj).1 (hz (Finset.mem_of_mem_erase hj) hk h.symm)
  set G : Space d → ℝ := fun X => P X - ∑ j ∈ s.erase k, F j X
  have hG : ContinuousAt G (z k) :=
    (hPz k hk).sub (tendsto_finsetSum _ fun j hj =>
      (contDiffAt_dipoleHessianKernel (n := 0) (z j) (A j) (B j) (hne' j hj)).continuousAt)
  have hfar : ∀ᶠ X in 𝓝 (z k), X ∉ z '' (s.erase k : Set ι) :=
    ((s.erase k).finite_toSet.image z).isClosed.isOpen_compl.mem_nhds
      fun ⟨j, hj, hjk⟩ => hne' j hj hjk.symm
  refine dipoleHessianKernel_eq_zero_of_eventually_abs_le hd ha (hB k hk) (z := z k)
    (M := |G (z k)| + 1) ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_abs_le_of_continuousAt hG),
    nhdsWithin_le_nhds hfar, self_mem_nhdsWithin] with X hX₁ hX₂ hX₃
  have hXS : X ∈ (z '' s)ᶜ := by
    rintro ⟨j, hj, rfl⟩
    by_cases hjk : j = k
    · subst hjk
      exact hX₃ rfl
    · exact hX₂ ⟨j, Finset.mem_erase.mpr ⟨hjk, hj⟩, rfl⟩
  have h₁ : F k X + ∑ j ∈ s.erase k, F j X = P X := by
    rw [Finset.add_sum_erase s (fun j => F j X) hk]
    exact hEq hXS
  have h₂ : dipoleHessianKernel d a (z k) (A k) (B k) X = G X := by
    simp only [G]
    linarith
  rw [h₂]
  exact hX₁

/-- For poles `z k` distinct on `s` and some `(A k, B k) ≠ 0`, the sum of the kernels agrees on
no nonempty open set containing no pole with a function analytic on the whole space. -/
theorem not_exists_analyticOnNhd_eqOn_sum_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {ι : Type*} {s : Finset ι} {z A : ι → Space d} {B : ι → Matrix (Fin d) (Fin d) ℝ}
    (hz : InjOn z s) (hB : ∀ k ∈ s, (B k).IsSymm) (h : ∃ k ∈ s, (A k, B k) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : ∀ k ∈ s, z k ∉ U) :
    ¬ ∃ P : Space d → ℝ, AnalyticOnNhd ℝ P univ ∧
      EqOn (fun X => ∑ k ∈ s, dipoleHessianKernel d a (z k) (A k) (B k) X) P U := by
  rintro ⟨P, hP, hFP⟩
  obtain ⟨k, hk, hAB⟩ := h
  obtain ⟨hA, hB'⟩ := sum_dipoleHessianKernel_eq_zero_of_eqOn hd ha hz hB
    (hP.mono (subset_univ _)) (fun k _ => (hP (z k) (mem_univ _)).continuousAt) hU hne hzU hFP
    k hk
  exact hAB (by rw [hA, hB']; rfl)

/-- For poles `z k` distinct on `s` and some `(A k, B k) ≠ 0`, the sum of the kernels agrees on
no nonempty open set containing no pole with a polynomial in the coordinates. -/
theorem not_exists_mvPolynomial_eqOn_sum_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {ι : Type*} {s : Finset ι} {z A : ι → Space d} {B : ι → Matrix (Fin d) (Fin d) ℝ}
    (hz : InjOn z s) (hB : ∀ k ∈ s, (B k).IsSymm) (h : ∃ k ∈ s, (A k, B k) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : ∀ k ∈ s, z k ∉ U) :
    ¬ ∃ p : MvPolynomial (Fin d) ℝ,
      EqOn (fun X => ∑ k ∈ s, dipoleHessianKernel d a (z k) (A k) (B k) X)
        (fun X => MvPolynomial.eval (fun i => X i) p) U :=
  fun ⟨p, hp⟩ => not_exists_analyticOnNhd_eqOn_sum_dipoleHessianKernel hd ha hz hB h hU hne hzU
    ⟨_, analyticOnNhd_mvPolynomial_eval p, hp⟩

/-- For poles `z k` distinct on `s` and some `(A k, B k) ≠ 0`, the sum of the kernels agrees on
no nonempty open set containing no pole with a Taylor polynomial `taylorPoly W x₀ j`; in
particular it agrees there with no harmonic polynomial. -/
theorem not_eqOn_taylorPoly_sum_dipoleHessianKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {ι : Type*} {s : Finset ι} {z A : ι → Space d} {B : ι → Matrix (Fin d) (Fin d) ℝ}
    (hz : InjOn z s) (hB : ∀ k ∈ s, (B k).IsSymm) (h : ∃ k ∈ s, (A k, B k) ≠ 0)
    {U : Set (Space d)} (hU : IsOpen U) (hne : U.Nonempty) (hzU : ∀ k ∈ s, z k ∉ U)
    (W : Space d → ℝ) (x₀ : Space d) (j : ℕ) :
    ¬ EqOn (fun X => ∑ k ∈ s, dipoleHessianKernel d a (z k) (A k) (B k) X)
      (taylorPoly W x₀ j) U := fun hW =>
  not_exists_analyticOnNhd_eqOn_sum_dipoleHessianKernel hd ha hz hB h hU hne hzU
    ⟨_, analyticOnNhd_taylorPoly W x₀ j, hW⟩

/-! ### Continuity in the parameters -/

/-- The map `(B, Y) ↦ B Y` is jointly continuous. -/
private lemma continuous_toEuclideanLin_apply :
    Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Space d => p.1.toEuclideanLin p.2 := by
  simp only [Matrix.toLpLin_apply]
  exact (PiLp.continuous_toLp 2 _).comp
    (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The kernel is jointly continuous in the pole, the coefficients and the point, away from the
pole. -/
theorem continuousOn_dipoleHessianKernel :
    ContinuousOn (fun p : (Space d × Space d × Matrix (Fin d) (Fin d) ℝ) × Space d =>
      dipoleHessianKernel d a p.1.1 p.1.2.1 p.1.2.2 p.2) {p | p.2 ≠ p.1.1} := by
  intro p hp
  have hN : ‖p.2 - p.1.1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
  have hY : Continuous fun p : (Space d × Space d × Matrix (Fin d) (Fin d) ℝ) × Space d =>
      p.2 - p.1.1 := continuous_snd.sub (continuous_fst.comp continuous_fst)
  have hA : Continuous fun p : (Space d × Space d × Matrix (Fin d) (Fin d) ℝ) × Space d =>
      p.1.2.1 := continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hT : Continuous fun p : (Space d × Space d × Matrix (Fin d) (Fin d) ℝ) × Space d =>
      p.1.2.2.toEuclideanLin (p.2 - p.1.1) :=
    continuous_toEuclideanLin_apply.comp
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk hY)
  refine ContinuousAt.continuousWithinAt (continuousAt_const.mul (ContinuousAt.add ?_ ?_))
  · exact (hA.inner hY).continuousAt.div (hY.norm.pow d).continuousAt (pow_ne_zero _ hN)
  · exact (continuous_const.mul (hY.inner hT)).continuousAt.div
      (hY.norm.pow (d + 2)).continuousAt (pow_ne_zero _ hN)

/-- On a compact set `K` avoiding the pole `z`, the kernel with parameters `(z', A', B')`
converges uniformly to the kernel with parameters `(z, A, B)` as `(z', A', B') → (z, A, B)`. -/
theorem tendstoUniformlyOn_dipoleHessianKernel {K : Set (Space d)} (hK : IsCompact K)
    {z A : Space d} {B : Matrix (Fin d) (Fin d) ℝ} (hzK : z ∉ K) :
    TendstoUniformlyOn
      (fun q : Space d × Space d × Matrix (Fin d) (Fin d) ℝ =>
        dipoleHessianKernel d a q.1 q.2.1 q.2.2)
      (dipoleHessianKernel d a z A B) (𝓝 (z, A, B)) K := by
  intro u hu
  have hs : {q : Space d × Space d × Matrix (Fin d) (Fin d) ℝ | q.1 ∉ K} ∈ 𝓝 (z, A, B) :=
    (hK.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hzK
  have hc : ContinuousOn
      (Function.uncurry fun (q : Space d × Space d × Matrix (Fin d) (Fin d) ℝ) X =>
        dipoleHessianKernel d a q.1 q.2.1 q.2.2 X)
      ({q : Space d × Space d × Matrix (Fin d) (Fin d) ℝ | q.1 ∉ K} ×ˢ K) := by
    refine (continuousOn_dipoleHessianKernel (a := a)).mono ?_
    rintro p ⟨hp₁, hp₂⟩ h
    exact hp₁ (h ▸ hp₂)
  obtain ⟨v, hv, hvu⟩ :=
    hK.mem_uniformity_of_prod hc (mem_of_mem_nhds hs) (symm_le_uniformity hu)
  rw [nhdsWithin_eq_nhds.mpr hs] at hv
  filter_upwards [hv] with q hq X hX
  have h₁ := hvu q hq X hX
  rw [mem_preimage] at h₁
  exact h₁

end SandpileBall
