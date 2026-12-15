/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/FourierIBP.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Symbol
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar


set_option maxSynthPendingDepth 3

open SandpileBall

/-!
# Integration by parts on the fundamental cube and radial norm-power bounds

Supporting estimates for the Fourier-coefficient decay argument at the end of Step 4 of
Proposition 4.1 of the note on periodic digraphs (`RandomSandpile.Periodic.FourierDecay`):
one-coordinate and iterated integration by parts against `PeriodicGraph.phase k` on the
fundamental cube `Q = (-π, π]^d` and on `ℝ^d`, together with sharp radial integral bounds for
`‖θ‖⁻¹` inside balls and `‖θ‖^{-(1+d)}` outside balls.

## Main definitions

* `fourierCube`, `closedFourierCube`: the half-open fundamental cube `(-π, π]^d` and its closure
  `[-π, π]^d` in `Fin d → ℝ`.
* `coordDeriv`, `iteratedCoordDeriv`: the coordinate partial derivative `∂_l F` and its `n`-fold
  iterate `∂_l^n F`.

## Main results

* `integral_fourierCube_phase_mul_coordDeriv`,
  `integral_fourierCube_phase_mul_iteratedCoordDeriv`: one-coordinate and iterated integration by
  parts against `PeriodicGraph.phase k` on `fourierCube d` (Proposition 4.1, Step 4).
* `integral_phase_mul_coordDeriv_of_hasCompactSupport`,
  `integral_phase_mul_iteratedCoordDeriv_of_hasCompactSupport`: the corresponding identities on
  `Fin d → ℝ` for compactly supported functions.
* `integrableOn_inv_norm_closedBall`, `integral_inv_norm_closedBall`,
  `exists_integral_fourierCube_inter_norm_le_inv_norm_le`,
  `integrableOn_inv_norm_pow_ge`, `integral_inv_norm_pow_ge`,
  `exists_integral_fourierCube_inter_norm_ge_inv_norm_pow_le`: integrability and sharp radial
  bounds for `‖θ‖⁻¹` inside balls and `‖θ‖^{-(1+d)}` outside balls (Proposition 4.1, Step 4).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff

namespace RandomSandpile

variable {d : ℕ}

/-! ### The fundamental cube and coordinate derivatives -/

/-- The fundamental cube `Q = (-π, π]^d ⊆ Fin d → ℝ`. -/
abbrev fourierCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Ioc (-Real.pi) Real.pi

/-- The closed fundamental cube `[-π, π]^d ⊆ Fin d → ℝ`. -/
abbrev closedFourierCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi

/-- The `l`-th coordinate partial derivative `∂_l F(θ) = D F(θ)(e_l)`. -/
noncomputable def coordDeriv (l : Fin d) (F : (Fin d → ℝ) → ℂ) (θ : Fin d → ℝ) : ℂ :=
  fderiv ℝ F θ (Pi.single l 1)

/-- The `n`-fold `l`-th coordinate partial derivative `∂_l^n F`. -/
noncomputable def iteratedCoordDeriv (l : Fin d) :
    ℕ → ((Fin d → ℝ) → ℂ) → (Fin d → ℝ) → ℂ
  | 0, F => F
  | n + 1, F => coordDeriv l (iteratedCoordDeriv l n F)

theorem fourierCube_subset_closedFourierCube :
    fourierCube d ⊆ closedFourierCube d :=
  Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

theorem measurableSet_fourierCube : MeasurableSet (fourierCube d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem isCompact_closedFourierCube : IsCompact (closedFourierCube d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem closedFourierCube_eq_closedBall :
    closedFourierCube d = Metric.closedBall (0 : Fin d → ℝ) Real.pi := by
  ext θ
  simp only [closedFourierCube, Set.mem_univ_pi, Set.mem_Icc, Metric.mem_closedBall,
    dist_zero_right, pi_norm_le_iff_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, abs_le]

theorem coordDeriv_congr_of_eventuallyEq {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (h : F =ᶠ[𝓝 θ] G) :
    coordDeriv l F θ = coordDeriv l G θ := by
  simp only [coordDeriv, h.fderiv_eq]

theorem eventuallyEq_coordDeriv {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (h : F =ᶠ[𝓝 θ] G) :
    coordDeriv l F =ᶠ[𝓝 θ] coordDeriv l G :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ h' => congrArg (fun L => L (Pi.single l 1)) h'

theorem eventuallyEq_iteratedCoordDeriv {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (n : ℕ) (h : F =ᶠ[𝓝 θ] G) :
    iteratedCoordDeriv l n F =ᶠ[𝓝 θ] iteratedCoordDeriv l n G := by
  induction n with
  | zero => exact h
  | succ n ih => exact eventuallyEq_coordDeriv ih

theorem contDiffAt_coordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    {n : ℕ} (hF : ContDiffAt ℝ (n + 1 : ℕ) F θ) :
    ContDiffAt ℝ n (coordDeriv l F) θ := by
  have h1 : ContDiffAt ℝ (n : WithTop ℕ∞) (fderiv ℝ F) θ := by
    have h' : ContDiffAt ℝ ((n : WithTop ℕ∞) + 1) F θ := by
      simpa [Nat.cast_add, Nat.cast_one] using hF
    exact h'.fderiv_right (by simp)
  exact h1.clm_apply contDiffAt_const

theorem contDiff_coordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ}
    {n : ℕ} (hF : ContDiff ℝ (n + 1 : ℕ) F) :
    ContDiff ℝ n (coordDeriv l F) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_coordDeriv hF.contDiffAt

theorem contDiffAt_iteratedCoordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    {m n : ℕ} (hF : ContDiffAt ℝ (m + n : ℕ) F θ) :
    ContDiffAt ℝ n (iteratedCoordDeriv l m F) θ := by
  induction m generalizing n with
  | zero => simpa [iteratedCoordDeriv] using hF
  | succ m ih =>
    have h1 : ContDiffAt ℝ (n + 1 : ℕ) (iteratedCoordDeriv l m F) θ := by
      have hmn : m + (n + 1) = m + 1 + n := by omega
      rw [← hmn] at hF
      exact ih hF
    exact contDiffAt_coordDeriv h1

theorem contDiff_iteratedCoordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ}
    {m n : ℕ} (hF : ContDiff ℝ (m + n : ℕ) F) :
    ContDiff ℝ n (iteratedCoordDeriv l m F) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_iteratedCoordDeriv hF.contDiffAt

theorem hasCompactSupport_coordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ}
    (hFc : HasCompactSupport F) :
    HasCompactSupport (coordDeriv l F) :=
  hFc.fderiv_apply ℝ (Pi.single l 1)

theorem hasCompactSupport_iteratedCoordDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ}
    (n : ℕ) (hFc : HasCompactSupport F) :
    HasCompactSupport (iteratedCoordDeriv l n F) := by
  induction n with
  | zero => exact hFc
  | succ n ih => exact hasCompactSupport_coordDeriv ih

/-! ### Derivatives of the phase and 1D coordinate slices -/

private lemma update_eq_add_smul (θ : Fin d → ℝ) (l : Fin d) (c : ℝ) :
    Function.update θ l (θ l + c) = θ + c • Pi.single l (1 : ℝ) := by
  funext j
  by_cases h : j = l
  · subst h
    simp
  · simp [h]

private lemma hasFDerivAt_update (θ : Fin d → ℝ) (l : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update θ l s) (Pi.single l (1 : ℝ)) t := by
  have heq : (fun s : ℝ => Function.update θ l s) =
      fun s : ℝ => Function.update θ l 0 + s • Pi.single l (1 : ℝ) := by
    funext s
    funext j
    by_cases h : j = l
    · subst h; simp
    · simp [h]
  rw [heq]
  simpa using (hasDerivAt_id t).smul_const (Pi.single l (1 : ℝ)) |>.const_add (Function.update θ l 0)

private lemma hasDerivAt_comp_update {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ} {l : Fin d} {t : ℝ}
    (hF : DifferentiableAt ℝ F (Function.update θ l t)) :
    HasDerivAt (fun s : ℝ => F (Function.update θ l s))
      (coordDeriv l F (Function.update θ l t)) t :=
  hF.hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_update θ l t)

theorem hasFDerivAt_phase (k : Site d) (θ : Fin d → ℝ) :
    HasFDerivAt (PeriodicGraph.phase k)
      ((Complex.I * (PeriodicGraph.phase k θ)) •
        (Complex.ofRealCLM.comp
          (∑ j : Fin d, (k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)))
      θ := by
  have hpair : HasFDerivAt (PeriodicGraph.pairing k)
      (∑ j : Fin d, (k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) θ := by
    unfold PeriodicGraph.pairing
    have hsum : ∀ j : Fin d, HasFDerivAt (fun x : Fin d → ℝ => (k j : ℝ) * x j)
        ((k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j) θ := fun j =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).hasFDerivAt).const_mul (k j : ℝ)
    simpa [Finset.sum_fn] using HasFDerivAt.fun_sum fun j _ => hsum j
  have hC : HasFDerivAt (fun x : Fin d → ℝ => (PeriodicGraph.pairing k x : ℂ) * Complex.I)
      (Complex.I • (Complex.ofRealCLM.comp
        (∑ j : Fin d, (k j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j))) θ := by
    have h1 := Complex.ofRealCLM.hasFDerivAt.comp θ hpair
    have h2 := h1.mul_const Complex.I
    convert h2 using 1
    ext v
    simp [mul_comm]
  have hexp := hC.cexp
  change HasFDerivAt (fun x => Complex.exp ((PeriodicGraph.pairing k x : ℂ) * Complex.I)) _ θ
  convert hexp using 1
  rw [smul_smul, PeriodicGraph.phase, mul_comm Complex.I]

theorem contDiff_phase (k : Site d) {n : WithTop ℕ∞} :
    ContDiff ℝ n (PeriodicGraph.phase k) := by
  have hpair : ContDiff ℝ n (PeriodicGraph.pairing k) := by
    unfold PeriodicGraph.pairing
    exact ContDiff.sum fun j _ =>
      contDiff_const.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff
  exact ((Complex.ofRealCLM.contDiff.comp hpair).mul contDiff_const).cexp

theorem coordDeriv_phase (k : Site d) (l : Fin d) (θ : Fin d → ℝ) :
    coordDeriv l (PeriodicGraph.phase k) θ =
      Complex.I * (k l : ℂ) * PeriodicGraph.phase k θ := by
  unfold coordDeriv
  rw [(hasFDerivAt_phase k θ).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply,
    Complex.ofRealCLM_apply, smul_eq_mul]
  have hsum : ∑ j : Fin d, (k j : ℝ) * ((Pi.single l (1 : ℝ) : Fin d → ℝ) j) = (k l : ℝ) := by
    simp [Pi.single_apply]
  rw [hsum]
  push_cast
  ring

theorem phase_update_pi_eq_neg_pi (k : Site d) (θ : Fin d → ℝ) (l : Fin d) :
    PeriodicGraph.phase k (Function.update θ l Real.pi) =
      PeriodicGraph.phase k (Function.update θ l (-Real.pi)) := by
  have hupd : Function.update θ l Real.pi =
      Function.update θ l (-Real.pi) + fun j => 2 * Real.pi * ((Pi.single l (1 : ℤ) : Fin d → ℤ) j : ℝ) := by
    funext j
    by_cases h : j = l
    · subst h; simp; ring
    · simp [h]
  rw [hupd, PeriodicGraph.phase_add_two_pi_mul]

/-! ### Integration by parts in one coordinate on `fourierCube d` -/

/-- One-dimensional integration by parts along coordinate `l` on `[-π, π]`. -/
private lemma intervalIntegral_phase_mul_coordDeriv (k : Site d) (l : Fin d)
    {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (hF : ∀ t ∈ Set.Icc (-Real.pi) Real.pi, ContDiffAt ℝ 1 F (Function.update θ l t))
    (hper : F (Function.update θ l Real.pi) = F (Function.update θ l (-Real.pi))) :
    ∫ t in (-Real.pi)..Real.pi,
        PeriodicGraph.phase k (Function.update θ l t) *
          coordDeriv l F (Function.update θ l t) =
      -(Complex.I * (k l : ℂ)) *
        ∫ t in (-Real.pi)..Real.pi,
          PeriodicGraph.phase k (Function.update θ l t) * F (Function.update θ l t) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  let u : ℝ → ℂ := fun t => PeriodicGraph.phase k (Function.update θ l t)
  let u' : ℝ → ℂ := fun t => Complex.I * (k l : ℂ) * u t
  let v : ℝ → ℂ := fun t => F (Function.update θ l t)
  let v' : ℝ → ℂ := fun t => coordDeriv l F (Function.update θ l t)
  have hu : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt u (u' t) t := by
    intro t _
    have h1 := hasDerivAt_comp_update (F := PeriodicGraph.phase k) (θ := θ) (l := l) (t := t)
      ((contDiff_phase k (n := 1)).differentiable one_ne_zero _)
    simpa [u, u', coordDeriv_phase] using h1
  have hv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt v (v' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    exact hasDerivAt_comp_update ((hF t ht).differentiableAt one_ne_zero)
  have hu'_cont : Continuous u' := by
    refine continuous_const.mul ?_
    exact (PeriodicGraph.continuous_phase k).comp
      (continuous_pi fun j => by
        by_cases h : j = l
        · subst h; simpa using continuous_id'
        · simpa [h] using continuous_const)
  have hv'_contOn : ContinuousOn v' (Set.uIcc (-Real.pi) Real.pi) := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have hc : ContinuousAt (coordDeriv l F) (Function.update θ l t) :=
      (contDiffAt_coordDeriv (n := 0) (hF t ht)).continuousAt
    exact (hc.comp (hasFDerivAt_update θ l t).continuousAt).continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable _ _) (hv'_contOn.intervalIntegrable)
  have hbdry : u Real.pi * v Real.pi - u (-Real.pi) * v (-Real.pi) = 0 := by
    simp only [u, v, phase_update_pi_eq_neg_pi, hper, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hpull : ∫ t in (-Real.pi)..Real.pi, u' t * v t =
      (Complex.I * (k l : ℂ)) * ∫ t in (-Real.pi)..Real.pi, u t * v t := by
    rw [show (fun t => u' t * v t) = fun t => (Complex.I * (k l : ℂ)) * (u t * v t) by
      funext t; simp only [u']; ring]
    exact intervalIntegral.integral_const_mul _ _
  rw [hpull] at hibp
  simpa [u, v, v', neg_mul] using hibp

/-- One-coordinate integration by parts on `fourierCube d` (Proposition 4.1, Step 4): if `F` is
`C^1` on a neighborhood of `closedFourierCube d` and agrees on the opposite faces `θ l = ±π`, then
`∫_Q e_k ∂_l F = -i k_l ∫_Q e_k F`. -/
theorem integral_fourierCube_phase_mul_coordDeriv (k : Site d) (l : Fin d)
    {F : (Fin d → ℝ) → ℂ}
    (hF : ∀ θ ∈ closedFourierCube d, ContDiffAt ℝ 1 F θ)
    (hper : ∀ θ ∈ closedFourierCube d,
      F (Function.update θ l Real.pi) = F (Function.update θ l (-Real.pi))) :
    ∫ θ in fourierCube d, PeriodicGraph.phase k θ * coordDeriv l F θ =
      -(Complex.I * (k l : ℂ)) * ∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ := by
  cases d with
  | zero => exact Fin.elim0 l
  | succ m =>
    have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) l
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) l
    have hpre : e ⁻¹' (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m) = fourierCube (m + 1) := by
      ext θ
      simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Set.mem_preimage, Set.mem_prod,
        fourierCube, Set.mem_univ_pi]
      constructor
      · rintro ⟨hl, hrest⟩ j
        refine l.succAboveCases ?_ ?_ j
        · exact hl
        · intro i; exact hrest i
      · intro h
        exact ⟨h l, fun i => h (l.succAbove i)⟩
    have hint_g : ∀ (g : (Fin (m + 1) → ℝ) → ℂ),
        ContinuousOn g (closedFourierCube (m + 1)) →
        ∫ θ in fourierCube (m + 1), g θ =
          ∫ y in fourierCube m, ∫ t in (-Real.pi)..Real.pi, g (l.insertNth t y) := by
      intro g hg
      have hg_int : IntegrableOn g (fourierCube (m + 1)) volume :=
        (hg.integrableOn_compact isCompact_closedFourierCube).mono_set
          fourierCube_subset_closedFourierCube
      have h1 : ∫ θ in fourierCube (m + 1), g θ =
          ∫ p in Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m, g (e.symm p) := by
        rw [← hpre]
        have hcomp := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g (e.symm p))
          (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m)
        simpa [MeasurableEquiv.symm_apply_apply] using hcomp
      have hint_prod : IntegrableOn (fun p : ℝ × (Fin m → ℝ) => g (e.symm p))
          (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m) volume := by
        have h2 := (hmp.integrableOn_comp_preimage e.measurableEmbedding
          (f := fun p => g (e.symm p)) (s := Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m)).1
        rw [hpre] at h2
        exact h2 (by simpa [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hg_int)
      rw [h1]
      change ∫ p, g (e.symm p) ∂((volume.prod volume).restrict
        (Set.Ioc (-Real.pi) Real.pi ×ˢ fourierCube m)) = _
      rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _
        (by rwa [Measure.prod_restrict])]
      refine setIntegral_congr_fun measurableSet_fourierCube fun y _ => ?_
      rw [← intervalIntegral.integral_of_le hle]
      rfl
    have hF_contOn : ContinuousOn F (closedFourierCube (m + 1)) := fun θ hθ =>
      (hF θ hθ).continuousAt.continuousWithinAt
    have hdF_contOn : ContinuousOn (coordDeriv l F) (closedFourierCube (m + 1)) := fun θ hθ =>
      (contDiffAt_coordDeriv (n := 0) (hF θ hθ)).continuousAt.continuousWithinAt
    have hLHS := hint_g (fun θ => PeriodicGraph.phase k θ * coordDeriv l F θ)
      ((PeriodicGraph.continuous_phase k).continuousOn.mul hdF_contOn)
    have hRHS := hint_g (fun θ => PeriodicGraph.phase k θ * F θ)
      ((PeriodicGraph.continuous_phase k).continuousOn.mul hF_contOn)
    rw [hLHS, hRHS, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_fourierCube fun y hy => ?_
    have hy_closed : ∀ i : Fin m, y i ∈ Set.Icc (-Real.pi) Real.pi := fun i =>
      Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    let θ₀ : Fin (m + 1) → ℝ := l.insertNth 0 y
    have hθ₀_closed : θ₀ ∈ closedFourierCube (m + 1) := by
      intro j _
      refine l.succAboveCases ?_ ?_ j
      · simp [θ₀, Real.pi_pos.le]
      · intro i; simpa [θ₀] using hy_closed i
    have hins_eq : ∀ t : ℝ, l.insertNth t y = Function.update θ₀ l t := by
      intro t
      funext j
      refine l.succAboveCases ?_ ?_ j
      · simp [θ₀]
      · intro i; simp [θ₀, Fin.succAbove_ne]
    simp_rw [hins_eq]
    refine intervalIntegral_phase_mul_coordDeriv k l (fun t ht => hF _ ?_) (hper θ₀ hθ₀_closed)
    intro j
    by_cases h : j = l
    · subst h; simpa using ht
    · simpa [h] using hθ₀_closed j

/-- Iterated integration by parts in one coordinate on `fourierCube d` (Proposition 4.1, Step 4):
if `F` is `C^n` on a neighborhood of `closedFourierCube d` and `2π`-periodic in coordinate `l` near
the face `θ l = -π`, then `∫_Q e_k ∂_l^n F = (-i k_l)^n ∫_Q e_k F`. -/
theorem integral_fourierCube_phase_mul_iteratedCoordDeriv (k : Site d) (l : Fin d) (n : ℕ)
    {F : (Fin d → ℝ) → ℂ}
    (hF : ∀ θ ∈ closedFourierCube d, ContDiffAt ℝ n F θ)
    (hper : ∀ θ ∈ closedFourierCube d,
      (fun ψ => F (Function.update ψ l (ψ l + 2 * Real.pi))) =ᶠ[𝓝 (Function.update θ l (-Real.pi))] F) :
    ∫ θ in fourierCube d, PeriodicGraph.phase k θ * iteratedCoordDeriv l n F θ =
      (-(Complex.I * (k l : ℂ))) ^ n * ∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ := by
  induction n generalizing F with
  | zero => simp [iteratedCoordDeriv]
  | succ n ih =>
    have hshift_eq : ∀ G : (Fin d → ℝ) → ℂ,
        (fun ψ => G (Function.update ψ l (ψ l + 2 * Real.pi))) =
          fun ψ => G (ψ + (2 * Real.pi) • Pi.single l (1 : ℝ)) := by
      intro G
      funext ψ
      rw [update_eq_add_smul]
    have hiter_per : ∀ (m : ℕ) (θ : Fin d → ℝ), θ ∈ closedFourierCube d →
        (fun ψ => iteratedCoordDeriv l m F (Function.update ψ l (ψ l + 2 * Real.pi)))
          =ᶠ[𝓝 (Function.update θ l (-Real.pi))] iteratedCoordDeriv l m F := by
      intro m
      induction m with
      | zero => exact hper
      | succ m ihm =>
        intro θ hθ
        have h1 := (ihm θ hθ).fderiv (𝕜 := ℝ)
        refine h1.mono fun ψ hψ => ?_
        have hcomp : fderiv ℝ (fun y => iteratedCoordDeriv l m F
            (Function.update y l (y l + 2 * Real.pi))) ψ =
            fderiv ℝ (iteratedCoordDeriv l m F) (Function.update ψ l (ψ l + 2 * Real.pi)) := by
          rw [hshift_eq, update_eq_add_smul]
          exact fderiv_comp_add_right _
        have h2 := congrArg (fun L => L (Pi.single l (1 : ℝ))) hψ
        rw [hcomp] at h2
        exact h2
    have hF_n : ∀ θ ∈ closedFourierCube d, ContDiffAt ℝ n F θ := fun θ hθ =>
      (hF θ hθ).of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have hGn_1 : ∀ θ ∈ closedFourierCube d, ContDiffAt ℝ 1 (iteratedCoordDeriv l n F) θ := by
      intro θ hθ
      have h' : ContDiffAt ℝ (n + 1 : ℕ) F θ := hF θ hθ
      exact contDiffAt_iteratedCoordDeriv (m := n) (n := 1) h'
    have hGn_bdry : ∀ θ ∈ closedFourierCube d,
        iteratedCoordDeriv l n F (Function.update θ l Real.pi) =
          iteratedCoordDeriv l n F (Function.update θ l (-Real.pi)) := by
      intro θ hθ
      have hself := (hiter_per n θ hθ).self_of_nhds
      dsimp only at hself
      have hupd : Function.update (Function.update θ l (-Real.pi)) l
          (Function.update θ l (-Real.pi) l + 2 * Real.pi) = Function.update θ l Real.pi := by
        simp only [Function.update_self, Function.update_idem]
        congr 1
        ring
      rwa [hupd] at hself
    rw [iteratedCoordDeriv,
      integral_fourierCube_phase_mul_coordDeriv k l hGn_1 hGn_bdry,
      ih hF_n hper, pow_succ', mul_assoc]

/-! ### Integration by parts on `Fin d → ℝ` for compactly supported functions -/

/-- One-coordinate integration by parts on `Fin d → ℝ` for a `C^1` compactly supported function:
`∫ e_k ∂_l F = -i k_l ∫ e_k F`. -/
theorem integral_phase_mul_coordDeriv_of_hasCompactSupport (k : Site d) (l : Fin d)
    {F : (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ θ : Fin d → ℝ, PeriodicGraph.phase k θ * coordDeriv l F θ =
      -(Complex.I * (k l : ℂ)) * ∫ θ : Fin d → ℝ, PeriodicGraph.phase k θ * F θ := by
  have he : ContDiff ℝ 1 (PeriodicGraph.phase k) := contDiff_phase k
  have hre_im : ∀ (g h : (Fin d → ℝ) → ℂ), ContDiff ℝ 1 g → ContDiff ℝ 1 h →
      HasCompactSupport h →
      ∫ θ : Fin d → ℝ, g θ * coordDeriv l h θ = -∫ θ : Fin d → ℝ, coordDeriv l g θ * h θ := by
    intro g h hg hh hhc
    have hreal : ∀ (a b : (Fin d → ℝ) → ℝ), ContDiff ℝ 1 a → ContDiff ℝ 1 b →
        HasCompactSupport b →
        ∫ θ : Fin d → ℝ, a θ * fderiv ℝ b θ (Pi.single l 1) =
          -∫ θ : Fin d → ℝ, fderiv ℝ a θ (Pi.single l 1) * b θ := by
      intro a b ha hb hbc
      have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
        (v := Pi.single l (1 : ℝ)) (f := b) (g := a)
        ((((hb.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul ha.continuous).integrable_of_hasCompactSupport
          (hbc.fderiv_apply ℝ (Pi.single l 1)).mul_right)
        ((hb.continuous.mul ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hbc.mul_right)
        ((hb.continuous.mul ha.continuous).integrable_of_hasCompactSupport hbc.mul_right)
        (fun x _ => hb.differentiable one_ne_zero x)
        (fun x _ => ha.differentiable one_ne_zero x)
      simpa [mul_comm, neg_eq_iff_eq_neg] using h1.symm
    have hgre : ContDiff ℝ 1 (fun θ => (g θ).re) := Complex.reCLM.contDiff.comp hg
    have hgim : ContDiff ℝ 1 (fun θ => (g θ).im) := Complex.imCLM.contDiff.comp hg
    have hhre : ContDiff ℝ 1 (fun θ => (h θ).re) := Complex.reCLM.contDiff.comp hh
    have hhim : ContDiff ℝ 1 (fun θ => (h θ).im) := Complex.imCLM.contDiff.comp hh
    have hhrec : HasCompactSupport (fun θ => (h θ).re) := hhc.comp_left Complex.zero_re
    have hhimc : HasCompactSupport (fun θ => (h θ).im) := hhc.comp_left Complex.zero_im
    have hcd_re : ∀ (u : (Fin d → ℝ) → ℂ), ContDiff ℝ 1 u → ∀ θ,
        (coordDeriv l u θ).re = fderiv ℝ (fun x => (u x).re) θ (Pi.single l 1) := by
      intro u hu θ
      have := (Complex.reCLM.hasFDerivAt.comp θ (hu.differentiable one_ne_zero θ).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (Pi.single l 1)) this).symm
    have hcd_im : ∀ (u : (Fin d → ℝ) → ℂ), ContDiff ℝ 1 u → ∀ θ,
        (coordDeriv l u θ).im = fderiv ℝ (fun x => (u x).im) θ (Pi.single l 1) := by
      intro u hu θ
      have := (Complex.imCLM.hasFDerivAt.comp θ (hu.differentiable one_ne_zero θ).hasFDerivAt).fderiv
      exact (congrArg (fun L => L (Pi.single l 1)) this).symm
    have hint1 : Integrable (fun θ : Fin d → ℝ => g θ * coordDeriv l h θ) :=
      (hg.continuous.mul ((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hasCompactSupport_coordDeriv hhc).mul_left
    have hint2 : Integrable (fun θ : Fin d → ℝ => coordDeriv l g θ * h θ) :=
      (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hh.continuous).integrable_of_hasCompactSupport
        hhc.mul_left
    have hint_rr : Integrable (fun θ : Fin d → ℝ => (g θ).re * fderiv ℝ (fun x => (h x).re) θ (Pi.single l 1)) :=
      (hgre.continuous.mul ((hhre.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hhrec.fderiv_apply ℝ (Pi.single l 1)).mul_left
    have hint_ii : Integrable (fun θ : Fin d → ℝ => (g θ).im * fderiv ℝ (fun x => (h x).im) θ (Pi.single l 1)) :=
      (hgim.continuous.mul ((hhim.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hhimc.fderiv_apply ℝ (Pi.single l 1)).mul_left
    have hint_ri : Integrable (fun θ : Fin d → ℝ => (g θ).re * fderiv ℝ (fun x => (h x).im) θ (Pi.single l 1)) :=
      (hgre.continuous.mul ((hhim.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hhimc.fderiv_apply ℝ (Pi.single l 1)).mul_left
    have hint_ir : Integrable (fun θ : Fin d → ℝ => (g θ).im * fderiv ℝ (fun x => (h x).re) θ (Pi.single l 1)) :=
      (hgim.continuous.mul ((hhre.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (hhrec.fderiv_apply ℝ (Pi.single l 1)).mul_left
    have hint_rr' : Integrable (fun θ : Fin d → ℝ => fderiv ℝ (fun x => (g x).re) θ (Pi.single l 1) * (h θ).re) :=
      (((hgre.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hhre.continuous).integrable_of_hasCompactSupport
        hhrec.mul_left
    have hint_ii' : Integrable (fun θ : Fin d → ℝ => fderiv ℝ (fun x => (g x).im) θ (Pi.single l 1) * (h θ).im) :=
      (((hgim.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hhim.continuous).integrable_of_hasCompactSupport
        hhimc.mul_left
    have hint_ri' : Integrable (fun θ : Fin d → ℝ => fderiv ℝ (fun x => (g x).re) θ (Pi.single l 1) * (h θ).im) :=
      (((hgre.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hhim.continuous).integrable_of_hasCompactSupport
        hhimc.mul_left
    have hint_ir' : Integrable (fun θ : Fin d → ℝ => fderiv ℝ (fun x => (g x).im) θ (Pi.single l 1) * (h θ).re) :=
      (((hgim.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hhre.continuous).integrable_of_hasCompactSupport
        hhrec.mul_left
    apply Complex.ext
    · rw [Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hint1, ← Complex.reCLM.integral_comp_comm hint2]
      simp only [Complex.reCLM_apply, Complex.mul_re, hcd_re _ hh, hcd_im _ hh,
        hcd_re _ hg, hcd_im _ hg]
      rw [integral_sub hint_rr hint_ii, integral_sub hint_rr' hint_ii',
        hreal _ _ hgre hhre hhrec, hreal _ _ hgim hhim hhimc]
      ring
    · rw [Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm hint1, ← Complex.imCLM.integral_comp_comm hint2]
      simp only [Complex.imCLM_apply, Complex.mul_im, hcd_re _ hh, hcd_im _ hh,
        hcd_re _ hg, hcd_im _ hg]
      rw [integral_add hint_ri hint_ir, integral_add hint_ri' hint_ir',
        hreal _ _ hgre hhim hhimc, hreal _ _ hgim hhre hhrec]
      ring
  rw [hre_im _ _ he hF hFc]
  rw [show (fun θ => coordDeriv l (PeriodicGraph.phase k) θ * F θ) =
      fun θ => (Complex.I * (k l : ℂ)) * (PeriodicGraph.phase k θ * F θ) by
    funext θ; rw [coordDeriv_phase]; ring]
  rw [MeasureTheory.integral_const_mul, neg_mul]

/-- Iterated integration by parts on `Fin d → ℝ` for a `C^n` compactly supported function:
`∫ e_k ∂_l^n F = (-i k_l)^n ∫ e_k F`. -/
theorem integral_phase_mul_iteratedCoordDeriv_of_hasCompactSupport (k : Site d) (l : Fin d)
    (n : ℕ) {F : (Fin d → ℝ) → ℂ} (hF : ContDiff ℝ n F) (hFc : HasCompactSupport F) :
    ∫ θ : Fin d → ℝ, PeriodicGraph.phase k θ * iteratedCoordDeriv l n F θ =
      (-(Complex.I * (k l : ℂ))) ^ n * ∫ θ : Fin d → ℝ, PeriodicGraph.phase k θ * F θ := by
  induction n with
  | zero => simp [iteratedCoordDeriv]
  | succ n ih =>
    have hF_n : ContDiff ℝ n F :=
      hF.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have hGn_1 : ContDiff ℝ 1 (iteratedCoordDeriv l n F) :=
      contDiff_iteratedCoordDeriv (m := n) (n := 1) hF
    rw [iteratedCoordDeriv,
      integral_phase_mul_coordDeriv_of_hasCompactSupport k l hGn_1
        (hasCompactSupport_iteratedCoordDeriv n hFc),
      ih hF_n, pow_succ', mul_assoc]

/-! ### Radial norm-power integrals on balls and their complements -/

private lemma hasDerivAt_neg_inv {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => -t⁻¹) (r ^ 2)⁻¹ r := by
  simpa [neg_neg] using (hasDerivAt_inv hr.ne').fun_neg

private lemma integrableOn_Ioi_inv_sq {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun r : ℝ => (r ^ 2)⁻¹) (Set.Ioi s) :=
  integrableOn_Ioi_deriv_of_nonneg
    ((continuousAt_inv₀ hs.ne').fun_neg.continuousWithinAt)
    (fun r hr => hasDerivAt_neg_inv (hs.trans hr))
    (fun r hr => by have := hs.trans hr; positivity)
    (by simpa using tendsto_inv_atTop_zero.neg)

private lemma integral_Ioi_inv_sq {s : ℝ} (hs : 0 < s) :
    ∫ r in Set.Ioi s, (r ^ 2)⁻¹ = s⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((continuousAt_inv₀ hs.ne').fun_neg.continuousWithinAt)
    (fun r hr => hasDerivAt_neg_inv (hs.trans hr))
    (fun r hr => by have := hs.trans hr; positivity)
    (by simpa using tendsto_inv_atTop_zero.neg)]
  ring

/-- `‖θ‖⁻¹` is integrable on every closed ball in `Fin d → ℝ` when `d ≥ 2`
(Proposition 4.1, Step 4). -/
theorem integrableOn_inv_norm_closedBall (hd : 2 ≤ d) (s : ℝ) :
    IntegrableOn (fun θ : Fin d → ℝ => ‖θ‖⁻¹) (Metric.closedBall 0 s) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin d → ℝ) := inferInstance
  by_cases hs : 0 < s
  · let f : ℝ → ℝ := Set.indicator (Set.Ioc 0 s) (fun r => r⁻¹)
    have hrad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ (Fin d → ℝ) - 1) • f r)
        (Set.Ioi 0) := by
      rw [Module.finrank_fin_fun]
      have hcongr : Set.EqOn
          (fun r : ℝ => r ^ (d - 1) • f r)
          (Set.indicator (Set.Ioc 0 s) (fun r : ℝ => r ^ (d - 2))) (Set.Ioi 0) := by
        intro r _
        by_cases hmem : r ∈ Set.Ioc 0 s
        · simp only [f, Set.indicator_of_mem hmem, smul_eq_mul]
          have hr : 0 < r := hmem.1
          have hexp : d - 1 = (d - 2) + 1 := by omega
          rw [hexp, pow_succ, mul_inv_cancel_right₀ hr.ne']
        · simp [f, Set.indicator_of_notMem hmem]
      refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
      rw [integrableOn_indicator_iff measurableSet_Ioc]
      have hinter : Set.Ioc 0 s ∩ Set.Ioi (0 : ℝ) = Set.Ioc 0 s :=
        Set.inter_eq_left.2 fun _ hr => hr.1
      rw [hinter]
      exact (continuous_pow (d - 2)).integrableOn_Ioc
    have hint_f : Integrable (fun θ : Fin d → ℝ => f ‖θ‖) volume :=
      (integrable_fun_norm_addHaar (μ := (volume : Measure (Fin d → ℝ))) (f := f)).2 hrad
    rw [← integrable_indicator_iff measurableSet_closedBall]
    refine hint_f.congr ?_
    have hne : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton]
    refine hne.mono fun θ hθ => ?_
    have hpos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    by_cases hle : ‖θ‖ ≤ s
    · have h1 : ‖θ‖ ∈ Set.Ioc 0 s := ⟨hpos, hle⟩
      have h2 : θ ∈ Metric.closedBall (0 : Fin d → ℝ) s := mem_closedBall_zero_iff.2 hle
      simp [f, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : ‖θ‖ ∉ Set.Ioc 0 s := fun h => hle h.2
      have h2 : θ ∉ Metric.closedBall (0 : Fin d → ℝ) s := by
        rwa [mem_closedBall_zero_iff]
      simp [f, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  · push Not at hs
    have hsub : Metric.closedBall (0 : Fin d → ℝ) s ⊆ {(0 : Fin d → ℝ)} := by
      intro θ hθ
      rw [mem_closedBall_zero_iff] at hθ
      exact Set.mem_singleton_iff.2 (norm_eq_zero.1 (le_antisymm (hθ.trans hs) (norm_nonneg _)))
    have hmeas : volume (Metric.closedBall (0 : Fin d → ℝ) s) = 0 :=
      measure_mono_null hsub (measure_singleton 0)
    rw [IntegrableOn, Measure.restrict_eq_zero.2 hmeas]
    exact integrable_zero_measure

/-- Exact value of `∫_{‖θ‖ ≤ s} ‖θ‖⁻¹ dθ` in `Fin d → ℝ` for `d ≥ 2` and `s > 0`
(Proposition 4.1, Step 4). -/
theorem integral_inv_norm_closedBall (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∫ θ in Metric.closedBall (0 : Fin d → ℝ) s, ‖θ‖⁻¹ =
      ((d : ℝ) * (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1) / ((d : ℝ) - 1)) *
        s ^ (d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin d → ℝ) := inferInstance
  let f : ℝ → ℝ := Set.indicator (Set.Ioc 0 s) (fun r => r⁻¹)
  have hae : Set.indicator (Metric.closedBall (0 : Fin d → ℝ) s) (fun θ => ‖θ‖⁻¹) =ᵐ[volume]
      fun θ => f ‖θ‖ := by
    have hne : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton]
    refine hne.mono fun θ hθ => ?_
    have hpos : 0 < ‖θ‖ := norm_pos_iff.2 hθ
    by_cases hle : ‖θ‖ ≤ s
    · have h1 : ‖θ‖ ∈ Set.Ioc 0 s := ⟨hpos, hle⟩
      have h2 : θ ∈ Metric.closedBall (0 : Fin d → ℝ) s := mem_closedBall_zero_iff.2 hle
      simp [f, Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : ‖θ‖ ∉ Set.Ioc 0 s := fun h => hle h.2
      have h2 : θ ∉ Metric.closedBall (0 : Fin d → ℝ) s := by
        rwa [mem_closedBall_zero_iff]
      simp [f, Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [← integral_indicator measurableSet_closedBall, integral_congr_ae hae,
    integral_fun_norm_addHaar (μ := (volume : Measure (Fin d → ℝ))) f, Module.finrank_fin_fun]
  have hcongr : Set.EqOn
      (fun r : ℝ => r ^ (d - 1) • f r)
      (Set.indicator (Set.Ioc 0 s) (fun r : ℝ => r ^ (d - 2))) (Set.Ioi 0) := by
    intro r _
    by_cases hmem : r ∈ Set.Ioc 0 s
    · simp only [f, Set.indicator_of_mem hmem, smul_eq_mul]
      have hr : 0 < r := hmem.1
      have hexp : d - 1 = (d - 2) + 1 := by omega
      rw [hexp, pow_succ, mul_inv_cancel_right₀ hr.ne']
    · simp [f, Set.indicator_of_notMem hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ioc]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioc 0 s = Set.Ioc 0 s :=
    Set.inter_eq_right.2 fun _ hr => hr.1
  rw [hinter, ← intervalIntegral.integral_of_le hs.le, integral_pow]
  have hd1 : d - 2 + 1 = d - 1 := by omega
  have hd1_pos : 0 < d - 1 := by omega
  have hcast : ((d - 2 : ℕ) : ℝ) + 1 = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    ring
  rw [hd1, zero_pow hd1_pos.ne', sub_zero, hcast]
  simp only [nsmul_eq_mul, smul_eq_mul]
  ring

/-- Inside-ball radial bound on `fourierCube d`: `∫_{Q ∩ {‖θ‖ ≤ s}} ‖θ‖⁻¹ ≤ C s^{d-1}` for
`d ≥ 2` and `s > 0` (Proposition 4.1, Step 4). -/
theorem exists_integral_fourierCube_inter_norm_le_inv_norm_le (hd : 2 ≤ d) :
    ∃ C ≥ 0, ∀ s : ℝ, 0 < s →
      ∫ θ in fourierCube d ∩ {θ : Fin d → ℝ | ‖θ‖ ≤ s}, ‖θ‖⁻¹ ≤ C * s ^ (d - 1) := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1) / ((d : ℝ) - 1)
  have hC : 0 ≤ C := by
    have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg) hd1.le
  refine ⟨C, hC, fun s hs => ?_⟩
  calc ∫ θ in fourierCube d ∩ {θ : Fin d → ℝ | ‖θ‖ ≤ s}, ‖θ‖⁻¹
      ≤ ∫ θ in Metric.closedBall (0 : Fin d → ℝ) s, ‖θ‖⁻¹ :=
        setIntegral_mono_set (integrableOn_inv_norm_closedBall hd s)
          (Eventually.of_forall fun _ => inv_nonneg.2 (norm_nonneg _))
          (Eventually.of_forall fun θ hθ => mem_closedBall_zero_iff.2 hθ.2)
    _ = C * s ^ (d - 1) := integral_inv_norm_closedBall hd hs

/-- `‖θ‖^{-(1+d)}` is integrable on `{θ : Fin d → ℝ | s ≤ ‖θ‖}` for `d ≥ 2` and `s > 0`
(Proposition 4.1, Step 4). -/
theorem integrableOn_inv_norm_pow_ge (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun θ : Fin d → ℝ => (‖θ‖ ^ (1 + d))⁻¹) {θ : Fin d → ℝ | s ≤ ‖θ‖} := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin d → ℝ) := inferInstance
  let g : ℝ → ℝ := Set.indicator (Set.Ici s) (fun r => (r ^ (1 + d))⁻¹)
  have hrad : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ (Fin d → ℝ) - 1) • g r)
      (Set.Ioi 0) := by
    rw [Module.finrank_fin_fun]
    have hcongr : Set.EqOn
        (fun r : ℝ => r ^ (d - 1) • g r)
        (Set.indicator (Set.Ici s) (fun r : ℝ => (r ^ 2)⁻¹)) (Set.Ioi 0) := by
      intro r _
      by_cases hmem : r ∈ Set.Ici s
      · simp only [g, Set.indicator_of_mem hmem, smul_eq_mul]
        have hr : 0 < r := hs.trans_le hmem
        have hexp : 1 + d = (d - 1) + 2 := by omega
        rw [hexp, pow_add]
        field_simp [hr.ne']
      · simp [g, Set.indicator_of_notMem hmem]
    refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioi
    rw [integrableOn_indicator_iff measurableSet_Ici]
    have hinter : Set.Ici s ∩ Set.Ioi (0 : ℝ) = Set.Ici s :=
      Set.inter_eq_left.2 fun _ hr => hs.trans_le hr
    rw [hinter]
    exact (integrableOn_Ioi_inv_sq hs).congr_set_ae Ioi_ae_eq_Ici.symm
  have hint_g : Integrable (fun θ : Fin d → ℝ => g ‖θ‖) volume :=
    (integrable_fun_norm_addHaar (μ := (volume : Measure (Fin d → ℝ))) (f := g)).2 hrad
  have hmeas : MeasurableSet {θ : Fin d → ℝ | s ≤ ‖θ‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  rw [← integrable_indicator_iff hmeas]
  refine hint_g.congr (Eventually.of_forall fun θ => ?_)
  by_cases hle : s ≤ ‖θ‖
  · simp only [g, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, hle, ↓reduceIte]
  · simp only [g, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, hle, ↓reduceIte]

/-- Exact value of `∫_{‖θ‖ ≥ s} ‖θ‖^{-(1+d)} dθ` in `Fin d → ℝ` for `d ≥ 2` and `s > 0`
(Proposition 4.1, Step 4). -/
theorem integral_inv_norm_pow_ge (hd : 2 ≤ d) {s : ℝ} (hs : 0 < s) :
    ∫ θ in {θ : Fin d → ℝ | s ≤ ‖θ‖}, (‖θ‖ ^ (1 + d))⁻¹ =
      ((d : ℝ) * (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1)) / s := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin d → ℝ) := inferInstance
  let g : ℝ → ℝ := Set.indicator (Set.Ici s) (fun r => (r ^ (1 + d))⁻¹)
  have hmeas : MeasurableSet {θ : Fin d → ℝ | s ≤ ‖θ‖} :=
    isClosed_le continuous_const continuous_norm |>.measurableSet
  have hpt : Set.indicator {θ : Fin d → ℝ | s ≤ ‖θ‖} (fun θ => (‖θ‖ ^ (1 + d))⁻¹) =
      fun θ => g ‖θ‖ := by
    funext θ
    by_cases hle : s ≤ ‖θ‖
    · simp only [g, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, hle, ↓reduceIte]
    · simp only [g, Set.indicator, Set.mem_Ici, Set.mem_ofPred_eq, hle, ↓reduceIte]
  rw [← integral_indicator hmeas, hpt,
    integral_fun_norm_addHaar (μ := (volume : Measure (Fin d → ℝ))) g, Module.finrank_fin_fun]
  have hcongr : Set.EqOn
      (fun r : ℝ => r ^ (d - 1) • g r)
      (Set.indicator (Set.Ici s) (fun r : ℝ => (r ^ 2)⁻¹)) (Set.Ioi 0) := by
    intro r _
    by_cases hmem : r ∈ Set.Ici s
    · simp only [g, Set.indicator_of_mem hmem, smul_eq_mul]
      have hr : 0 < r := hs.trans_le hmem
      have hexp : 1 + d = (d - 1) + 2 := by omega
      rw [hexp, pow_add]
      field_simp [hr.ne']
    · simp [g, Set.indicator_of_notMem hmem]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    setIntegral_indicator measurableSet_Ici]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici s = Set.Ici s :=
    Set.inter_eq_right.2 fun _ hr => hs.trans_le hr
  rw [hinter, setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_inv_sq hs]
  simp only [nsmul_eq_mul, smul_eq_mul, div_eq_mul_inv]
  ring

/-- Outside-ball radial bound on `fourierCube d`: `∫_{Q ∩ {‖θ‖ ≥ s}} ‖θ‖^{-(1+d)} ≤ C / s` for
`d ≥ 2` and `s > 0` (Proposition 4.1, Step 4). -/
theorem exists_integral_fourierCube_inter_norm_ge_inv_norm_pow_le (hd : 2 ≤ d) :
    ∃ C ≥ 0, ∀ s : ℝ, 0 < s →
      ∫ θ in fourierCube d ∩ {θ : Fin d → ℝ | s ≤ ‖θ‖}, (‖θ‖ ^ (1 + d))⁻¹ ≤ C / s := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Fin d → ℝ)).real (Metric.ball 0 1)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg d) ENNReal.toReal_nonneg
  refine ⟨C, hC, fun s hs => ?_⟩
  calc ∫ θ in fourierCube d ∩ {θ : Fin d → ℝ | s ≤ ‖θ‖}, (‖θ‖ ^ (1 + d))⁻¹
      ≤ ∫ θ in {θ : Fin d → ℝ | s ≤ ‖θ‖}, (‖θ‖ ^ (1 + d))⁻¹ :=
        setIntegral_mono_set (integrableOn_inv_norm_pow_ge hd hs)
          (Eventually.of_forall fun _ => by positivity)
          (Eventually.of_forall fun _ hθ => hθ.2)
    _ = C / s := integral_inv_norm_pow_ge hd hs

end RandomSandpile
