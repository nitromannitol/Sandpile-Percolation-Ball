/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/FourierDecay.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.FourierIBP
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


set_option maxSynthPendingDepth 3

open SandpileBall

/-!
# Decay of Fourier coefficients with a singularity of order one

This file proves the abstract Fourier-coefficient decay estimate used at the end of Step 4 of
Proposition 4.1 of the note on periodic digraphs: for a complex-valued function `M = M₁ - M₂`
on `ℝ^d` (`d ≥ 2`), where `M₁` is `2π`-periodic and smooth away from `2π ℤ^d`, `M₂` is smooth
away from `0` with closed support inside `(-π, π)^d`, and `‖Dᵃ M(θ)‖ ≤ C / ‖θ‖^{1+a}` for
`a ≤ d` near `0`, the function `M` is integrable on the fundamental cube `Q = (-π, π]^d` and its
Fourier coefficients decay as `O((1 + ‖k‖)^{-(d-1)})`.

The integration-by-parts identities and radial norm-power bounds are in
`RandomSandpile.Periodic.FourierIBP`.

## Main results

* `iteratedCoordDeriv_mul`: one-coordinate Leibniz rule for `iteratedCoordDeriv`.
* `iteratedCoordDeriv_eq_iteratedFDeriv`, `norm_iteratedCoordDeriv_le_norm_iteratedFDeriv`:
  identification and norm bound comparing `iteratedCoordDeriv` with `iteratedFDeriv`.
* `integrableOn_and_exists_norm_integral_fourierCube_phase_mul_le`: integrability on
  `fourierCube d` and `O((1 + ‖toEuclidean k‖)^{-(d-1)})` Fourier-coefficient decay for a function
  `M₁ - M₂` with an order-one singularity at `0` (Proposition 4.1, Step 4).
-/

open MeasureTheory Real Set Filter Topology Metric
open scoped ContDiff

namespace RandomSandpile

variable {d : ℕ}

/-! ### Calculus rules for iterated coordinate derivatives -/

private lemma coordDeriv_zero (l : Fin d) (θ : Fin d → ℝ) :
    coordDeriv l (0 : (Fin d → ℝ) → ℂ) θ = 0 := by
  simp [coordDeriv]

private lemma iteratedCoordDeriv_zero_fun (l : Fin d) (n : ℕ) (θ : Fin d → ℝ) :
    iteratedCoordDeriv l n (0 : (Fin d → ℝ) → ℂ) θ = 0 := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    have h0 : iteratedCoordDeriv l n (0 : (Fin d → ℝ) → ℂ) = 0 := funext ih
    rw [iteratedCoordDeriv, h0, coordDeriv_zero]

private lemma coordDeriv_const (l : Fin d) (c : ℂ) (θ : Fin d → ℝ) :
    coordDeriv l (fun _ => c) θ = 0 := by
  simp [coordDeriv]

private lemma iteratedCoordDeriv_const_of_pos (l : Fin d) {n : ℕ} (hn : 0 < n) (c : ℂ)
    (θ : Fin d → ℝ) :
    iteratedCoordDeriv l n (fun _ => c) θ = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m generalizing θ with
  | zero => exact coordDeriv_const l c θ
  | succ m ih =>
    have h0 : iteratedCoordDeriv l (m + 1) (fun _ => c) = 0 := funext fun x => ih x (Nat.succ_pos m)
    rw [iteratedCoordDeriv, h0, coordDeriv_zero]

private lemma coordDeriv_const_mul {l : Fin d} {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (c : ℂ) (hF : DifferentiableAt ℝ F θ) :
    coordDeriv l (fun x => c * F x) θ = c * coordDeriv l F θ := by
  have h := (hF.hasFDerivAt.const_mul c).fderiv
  simp [coordDeriv, h]

private lemma coordDeriv_add {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F θ) (hG : DifferentiableAt ℝ G θ) :
    coordDeriv l (fun x => F x + G x) θ = coordDeriv l F θ + coordDeriv l G θ := by
  have h := (hF.hasFDerivAt.fun_add hG.hasFDerivAt).fderiv
  simp [coordDeriv, h]

private lemma coordDeriv_sub {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F θ) (hG : DifferentiableAt ℝ G θ) :
    coordDeriv l (fun x => F x - G x) θ = coordDeriv l F θ - coordDeriv l G θ := by
  have h := (hF.hasFDerivAt.fun_sub hG.hasFDerivAt).fderiv
  simp [coordDeriv, h]

private lemma coordDeriv_mul {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F θ) (hG : DifferentiableAt ℝ G θ) :
    coordDeriv l (fun x => F x * G x) θ =
      coordDeriv l F θ * G θ + F θ * coordDeriv l G θ := by
  have h := (hF.hasFDerivAt.fun_mul hG.hasFDerivAt).fderiv
  simp only [coordDeriv, h, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coordDeriv_sum {ι : Type*} (s : Finset ι) {l : Fin d}
    {f : ι → (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) θ) :
    coordDeriv l (fun x => ∑ i ∈ s, f i x) θ = ∑ i ∈ s, coordDeriv l (f i) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coordDeriv_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hdiff_s : DifferentiableAt ℝ (fun x => ∑ i ∈ s, f i x) θ :=
      DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [coordDeriv_add (hf a (Finset.mem_insert_self a s)) hdiff_s,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma iteratedCoordDeriv_sub {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    {n : ℕ} (hF : ContDiffAt ℝ n F θ) (hG : ContDiffAt ℝ n G θ) :
    iteratedCoordDeriv l n (fun x => F x - G x) θ =
      iteratedCoordDeriv l n F θ - iteratedCoordDeriv l n G θ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    have hF_ev : ∀ᶠ y in 𝓝 θ, ContDiffAt ℝ n F y :=
      (hF.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun _ hy =>
        hy.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have hG_ev : ∀ᶠ y in 𝓝 θ, ContDiffAt ℝ n G y :=
      (hG.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun _ hy =>
        hy.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have heq : iteratedCoordDeriv l n (fun x => F x - G x) =ᶠ[𝓝 θ]
        fun y => iteratedCoordDeriv l n F y - iteratedCoordDeriv l n G y :=
      (hF_ev.and hG_ev).mono fun _ ⟨h1, h2⟩ => ih h1 h2
    have hdF : DifferentiableAt ℝ (iteratedCoordDeriv l n F) θ :=
      (contDiffAt_iteratedCoordDeriv (m := n) (n := 1) hF).differentiableAt one_ne_zero
    have hdG : DifferentiableAt ℝ (iteratedCoordDeriv l n G) θ :=
      (contDiffAt_iteratedCoordDeriv (m := n) (n := 1) hG).differentiableAt one_ne_zero
    rw [iteratedCoordDeriv, coordDeriv_congr_of_eventuallyEq heq, coordDeriv_sub hdF hdG]
    rfl

private lemma iteratedCoordDeriv_comp_smul {l : Fin d} {F : (Fin d → ℝ) → ℂ} (r : ℝ)
    {n : ℕ} (hF : ContDiff ℝ n F) (θ : Fin d → ℝ) :
    iteratedCoordDeriv l n (fun x => F (r • x)) θ =
      (r : ℂ) ^ n * iteratedCoordDeriv l n F (r • θ) := by
  induction n generalizing θ with
  | zero => simp [iteratedCoordDeriv]
  | succ n ih =>
    have hFn : ContDiff ℝ n F :=
      hF.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have hGn : ContDiff ℝ 1 (iteratedCoordDeriv l n F) :=
      contDiff_iteratedCoordDeriv (m := n) (n := 1) hF
    have hfun : iteratedCoordDeriv l n (fun x => F (r • x)) =
        fun x => (r : ℂ) ^ n * iteratedCoordDeriv l n F (r • x) :=
      funext fun x => ih hFn x
    have hsmul : HasFDerivAt (fun x : Fin d → ℝ => r • x)
        (r • ContinuousLinearMap.id ℝ (Fin d → ℝ)) θ :=
      (hasFDerivAt_id θ).const_smul r
    have hcomp : HasFDerivAt (fun x : Fin d → ℝ => iteratedCoordDeriv l n F (r • x))
        ((fderiv ℝ (iteratedCoordDeriv l n F) (r • θ)).comp
          (r • ContinuousLinearMap.id ℝ (Fin d → ℝ))) θ :=
      (hGn.differentiable one_ne_zero (r • θ)).hasFDerivAt.comp θ hsmul
    rw [iteratedCoordDeriv, hfun, coordDeriv_const_mul _ hcomp.differentiableAt]
    change (r : ℂ) ^ n * coordDeriv l (fun x => iteratedCoordDeriv l n F (r • x)) θ =
      (r : ℂ) ^ (n + 1) * coordDeriv l (iteratedCoordDeriv l n F) (r • θ)
    unfold coordDeriv
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
    rw [pow_succ']
    ring

/-- One-coordinate Leibniz rule for `iteratedCoordDeriv`. -/
theorem iteratedCoordDeriv_mul {l : Fin d} {F G : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    {n : ℕ} (hF : ContDiffAt ℝ n F θ) (hG : ContDiffAt ℝ n G θ) :
    iteratedCoordDeriv l n (fun x => F x * G x) θ =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℂ) * iteratedCoordDeriv l j F θ * iteratedCoordDeriv l (n - j) G θ := by
  induction n generalizing θ with
  | zero => simp [iteratedCoordDeriv]
  | succ n ih =>
    have hF_ev : ∀ᶠ y in 𝓝 θ, ContDiffAt ℝ n F y :=
      (hF.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun _ hy =>
        hy.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have hG_ev : ∀ᶠ y in 𝓝 θ, ContDiffAt ℝ n G y :=
      (hG.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun _ hy =>
        hy.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have heq : iteratedCoordDeriv l n (fun x => F x * G x) =ᶠ[𝓝 θ]
        fun y => ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℂ) * (iteratedCoordDeriv l j F y * iteratedCoordDeriv l (n - j) G y) :=
      (hF_ev.and hG_ev).mono fun y ⟨h1, h2⟩ => by
        rw [ih h1 h2]
        exact Finset.sum_congr rfl fun j _ => by ring
    have hdF : ∀ j ≤ n, DifferentiableAt ℝ (iteratedCoordDeriv l j F) θ := by
      intro j hj
      have h1 : ContDiffAt ℝ (j + 1 : ℕ) F θ :=
        hF.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.succ_le_succ hj))
      exact (contDiffAt_iteratedCoordDeriv (m := j) (n := 1) h1).differentiableAt one_ne_zero
    have hdG : ∀ j ≤ n, DifferentiableAt ℝ (iteratedCoordDeriv l j G) θ := by
      intro j hj
      have h1 : ContDiffAt ℝ (j + 1 : ℕ) G θ :=
        hG.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.succ_le_succ hj))
      exact (contDiffAt_iteratedCoordDeriv (m := j) (n := 1) h1).differentiableAt one_ne_zero
    rw [iteratedCoordDeriv, coordDeriv_congr_of_eventuallyEq heq, coordDeriv_sum]
    · have hterm : ∀ j ∈ Finset.range (n + 1),
          coordDeriv l (fun y => (n.choose j : ℂ) *
            (iteratedCoordDeriv l j F y * iteratedCoordDeriv l (n - j) G y)) θ =
          (n.choose j : ℂ) * iteratedCoordDeriv l (j + 1) F θ * iteratedCoordDeriv l (n - j) G θ +
            (n.choose j : ℂ) * iteratedCoordDeriv l j F θ *
              iteratedCoordDeriv l (n - j + 1) G θ := by
        intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have hnj : n - j ≤ n := Nat.sub_le n j
        rw [coordDeriv_const_mul _ ((hdF j hjn).fun_mul (hdG (n - j) hnj)),
          coordDeriv_mul (hdF j hjn) (hdG (n - j) hnj)]
        simp only [iteratedCoordDeriv]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        Finset.sum_range_succ (f := fun j => (n.choose j : ℂ) *
          iteratedCoordDeriv l (j + 1) F θ * iteratedCoordDeriv l (n - j) G θ),
        Finset.sum_range_succ' (f := fun j => (n.choose j : ℂ) *
          iteratedCoordDeriv l j F θ * iteratedCoordDeriv l (n - j + 1) G θ)]
      rw [Finset.sum_range_succ (f := fun j => ((n + 1).choose j : ℂ) *
        iteratedCoordDeriv l j F θ * iteratedCoordDeriv l (n + 1 - j) G θ),
        Finset.sum_range_succ' (f := fun j => ((n + 1).choose j : ℂ) *
        iteratedCoordDeriv l j F θ * iteratedCoordDeriv l (n + 1 - j) G θ)]
      simp only [Nat.choose_self, Nat.choose_zero_right, Nat.sub_self, Nat.sub_zero, Nat.cast_one]
      have hmid : (∑ j ∈ Finset.range n, (n.choose j : ℂ) *
          iteratedCoordDeriv l (j + 1) F θ * iteratedCoordDeriv l (n - j) G θ) +
          (∑ j ∈ Finset.range n, (n.choose (j + 1) : ℂ) *
            iteratedCoordDeriv l (j + 1) F θ * iteratedCoordDeriv l (n - (j + 1) + 1) G θ) =
          ∑ j ∈ Finset.range n, ((n + 1).choose (j + 1) : ℂ) *
            iteratedCoordDeriv l (j + 1) F θ * iteratedCoordDeriv l (n + 1 - (j + 1)) G θ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < n := Finset.mem_range.1 hj
        have hs1 : n - (j + 1) + 1 = n - j := by omega
        have hs2 : n + 1 - (j + 1) = n - j := by omega
        rw [hs1, hs2, Nat.choose_succ_succ]
        push_cast
        ring
      linear_combination hmid
    · intro j hj
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      exact ((hdF j hjn).mul (hdG (n - j) (Nat.sub_le n j))).const_mul _

/-- Agreement of `iteratedCoordDeriv` with `iteratedFDeriv` evaluated along the `l`-th basis
vector. -/
theorem iteratedCoordDeriv_eq_iteratedFDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ} {θ : Fin d → ℝ}
    {n : ℕ} (hF : ContDiffAt ℝ n F θ) :
    iteratedCoordDeriv l n F θ = iteratedFDeriv ℝ n F θ (fun _ => Pi.single l 1) := by
  induction n generalizing θ with
  | zero => simp [iteratedCoordDeriv, iteratedFDeriv_zero_apply]
  | succ n ih =>
    have hF_ev : ∀ᶠ y in 𝓝 θ, ContDiffAt ℝ n F y :=
      (hF.eventually (by simp : ((n + 1 : ℕ) : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun _ hy =>
        hy.of_le (WithTop.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n))
    have heq : iteratedCoordDeriv l n F =ᶠ[𝓝 θ]
        fun y => iteratedFDeriv ℝ n F y (fun _ => Pi.single l 1) :=
      hF_ev.mono fun _ hy => ih hy
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n F) θ := by
      have hat : ContDiffAt ℝ 1 (iteratedFDeriv ℝ n F) θ :=
        hF.iteratedFDeriv_right (i := n) (m := 1) (by rw [add_comm]; exact le_rfl)
      exact hat.differentiableAt one_ne_zero
    rw [iteratedCoordDeriv, coordDeriv_congr_of_eventuallyEq heq, coordDeriv,
      fderiv_continuousMultilinear_apply_const_apply hdiff,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- Bound on a coordinate derivative by the operator norm of `iteratedFDeriv`. -/
theorem norm_iteratedCoordDeriv_le_norm_iteratedFDeriv {l : Fin d} {F : (Fin d → ℝ) → ℂ}
    {θ : Fin d → ℝ} {n : ℕ} (hF : ContDiffAt ℝ n F θ) :
    ‖iteratedCoordDeriv l n F θ‖ ≤ ‖iteratedFDeriv ℝ n F θ‖ := by
  rw [iteratedCoordDeriv_eq_iteratedFDeriv hF]
  have h1 := (iteratedFDeriv ℝ n F θ).le_opNorm (fun _ : Fin n => Pi.single l (1 : ℝ))
  have hprod : ∏ _ : Fin n, ‖(Pi.single l (1 : ℝ) : Fin d → ℝ)‖ = 1 := by
    simp [Pi.norm_single]
  simpa [hprod] using h1

/-! ### Smooth radial cutoff on `Fin d → ℝ` -/

/-- A smooth 1D bump function equal to `1` on `[0, d]` and `0` outside `[0, 4d]`. -/
private noncomputable def cutoffBump1D (hd : 2 ≤ d) : ContDiffBump (0 : ℝ) where
  rIn := (d : ℝ)
  rOut := 4 * (d : ℝ)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hd_pos : (0 : ℝ) < d := by positivity
    linarith

/-- Smooth cutoff `φ : (Fin d → ℝ) → ℂ` equal to `1` on `‖θ‖ ≤ 1` and `0` on `‖θ‖ ≥ 2 √d`. -/
private noncomputable def fourierDecayCutoff (hd : 2 ≤ d) (θ : Fin d → ℝ) : ℂ :=
  ((cutoffBump1D hd (∑ i : Fin d, (θ i) ^ 2) : ℝ) : ℂ)

private lemma contDiff_fourierDecayCutoff (hd : 2 ≤ d) {n : ℕ∞} :
    ContDiff ℝ n (fourierDecayCutoff hd) := by
  have hsq : ContDiff ℝ n (fun θ : Fin d → ℝ => ∑ i : Fin d, (θ i) ^ 2) :=
    ContDiff.sum fun i _ =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).contDiff).pow 2
  exact Complex.ofRealCLM.contDiff.comp
    (((cutoffBump1D hd).contDiff.of_le (WithTop.coe_le_coe.2 le_top)).comp hsq)

private lemma norm_fourierDecayCutoff_le_one (hd : 2 ≤ d) (θ : Fin d → ℝ) :
    ‖fourierDecayCutoff hd θ‖ ≤ 1 := by
  unfold fourierDecayCutoff
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutoffBump1D hd).nonneg]
  exact (cutoffBump1D hd).le_one

private lemma norm_one_sub_fourierDecayCutoff_le_one (hd : 2 ≤ d) (θ : Fin d → ℝ) :
    ‖1 - fourierDecayCutoff hd θ‖ ≤ 1 := by
  unfold fourierDecayCutoff
  have hsub : (1 : ℂ) - ((cutoffBump1D hd (∑ i : Fin d, (θ i) ^ 2) : ℝ) : ℂ) =
      ((1 - cutoffBump1D hd (∑ i : Fin d, (θ i) ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have h0 : 0 ≤ cutoffBump1D hd (∑ i : Fin d, (θ i) ^ 2) := (cutoffBump1D hd).nonneg
  have h1 : cutoffBump1D hd (∑ i : Fin d, (θ i) ^ 2) ≤ 1 := (cutoffBump1D hd).le_one
  rw [abs_of_nonneg (by linarith)]
  linarith

private lemma fourierDecayCutoff_eq_one_of_norm_le_one (hd : 2 ≤ d) {θ : Fin d → ℝ}
    (hθ : ‖θ‖ ≤ 1) :
    fourierDecayCutoff hd θ = 1 := by
  unfold fourierDecayCutoff
  have hsum_le : ∑ i : Fin d, (θ i) ^ 2 ≤ (d : ℝ) := by
    calc ∑ i : Fin d, (θ i) ^ 2
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : |θ i| ≤ 1 := (norm_le_pi_norm θ i).trans hθ
          nlinarith [sq_abs (θ i), abs_nonneg (θ i)]
      _ = (d : ℝ) := by simp
  have hmem : (∑ i : Fin d, (θ i) ^ 2) ∈ Metric.closedBall (0 : ℝ) (cutoffBump1D hd).rIn := by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (θ i))]
    exact hsum_le
  rw [(cutoffBump1D hd).one_of_mem_closedBall hmem]
  simp

private lemma fourierDecayCutoff_eq_zero_of_norm_ge (hd : 2 ≤ d) {θ : Fin d → ℝ}
    (hθ : 2 * √(d : ℝ) ≤ ‖θ‖) :
    fourierDecayCutoff hd θ = 0 := by
  unfold fourierDecayCutoff
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d => |θ i|) hne
  have hnorm_eq : ‖θ‖ = |θ i₀| := by
    refine le_antisymm ?_ (norm_le_pi_norm θ i₀)
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j
    exact hi₀ j (Finset.mem_univ j)
  have hsq_ge : 4 * (d : ℝ) ≤ (θ i₀) ^ 2 := by
    have h1 : 2 * √(d : ℝ) ≤ |θ i₀| := by rwa [← hnorm_eq]
    have h2 : (2 * √(d : ℝ)) ^ 2 ≤ |θ i₀| ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), sq_abs] at h2
    linarith
  have hsum_ge : (cutoffBump1D hd).rOut ≤ dist (∑ i : Fin d, (θ i) ^ 2) 0 := by
    rw [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (θ i))]
    exact hsq_ge.trans (Finset.single_le_sum (fun i _ => sq_nonneg (θ i)) (Finset.mem_univ i₀))
  rw [(cutoffBump1D hd).zero_of_le_dist hsum_ge]
  simp

/-! ### Decay of Fourier coefficients with an order-one singularity (Proposition 4.1, Step 4) -/

private lemma not_mem_two_pi_int_of_mem_closedFourierCube_ne_zero {θ : Fin d → ℝ}
    (hθ : θ ∈ closedFourierCube d) (hne : θ ≠ 0) :
    ¬ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n := by
  intro hall
  apply hne
  funext j
  obtain ⟨n, hn⟩ := hall j
  have hj := hθ j (Set.mem_univ j)
  rw [hn] at hj
  have hn1 : (-1 : ℝ) ≤ 2 * (n : ℝ) := by nlinarith [hj.1, Real.pi_pos]
  have hn2 : 2 * (n : ℝ) ≤ 1 := by nlinarith [hj.2, Real.pi_pos]
  have hn0 : n = 0 := by
    have hlt1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
    have hlt2 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < (1 : ℝ))
    omega
  simp [hn, hn0]

private lemma exists_gap_tsupport_subset_openCube {M₂ : (Fin d → ℝ) → ℂ}
    (hM₂_supp : tsupport M₂ ⊆ Set.pi Set.univ fun _ => Set.Ioo (-Real.pi) Real.pi) :
    ∃ η : ℝ, 0 < η ∧ η < Real.pi / 2 ∧
      tsupport M₂ ⊆ Metric.closedBall (0 : Fin d → ℝ) (Real.pi - η) := by
  have hball : tsupport M₂ ⊆ Metric.ball (0 : Fin d → ℝ) Real.pi := by
    intro θ hθ
    rw [mem_ball_zero_iff, pi_norm_lt_iff Real.pi_pos]
    intro j
    rw [Real.norm_eq_abs, abs_lt]
    exact hM₂_supp hθ j (Set.mem_univ j)
  by_cases hempty : (tsupport M₂).Nonempty
  · have hcomp : IsCompact (tsupport M₂) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin d → ℝ) Real.pi)
        (isClosed_tsupport M₂) (hball.trans Metric.ball_subset_closedBall)
    obtain ⟨θ₀, hθ₀, hmax⟩ := hcomp.exists_isMaxOn hempty continuous_norm.continuousOn
    have hlt : ‖θ₀‖ < Real.pi := mem_ball_zero_iff.1 (hball hθ₀)
    refine ⟨min ((Real.pi - ‖θ₀‖) / 2) (Real.pi / 4), lt_min (by linarith) (by positivity),
      (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun θ hθ => ?_⟩
    rw [mem_closedBall_zero_iff]
    have hle : ‖θ‖ ≤ ‖θ₀‖ := hmax hθ
    have hη : min ((Real.pi - ‖θ₀‖) / 2) (Real.pi / 4) ≤ (Real.pi - ‖θ₀‖) / 2 := min_le_left _ _
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine ⟨Real.pi / 4, by positivity, by linarith [Real.pi_pos], ?_⟩
    simp [hempty]

/-- **Proposition 4.1 (Step 4), abstract Fourier-coefficient decay**: for `d ≥ 2` and
`M = M₁ - M₂ : (Fin d → ℝ) → ℂ`, where `M₁` is `2π`-periodic in each coordinate and smooth away
from `2π ℤ^d`, `M₂` is smooth away from `0` with closed support inside `(-π, π)^d`, and
`‖Dᵃ M(θ)‖ ≤ C / ‖θ‖^{1+a}` for `a ≤ d` and `0 < ‖θ‖ ≤ δ`, the function `M` is integrable on
`fourierCube d` and its Fourier coefficients satisfy
`‖∫_{Q} e_k(θ) M(θ) dθ‖ ≤ C' / (1 + ‖toEuclidean k‖)^{d-1}` for every `k : Site d`. -/
theorem integrableOn_and_exists_norm_integral_fourierCube_phase_mul_le
    (hd : 2 ≤ d) {M₁ M₂ : (Fin d → ℝ) → ℂ}
    (hM₁_per : ∀ (θ : Fin d → ℝ) (l : Fin d),
      M₁ (Function.update θ l (θ l + 2 * Real.pi)) = M₁ θ)
    (hM₁_smooth : ∀ θ : Fin d → ℝ, (¬ ∀ j, ∃ n : ℤ, θ j = 2 * Real.pi * n) →
      ContDiffAt ℝ (⊤ : ℕ∞) M₁ θ)
    (hM₂_smooth : ∀ θ : Fin d → ℝ, θ ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) M₂ θ)
    (hM₂_supp : tsupport M₂ ⊆ Set.pi Set.univ fun _ => Set.Ioo (-Real.pi) Real.pi)
    {δ C : ℝ} (hδ : 0 < δ)
    (hbound : ∀ a ≤ d, ∀ θ : Fin d → ℝ, 0 < ‖θ‖ → ‖θ‖ ≤ δ →
      ‖iteratedFDeriv ℝ a (fun θ => M₁ θ - M₂ θ) θ‖ ≤ C / ‖θ‖ ^ (1 + a)) :
    IntegrableOn (fun θ => M₁ θ - M₂ θ) (fourierCube d) ∧
      ∃ C' ≥ 0, ∀ k : Site d,
        ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * (M₁ θ - M₂ θ)‖ ≤
          C' / (1 + ‖toEuclidean k‖) ^ (d - 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Fin d → ℝ) := inferInstance
  let M : (Fin d → ℝ) → ℂ := fun θ => M₁ θ - M₂ θ
  have hM_smooth : ∀ θ ∈ closedFourierCube d, θ ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) M θ := by
    intro θ hθ hne
    exact (hM₁_smooth θ (not_mem_two_pi_int_of_mem_closedFourierCube_ne_zero hθ hne)).sub
      (hM₂_smooth θ hne)
  -- Step 1: Integrability of `M` on `fourierCube d`.
  have hC_nn : 0 ≤ C := by
    let θ₀ : Fin d → ℝ := fun _ => δ
    have hnorm₀ : ‖θ₀‖ = δ := by
      simp [θ₀, abs_of_pos hδ]
    have hb0 := hbound 0 (Nat.zero_le d) θ₀ (by rwa [hnorm₀]) (by rw [hnorm₀])
    have h0 : 0 ≤ C / δ ^ (1 + 0) := (norm_nonneg _).trans (by rwa [hnorm₀] at hb0)
    have hpos : 0 < δ ^ (1 + 0) := by positivity
    exact (div_nonneg_iff.1 h0).resolve_right (fun h => not_le.2 hpos h.2) |>.1
  have hM_int : IntegrableOn M (fourierCube d) := by
    let Q₁ : Set (Fin d → ℝ) := fourierCube d ∩ Metric.closedBall 0 δ
    let Q₂ : Set (Fin d → ℝ) := fourierCube d \ Metric.closedBall 0 δ
    have hQ_eq : fourierCube d = Q₁ ∪ Q₂ := (Set.inter_union_sdiff _ _).symm
    have hM_int₁ : IntegrableOn M Q₁ := by
      have hdom : IntegrableOn (fun θ : Fin d → ℝ => C * ‖θ‖⁻¹) Q₁ :=
        IntegrableOn.mono_set ((integrableOn_inv_norm_closedBall hd δ).const_mul C)
          Set.inter_subset_right
      have haesm : AEStronglyMeasurable M (volume.restrict Q₁) := by
        have hcont : ContinuousOn M (Q₁ \ {0}) := fun θ hθ =>
          (hM_smooth θ (fourierCube_subset_closedFourierCube hθ.1.1) hθ.2).continuousAt.continuousWithinAt
        have h1 : AEStronglyMeasurable M (volume.restrict (Q₁ \ {0})) :=
          hcont.aestronglyMeasurable
            ((measurableSet_fourierCube.inter measurableSet_closedBall).diff (measurableSet_singleton 0))
        have hres : volume.restrict (Q₁ \ {0}) = volume.restrict Q₁ := by
          refine Measure.restrict_congr_set ?_
          exact (ae_eq_set.2 ⟨measure_mono_null (Set.sdiff_subset_sdiff_left Set.sdiff_subset) (by simp),
            measure_mono_null (fun θ hθ => by
              simp only [Set.mem_sdiff, Set.mem_singleton_iff, not_and, Classical.not_not] at hθ
              exact Set.mem_singleton_iff.2 (hθ.2 hθ.1)) (measure_singleton 0)⟩)
        rwa [hres] at h1
      refine hdom.mono' haesm ?_
      have hne : ∀ᵐ θ : Fin d → ℝ ∂volume.restrict Q₁, θ ≠ 0 := by
        rw [ae_restrict_iff' (measurableSet_fourierCube.inter measurableSet_closedBall)]
        have h0 : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
        exact h0.mono fun _ h _ => h
      filter_upwards [ae_restrict_mem (measurableSet_fourierCube.inter measurableSet_closedBall),
        hne] with θ hθ hθ0
      have hpos : 0 < ‖θ‖ := norm_pos_iff.2 hθ0
      have hle : ‖θ‖ ≤ δ := mem_closedBall_zero_iff.1 hθ.2
      have hb := hbound 0 (Nat.zero_le d) θ hpos hle
      simpa [M, norm_iteratedFDeriv_zero, pow_one, div_eq_mul_inv] using hb
    have hM_int₂ : IntegrableOn M Q₂ := by
      let K : Set (Fin d → ℝ) := closedFourierCube d \ Metric.ball 0 δ
      have hK_comp : IsCompact K := isCompact_closedFourierCube.diff Metric.isOpen_ball
      have hK_cont : ContinuousOn M K := by
        intro θ hθ
        have hne : θ ≠ 0 := by
          intro h0; subst h0
          exact hθ.2 (Metric.mem_ball_self hδ)
        exact (hM_smooth θ hθ.1 hne).continuousAt.continuousWithinAt
      exact (hK_cont.integrableOn_compact hK_comp).mono_set
        (Set.sdiff_subset_sdiff fourierCube_subset_closedFourierCube Metric.ball_subset_closedBall)
    rw [hQ_eq]
    exact hM_int₁.union hM_int₂
  refine ⟨hM_int, ?_⟩
  -- Step 2: Uniform constants independent of `k`.
  obtain ⟨η, hη_pos, hη_lt, hM₂_ball⟩ := exists_gap_tsupport_subset_openCube hM₂_supp
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_integral_fourierCube_inter_norm_le_inv_norm_le hd
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_integral_fourierCube_inter_norm_ge_inv_norm_pow_le hd
  let R₀ : ℝ := 2 * √(d : ℝ)
  have hR₀_pos : 0 < R₀ := by positivity
  have hR₀_ge_one : 1 ≤ R₀ := by
    have h1 : (1 : ℝ) ≤ √(d : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  -- Uniform bound `B_φ` on `‖iteratedFDeriv ℝ j (fourierDecayCutoff hd) z‖` for all `j ≤ d`, `z`.
  have hφ_bound : ∃ Bφ ≥ 0, ∀ j ≤ d, ∀ z : Fin d → ℝ,
      ‖iteratedFDeriv ℝ j (fourierDecayCutoff hd) z‖ ≤ Bφ := by
    have hex : ∀ j : Fin (d + 1), ∃ B ≥ 0, ∀ z : Fin d → ℝ,
        ‖iteratedFDeriv ℝ j.1 (fourierDecayCutoff hd) z‖ ≤ B := by
      intro j
      have hcont : Continuous (fun z : Fin d → ℝ =>
          ‖iteratedFDeriv ℝ j.1 (fourierDecayCutoff hd) z‖) :=
        ((contDiff_fourierDecayCutoff hd (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv
          (WithTop.coe_le_coe.2 le_top)).norm
      obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Fin d → ℝ) R₀).exists_bound_of_continuousOn
        hcont.continuousOn
      refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
      by_cases hz : ‖z‖ ≤ R₀
      · have h1 := hB z (mem_closedBall_zero_iff.2 hz)
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · push Not at hz
        have hev : fourierDecayCutoff hd =ᶠ[𝓝 z] (0 : (Fin d → ℝ) → ℂ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
          exact fourierDecayCutoff_eq_zero_of_norm_ge hd (le_of_lt hw)
        have h0 : iteratedFDeriv ℝ j.1 (fourierDecayCutoff hd) z = 0 := by
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j.1).self_of_nhds]
          simp
        rw [h0, norm_zero]
        exact le_max_right _ _
    choose B hB_nn hB_le using hex
    refine ⟨∑ j : Fin (d + 1), B j, Finset.sum_nonneg fun j _ => hB_nn j, fun j hj z => ?_⟩
    exact (hB_le ⟨j, Nat.lt_succ_of_le hj⟩ z).trans
      (Finset.single_le_sum (fun i _ => hB_nn i)
        (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (d + 1))))
  obtain ⟨Bφ, hBφ_nn, hBφ⟩ := hφ_bound
  -- Uniform bound `C_far` on `‖iteratedFDeriv ℝ d M θ‖` on `closedFourierCube d \ ball 0 δ`.
  let K_far : Set (Fin d → ℝ) := closedFourierCube d \ Metric.ball 0 δ
  have hK_far_comp : IsCompact K_far := isCompact_closedFourierCube.diff Metric.isOpen_ball
  have hK_far_cont : ContinuousOn (fun θ : Fin d → ℝ => ‖iteratedFDeriv ℝ d M θ‖) K_far := by
    intro θ hθ
    have hne : θ ≠ 0 := by
      intro h0; subst h0; exact hθ.2 (Metric.mem_ball_self hδ)
    have hsm : ContDiffAt ℝ (d : ℕ) M θ :=
      (hM_smooth θ hθ.1 hne).of_le (WithTop.coe_le_coe.2 le_top)
    exact (hsm.continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt
  obtain ⟨Cfar_raw, hCfar_raw⟩ := hK_far_comp.exists_bound_of_continuousOn hK_far_cont
  let C_far : ℝ := max Cfar_raw 0
  have hC_far_nn : 0 ≤ C_far := le_max_right _ _
  have hC_far : ∀ θ ∈ K_far, ‖iteratedFDeriv ℝ d M θ‖ ≤ C_far := by
    intro θ hθ
    have h1 := hCfar_raw θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  -- Threshold `r₀` for large `r = ‖toEuclidean k‖`.
  have hπη_pos : 0 < Real.pi - η := by linarith [Real.pi_pos]
  let r₀ : ℝ := max 1 (max (R₀ / δ) (R₀ / (Real.pi - η) + 1))
  have hr₀_ge_one : 1 ≤ r₀ := le_max_left _ _
  -- Combined constants for small and large `r`.
  let I₀ : ℝ := ∫ θ in fourierCube d, ‖M θ‖
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ => norm_nonneg _
  let C_small : ℝ := I₀ * (1 + r₀) ^ (d - 1)
  let C_A : ℝ := C * C₁ * R₀ ^ (d - 1)
  let A_phi : ℝ := max 1 (Bφ * R₀ ^ d)
  have hA_phi_nn : 0 ≤ A_phi := le_trans zero_le_one (le_max_left _ _)
  let C_near : ℝ := ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * (A_phi * C)
  have hC_near_nn : 0 ≤ C_near :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA_phi_nn hC_nn)
  let C_tot : ℝ := max C_near (C_far * Real.pi ^ (1 + d))
  have hC_tot_nn : 0 ≤ C_tot := le_trans hC_near_nn (le_max_left _ _)
  let C_B : ℝ := (√(d : ℝ)) ^ d * C_tot * C₂
  let C_large : ℝ := 2 ^ (d - 1) * (C_A + C_B)
  let C' : ℝ := max C_small C_large
  have hC'_nn : 0 ≤ C' := le_trans (mul_nonneg hI₀_nn (by positivity)) (le_max_left _ _)
  refine ⟨C', hC'_nn, fun k => ?_⟩
  set r : ℝ := ‖toEuclidean k‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  -- Case 1: `r ≤ r₀` (bounded by the L¹ norm of `M` on `Q`).
  by_cases hsmall : r ≤ r₀
  · have hbound0 : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * M θ‖ ≤ I₀ := by
      refine norm_integral_le_of_norm_le hM_int.norm (Eventually.of_forall fun θ => ?_)
      rw [norm_mul, PeriodicGraph.norm_phase, one_mul]
    have hpow : (1 + r) ^ (d - 1) ≤ (1 + r₀) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
    have hpos : 0 < (1 + r) ^ (d - 1) := by positivity
    calc ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * M θ‖
        ≤ I₀ := hbound0
      _ = (I₀ * (1 + r) ^ (d - 1)) / (1 + r) ^ (d - 1) := by field_simp [hpos.ne']
      _ ≤ C_small / (1 + r) ^ (d - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hI₀_nn) hpos.le
      _ ≤ C' / (1 + r) ^ (d - 1) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hpos.le
  -- Case 2: `r > r₀` (cutoff at scale `1 / r` and `d`-fold integration by parts).
  push Not at hsmall
  have hr_pos : 0 < r := lt_of_lt_of_le (by linarith) hsmall.le
  have hr_ge_one : 1 ≤ r := (hr₀_ge_one.trans hsmall.le)
  have hR₀r_le_δ : R₀ / r ≤ δ := by
    have h1 : R₀ / δ < r := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hsmall
    rw [div_le_iff₀ hr_pos]
    have h2 := (div_lt_iff₀ hδ).1 h1
    linarith
  have hR₀r_lt_πη : R₀ / r < Real.pi - η := by
    have h1 : R₀ / (Real.pi - η) < r := by
      have : R₀ / (Real.pi - η) + 1 ≤ r₀ := (le_max_right _ _).trans (le_max_right _ _)
      linarith
    rw [div_lt_iff₀ hr_pos]
    have h2 := (div_lt_iff₀ hπη_pos).1 h1
    linarith
  let φr : (Fin d → ℝ) → ℂ := fun θ => fourierDecayCutoff hd (r • θ)
  let ψr : (Fin d → ℝ) → ℂ := fun θ => 1 - φr θ
  let F : (Fin d → ℝ) → ℂ := fun θ => ψr θ * M θ
  have hφr_cont : Continuous φr :=
    (contDiff_fourierDecayCutoff hd (n := 0)).continuous.comp (continuous_const_smul r)
  have hψr_cont : Continuous ψr := continuous_const.sub hφr_cont
  have hint_in : IntegrableOn (fun θ => PeriodicGraph.phase k θ * (φr θ * M θ)) (fourierCube d) := by
    refine hM_int.norm.mono' ?_ (Eventually.of_forall fun θ => ?_)
    · exact ((PeriodicGraph.continuous_phase k).aestronglyMeasurable.mul
        (hφr_cont.aestronglyMeasurable.mul hM_int.aestronglyMeasurable))
    · rw [norm_mul, PeriodicGraph.norm_phase, one_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_fourierDecayCutoff_le_one hd _)
  have hint_out : IntegrableOn (fun θ => PeriodicGraph.phase k θ * F θ) (fourierCube d) := by
    refine hM_int.norm.mono' ?_ (Eventually.of_forall fun θ => ?_)
    · exact ((PeriodicGraph.continuous_phase k).aestronglyMeasurable.mul
        (hψr_cont.aestronglyMeasurable.mul hM_int.aestronglyMeasurable))
    · simp only [F, ψr, norm_mul, PeriodicGraph.norm_phase, one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_one_sub_fourierDecayCutoff_le_one hd _)
  have hsplit : ∫ θ in fourierCube d, PeriodicGraph.phase k θ * M θ =
      (∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)) +
        ∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ := by
    rw [← integral_add hint_in hint_out]
    refine setIntegral_congr_fun measurableSet_fourierCube fun θ _ => ?_
    simp only [F, ψr]
    ring
  -- Part A: bound on the inner cutoff integral `φ(r θ) M(θ)`.
  have hPartA : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)‖ ≤
      C_A / r ^ (d - 1) := by
    let S_in : Set (Fin d → ℝ) := fourierCube d ∩ {θ : Fin d → ℝ | ‖θ‖ ≤ R₀ / r}
    have hS_in_meas : MeasurableSet S_in :=
      measurableSet_fourierCube.inter (isClosed_le continuous_norm continuous_const).measurableSet
    have hdom_in : IntegrableOn (S_in.indicator fun θ : Fin d → ℝ => C * ‖θ‖⁻¹)
        (fourierCube d) := by
      rw [integrableOn_indicator_iff hS_in_meas]
      have hsub : S_in ∩ fourierCube d ⊆ Metric.closedBall (0 : Fin d → ℝ) (R₀ / r) :=
        fun _ hθ => mem_closedBall_zero_iff.2 hθ.1.2
      exact IntegrableOn.mono_set ((integrableOn_inv_norm_closedBall hd (R₀ / r)).const_mul C) hsub
    have hle_dom : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)‖ ≤
        ∫ θ in fourierCube d, S_in.indicator (fun θ => C * ‖θ‖⁻¹) θ := by
      refine norm_integral_le_of_norm_le hdom_in ?_
      have hne : ∀ᵐ θ : Fin d → ℝ ∂volume.restrict (fourierCube d), θ ≠ 0 := by
        rw [ae_restrict_iff' measurableSet_fourierCube]
        have h0 : ∀ᵐ θ : Fin d → ℝ ∂volume, θ ≠ 0 := by rw [ae_iff]; simp [measure_singleton]
        exact h0.mono fun _ h _ => h
      filter_upwards [ae_restrict_mem measurableSet_fourierCube, hne] with θ hθQ hθ0
      by_cases hle : ‖θ‖ ≤ R₀ / r
      · have hmem : θ ∈ S_in := ⟨hθQ, hle⟩
        rw [Set.indicator_of_mem hmem, norm_mul, PeriodicGraph.norm_phase, one_mul, norm_mul]
        have hM_le : ‖M θ‖ ≤ C * ‖θ‖⁻¹ := by
          have hb := hbound 0 (Nat.zero_le d) θ (norm_pos_iff.2 hθ0) (hle.trans hR₀r_le_δ)
          simpa [M, norm_iteratedFDeriv_zero, pow_one, div_eq_mul_inv] using hb
        exact (mul_le_of_le_one_left (norm_nonneg _) (norm_fourierDecayCutoff_le_one hd _)).trans
          hM_le
      · push Not at hle
        have hnot : θ ∉ S_in := fun h => not_le.2 hle h.2
        have hnorm_smul : R₀ ≤ ‖r • θ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact ((div_lt_iff₀ hr_pos).1 hle).le |> fun h => by linarith
        have hzero : φr θ = 0 := fourierDecayCutoff_eq_zero_of_norm_ge hd hnorm_smul
        simp [Set.indicator_of_notMem hnot, hzero]
    have hinter : fourierCube d ∩ S_in = S_in := Set.inter_eq_right.2 Set.inter_subset_left
    rw [setIntegral_indicator hS_in_meas, hinter, integral_const_mul] at hle_dom
    have hrad := hC₁ (R₀ / r) (div_pos hR₀_pos hr_pos)
    calc ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)‖
        ≤ C * ∫ θ in S_in, ‖θ‖⁻¹ := hle_dom
      _ ≤ C * (C₁ * (R₀ / r) ^ (d - 1)) := mul_le_mul_of_nonneg_left hrad hC_nn
      _ = C_A / r ^ (d - 1) := by
          simp only [C_A, div_pow]
          ring
  -- Part B: choose coordinate `l` with `|k l| ≥ r / √d` and integrate by parts `d` times.
  have hne_fin : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨l, -, hl_max⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => |(k j : ℝ)|) hne_fin
  have hkl_ge : r / √(d : ℝ) ≤ |(k l : ℝ)| := by
    have hr_sq : r ^ 2 ≤ (d : ℝ) * |(k l : ℝ)| ^ 2 := by
      have hsq_eq : r ^ 2 = ∑ j : Fin d, (k j : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [toEuclidean_apply, Real.norm_eq_abs, sq_abs]
      rw [hsq_eq]
      calc ∑ j : Fin d, (k j : ℝ) ^ 2
          ≤ ∑ _j : Fin d, |(k l : ℝ)| ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [← sq_abs (k j : ℝ)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hl_max j (Finset.mem_univ j)) 2
        _ = (d : ℝ) * |(k l : ℝ)| ^ 2 := by simp
    have hsqrt : r ≤ √(d : ℝ) * |(k l : ℝ)| := by
      have h1 := Real.sqrt_le_sqrt hr_sq
      rw [Real.sqrt_sq hr_nn, Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (abs_nonneg _)] at h1
      exact h1
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  have hkl_pos : 0 < |(k l : ℝ)| := lt_of_lt_of_le (div_pos hr_pos (by positivity)) hkl_ge
  -- Smoothness and boundary periodicity of `F = ψr * M` on `closedFourierCube d`.
  have hF_smooth : ∀ θ ∈ closedFourierCube d, ContDiffAt ℝ d F θ := by
    intro θ hθ
    by_cases h0 : ‖θ‖ < 1 / r
    · have hev : F =ᶠ[𝓝 θ] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h0] with y hy
        have hle1 : ‖r • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact ((lt_div_iff₀ hr_pos).1 hy).le |> fun h => by linarith
        simp [F, ψr, φr, fourierDecayCutoff_eq_one_of_norm_le_one hd hle1]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at h0
      have hne : θ ≠ 0 := by
        intro h; subst h; rw [norm_zero] at h0; linarith [div_pos zero_lt_one hr_pos]
      have hψ_sm : ContDiffAt ℝ d ψr θ :=
        (contDiff_const.sub ((contDiff_fourierDecayCutoff hd (n := d)).comp
          (contDiff_const_smul r))).contDiffAt
      exact hψ_sm.mul ((hM_smooth θ hθ hne).of_le (WithTop.coe_le_coe.2 le_top))
  have hF_per : ∀ θ ∈ closedFourierCube d,
      (fun ψ => F (Function.update ψ l (ψ l + 2 * Real.pi))) =ᶠ[𝓝 (Function.update θ l (-Real.pi))]
        F := by
    intro θ _
    let V : Set (Fin d → ℝ) := {y : Fin d → ℝ | |y l - (-Real.pi)| < η}
    have hV_open : IsOpen V :=
      isOpen_lt ((continuous_apply l).sub continuous_const).abs continuous_const
    have hV_mem : Function.update θ l (-Real.pi) ∈ V := by
      simp [V, hη_pos]
    filter_upwards [hV_open.mem_nhds hV_mem] with y hy
    have hy_abs : |y l - (-Real.pi)| < η := hy
    have hyl_lt : y l < -(Real.pi - η) := by linarith [(abs_lt.1 hy_abs).2]
    have hyl_gt : -Real.pi - η < y l := by linarith [(abs_lt.1 hy_abs).1]
    have hy_norm : Real.pi - η < ‖y‖ := by
      have h1 : Real.pi - η < |y l| := by
        rw [abs_of_neg (by linarith)]
        linarith
      exact h1.trans_le (norm_le_pi_norm y l)
    let y' : Fin d → ℝ := Function.update y l (y l + 2 * Real.pi)
    have hy'_norm : Real.pi - η < ‖y'‖ := by
      have h1 : Real.pi - η < y' l := by simp only [y', Function.update_self]; linarith
      have h2 : Real.pi - η < |y' l| := h1.trans_le (le_abs_self _)
      exact h2.trans_le (norm_le_pi_norm y' l)
    have hφy : φr y = 0 := fourierDecayCutoff_eq_zero_of_norm_ge hd (by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 : R₀ / r < ‖y‖ := hR₀r_lt_πη.trans hy_norm
      linarith [(div_lt_iff₀ hr_pos).1 h1])
    have hφy' : φr y' = 0 := fourierDecayCutoff_eq_zero_of_norm_ge hd (by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      have h1 : R₀ / r < ‖y'‖ := hR₀r_lt_πη.trans hy'_norm
      linarith [(div_lt_iff₀ hr_pos).1 h1])
    have hM₂y : M₂ y = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      not_le.2 hy_norm (mem_closedBall_zero_iff.1 (hM₂_ball h))
    have hM₂y' : M₂ y' = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      not_le.2 hy'_norm (mem_closedBall_zero_iff.1 (hM₂_ball h))
    change F y' = F y
    simp only [F, ψr, M, hφy, hφy', hM₂y, hM₂y', sub_zero, one_mul, y', hM₁_per]
  -- Apply `d`-fold integration by parts.
  have hibp := integral_fourierCube_phase_mul_iteratedCoordDeriv k l d hF_smooth hF_per
  -- Pointwise bound on `‖iteratedCoordDeriv l d F θ‖` on `fourierCube d`.
  let S_out : Set (Fin d → ℝ) := fourierCube d ∩ {θ : Fin d → ℝ | 1 / r ≤ ‖θ‖}
  have hS_out_meas : MeasurableSet S_out :=
    measurableSet_fourierCube.inter (isClosed_le continuous_const continuous_norm).measurableSet
  have hdom_out : IntegrableOn
      (S_out.indicator fun θ : Fin d → ℝ => C_tot * (‖θ‖ ^ (1 + d))⁻¹) (fourierCube d) := by
    rw [integrableOn_indicator_iff hS_out_meas]
    have hsub : S_out ∩ fourierCube d ⊆ {θ : Fin d → ℝ | 1 / r ≤ ‖θ‖} :=
      fun _ hθ => hθ.1.2
    exact IntegrableOn.mono_set
      ((integrableOn_inv_norm_pow_ge hd (div_pos zero_lt_one hr_pos)).const_mul C_tot) hsub
  have hpt_out : ∀ θ ∈ fourierCube d,
      ‖PeriodicGraph.phase k θ * iteratedCoordDeriv l d F θ‖ ≤
        S_out.indicator (fun θ => C_tot * (‖θ‖ ^ (1 + d))⁻¹) θ := by
    intro θ hθQ
    rw [norm_mul, PeriodicGraph.norm_phase, one_mul]
    by_cases hlt : ‖θ‖ < 1 / r
    · have hnot : θ ∉ S_out := fun h => not_le.2 hlt h.2
      have hev : F =ᶠ[𝓝 θ] 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
        have hle1 : ‖r • y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          exact ((lt_div_iff₀ hr_pos).1 hy).le |> fun h => by linarith
        simp [F, ψr, φr, fourierDecayCutoff_eq_one_of_norm_le_one hd hle1]
      have h0 : iteratedCoordDeriv l d F θ = 0 := by
        rw [(eventuallyEq_iteratedCoordDeriv d hev).self_of_nhds, iteratedCoordDeriv_zero_fun]
      simp [Set.indicator_of_notMem hnot, h0]
    · push Not at hlt
      have hmem : θ ∈ S_out := ⟨hθQ, hlt⟩
      rw [Set.indicator_of_mem hmem]
      have hθ_pos : 0 < ‖θ‖ := lt_of_lt_of_le (div_pos zero_lt_one hr_pos) hlt
      have hθ_ne : θ ≠ 0 := norm_pos_iff.1 hθ_pos
      have hθ_closed : θ ∈ closedFourierCube d := fourierCube_subset_closedFourierCube hθQ
      by_cases hδ_le : ‖θ‖ ≤ δ
      · -- Near `0` (`1 / r ≤ ‖θ‖ ≤ δ`): use Leibniz rule.
        have hψ_sm : ContDiffAt ℝ d ψr θ :=
          (contDiff_const.sub ((contDiff_fourierDecayCutoff hd (n := d)).comp
            (contDiff_const_smul r))).contDiffAt
        have hM_sm : ContDiffAt ℝ d M θ :=
          (hM_smooth θ hθ_closed hθ_ne).of_le (WithTop.coe_le_coe.2 le_top)
        rw [show F = fun x => ψr x * M x from rfl, iteratedCoordDeriv_mul hψ_sm hM_sm]
        refine (norm_sum_le _ _).trans ?_
        have hterm_le : ∀ j ∈ Finset.range (d + 1),
            ‖(d.choose j : ℂ) * iteratedCoordDeriv l j ψr θ *
              iteratedCoordDeriv l (d - j) M θ‖ ≤
            ((d.choose j : ℝ) * (A_phi * C)) * (‖θ‖ ^ (1 + d))⁻¹ := by
          intro j hj
          have hjd : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
          have hM_j : ‖iteratedCoordDeriv l (d - j) M θ‖ ≤ C / ‖θ‖ ^ (1 + (d - j)) := by
            have hM_sm' : ContDiffAt ℝ (d - j : ℕ) M θ :=
              (hM_smooth θ hθ_closed hθ_ne).of_le (WithTop.coe_le_coe.2 le_top)
            exact (norm_iteratedCoordDeriv_le_norm_iteratedFDeriv hM_sm').trans
              (hbound (d - j) (Nat.sub_le d j) θ hθ_pos hδ_le)
          have hψ_j : ‖iteratedCoordDeriv l j ψr θ‖ ≤ A_phi / ‖θ‖ ^ j := by
            rcases Nat.eq_zero_or_pos j with rfl | hj_pos
            · simp only [iteratedCoordDeriv, pow_zero, div_one]
              exact (norm_one_sub_fourierDecayCutoff_le_one hd (r • θ)).trans (le_max_left _ _)
            · by_cases hbig : R₀ / r < ‖θ‖
              · have hev : ψr =ᶠ[𝓝 θ] fun _ => (1 : ℂ) := by
                  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hbig] with y hy
                  have hge : R₀ ≤ ‖r • y‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
                    linarith [(div_lt_iff₀ hr_pos).1 hy]
                  simp [ψr, φr, fourierDecayCutoff_eq_zero_of_norm_ge hd hge]
                have h0 : iteratedCoordDeriv l j ψr θ = 0 := by
                  rw [(eventuallyEq_iteratedCoordDeriv j hev).self_of_nhds,
                    iteratedCoordDeriv_const_of_pos l hj_pos]
                rw [h0, norm_zero]
                exact div_nonneg hA_phi_nn (pow_nonneg hθ_pos.le _)
              · push Not at hbig
                have hsub_eq : iteratedCoordDeriv l j ψr θ =
                    -(iteratedCoordDeriv l j φr θ) := by
                  have h1 : ContDiffAt ℝ j (fun _ : Fin d → ℝ => (1 : ℂ)) θ := contDiffAt_const
                  have h2 : ContDiffAt ℝ j φr θ :=
                    ((contDiff_fourierDecayCutoff hd (n := j)).comp
                      (contDiff_const_smul r)).contDiffAt
                  rw [show ψr = fun x => (1 : ℂ) - φr x from rfl,
                    iteratedCoordDeriv_sub h1 h2, iteratedCoordDeriv_const_of_pos l hj_pos,
                    zero_sub]
                rw [hsub_eq, norm_neg,
                  show φr = fun x => fourierDecayCutoff hd (r • x) from rfl,
                  iteratedCoordDeriv_comp_smul r (contDiff_fourierDecayCutoff hd (n := j)) θ,
                  norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
                have hφ_le : ‖iteratedCoordDeriv l j (fourierDecayCutoff hd) (r • θ)‖ ≤ Bφ :=
                  (norm_iteratedCoordDeriv_le_norm_iteratedFDeriv
                    (contDiff_fourierDecayCutoff hd (n := j)).contDiffAt).trans (hBφ j hjd _)
                have hr_le : r ≤ R₀ / ‖θ‖ := (le_div_iff₀ hθ_pos).2
                  (by linarith [(le_div_iff₀ hr_pos).1 hbig])
                have hR₀_pow : R₀ ^ j ≤ R₀ ^ d :=
                  pow_le_pow_right₀ hR₀_ge_one hjd
                calc r ^ j * ‖iteratedCoordDeriv l j (fourierDecayCutoff hd) (r • θ)‖
                    ≤ (R₀ / ‖θ‖) ^ j * Bφ :=
                      mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le j) hφ_le (norm_nonneg _)
                        (by positivity)
                  _ = (Bφ * R₀ ^ j) / ‖θ‖ ^ j := by rw [div_pow]; ring
                  _ ≤ (Bφ * R₀ ^ d) / ‖θ‖ ^ j :=
                      div_le_div_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hR₀_pow hBφ_nn) (pow_nonneg hθ_pos.le _)
                  _ ≤ A_phi / ‖θ‖ ^ j :=
                      div_le_div_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ_pos.le _)
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          have hmul : ‖iteratedCoordDeriv l j ψr θ‖ * ‖iteratedCoordDeriv l (d - j) M θ‖ ≤
              (A_phi / ‖θ‖ ^ j) * (C / ‖θ‖ ^ (1 + (d - j))) :=
            mul_le_mul hψ_j hM_j (norm_nonneg _) (div_nonneg hA_phi_nn (pow_nonneg hθ_pos.le _))
          have hexp : j + (1 + (d - j)) = 1 + d := by omega
          calc (d.choose j : ℝ) * ‖iteratedCoordDeriv l j ψr θ‖ *
                ‖iteratedCoordDeriv l (d - j) M θ‖
              = (d.choose j : ℝ) * (‖iteratedCoordDeriv l j ψr θ‖ *
                  ‖iteratedCoordDeriv l (d - j) M θ‖) := by ring
            _ ≤ (d.choose j : ℝ) * ((A_phi / ‖θ‖ ^ j) * (C / ‖θ‖ ^ (1 + (d - j)))) :=
                mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
            _ = ((d.choose j : ℝ) * (A_phi * C)) * (‖θ‖ ^ (1 + d))⁻¹ := by
                rw [div_mul_div_comm, ← pow_add, hexp, div_eq_mul_inv]
                ring
        calc ∑ j ∈ Finset.range (d + 1),
              ‖(d.choose j : ℂ) * iteratedCoordDeriv l j ψr θ *
                iteratedCoordDeriv l (d - j) M θ‖
            ≤ ∑ j ∈ Finset.range (d + 1), ((d.choose j : ℝ) * (A_phi * C)) * (‖θ‖ ^ (1 + d))⁻¹ :=
              Finset.sum_le_sum hterm_le
          _ = C_near * (‖θ‖ ^ (1 + d))⁻¹ := by rw [← Finset.sum_mul]
          _ ≤ C_tot * (‖θ‖ ^ (1 + d))⁻¹ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      · -- Away from `0` (`δ < ‖θ‖`): `F = M` locally and `‖D^d M‖ ≤ C_far` on `K_far`.
        push Not at hδ_le
        have hbig : R₀ / r < ‖θ‖ := lt_of_le_of_lt hR₀r_le_δ hδ_le
        have hev : F =ᶠ[𝓝 θ] M := by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hbig] with y hy
          have hge : R₀ ≤ ‖r • y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
            linarith [(div_lt_iff₀ hr_pos).1 hy]
          simp [F, ψr, φr, fourierDecayCutoff_eq_zero_of_norm_ge hd hge]
        rw [(eventuallyEq_iteratedCoordDeriv d hev).self_of_nhds]
        have hθ_K : θ ∈ K_far := ⟨hθ_closed, by rw [mem_ball_zero_iff]; linarith⟩
        have hM_sm : ContDiffAt ℝ d M θ :=
          (hM_smooth θ hθ_closed hθ_ne).of_le (WithTop.coe_le_coe.2 le_top)
        have hle_far : ‖iteratedCoordDeriv l d M θ‖ ≤ C_far :=
          (norm_iteratedCoordDeriv_le_norm_iteratedFDeriv hM_sm).trans (hC_far θ hθ_K)
        have hθ_pi : ‖θ‖ ≤ Real.pi := by
          rw [← mem_closedBall_zero_iff, ← closedFourierCube_eq_closedBall]
          exact hθ_closed
        have hpow_le : ‖θ‖ ^ (1 + d) ≤ Real.pi ^ (1 + d) :=
          pow_le_pow_left₀ hθ_pos.le hθ_pi _
        have h1 : C_far ≤ (C_far * Real.pi ^ (1 + d)) * (‖θ‖ ^ (1 + d))⁻¹ := by
          have hge1 : 1 ≤ Real.pi ^ (1 + d) * (‖θ‖ ^ (1 + d))⁻¹ := by
            rw [← div_eq_mul_inv]
            exact (one_le_div (pow_pos hθ_pos _)).2 hpow_le
          calc C_far = C_far * 1 := (mul_one C_far).symm
            _ ≤ C_far * (Real.pi ^ (1 + d) * (‖θ‖ ^ (1 + d))⁻¹) :=
                mul_le_mul_of_nonneg_left hge1 hC_far_nn
            _ = (C_far * Real.pi ^ (1 + d)) * (‖θ‖ ^ (1 + d))⁻¹ := by ring
        exact hle_far.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hnorm_ibp : |(k l : ℝ)| ^ d * ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ ≤
      C_tot * C₂ * r := by
    have hnorm_eq : ‖(-(Complex.I * (k l : ℂ))) ^ d *
        ∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ =
        |(k l : ℝ)| ^ d * ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ := by
      rw [norm_mul, norm_pow, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
    rw [← hnorm_eq, ← hibp]
    have hle1 : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * iteratedCoordDeriv l d F θ‖ ≤
        ∫ θ in fourierCube d, S_out.indicator (fun θ => C_tot * (‖θ‖ ^ (1 + d))⁻¹) θ :=
      norm_integral_le_of_norm_le hdom_out
        ((ae_restrict_mem measurableSet_fourierCube).mono hpt_out)
    have hinter : fourierCube d ∩ S_out = S_out := Set.inter_eq_right.2 Set.inter_subset_left
    rw [setIntegral_indicator hS_out_meas, hinter, integral_const_mul] at hle1
    have hrad := hC₂ (1 / r) (div_pos zero_lt_one hr_pos)
    calc ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * iteratedCoordDeriv l d F θ‖
        ≤ C_tot * ∫ θ in S_out, (‖θ‖ ^ (1 + d))⁻¹ := hle1
      _ ≤ C_tot * (C₂ / (1 / r)) := mul_le_mul_of_nonneg_left hrad hC_tot_nn
      _ = C_tot * C₂ * r := by field_simp [hr_pos.ne']
  have hPartB : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ ≤ C_B / r ^ (d - 1) := by
    have hpow_kl : (r / √(d : ℝ)) ^ d ≤ |(k l : ℝ)| ^ d :=
      pow_le_pow_left₀ (by positivity) hkl_ge d
    have hle1 : (r / √(d : ℝ)) ^ d * ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ ≤
        C_tot * C₂ * r :=
      (mul_le_mul_of_nonneg_right hpow_kl (norm_nonneg _)).trans hnorm_ibp
    have hsqrt_pos : 0 < (√(d : ℝ)) ^ d := by positivity
    have hrd_eq : r ^ d = r * r ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hsqrt_pos] at hle1
    rw [le_div_iff₀ (pow_pos hr_pos _)]
    have hle2 : r * (‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ * r ^ (d - 1)) ≤
        r * C_B := by
      have : r ^ d * ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ =
          r * (‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ * r ^ (d - 1)) := by
        rw [hrd_eq]; ring
      rw [← this]
      have : r * C_B = C_tot * C₂ * r * (√(d : ℝ)) ^ d := by simp only [C_B]; ring
      linarith
    exact le_of_mul_le_mul_left hle2 hr_pos
  -- Combine Parts A and B and pass from `r` to `1 + r`.
  have hcomb : ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * M θ‖ ≤
      (C_A + C_B) / r ^ (d - 1) := by
    rw [hsplit]
    calc ‖(∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)) +
            ∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖
        ≤ ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * (φr θ * M θ)‖ +
            ‖∫ θ in fourierCube d, PeriodicGraph.phase k θ * F θ‖ := norm_add_le _ _
      _ ≤ C_A / r ^ (d - 1) + C_B / r ^ (d - 1) := add_le_add hPartA hPartB
      _ = (C_A + C_B) / r ^ (d - 1) := (add_div _ _ _).symm
  have h1r : (1 + r) ^ (d - 1) ≤ (2 * r) ^ (d - 1) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
  have hAB_nn : 0 ≤ C_A + C_B := by
    have hA_nn : 0 ≤ C_A := mul_nonneg (mul_nonneg hC_nn hC₁_nn) (by positivity)
    have hB_nn : 0 ≤ C_B := mul_nonneg (mul_nonneg (by positivity) hC_tot_nn) hC₂_nn
    linarith
  have h2r : (C_A + C_B) / r ^ (d - 1) ≤ C_large / (1 + r) ^ (d - 1) := by
    rw [div_le_div_iff₀ (pow_pos hr_pos _) (by positivity)]
    have h1 : (C_A + C_B) * (1 + r) ^ (d - 1) ≤ (C_A + C_B) * (2 * r) ^ (d - 1) :=
      mul_le_mul_of_nonneg_left h1r hAB_nn
    calc (C_A + C_B) * (1 + r) ^ (d - 1)
        ≤ (C_A + C_B) * (2 * r) ^ (d - 1) := h1
      _ = C_large * r ^ (d - 1) := by simp only [C_large, mul_pow]; ring
  exact hcomb.trans (h2r.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

end RandomSandpile
