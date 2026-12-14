import SandpilePercolationBall.Lattice.Basic
import SandpilePercolationBall.Continuum.HarmonicEstimatesPolynomial
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Harmonic polynomials

The lifts of Section 2.1 of the proof (harmonic polynomials from the Green estimate) are indexed by
harmonic polynomials on `ℝ^d`. By the Liouville theorem with polynomial growth
(`HarmonicOnNhd.eq_taylorPoly_of_abs_le`), the harmonic polynomials of degree at most `j` are
exactly the functions harmonic on the whole space with `|P(X)| ≤ B (1 + |X|)^j`; we take this as
the definition (`harmonicPolys d j`), which makes the Taylor and Liouville estimates of
`Continuum/HarmonicEstimatesTaylor.lean` directly available.

The *homogeneous component* of degree `k` of `P` is `P_k(X) = (k!)⁻¹ D^k P(0)(X, …, X)`
(`homComponent k P`), the degree `k` term of the Taylor polynomial of `P` at the origin. The
homogeneous harmonic polynomials of degree `k` (`homHarmonicPolys d k`) are the harmonic functions
on the whole space with `P(t X) = t^k P(X)`.

## Main definitions

* `homComponent k P`: the homogeneous component `P_k`.
* `harmonicPolys d j`, `homHarmonicPolys d k`: the spaces above, as submodules of `ℝ^d → ℝ`.
* `homComponentLinearMap d j k`: `P ↦ P_k` as a linear map
  `harmonicPolys d j → homHarmonicPolys d k`.
* `polyNorm P = sup_{|X| ≤ 1} |P(X)|`.

## Main results

* `eq_sum_homComponent`: `P = ∑_{k ≤ j} P_k` for `P ∈ harmonicPolys d j`, where
  `P_k ∈ homHarmonicPolys d k` (`homComponent_mem_homHarmonicPolys`), and
  `homComponent_of_mem_homHarmonicPolys`: the components of `P ∈ homHarmonicPolys d k` are `P`
  itself in degree `k` and zero otherwise; so the decomposition is unique.
* `abs_le_polyNorm_mul_pow`: `|P(X)| ≤ ‖P‖ |X|^k` for `P ∈ homHarmonicPolys d k`; hence
  `|P(X)| ≤ ∑_k ‖P_k‖ |X|^k` (`abs_le_sum_polyNorm_mul_pow`), the upper half of the scaling
  `sup_{B_s} |P| ≍ ∑_k s^k ‖P_k‖`.
* `polyNorm_homComponent_le_of_abs_le`: if `P` is harmonic on `B_R` with `|P| ≤ B` there, then
  `‖P_k‖ ≤ (k!)⁻¹ C(d, k) B / R^k` (interior derivative estimates); this is the lower half of the
  scaling and the coefficient bound for Taylor polynomials.
* `abs_le_sum_pow_mul_polyNorm`, `sum_pow_mul_polyNorm_le`: the scaling
  `sup_{B_s} |P| ≍ ∑_{k ≤ j} s^k ‖P_k‖` for `P ∈ harmonicPolys d j`, with constants depending only
  on `d` and `j`.
* `harmonicPolys d j` and `homHarmonicPolys d k` are finite-dimensional, and every linear form on
  `homHarmonicPolys d k` is bounded by a multiple of `polyNorm` (`exists_abs_le_polyNorm`).
-/

open InnerProductSpace Set Metric Module

namespace SandpileBall

variable {d j k l : ℕ} {P Q W : Space d → ℝ}

/-! ### Homogeneous components -/

/-- The homogeneous component of degree `k` of `P` at the origin,
`P_k(X) = (k!)⁻¹ D^k P(0)(X, …, X)`: the degree `k` term of the Taylor polynomial of `P` at `0`. -/
noncomputable def homComponent (k : ℕ) (P : Space d → ℝ) (X : Space d) : ℝ :=
  ((Nat.factorial k : ℕ) : ℝ)⁻¹ * iteratedFDeriv ℝ k P 0 (fun _ => X)

/-- The Taylor polynomial at the origin is the sum of the homogeneous components. -/
theorem taylorPoly_zero_eq_sum_homComponent (W : Space d → ℝ) (j : ℕ) (X : Space d) :
    taylorPoly W 0 j X = ∑ k ∈ Finset.range (j + 1), homComponent k W X := by
  rw [taylorPoly_zero_center]
  rfl

/-- The homogeneous component of degree `k` is homogeneous of degree `k`. -/
theorem homComponent_smul_apply (k : ℕ) (P : Space d → ℝ) (t : ℝ) (X : Space d) :
    homComponent k P (t • X) = t ^ k * homComponent k P X := by
  have h : (iteratedFDeriv ℝ k P 0 fun _ => t • X) =
      (∏ _i : Fin k, t) • iteratedFDeriv ℝ k P 0 fun _ => X :=
    (iteratedFDeriv ℝ k P 0).map_smul_univ (fun _ => t) fun _ => X
  rw [homComponent, homComponent, h, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

theorem abs_homComponent_le (k : ℕ) (P : Space d → ℝ) (X : Space d) :
    |homComponent k P X| ≤
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖ * ‖X‖ ^ k := by
  rw [homComponent, abs_mul, abs_inv, Nat.abs_cast, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ k P 0).le_opNorm _).trans_eq ?_
  simp

theorem contDiff_homComponent (k : ℕ) (P : Space d → ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (homComponent k P) := by
  have hdiag : ContDiff ℝ n fun X : Space d => fun _ : Fin k => X :=
    contDiff_pi.2 fun _ => contDiff_id
  exact contDiff_const.mul ((iteratedFDeriv ℝ k P 0).contDiff.comp hdiag)

theorem continuous_homComponent (k : ℕ) (P : Space d → ℝ) : Continuous (homComponent k P) :=
  (contDiff_homComponent (n := 0) k P).continuous

/-- The homogeneous components of a function harmonic near the origin are harmonic: they are
differences of consecutive Taylor polynomials, which are harmonic. -/
theorem HarmonicAt.harmonicOnNhd_homComponent (hW : HarmonicAt W 0) (k : ℕ) :
    HarmonicOnNhd (homComponent k W) univ := by
  cases k with
  | zero =>
    have h : homComponent 0 W = taylorPoly W 0 0 := funext fun X => by
      rw [taylorPoly_zero_eq_sum_homComponent]
      simp
    rw [h]
    exact HarmonicAt.harmonicOnNhd_taylorPoly hW 0
  | succ k =>
    have h : homComponent (k + 1) W = taylorPoly W 0 (k + 1) - taylorPoly W 0 k := funext
      fun X => by
        simp [taylorPoly_zero_eq_sum_homComponent, Finset.sum_range_succ _ (k + 1)]
    rw [h]
    exact (HarmonicAt.harmonicOnNhd_taylorPoly hW _).sub (HarmonicAt.harmonicOnNhd_taylorPoly hW _)

/-- For `P` smooth and homogeneous of degree `k`, `D^l P(0)(X, …, X)` is `k! P(X)` if `l = k`
and zero otherwise: differentiate `t ↦ P(t X) = t^k P(X)` at `t = 0`. -/
theorem iteratedFDeriv_zero_apply_of_homogeneous (hP : ContDiff ℝ l P)
    (hhom : ∀ (t : ℝ) (X : Space d), P (t • X) = t ^ k * P X) (X : Space d) :
    iteratedFDeriv ℝ l P 0 (fun _ => X) =
      if l = k then ((Nat.factorial k : ℕ) : ℝ) * P X else 0 := by
  have h₁ := iteratedDeriv_comp_add_smul (W := P) isOpen_univ (x₀ := 0) (v := X) (m := l)
    hP.contDiffOn (t := 0) (mem_univ _) le_rfl
  simp only [zero_smul, add_zero, zero_add] at h₁
  rw [← h₁]
  have h₂ : (fun t : ℝ => P (t • X)) = fun t => P X * t ^ k :=
    funext fun t => by rw [hhom, mul_comm]
  have h₃ : iteratedDeriv l (fun t : ℝ => P X * t ^ k) 0 =
      P X * iteratedDeriv l (fun t : ℝ => t ^ k) 0 :=
    iteratedDeriv_const_mul (P X) (contDiff_id.pow k).contDiffAt
  rw [h₂, h₃, iteratedDeriv_fun_pow_zero]
  split_ifs <;> ring

/-- The homogeneous components of a smooth function homogeneous of degree `k`. -/
theorem homComponent_of_homogeneous (hP : ContDiff ℝ l P)
    (hhom : ∀ (t : ℝ) (X : Space d), P (t • X) = t ^ k * P X) :
    homComponent l P = if l = k then P else 0 := by
  funext X
  rw [homComponent, iteratedFDeriv_zero_apply_of_homogeneous hP hhom]
  split_ifs with h
  · subst h
    have : ((Nat.factorial l : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- The homogeneous components of a homogeneous component. -/
theorem homComponent_homComponent (k l : ℕ) (P : Space d → ℝ) :
    homComponent l (homComponent k P) = if l = k then homComponent k P else 0 :=
  homComponent_of_homogeneous (contDiff_homComponent k P) (homComponent_smul_apply k P)

theorem homComponent_add (hP : ContDiffAt ℝ k P 0) (hQ : ContDiffAt ℝ k Q 0) :
    homComponent k (P + Q) = homComponent k P + homComponent k Q := by
  funext X
  simp only [homComponent, Pi.add_apply, iteratedFDeriv_add_apply hP hQ, add_apply]
  ring

theorem homComponent_smul (hP : ContDiffAt ℝ k P 0) (c : ℝ) :
    homComponent k (c • P) = c • homComponent k P := by
  funext X
  simp only [homComponent, Pi.smul_apply, iteratedFDeriv_const_smul_apply hP, smul_apply,
    smul_eq_mul]
  ring

theorem homComponent_finsetSum {ι : Type*} (t : Finset ι) {f : ι → Space d → ℝ}
    (hf : ∀ i ∈ t, ContDiff ℝ k (f i)) :
    homComponent k (∑ i ∈ t, f i) = ∑ i ∈ t, homComponent k (f i) := by
  funext X
  have h : (∑ i ∈ t, f i) = fun Y => ∑ i ∈ t, f i Y := funext fun Y => Finset.sum_apply _ _ _
  simp only [homComponent, h, iteratedFDeriv_sum hf, Finset.sum_apply, sum_apply,
    Finset.mul_sum]

/-! ### The spaces of harmonic polynomials -/

/-- The harmonic polynomials of degree at most `j` on `ℝ^d`: the functions harmonic on the whole
space with `|P(X)| ≤ B (1 + |X|)^j` for some `B`. By the Liouville theorem these are the
polynomials of degree at most `j` with vanishing Laplacian (`eq_sum_homComponent`). -/
def harmonicPolys (d j : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {P | HarmonicOnNhd P univ ∧ ∃ B, ∀ X, |P X| ≤ B * (1 + ‖X‖) ^ j}
  add_mem' := by
    rintro P Q ⟨hP, B, hB⟩ ⟨hQ, B', hB'⟩
    refine ⟨hP.add hQ, B + B', fun X => ?_⟩
    calc |(P + Q) X| ≤ |P X| + |Q X| := abs_add_le _ _
      _ ≤ B * (1 + ‖X‖) ^ j + B' * (1 + ‖X‖) ^ j := add_le_add (hB X) (hB' X)
      _ = (B + B') * (1 + ‖X‖) ^ j := by ring
  zero_mem' := ⟨harmonicOnNhd_const (0 : ℝ), 0, fun X => by simp⟩
  smul_mem' := by
    rintro c P ⟨hP, B, hB⟩
    refine ⟨hP.const_smul, |c| * B, fun X => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB X) (abs_nonneg c)

/-- The homogeneous harmonic polynomials of degree `k` on `ℝ^d`: the functions harmonic on the
whole space with `P(t X) = t^k P(X)` for all real `t`. -/
def homHarmonicPolys (d k : ℕ) : Submodule ℝ (Space d → ℝ) where
  carrier := {P | HarmonicOnNhd P univ ∧ ∀ (t : ℝ) (X : Space d), P (t • X) = t ^ k * P X}
  add_mem' := by
    rintro P Q ⟨hP, hPh⟩ ⟨hQ, hQh⟩
    exact ⟨hP.add hQ, fun t X => by simp only [Pi.add_apply, hPh, hQh]; ring⟩
  zero_mem' := ⟨harmonicOnNhd_const (0 : ℝ), fun t X => by simp⟩
  smul_mem' := by
    rintro c P ⟨hP, hPh⟩
    exact ⟨hP.const_smul, fun t X => by simp only [Pi.smul_apply, smul_eq_mul, hPh]; ring⟩

theorem mem_harmonicPolys :
    P ∈ harmonicPolys d j ↔ HarmonicOnNhd P univ ∧ ∃ B, ∀ X, |P X| ≤ B * (1 + ‖X‖) ^ j :=
  Iff.rfl

theorem mem_homHarmonicPolys : P ∈ homHarmonicPolys d k ↔
    HarmonicOnNhd P univ ∧ ∀ (t : ℝ) (X : Space d), P (t • X) = t ^ k * P X :=
  Iff.rfl

theorem contDiff_of_mem_harmonicPolys (hP : P ∈ harmonicPolys d j) {n : ℕ∞} :
    ContDiff ℝ n P :=
  HarmonicOnNhd.contDiff hP.1

theorem contDiff_of_mem_homHarmonicPolys (hP : P ∈ homHarmonicPolys d k) {n : ℕ∞} :
    ContDiff ℝ n P :=
  HarmonicOnNhd.contDiff hP.1

theorem homComponent_mem_homHarmonicPolys (hW : HarmonicAt W 0) (k : ℕ) :
    homComponent k W ∈ homHarmonicPolys d k :=
  ⟨HarmonicAt.harmonicOnNhd_homComponent hW k, homComponent_smul_apply k W⟩

/-- The homogeneous components of `P ∈ homHarmonicPolys d k`: `P` itself in degree `k`, zero in
the other degrees. -/
theorem homComponent_of_mem_homHarmonicPolys (hP : P ∈ homHarmonicPolys d k) (l : ℕ) :
    homComponent l P = if l = k then P else 0 :=
  homComponent_of_homogeneous (contDiff_of_mem_homHarmonicPolys hP (n := l)) hP.2

theorem homComponent_self_of_mem_homHarmonicPolys (hP : P ∈ homHarmonicPolys d k) :
    homComponent k P = P := by
  simp [homComponent_of_mem_homHarmonicPolys hP]

/-- A homogeneous harmonic polynomial of degree `k` grows like `|X|^k`. -/
theorem abs_le_of_mem_homHarmonicPolys (hP : P ∈ homHarmonicPolys d k) (X : Space d) :
    |P X| ≤ ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖ * ‖X‖ ^ k := by
  conv_lhs => rw [← homComponent_self_of_mem_homHarmonicPolys hP]
  exact abs_homComponent_le k P X

theorem homHarmonicPolys_le_harmonicPolys (hkj : k ≤ j) :
    homHarmonicPolys d k ≤ harmonicPolys d j := by
  intro P hP
  refine ⟨hP.1, ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖, fun X => ?_⟩
  refine (abs_le_of_mem_homHarmonicPolys hP X).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc ‖X‖ ^ k ≤ (1 + ‖X‖) ^ k := pow_le_pow_left₀ (norm_nonneg X) (by linarith) k
    _ ≤ (1 + ‖X‖) ^ j := pow_le_pow_right₀ (by linarith [norm_nonneg X]) hkj

/-- **Decomposition into homogeneous components.** A harmonic polynomial of degree at most `j` is
the sum of its homogeneous components of degree at most `j` (Liouville theorem). -/
theorem eq_sum_homComponent (hP : P ∈ harmonicPolys d j) (X : Space d) :
    P X = ∑ k ∈ Finset.range (j + 1), homComponent k P X := by
  obtain ⟨hPh, B, hB⟩ := hP
  rw [HarmonicOnNhd.eq_taylorPoly_of_abs_le hPh hB 0 X, taylorPoly_zero_eq_sum_homComponent]

theorem eq_sum_homComponent' (hP : P ∈ harmonicPolys d j) :
    P = ∑ k ∈ Finset.range (j + 1), homComponent k P :=
  funext fun X => by rw [eq_sum_homComponent hP X, Finset.sum_apply]

/-- A harmonic polynomial of degree at most `j` has no homogeneous components of degree `> j`. -/
theorem homComponent_eq_zero_of_lt (hP : P ∈ harmonicPolys d j) (hjk : j < k) :
    homComponent k P = 0 := by
  rw [eq_sum_homComponent' hP, homComponent_finsetSum _ fun l _ => contDiff_homComponent l P]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hkl : k ≠ l := by
    rintro rfl
    exact absurd (Finset.mem_range.1 hl) (by omega)
  simp [homComponent_homComponent, hkl]

theorem homComponent_mem_harmonicPolys (hP : P ∈ harmonicPolys d j) (k : ℕ) :
    homComponent k P ∈ harmonicPolys d j := by
  rcases le_or_gt k j with hkj | hjk
  · exact homHarmonicPolys_le_harmonicPolys hkj
      (homComponent_mem_homHarmonicPolys (hP.1 0 (mem_univ 0)) k)
  · rw [homComponent_eq_zero_of_lt hP hjk]
    exact (harmonicPolys d j).zero_mem

/-- `P ↦ P_k` as a linear map from the harmonic polynomials of degree at most `j` to the
homogeneous harmonic polynomials of degree `k`. -/
noncomputable def homComponentLinearMap (d j k : ℕ) :
    harmonicPolys d j →ₗ[ℝ] homHarmonicPolys d k where
  toFun P := ⟨homComponent k P, homComponent_mem_homHarmonicPolys (P.2.1 0 (mem_univ 0)) k⟩
  map_add' P Q := Subtype.ext <| homComponent_add
    (contDiff_of_mem_harmonicPolys P.2 (n := k)).contDiffAt
    (contDiff_of_mem_harmonicPolys Q.2 (n := k)).contDiffAt
  map_smul' c P := Subtype.ext <| homComponent_smul
    (contDiff_of_mem_harmonicPolys P.2 (n := k)).contDiffAt c

@[simp]
theorem coe_homComponentLinearMap (P : harmonicPolys d j) :
    (homComponentLinearMap d j k P : Space d → ℝ) = homComponent k P :=
  rfl

/-! ### The norm -/

/-- The norm `‖P‖ = sup_{|X| ≤ 1} |P(X)|` of a function on `ℝ^d` (for continuous `P` the maximum
of `|P|` on the closed unit ball). -/
noncomputable def polyNorm (P : Space d → ℝ) : ℝ :=
  ⨆ X : closedBall (0 : Space d) 1, |P X|

theorem polyNorm_nonneg (P : Space d → ℝ) : 0 ≤ polyNorm P :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem abs_le_polyNorm (hP : Continuous P) {X : Space d} (hX : ‖X‖ ≤ 1) :
    |P X| ≤ polyNorm P := by
  have hbdd : BddAbove (range fun Y : closedBall (0 : Space d) 1 => |P Y|) :=
    ((isCompact_closedBall (0 : Space d) 1).bddAbove_image
      (continuous_abs.comp hP).continuousOn).mono (by
        rintro _ ⟨Y, rfl⟩
        exact ⟨Y, Y.2, rfl⟩)
  exact le_ciSup (f := fun Y : closedBall (0 : Space d) 1 => |P Y|) hbdd
    ⟨X, mem_closedBall_zero_iff.2 hX⟩

theorem polyNorm_le {M : ℝ} (h : ∀ X : Space d, ‖X‖ ≤ 1 → |P X| ≤ M) : polyNorm P ≤ M := by
  have : Nonempty (closedBall (0 : Space d) 1) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
  exact ciSup_le fun X => h X (mem_closedBall_zero_iff.1 X.2)

/-- `|P(X)| ≤ ‖P‖ |X|^k` for a homogeneous harmonic polynomial of degree `k`. -/
theorem abs_le_polyNorm_mul_pow (hP : P ∈ homHarmonicPolys d k) (X : Space d) :
    |P X| ≤ polyNorm P * ‖X‖ ^ k := by
  have hc : Continuous P := (contDiff_of_mem_homHarmonicPolys hP (n := 0)).continuous
  rcases eq_or_ne X 0 with rfl | hX
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using abs_le_polyNorm hc (X := 0) (by simp)
    · have h0 : P 0 = 0 := by simpa [zero_pow hk.ne'] using hP.2 0 0
      simp [h0, zero_pow hk.ne']
  · have hX' : 0 < ‖X‖ := norm_pos_iff.2 hX
    have hXe : X = ‖X‖ • (‖X‖⁻¹ • X) := by rw [smul_smul, mul_inv_cancel₀ hX'.ne', one_smul]
    have hu : ‖‖X‖⁻¹ • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hX'.ne']
    rw [hXe, hP.2, abs_mul, abs_pow, abs_norm, ← hXe, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le_polyNorm hc hu) (by positivity)

/-- A homogeneous harmonic polynomial of norm zero vanishes. -/
theorem eq_zero_of_polyNorm_eq_zero (hP : P ∈ homHarmonicPolys d k) (h : polyNorm P = 0) :
    P = 0 :=
  funext fun X => abs_nonpos_iff.1 (by simpa [h] using abs_le_polyNorm_mul_pow hP X)

theorem polyNorm_homComponent_le (k : ℕ) (P : Space d → ℝ) :
    polyNorm (homComponent k P) ≤
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖ :=
  polyNorm_le fun X hX => (abs_homComponent_le k P X).trans <| by
    have : ‖X‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg X) hX
    calc ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖ * ‖X‖ ^ k
        ≤ ((Nat.factorial k : ℕ) : ℝ)⁻¹ * ‖iteratedFDeriv ℝ k P 0‖ * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := mul_one _

/-- **Coefficient bound.** If `P` is harmonic on `B_R` with `|P| ≤ B` there, then its
homogeneous component of degree `k` has norm at most `(k!)⁻¹ C(d, k) B / R^k`. -/
theorem polyNorm_homComponent_le_of_abs_le {R B : ℝ} (hR : 0 < R)
    (hP : HarmonicOnNhd P (ball 0 R)) (hB : ∀ Y ∈ ball (0 : Space d) R, |P Y| ≤ B) (k : ℕ) :
    polyNorm (homComponent k P) ≤
      ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * B / R ^ k := by
  have h := HarmonicOnNhd.norm_iteratedFDeriv_le hR hP hB k
  rw [finrank_euclideanSpace_fin] at h
  refine (polyNorm_homComponent_le k P).trans ?_
  rw [mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [mul_div_assoc] using h) (by positivity)

/-- `‖D^k P(0)‖ ≤ C(d, k) ‖P‖` for `P` harmonic on the whole space. -/
theorem norm_iteratedFDeriv_zero_le_polyNorm (hP : HarmonicOnNhd P univ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k P 0‖ ≤ harmonicDerivConst d k * polyNorm P := by
  have hc : Continuous P := (HarmonicOnNhd.contDiff (n := 0) hP).continuous
  have h := HarmonicOnNhd.norm_iteratedFDeriv_le (x := (0 : Space d)) one_pos
    (hP.mono (subset_univ _)) (fun Y hY => abs_le_polyNorm hc (by
      simpa using (mem_ball_zero_iff.1 hY).le)) k
  simpa [finrank_euclideanSpace_fin] using h

/-- `|P(X)| ≤ ∑_{k ≤ j} ‖P_k‖ |X|^k` for a harmonic polynomial of degree at most `j`. -/
theorem abs_le_sum_polyNorm_mul_pow (hP : P ∈ harmonicPolys d j) (X : Space d) :
    |P X| ≤ ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k P) * ‖X‖ ^ k := by
  rw [eq_sum_homComponent hP X]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  exact abs_le_polyNorm_mul_pow (homComponent_mem_homHarmonicPolys (hP.1 0 (mem_univ 0)) k) X

/-- **Scaling of the norm, upper bound.** On the ball of radius `s`,
`|P| ≤ ∑_{k ≤ j} s^k ‖P_k‖`. -/
theorem abs_le_sum_pow_mul_polyNorm (hP : P ∈ harmonicPolys d j) {s : ℝ} {X : Space d}
    (hX : ‖X‖ ≤ s) :
    |P X| ≤ ∑ k ∈ Finset.range (j + 1), s ^ k * polyNorm (homComponent k P) := by
  refine (abs_le_sum_polyNorm_mul_pow hP X).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg X) hX k) (polyNorm_nonneg _)

/-- **Scaling of the norm, lower bound.** If `|P| ≤ B` on the ball of radius `s > 0`, then
`∑_{k ≤ j} s^k ‖P_k‖ ≤ C_j B`, where `C_j = ∑_{k ≤ j} (k!)⁻¹ C(d, k)` only depends on `d` and
`j`. Together with `abs_le_sum_pow_mul_polyNorm`, `sup_{B_s} |P| ≍ ∑_{k ≤ j} s^k ‖P_k‖`. -/
theorem sum_pow_mul_polyNorm_le (hP : P ∈ harmonicPolys d j) {s B : ℝ} (hs : 0 < s)
    (hB : ∀ X ∈ ball (0 : Space d) s, |P X| ≤ B) :
    ∑ k ∈ Finset.range (j + 1), s ^ k * polyNorm (homComponent k P) ≤
      (∑ k ∈ Finset.range (j + 1), ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k) *
        B := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := polyNorm_homComponent_le_of_abs_le hs (hP.1.mono (subset_univ _)) hB k
  have hsk : 0 < s ^ k := pow_pos hs k
  calc s ^ k * polyNorm (homComponent k P)
      ≤ s ^ k * (((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * B / s ^ k) :=
        mul_le_mul_of_nonneg_left h hsk.le
    _ = ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * B := by
        field_simp

/-! ### Finite dimension -/

private theorem finiteDimensional_continuousMultilinearMap (d k : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => Space d) ℝ) :=
  Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear (R' := ℝ))
    ContinuousMultilinearMap.toMultilinearMap_injective

/-- The derivative of order `k` at the origin, as a linear map on homogeneous harmonic polynomials
of degree `k`. It is injective (`homJet_injective`). -/
private noncomputable def homJet (d k : ℕ) :
    homHarmonicPolys d k →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => Space d) ℝ where
  toFun P := iteratedFDeriv ℝ k (P : Space d → ℝ) 0
  map_add' P Q := by
    rw [Submodule.coe_add]
    exact iteratedFDeriv_add_apply (contDiff_of_mem_homHarmonicPolys P.2 (n := k)).contDiffAt
      (contDiff_of_mem_homHarmonicPolys Q.2 (n := k)).contDiffAt
  map_smul' c P := by
    rw [Submodule.coe_smul]
    exact iteratedFDeriv_const_smul_apply
      (contDiff_of_mem_homHarmonicPolys P.2 (n := k)).contDiffAt

private theorem homJet_injective : Function.Injective (homJet d k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  refine Subtype.ext ?_
  rw [← homComponent_self_of_mem_homHarmonicPolys P.2]
  funext X
  have h : iteratedFDeriv ℝ k (P : Space d → ℝ) 0 = 0 := hP
  simp [homComponent, h]

instance (d k : ℕ) : FiniteDimensional ℝ (homHarmonicPolys d k) :=
  have := finiteDimensional_continuousMultilinearMap d k
  Module.Finite.of_injective (homJet d k) homJet_injective

instance (d j : ℕ) : FiniteDimensional ℝ (harmonicPolys d j) := by
  refine Module.Finite.of_injective
    (LinearMap.pi fun k : Fin (j + 1) => homComponentLinearMap d j k) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  refine Subtype.ext (funext fun X => ?_)
  rw [eq_sum_homComponent P.2 X, Submodule.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have h := congrArg (fun f => ((f ⟨k, Finset.mem_range.1 hk⟩ : homHarmonicPolys d k) :
    Space d → ℝ) X) hP
  simpa using h

/-- Every linear form on the homogeneous harmonic polynomials of degree `k` is bounded by a
multiple of `polyNorm`. -/
theorem exists_abs_le_polyNorm (f : homHarmonicPolys d k →ₗ[ℝ] ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ P : homHarmonicPolys d k, |f P| ≤ C * polyNorm (P : Space d → ℝ) := by
  have := finiteDimensional_continuousMultilinearMap d k
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (homJet d k)
    (LinearMap.ker_eq_bot.2 homJet_injective)
  set g : ContinuousMultilinearMap ℝ (fun _ : Fin k => Space d) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (𝕜 := ℝ) (f.comp r)
  refine ⟨‖g‖ * harmonicDerivConst d k,
    mul_nonneg (norm_nonneg g) (harmonicDerivConst_nonneg d k), fun P => ?_⟩
  have h₁ : f P = g (homJet d k P) := by
    have : r (homJet d k P) = P := LinearMap.congr_fun hr P
    simp [g, this]
  rw [h₁, ← Real.norm_eq_abs, mul_assoc]
  refine (g.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg g))
  exact norm_iteratedFDeriv_zero_le_polyNorm P.2.1 k

end SandpileBall
