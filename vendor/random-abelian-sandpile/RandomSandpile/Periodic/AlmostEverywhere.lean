/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/AlmostEverywhere.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Statement
import RandomSandpile.Periodic.OneScale
import RandomSandpile.Periodic.SecondOrderAE


open SandpileBall

/-!
# Theorem 1.2: second-order expansions and the Hessian condition

This file proves the existence and basic properties of almost-everywhere second-order expansions
and the Hessian boundary condition for Theorem 1.2 (§7.5 of the note on periodic digraphs):

* Basic facts about `IsTwiceDifferentiableAt`: uniqueness of the Hessian, `C²` functions are twice
  differentiable with their Hessian matrix, closure under sums, differences, negation, local
  equality, and linear changes of variables (`comp_toEuclideanLin`, `comp_linearEquiv`, and a.e.
  transfer under linear equivalences).
* The Hessian condition of the first paragraph of §7.5: if `U` satisfies the quadratic tests
  (condition (ii) of Theorem 1.1) and is twice differentiable at `X ≠ 0` with Hessian `S`, then
  `S ∈ ∂Γ` when `U X > 0`.
* Existence of second-order expansions almost everywhere for `IsLimitPotential` (`d ≥ 2`).
* The zero set (second paragraph of §7.5): if `U ≥ 0` off `0`, then for almost every `X ≠ 0` with
  `U X = 0`, every symmetric Hessian `S` with `IsTwiceDifferentiableAt U X S` is `0`.

## Main results

* `IsTwiceDifferentiableAt.unique`, `IsTwiceDifferentiableAt.comp_sqrtEquiv`: the Hessian is
  unique, and it transforms as `Mᵀ S M` under `X = M Y`.
* `IsTwiceDifferentiableAt.mem_symBoundary_of_satisfiesQuadraticTests`: the Hessian condition.
* `IsLimitPotential.ae_exists_isTwiceDifferentiableAt`: a pair satisfying condition (i) is twice
  differentiable almost everywhere (PS13, Proposition 2.4, through
  `exists_ae_second_order_expansion`).
* `IsLimitPotential.ae_eq_zero_of_isTwiceDifferentiableAt`: the Hessian vanishes almost
  everywhere on the zero set.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Asymptotics
open scoped Matrix

variable {d : ℕ}

/-- Difference of two quadratic polynomials on `ℝ^d`. -/
theorem quadPolyOn_sub (S₁ S₂ : Matrix (Fin d) (Fin d) ℝ) (v₁ v₂ : Fin d → ℝ) (c₁ c₂ : ℝ)
    (Y : Space d) :
    quadPolyOn S₁ v₁ c₁ Y - quadPolyOn S₂ v₂ c₂ Y =
      quadPolyOn (S₁ - S₂) (v₁ - v₂) (c₁ - c₂) Y := by
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.sub_mulVec, dotProduct_sub,
    sub_dotProduct]
  ring

/-- Negation of a quadratic polynomial on `ℝ^d`. -/
theorem quadPolyOn_neg (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (c : ℝ) (Y : Space d) :
    -quadPolyOn S v c Y = quadPolyOn (-S) (-v) (-c) Y := by
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.neg_mulVec, dotProduct_neg, neg_dotProduct]
  ring

/-- Centering a quadratic polynomial with symmetric Hessian `S` at `X`. -/
theorem quadPolyOn_centered {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (v : Fin d → ℝ)
    (a : ℝ) (X Y : Space d) :
    quadPolyOn S v a Y =
      quadPolyOn S v a X + (S *ᵥ WithLp.ofLp X + v) ⬝ᵥ (WithLp.ofLp Y - WithLp.ofLp X) +
        PeriodicGraph.quadForm S (WithLp.ofLp Y - WithLp.ofLp X) := by
  set x := WithLp.ofLp X
  set y := WithLp.ofLp Y
  have hsym : x ⬝ᵥ S *ᵥ y = y ⬝ᵥ S *ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
  have hSx : (S *ᵥ x) ⬝ᵥ y = y ⬝ᵥ S *ᵥ x := dotProduct_comm _ _
  have hSxx : (S *ᵥ x) ⬝ᵥ x = x ⬝ᵥ S *ᵥ x := dotProduct_comm _ _
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    add_dotProduct, hsym, hSx, hSxx]
  ring

/-- Writing a centered quadratic polynomial with symmetric Hessian `S` as `quadPolyOn`. -/
theorem quadPolyOn_of_centered {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm) (w : Fin d → ℝ)
    (c : ℝ) (X Y : Space d) :
    c + w ⬝ᵥ (WithLp.ofLp Y - WithLp.ofLp X) +
        PeriodicGraph.quadForm S (WithLp.ofLp Y - WithLp.ofLp X) =
      quadPolyOn S (w - S *ᵥ WithLp.ofLp X)
        (c - w ⬝ᵥ WithLp.ofLp X + PeriodicGraph.quadForm S (WithLp.ofLp X)) Y := by
  have hsym : WithLp.ofLp X ⬝ᵥ S *ᵥ WithLp.ofLp Y = WithLp.ofLp Y ⬝ᵥ S *ᵥ WithLp.ofLp X := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
  have hSx : (S *ᵥ WithLp.ofLp X) ⬝ᵥ WithLp.ofLp Y = WithLp.ofLp Y ⬝ᵥ S *ᵥ WithLp.ofLp X :=
    dotProduct_comm _ _
  simp only [quadPolyOn, PeriodicGraph.quadForm, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct,
    hsym, hSx]
  ring

/-- Composition of a quadratic polynomial with a linear map `M.toEuclideanLin`. -/
theorem quadPolyOn_comp_toEuclideanLin (M S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) (a : ℝ)
    (Y : Space d) :
    quadPolyOn S v a (M.toEuclideanLin Y) = quadPolyOn (Mᵀ * S * M) (Mᵀ *ᵥ v) a Y := by
  have hMY : WithLp.ofLp (M.toEuclideanLin Y) = M *ᵥ WithLp.ofLp Y := rfl
  simp only [quadPolyOn, PeriodicGraph.quadForm, hMY]
  have hq : (M *ᵥ WithLp.ofLp Y) ⬝ᵥ S *ᵥ (M *ᵥ WithLp.ofLp Y) =
      WithLp.ofLp Y ⬝ᵥ (Mᵀ * S * M) *ᵥ WithLp.ofLp Y := by
    conv_lhs =>
      arg 1
      rw [← Matrix.vecMul_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hl : v ⬝ᵥ M *ᵥ WithLp.ofLp Y = (Mᵀ *ᵥ v) ⬝ᵥ WithLp.ofLp Y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hq, hl]

/-- The symmetric matrix associated with a continuous bilinear form on `Space d`. -/
noncomputable def symmMatrixOfBilinear (H : Space d →L[ℝ] Space d →L[ℝ] ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    (H (EuclideanSpace.basisFun (Fin d) ℝ i) (EuclideanSpace.basisFun (Fin d) ℝ j) +
      H (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ i)) / 2

theorem isSymm_symmMatrixOfBilinear (H : Space d →L[ℝ] Space d →L[ℝ] ℝ) :
    (symmMatrixOfBilinear H).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmMatrixOfBilinear, Matrix.of_apply, add_comm]

theorem quadForm_symmMatrixOfBilinear (H : Space d →L[ℝ] Space d →L[ℝ] ℝ) (Z : Space d) :
    PeriodicGraph.quadForm (symmMatrixOfBilinear H) (WithLp.ofLp Z) = H Z Z / 2 := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have hZ : Z = ∑ i : Fin d, WithLp.ofLp Z i • e i := by
    ext k
    simp [e, Pi.single_apply]
  have hHZZ' : H Z Z = ∑ i : Fin d, ∑ j : Fin d,
      WithLp.ofLp Z i * (WithLp.ofLp Z j * H (e j) (e i)) := by
    conv_lhs => rw [hZ]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hHZZ : H Z Z = ∑ i : Fin d, ∑ j : Fin d,
      WithLp.ofLp Z i * (WithLp.ofLp Z j * H (e i) (e j)) := by
    rw [hHZZ', Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hdot : WithLp.ofLp Z ⬝ᵥ symmMatrixOfBilinear H *ᵥ WithLp.ofLp Z = H Z Z := by
    have h1 : WithLp.ofLp Z ⬝ᵥ symmMatrixOfBilinear H *ᵥ WithLp.ofLp Z =
        (∑ i : Fin d, ∑ j : Fin d, WithLp.ofLp Z i * (WithLp.ofLp Z j * H (e i) (e j)) +
          ∑ i : Fin d, ∑ j : Fin d, WithLp.ofLp Z i * (WithLp.ofLp Z j * H (e j) (e i))) / 2 := by
      simp only [dotProduct, Matrix.mulVec, symmMatrixOfBilinear, Matrix.of_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1, ← hHZZ, ← hHZZ']
    ring
  rw [PeriodicGraph.quadForm, hdot]

/-- The Hessian matrix of `W` at `X` in the standard basis of `Space d`. -/
noncomputable def hessianMatrix (W : Space d → ℝ) (X : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    fderiv ℝ (fderiv ℝ W) X (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ j)

/-- A symmetric matrix whose quadratic form vanishes everywhere is zero. -/
theorem eq_zero_of_isSymm_of_quadForm_eq_zero {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (h0 : ∀ u : Fin d → ℝ, PeriodicGraph.quadForm S u = 0) : S = 0 := by
  have hdot : ∀ u : Fin d → ℝ, u ⬝ᵥ S *ᵥ u = 0 := fun u => by
    have h := h0 u
    simp only [PeriodicGraph.quadForm, div_eq_zero_iff, OfNat.ofNat_ne_zero, or_false] at h
    exact h
  have hbil : ∀ u v : Fin d → ℝ, u ⬝ᵥ S *ᵥ v = 0 := fun u v => by
    have h1 := hdot (u + v)
    have h2 := hdot u
    have h3 := hdot v
    have hsym : v ⬝ᵥ S *ᵥ u = u ⬝ᵥ S *ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, dotProduct_comm]
    simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsym] at h1
    linarith
  ext i j
  have h := hbil (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single, dotProduct_single] using h

/-- Almost-everywhere statements transfer under a linear equivalence of `Space d` (Theorem 1.2). -/
theorem ae_comp_linearEquiv {P : Space d → Prop} (L : Space d ≃ₗ[ℝ] Space d)
    (hP : ∀ᵐ X ∂volume, P X) : ∀ᵐ Y ∂volume, P (L Y) := by
  have hdet : LinearMap.det L.toLinearMap ≠ 0 := by
    have hunit : IsUnit (LinearMap.det L.toLinearMap) := by
      rw [← LinearEquiv.coe_det]
      exact Units.isUnit _
    exact hunit.ne_zero
  rw [ae_iff] at hP ⊢
  change volume (L.toLinearMap ⁻¹' {X | ¬P X}) = 0
  rw [Measure.addHaar_preimage_linearMap volume hdet, hP, mul_zero]

namespace IsTwiceDifferentiableAt

variable {U : Space d → ℝ} {X : Space d} {S : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {a : ℝ}

/-- A second-order expansion agrees with `U` up to `ε |Y - X|²` near `X`, for every `ε > 0`. -/
theorem eventually_abs_sub_le
    (h : (fun Y => U Y - quadPolyOn S v a Y) =o[𝓝 X] fun Y => ‖Y - X‖ ^ 2) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ Y in 𝓝 X, |U Y - quadPolyOn S v a Y| ≤ ε * ‖Y - X‖ ^ 2 := by
  filter_upwards [h.bound hε] with Y hY
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using hY

/-- A second-order expansion takes the value of `U` at `X`. -/
theorem apply_eq_of_isLittleO
    (h : (fun Y => U Y - quadPolyOn S v a Y) =o[𝓝 X] fun Y => ‖Y - X‖ ^ 2) :
    quadPolyOn S v a X = U X := by
  have h1 := (eventually_abs_sub_le h one_pos).self_of_nhds
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero, abs_nonpos_iff, sub_eq_zero] at h1
  exact h1.symm

/-- Twice differentiability depends only on the germ near `X` (Theorem 1.2). -/
theorem congr_eventuallyEq {V : Space d → ℝ} (h : IsTwiceDifferentiableAt U X S)
    (heq : V =ᶠ[𝓝 X] U) : IsTwiceDifferentiableAt V X S := by
  obtain ⟨hS, v, a, ho⟩ := h
  refine ⟨hS, v, a, ho.congr' ?_ EventuallyEq.rfl⟩
  filter_upwards [heq] with Y hY
  rw [hY]

/-- Negation preserves twice differentiability and negates the Hessian (Theorem 1.2). -/
theorem neg (h : IsTwiceDifferentiableAt U X S) :
    IsTwiceDifferentiableAt (fun Y => -U Y) X (-S) := by
  obtain ⟨hS, v, a, ho⟩ := h
  refine ⟨hS.neg, -v, -a, ?_⟩
  have hfun : (fun Y => -U Y - quadPolyOn (-S) (-v) (-a) Y) =
      fun Y => -(U Y - quadPolyOn S v a Y) := by
    funext Y
    rw [← quadPolyOn_neg]
    ring
  rw [hfun]
  exact ho.neg_left

/-- Sum of twice differentiable functions at `X` (Theorem 1.2). -/
theorem add {V : Space d → ℝ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsTwiceDifferentiableAt U X S) (hV : IsTwiceDifferentiableAt V X T) :
    IsTwiceDifferentiableAt (fun Y => U Y + V Y) X (S + T) := by
  obtain ⟨hS, v₁, a₁, ho₁⟩ := hU
  obtain ⟨hT, v₂, a₂, ho₂⟩ := hV
  refine ⟨hS.add hT, v₁ + v₂, a₁ + a₂, ?_⟩
  have hfun : (fun Y => U Y + V Y - quadPolyOn (S + T) (v₁ + v₂) (a₁ + a₂) Y) =
      fun Y => (U Y - quadPolyOn S v₁ a₁ Y) + (V Y - quadPolyOn T v₂ a₂ Y) := by
    funext Y
    rw [← quadPolyOn_add]
    ring
  rw [hfun]
  exact ho₁.add ho₂

/-- Difference of twice differentiable functions at `X` (Theorem 1.2). -/
theorem sub {V : Space d → ℝ} {T : Matrix (Fin d) (Fin d) ℝ}
    (hU : IsTwiceDifferentiableAt U X S) (hV : IsTwiceDifferentiableAt V X T) :
    IsTwiceDifferentiableAt (fun Y => U Y - V Y) X (S - T) := by
  obtain ⟨hS, v₁, a₁, ho₁⟩ := hU
  obtain ⟨hT, v₂, a₂, ho₂⟩ := hV
  refine ⟨hS.sub hT, v₁ - v₂, a₁ - a₂, ?_⟩
  have hfun : (fun Y => U Y - V Y - quadPolyOn (S - T) (v₁ - v₂) (a₁ - a₂) Y) =
      fun Y => (U Y - quadPolyOn S v₁ a₁ Y) - (V Y - quadPolyOn T v₂ a₂ Y) := by
    funext Y
    rw [← quadPolyOn_sub]
    ring
  rw [hfun]
  exact ho₁.sub ho₂

/-- **Uniqueness of the Hessian (Theorem 1.2).** If `U` is twice differentiable at `X` with
symmetric Hessians `S₁` and `S₂`, then `S₁ = S₂`. -/
theorem unique {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : IsTwiceDifferentiableAt U X S₁)
    (h₂ : IsTwiceDifferentiableAt U X S₂) : S₁ = S₂ := by
  have h0 : IsTwiceDifferentiableAt (fun _ : Space d => (0 : ℝ)) X (S₁ - S₂) := by
    have hsub := h₁.sub h₂
    simpa only [sub_self] using hsub
  obtain ⟨hS, v, a, ho⟩ := h0
  have hX0 : quadPolyOn (S₁ - S₂) v a X = 0 := apply_eq_of_isLittleO ho
  suffices hdiff : S₁ - S₂ = 0 from sub_eq_zero.1 hdiff
  refine eq_zero_of_isSymm_of_quadForm_eq_zero hS fun u => ?_
  set z : Space d := WithLp.toLp 2 u
  suffices hle : ∀ ε > 0, |PeriodicGraph.quadForm (S₁ - S₂) u| ≤ ε * ‖z‖ ^ 2 by
    by_contra hne
    have hpos : 0 < |PeriodicGraph.quadForm (S₁ - S₂) u| := abs_pos.2 hne
    have hz : ‖z‖ ≠ 0 := by
      intro hz0
      have hu0 : u = 0 := by
        have := norm_eq_zero.1 hz0
        simpa [z] using congrArg WithLp.ofLp this
      apply hne
      simp [PeriodicGraph.quadForm, hu0]
    have hε : 0 < |PeriodicGraph.quadForm (S₁ - S₂) u| / (2 * ‖z‖ ^ 2) := by positivity
    have h := hle _ hε
    have hcancel : |PeriodicGraph.quadForm (S₁ - S₂) u| / (2 * ‖z‖ ^ 2) * ‖z‖ ^ 2 =
        |PeriodicGraph.quadForm (S₁ - S₂) u| / 2 := by
      field_simp
    linarith
  intro ε hε
  have hbd := eventually_abs_sub_le ho hε
  have ht_pos : Tendsto (fun t : ℝ => X + t • z) (𝓝[>] 0) (𝓝 X) := by
    have hc : Continuous fun t : ℝ => X + t • z := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht_neg : Tendsto (fun t : ℝ => X + (-t) • z) (𝓝[>] 0) (𝓝 X) := by
    have hc : Continuous fun t : ℝ => X + (-t) • z := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2, htpos⟩ :=
    ((ht_pos.eventually hbd).and ((ht_neg.eventually hbd).and self_mem_nhdsWithin)).exists
  have hpos_t : 0 < t := Set.mem_Ioi.1 htpos
  have hp1 : quadPolyOn (S₁ - S₂) v a (X + t • z) =
      t * (((S₁ - S₂) *ᵥ WithLp.ofLp X + v) ⬝ᵥ u) +
        t ^ 2 * PeriodicGraph.quadForm (S₁ - S₂) u := by
    rw [quadPolyOn_centered hS v a X (X + t • z), hX0, zero_add]
    have hdiff : WithLp.ofLp (X + t • z) - WithLp.ofLp X = t • u := by
      ext i; simp [z]
    rw [hdiff]
    simp only [dotProduct_smul, smul_eq_mul, PeriodicGraph.quadForm, Matrix.mulVec_smul,
      smul_dotProduct]
    ring
  have hp2 : quadPolyOn (S₁ - S₂) v a (X + (-t) • z) =
      (-t) * (((S₁ - S₂) *ᵥ WithLp.ofLp X + v) ⬝ᵥ u) +
        t ^ 2 * PeriodicGraph.quadForm (S₁ - S₂) u := by
    rw [quadPolyOn_centered hS v a X (X + (-t) • z), hX0, zero_add]
    have hdiff : WithLp.ofLp (X + (-t) • z) - WithLp.ofLp X = (-t) • u := by
      ext i; simp [z]
    rw [hdiff]
    simp only [dotProduct_smul, smul_eq_mul, PeriodicGraph.quadForm, Matrix.mulVec_smul,
      smul_dotProduct]
    ring
  have h1 : |quadPolyOn (S₁ - S₂) v a (X + t • z)| ≤ ε * (t ^ 2 * ‖z‖ ^ 2) := by
    have hnorm : ‖X + t • z - X‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos_t.le, mul_pow]
    rw [hnorm] at ht1
    simpa [zero_sub, abs_neg] using ht1
  have h2 : |quadPolyOn (S₁ - S₂) v a (X + (-t) • z)| ≤ ε * (t ^ 2 * ‖z‖ ^ 2) := by
    have hnorm : ‖X + (-t) • z - X‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hpos_t, mul_pow]
    rw [hnorm] at ht2
    simpa [zero_sub, abs_neg] using ht2
  have hsum : 2 * t ^ 2 * PeriodicGraph.quadForm (S₁ - S₂) u =
      quadPolyOn (S₁ - S₂) v a (X + t • z) + quadPolyOn (S₁ - S₂) v a (X + (-t) • z) := by
    rw [hp1, hp2]; ring
  have hbound : 2 * t ^ 2 * |PeriodicGraph.quadForm (S₁ - S₂) u| ≤ 2 * t ^ 2 * (ε * ‖z‖ ^ 2) := by
    calc 2 * t ^ 2 * |PeriodicGraph.quadForm (S₁ - S₂) u|
        = |2 * t ^ 2 * PeriodicGraph.quadForm (S₁ - S₂) u| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * t ^ 2)]
      _ ≤ |quadPolyOn (S₁ - S₂) v a (X + t • z)| +
            |quadPolyOn (S₁ - S₂) v a (X + (-t) • z)| := by
          rw [hsum]; exact abs_add_le _ _
      _ ≤ ε * (t ^ 2 * ‖z‖ ^ 2) + ε * (t ^ 2 * ‖z‖ ^ 2) := add_le_add h1 h2
      _ = 2 * t ^ 2 * (ε * ‖z‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hbound (by positivity)

/-- Converting a bilinear second-order expansion
`U(Y) = c + ℓ(Y - X) + ½ H(Y - X, Y - X) + o(|Y - X|²)` into `IsTwiceDifferentiableAt` with the
symmetrized matrix of `H` (Theorem 1.2). -/
theorem of_bilinear_isLittleO {c : ℝ} {ℓ : Space d →L[ℝ] ℝ}
    {H : Space d →L[ℝ] Space d →L[ℝ] ℝ}
    (h : (fun Y => U Y - (c + ℓ (Y - X) + H (Y - X) (Y - X) / 2)) =o[𝓝 X]
      fun Y => ‖Y - X‖ ^ 2) :
    IsTwiceDifferentiableAt U X (symmMatrixOfBilinear H) := by
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  set S := symmMatrixOfBilinear H
  set w : Fin d → ℝ := fun i => ℓ (e i)
  have hS : S.IsSymm := isSymm_symmMatrixOfBilinear H
  refine ⟨hS, w - S *ᵥ WithLp.ofLp X,
    c - w ⬝ᵥ WithLp.ofLp X + PeriodicGraph.quadForm S (WithLp.ofLp X), ?_⟩
  have hpoly : ∀ Y, quadPolyOn S (w - S *ᵥ WithLp.ofLp X)
      (c - w ⬝ᵥ WithLp.ofLp X + PeriodicGraph.quadForm S (WithLp.ofLp X)) Y =
      c + ℓ (Y - X) + H (Y - X) (Y - X) / 2 := by
    intro Y
    rw [← quadPolyOn_of_centered hS w c X Y]
    have hZ : Y - X = ∑ i : Fin d, (WithLp.ofLp Y i - WithLp.ofLp X i) • e i := by
      ext k
      simp [e, Pi.single_apply]
    have hℓ : ℓ (Y - X) = w ⬝ᵥ (WithLp.ofLp Y - WithLp.ofLp X) := by
      conv_lhs => rw [hZ]
      rw [map_sum]
      simp only [map_smul, smul_eq_mul, dotProduct, w, Pi.sub_apply]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hH : PeriodicGraph.quadForm S (WithLp.ofLp Y - WithLp.ofLp X) =
        H (Y - X) (Y - X) / 2 := by
      simpa using quadForm_symmMatrixOfBilinear H (Y - X)
    rw [hℓ, hH]
  simpa only [hpoly] using h

/-- **Twice differentiability of `C²` functions (Theorem 1.2).** A function that is `C²` at `X` is
twice differentiable at `X` with its Hessian matrix `hessianMatrix W X`. -/
theorem of_contDiffAt_two {W : Space d → ℝ} (hW : ContDiffAt ℝ 2 W X) :
    IsTwiceDifferentiableAt W X (hessianMatrix W X) := by
  set H : Space d →L[ℝ] Space d →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ W) X
  have hHsymm : ∀ u v, H u v = H v u := fun u v => hW.isSymmSndFDerivAt (by simp) u v
  have hmat : symmMatrixOfBilinear H = hessianMatrix W X := by
    ext i j
    simp only [symmMatrixOfBilinear, hessianMatrix, Matrix.of_apply,
      hHsymm (EuclideanSpace.basisFun (Fin d) ℝ j) (EuclideanSpace.basisFun (Fin d) ℝ i)]
    ring
  rw [← hmat]
  refine of_bilinear_isLittleO (c := W X) (ℓ := fderiv ℝ W X) (H := H) ?_
  have hdiff : ∀ᶠ Z in 𝓝 X, DifferentiableAt ℝ W Z :=
    (hW.eventually (by simp : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))).mono fun Z hZ =>
      hZ.differentiableAt (by norm_num)
  have hW1 : DifferentiableAt ℝ (fderiv ℝ W) X :=
    (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hHo : (fun Z => fderiv ℝ W Z - fderiv ℝ W X - H (Z - X)) =o[𝓝 X] fun Z => Z - X :=
    hW1.hasFDerivAt.isLittleO
  set R : Space d → ℝ := fun Y => W Y - (W X + fderiv ℝ W X (Y - X) + H (Y - X) (Y - X) / 2)
  have hRX : R X = 0 := by simp [R]
  have hRderiv : ∀ Z, DifferentiableAt ℝ W Z →
      HasFDerivAt R (fderiv ℝ W Z - fderiv ℝ W X - H (Z - X)) Z := by
    intro Z hWZ
    have hQ : HasFDerivAt (fun Y => W X + fderiv ℝ W X (Y - X) + H (Y - X) (Y - X) / 2)
        (fderiv ℝ W X + H (Z - X)) Z := by
      have h1 := hasFDerivAt_quadratic (W X) (fderiv ℝ W X) hHsymm (Z - X)
      have h2 : HasFDerivAt (fun Y : Space d => Y - X) (ContinuousLinearMap.id ℝ (Space d)) Z :=
        (hasFDerivAt_id Z).sub_const X
      exact (h1.comp Z h2).congr_fderiv (ContinuousLinearMap.comp_id _)
    exact (hWZ.hasFDerivAt.fun_sub hQ).congr_fderiv (by rw [sub_add_eq_sub_sub])
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hHbd : ∀ᶠ Z in 𝓝 X, ‖fderiv ℝ W Z - fderiv ℝ W X - H (Z - X)‖ ≤ ε * ‖Z - X‖ :=
    hHo.bound hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hdiff.and hHbd)
  filter_upwards [Metric.ball_mem_nhds X hδ] with Y hY
  have hYdist : ‖Y - X‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hY
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (s := Metric.closedBall X ‖Y - X‖) (f := R)
    (f' := fun Z => fderiv ℝ W Z - fderiv ℝ W X - H (Z - X)) (C := ε * ‖Y - X‖)
    (x := X) (y := Y)
    (fun Z hZ => by
      have hZd : dist Z X < δ := (Metric.mem_closedBall.1 hZ).trans_lt hYdist
      exact (hRderiv Z (hball hZd).1).hasFDerivWithinAt)
    (fun Z hZ => by
      have hZle : ‖Z - X‖ ≤ ‖Y - X‖ := by rwa [Metric.mem_closedBall, dist_eq_norm] at hZ
      have hZd : dist Z X < δ := (Metric.mem_closedBall.1 hZ).trans_lt hYdist
      exact (hball hZd).2.trans (mul_le_mul_of_nonneg_left hZle hε.le))
    (convex_closedBall X ‖Y - X‖) (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [hRX, sub_zero] at hmvt
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  exact hmvt

/-- Linear change of variables for twice differentiability (Theorem 1.2): if `W` is twice
differentiable at `M Y` with Hessian `S`, then `W ∘ M` is twice differentiable at `Y` with
Hessian `Mᵀ S M`. -/
theorem comp_toEuclideanLin (M : Matrix (Fin d) (Fin d) ℝ) {W : Space d → ℝ} {Y : Space d}
    (h : IsTwiceDifferentiableAt W (M.toEuclideanLin Y) S) :
    IsTwiceDifferentiableAt (W ∘ M.toEuclideanLin) Y (Mᵀ * S * M) := by
  obtain ⟨hS, v, a, ho⟩ := h
  have hsymm : (Mᵀ * S * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hS.eq, Matrix.mul_assoc]
  refine ⟨hsymm, Mᵀ *ᵥ v, a, ?_⟩
  set T : Space d →L[ℝ] Space d := M.toEuclideanLin.toContinuousLinearMap
  have hTcomp : (fun Z => (W ∘ M.toEuclideanLin) Z - quadPolyOn (Mᵀ * S * M) (Mᵀ *ᵥ v) a Z) =
      fun Z => W (T Z) - quadPolyOn S v a (T Z) := by
    funext Z
    simp only [Function.comp_apply, quadPolyOn_comp_toEuclideanLin, T,
      LinearMap.coe_toContinuousLinearMap']
  rw [hTcomp]
  have hcomp : (fun Z => W (T Z) - quadPolyOn S v a (T Z)) =o[𝓝 Y] fun Z => ‖T Z - T Y‖ ^ 2 :=
    ho.comp_tendsto T.continuous.continuousAt
  have hbig : (fun Z => ‖T Z - T Y‖ ^ 2) =O[𝓝 Y] fun Z => ‖Z - Y‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound (‖T‖ ^ 2) (Eventually.of_forall fun Z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← map_sub]
    calc ‖T (Z - Y)‖ ^ 2 ≤ (‖T‖ * ‖Z - Y‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
      _ = ‖T‖ ^ 2 * ‖Z - Y‖ ^ 2 := mul_pow _ _ _
  exact hcomp.trans_isBigO hbig

/-- Linear change of variables for twice differentiability along a linear equivalence
`L : Space d ≃ₗ[ℝ] Space d` (Theorem 1.2). -/
theorem comp_linearEquiv (L : Space d ≃ₗ[ℝ] Space d) {W : Space d → ℝ} {Y : Space d}
    (h : IsTwiceDifferentiableAt W (L Y) S) :
    IsTwiceDifferentiableAt (W ∘ L) Y
      ((LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap)ᵀ * S *
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis L.toLinearMap) := by
  set e := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  set M := LinearMap.toMatrix e e L.toLinearMap
  have hML : ∀ Z : Space d, M.toEuclideanLin Z = L Z := by
    intro Z
    have hZ : Z = ∑ j : Fin d, WithLp.ofLp Z j • e j := by
      ext k
      simp [e, Pi.single_apply]
    ext i
    conv_rhs => rw [hZ]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, M, LinearMap.toMatrix_apply,
      map_sum, map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, e]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [EuclideanSpace.basisFun_repr, mul_comm]
  have hfun : W ∘ L = W ∘ M.toEuclideanLin := funext fun Z => congrArg W (hML Z).symm
  rw [hfun]
  exact comp_toEuclideanLin M (hML Y ▸ h)

/-- Change of variables for twice differentiability along `X = B^{1/2} Y` (Theorem 1.2):
if `W` is twice differentiable at `B^{1/2} Y` with Hessian `S`, then `W ∘ B^{1/2}` is twice
differentiable at `Y` with Hessian `B^{1/2} S B^{1/2}`. -/
theorem comp_sqrtEquiv {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {W : Space d → ℝ}
    {Y : Space d} (h : IsTwiceDifferentiableAt W (ellipticSqrtEquiv hB Y) S) :
    IsTwiceDifferentiableAt (W ∘ ellipticSqrtEquiv hB) Y
      (ellipticSqrt hB * S * ellipticSqrt hB) := by
  have h1 := comp_toEuclideanLin (ellipticSqrt hB) h
  rwa [(ellipticSqrt_isSymm hB).eq] at h1

/-- Almost-everywhere twice differentiability transfers under a linear equivalence (Theorem 1.2). -/
theorem ae_exists_comp_linearEquiv (L : Space d ≃ₗ[ℝ] Space d) {W : Space d → ℝ}
    (h : ∀ᵐ X ∂volume, ∃ S, IsTwiceDifferentiableAt W X S) :
    ∀ᵐ Y ∂volume, ∃ S, IsTwiceDifferentiableAt (W ∘ L) Y S := by
  filter_upwards [ae_comp_linearEquiv L h] with Y ⟨S, hS⟩
  exact ⟨_, hS.comp_linearEquiv L⟩

/-- Almost-everywhere twice differentiability of `W ∘ L` implies that of `W` for a linear
equivalence `L` (Theorem 1.2). -/
theorem ae_exists_of_comp_linearEquiv (L : Space d ≃ₗ[ℝ] Space d) {W : Space d → ℝ}
    (h : ∀ᵐ Y ∂volume, ∃ S, IsTwiceDifferentiableAt (W ∘ L) Y S) :
    ∀ᵐ X ∂volume, ∃ S, IsTwiceDifferentiableAt W X S := by
  have h1 := ae_exists_comp_linearEquiv L.symm h
  have hcomp : (W ∘ L) ∘ L.symm = W := funext fun X => by simp
  rwa [hcomp] at h1

theorem isSymm_add_smul_one (hS : S.IsSymm) (t : ℝ) :
    (S + t • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
  hS.add (Matrix.isSymm_one.smul t)

/-- The lower test at scale `ε` (Theorem 1.2): `S - 2 ε I ∈ Γ`. -/
theorem sub_smul_one_mem_of_satisfiesQuadraticTests {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hU : SatisfiesQuadraticTests Γ U) (hX : X ≠ 0) (h : IsTwiceDifferentiableAt U X S) {ε : ℝ}
    (hε : 0 < ε) : S + (-(2 * ε)) • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ Γ := by
  obtain ⟨hS, v, a, h⟩ := h
  have hP : ∀ Y, quadPolyOn S v a Y - ε * ‖Y - X‖ ^ 2 =
      quadPolyOn (S + (-(2 * ε)) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (v - fun i => -(2 * ε) * WithLp.ofLp X i) (a - ε * ‖X‖ ^ 2) Y := by
    intro Y
    rw [mul_norm_sub_sq_eq_quadPolyOn, quadPolyOn_sub, neg_smul, ← sub_eq_add_neg]
  refine (hU X hX _ (v - fun i => -(2 * ε) * WithLp.ofLp X i) (a - ε * ‖X‖ ^ 2)
    (isSymm_add_smul_one hS _)).1 ⟨?_, ?_⟩
  · rw [← hP, sub_self, norm_zero, apply_eq_of_isLittleO h]
    ring
  · filter_upwards [eventually_abs_sub_le h hε] with Y hY
    rw [← hP]
    linarith [(abs_le.1 hY).1]

/-- The upper test at scale `ε` (Theorem 1.2): `S + 2 ε I ∉ int Γ` when `U X > 0`. -/
theorem add_smul_one_notMem_of_satisfiesQuadraticTests {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hU : SatisfiesQuadraticTests Γ U) (hX : X ≠ 0) (hpos : 0 < U X)
    (h : IsTwiceDifferentiableAt U X S) {ε : ℝ} (hε : 0 < ε) :
    S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) ∉ symInterior Γ := by
  obtain ⟨hS, v, a, h⟩ := h
  have hP : ∀ Y, quadPolyOn S v a Y + ε * ‖Y - X‖ ^ 2 =
      quadPolyOn (S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ))
        (v + fun i => -(2 * ε) * WithLp.ofLp X i) (a + ε * ‖X‖ ^ 2) Y := by
    intro Y
    rw [mul_norm_sub_sq_eq_quadPolyOn, quadPolyOn_add]
  refine (hU X hX _ (v + fun i => -(2 * ε) * WithLp.ofLp X i) (a + ε * ‖X‖ ^ 2)
    (isSymm_add_smul_one hS _)).2 hpos ⟨?_, ?_⟩
  · rw [← hP, sub_self, norm_zero, apply_eq_of_isLittleO h]
    ring
  · filter_upwards [eventually_abs_sub_le h hε] with Y hY
    rw [← hP]
    linarith [(abs_le.1 hY).2]

/-- **Theorem 1.2, lower half of the Hessian condition.** If `U` satisfies the quadratic tests
and is twice differentiable at `X ≠ 0` with Hessian `S`, then `S ∈ closure Γ`. -/
theorem mem_closure_of_satisfiesQuadraticTests {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hU : SatisfiesQuadraticTests Γ U) (hX : X ≠ 0) (h : IsTwiceDifferentiableAt U X S) :
    S ∈ closure Γ := by
  have hlim : Tendsto (fun ε : ℝ => S + (-(2 * ε)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      (𝓝[>] 0) (𝓝 S) := by
    have hc : Continuous fun ε : ℝ => S + (-(2 * ε)) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε =>
    sub_smul_one_mem_of_satisfiesQuadraticTests hU hX h hε)

/-- **Theorem 1.2, upper half of the Hessian condition.** If `U` satisfies the quadratic tests
and is twice differentiable at `X ≠ 0` with Hessian `S`, and `U X > 0`, then `S ∉ int Γ`. -/
theorem notMem_symInterior_of_satisfiesQuadraticTests {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hU : SatisfiesQuadraticTests Γ U) (hX : X ≠ 0) (hpos : 0 < U X)
    (h : IsTwiceDifferentiableAt U X S) : S ∉ symInterior Γ := by
  rintro ⟨T, hT, rfl⟩
  let g : ℝ → {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} := fun ε =>
    ⟨T.1 + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ), isSymm_add_smul_one T.2 _⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have hg0 : g 0 = T := Subtype.ext (by simp [g])
  have hpre : g ⁻¹' interior {T : {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} | T.1 ∈ Γ} ∈
      𝓝 (0 : ℝ) :=
    hg.continuousAt.preimage_mem_nhds (by rw [hg0]; exact isOpen_interior.mem_nhds hT)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      g ε ∈ interior {T : {S : Matrix (Fin d) (Fin d) ℝ // S.IsSymm} | T.1 ∈ Γ} :=
    nhdsWithin_le_nhds hpre
  obtain ⟨ε, hεint, hε⟩ := (hev.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  exact add_smul_one_notMem_of_satisfiesQuadraticTests hU hX hpos h hε ⟨g ε, hεint, rfl⟩

/-- **Theorem 1.2, the Hessian condition.** If `U` satisfies the quadratic tests (condition (ii)
of Theorem 1.1) and is twice differentiable at `X ≠ 0` with Hessian `S`, and `U X > 0`, then
`S ∈ ∂Γ`. -/
theorem mem_symBoundary_of_satisfiesQuadraticTests {Γ : Set (Matrix (Fin d) (Fin d) ℝ)}
    (hU : SatisfiesQuadraticTests Γ U) (hX : X ≠ 0) (hpos : 0 < U X)
    (h : IsTwiceDifferentiableAt U X S) : S ∈ symBoundary Γ :=
  ⟨⟨h.1, mem_closure_of_satisfiesQuadraticTests hU hX h⟩,
    notMem_symInterior_of_satisfiesQuadraticTests hU hX hpos h⟩

end IsTwiceDifferentiableAt

/-! ### Existence of second-order expansions almost everywhere (Theorem 1.2) -/

/-- **Almost-everywhere twice differentiability of the elliptic Newtonian potential (Theorem 1.2).**
For `d ≥ 2`, a positive definite matrix `B`, and a bounded measurable compactly supported density
`f`, the elliptic Newtonian potential `Φ_B * f` is twice differentiable at almost every point. -/
theorem ae_exists_isTwiceDifferentiableAt_ellipticNewtonPotential (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {f : Space d → ℝ} (hf : Measurable f)
    (hfb : ∃ C, ∀ Y, |f Y| ≤ C) (hfc : HasCompactSupport f) :
    ∀ᵐ X ∂volume, ∃ S, IsTwiceDifferentiableAt (ellipticNewtonPotential hB f) X S := by
  obtain ⟨C, hC⟩ := hfb
  have hM0 : 0 ≤ max C 0 := le_max_right C 0
  have hfS : Measurable (f ∘ ellipticSqrtEquiv hB) :=
    hf.comp (ellipticSqrtCLE hB).continuous.measurable
  have hfbS : ∃ M, ∀ Y, |(f ∘ ellipticSqrtEquiv hB) Y| ≤ M :=
    ⟨max C 0, fun Y => (hC _).trans (le_max_left C 0)⟩
  have hfcS : HasCompactSupport (f ∘ ellipticSqrtEquiv hB) :=
    hfc.comp_homeomorph (ellipticSqrtCLE hB).toHomeomorph
  have hC1 : ContDiff ℝ 1 (newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB)) :=
    SandpileBall.contDiff_one_newtonPotential hd one_pos hfS hfbS hfcS
  have hweak : IsWeakLaplacianEqOn 1 (newtonPotential d 1 (f ∘ ellipticSqrtEquiv hB))
      (fun Y => -(f ∘ ellipticSqrtEquiv hB) Y) Set.univ := by
    have hw := isWeakEllipticEqOn_ellipticNewtonPotential hd hB hf ⟨C, hC⟩ hfc
    rw [isWeakEllipticEqOn_iff hB, ellipticNewtonPotential_comp_sqrtEquiv,
      Set.image_univ_of_surjective (ellipticSqrtEquiv hB).symm.surjective] at hw
    exact hw
  obtain ⟨H, -, -, -, hHae⟩ := SandpileBall.exists_ae_second_order_expansion (O := Set.univ) hd
    one_pos isOpen_univ hM0 hC1.contDiffOn hfS hweak
    (Eventually.of_forall fun Y _ => (hC _).trans (le_max_left C 0))
  have hcomp : ∀ᵐ Y ∂volume,
      ∃ S, IsTwiceDifferentiableAt (ellipticNewtonPotential hB f ∘ ellipticSqrtEquiv hB) Y S := by
    rw [ellipticNewtonPotential_comp_sqrtEquiv]
    filter_upwards [hHae] with Y hY
    exact ⟨symmMatrixOfBilinear (H Y), IsTwiceDifferentiableAt.of_bilinear_isLittleO (hY trivial)⟩
  exact IsTwiceDifferentiableAt.ae_exists_of_comp_linearEquiv (ellipticSqrtEquiv hB) hcomp

namespace IsLimitPotential

/-- **Theorem 1.2, existence of second-order expansions almost everywhere.** If `(U, f)` satisfies
condition (i) of Theorem 1.1 (`IsLimitPotential hB K U f`) with `d ≥ 2`, then `U` is twice
differentiable at almost every point `X ∈ ℝ^d`. -/
theorem ae_exists_isTwiceDifferentiableAt (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    {hB : B.PosDef} {K : ℝ} {U f : Space d → ℝ} (h : IsLimitPotential hB K U f) :
    ∀ᵐ X ∂volume, ∃ S, IsTwiceDifferentiableAt U X S := by
  have hne : ∀ᵐ X : Space d ∂volume, X ≠ 0 := by
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have : Nontrivial (Space d) := inferInstance
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  have hN := ae_exists_isTwiceDifferentiableAt_ellipticNewtonPotential hd hB h.1
    ⟨K, h.abs_density_le⟩ h.hasCompactSupport_density
  filter_upwards [hne, hN] with X hX ⟨S, hS⟩
  have hΦ : IsTwiceDifferentiableAt (ellipticFundamentalSolution hB) X
      (hessianMatrix (ellipticFundamentalSolution hB) X) :=
    IsTwiceDifferentiableAt.of_contDiffAt_two
      ((contDiffOn_ellipticFundamentalSolution hd hB (n := 2)).contDiffAt
        (isOpen_compl_singleton.mem_nhds hX))
  have heq : U =ᶠ[𝓝 X] fun Z =>
      ellipticFundamentalSolution hB Z - ellipticNewtonPotential hB f Z := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hX] with Z hZ
    exact h.2.2.2.2.1 Z hZ
  exact ⟨hessianMatrix (ellipticFundamentalSolution hB) X - S, (hΦ.sub hS).congr_eventuallyEq heq⟩

end IsLimitPotential

/-! ### The zero set (Theorem 1.2) -/

namespace IsTwiceDifferentiableAt

variable {U : Space d → ℝ} {X : Space d} {S : Matrix (Fin d) (Fin d) ℝ}

/-- At a local minimum `X` with `U X = 0` where `U` is twice differentiable with Hessian `S`,
the gradient vanishes, the quadratic form of `S` is nonnegative, and
`U Y = Q_S(Y - X) + o(|Y - X|²)` (Theorem 1.2). -/
theorem quadForm_nonneg_and_isLittleO_of_nonneg (h : IsTwiceDifferentiableAt U X S)
    (hU0 : U X = 0) (hnonneg : ∀ᶠ Y in 𝓝 X, 0 ≤ U Y) :
    (∀ u : Fin d → ℝ, 0 ≤ PeriodicGraph.quadForm S u) ∧
      (fun Y => U Y - PeriodicGraph.quadForm S (WithLp.ofLp (Y - X))) =o[𝓝 X]
        fun Y => ‖Y - X‖ ^ 2 := by
  obtain ⟨hS, v, a, ho⟩ := h
  set w : Fin d → ℝ := S *ᵥ WithLp.ofLp X + v
  have hX0 : quadPolyOn S v a X = 0 := (apply_eq_of_isLittleO ho).trans hU0
  have hpoly_line : ∀ (u : Fin d → ℝ) (t : ℝ),
      quadPolyOn S v a (X + t • WithLp.toLp 2 u) =
        t * (w ⬝ᵥ u) + t ^ 2 * PeriodicGraph.quadForm S u := by
    intro u t
    rw [quadPolyOn_centered hS v a X (X + t • WithLp.toLp 2 u), hX0, zero_add]
    have hdiff : WithLp.ofLp (X + t • WithLp.toLp 2 u) - WithLp.ofLp X = t • u := by
      ext i; simp
    rw [hdiff]
    simp only [dotProduct_smul, smul_eq_mul, PeriodicGraph.quadForm, Matrix.mulVec_smul,
      smul_dotProduct, w]
    ring
  have hw_nonneg : ∀ u : Fin d → ℝ, 0 ≤ w ⬝ᵥ u := by
    intro u
    set z : Space d := WithLp.toLp 2 u
    have ht : Tendsto (fun t : ℝ => X + t • z) (𝓝[>] 0) (𝓝 X) := by
      have hc : Continuous fun t : ℝ => X + t • z := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun t : ℝ => w ⬝ᵥ u + t * (PeriodicGraph.quadForm S u + ‖z‖ ^ 2))
        (𝓝[>] 0) (𝓝 (w ⬝ᵥ u)) := by
      have hc : Continuous fun t : ℝ => w ⬝ᵥ u + t * (PeriodicGraph.quadForm S u + ‖z‖ ^ 2) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [ht.eventually hnonneg, ht.eventually (eventually_abs_sub_le ho one_pos),
      self_mem_nhdsWithin] with t ht0 htbd htpos
    have hpos : 0 < t := Set.mem_Ioi.1 htpos
    have hnorm : ‖X + t • z - X‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
    rw [hnorm, one_mul, hpoly_line u t] at htbd
    have hupper := (abs_le.1 htbd).2
    have hmul : 0 ≤ t * (w ⬝ᵥ u + t * (PeriodicGraph.quadForm S u + ‖z‖ ^ 2)) := by
      linarith
    exact nonneg_of_mul_nonneg_right hmul hpos
  have hw0 : w = 0 := by
    ext i
    have h1 := hw_nonneg (Pi.single i 1)
    have h2 := hw_nonneg (-(Pi.single i 1))
    simp only [dotProduct_neg, dotProduct_single, mul_one] at h1 h2
    simp only [Pi.zero_apply]
    linarith
  have hpoly_eq : ∀ Y : Space d,
      quadPolyOn S v a Y = PeriodicGraph.quadForm S (WithLp.ofLp (Y - X)) := by
    intro Y
    rw [quadPolyOn_centered hS v a X Y, hX0, zero_add]
    change (w ⬝ᵥ (WithLp.ofLp Y - WithLp.ofLp X)) +
      PeriodicGraph.quadForm S (WithLp.ofLp Y - WithLp.ofLp X) = _
    rw [hw0, zero_dotProduct, zero_add]
    rfl
  have ho' : (fun Y => U Y - PeriodicGraph.quadForm S (WithLp.ofLp (Y - X))) =o[𝓝 X]
      fun Y => ‖Y - X‖ ^ 2 := by
    simpa only [hpoly_eq] using ho
  refine ⟨fun u => ?_, ho'⟩
  set z : Space d := WithLp.toLp 2 u
  by_contra hlt
  push Not at hlt
  set ε : ℝ := -PeriodicGraph.quadForm S u / (2 * (‖z‖ ^ 2 + 1))
  have hε : 0 < ε := div_pos (neg_pos.2 hlt) (by positivity)
  have ht : Tendsto (fun t : ℝ => X + t • z) (𝓝[>] 0) (𝓝 X) := by
    have hc : Continuous fun t : ℝ => X + t • z := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht0, htbd, htpos⟩ :=
    ((ht.eventually hnonneg).and
      ((ht.eventually (eventually_abs_sub_le ho hε)).and self_mem_nhdsWithin)).exists
  have hpos : 0 < t := Set.mem_Ioi.1 htpos
  have hnorm : ‖X + t • z - X‖ ^ 2 = t ^ 2 * ‖z‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le, mul_pow]
  rw [hnorm, hpoly_line u t, hw0, zero_dotProduct, mul_zero, zero_add] at htbd
  have hupper := (abs_le.1 htbd).2
  have hmul : 0 ≤ t ^ 2 * (PeriodicGraph.quadForm S u + ε * ‖z‖ ^ 2) := by linarith
  have hsum : 0 ≤ PeriodicGraph.quadForm S u + ε * ‖z‖ ^ 2 :=
    nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos hpos)
  have hεz : ε * ‖z‖ ^ 2 < -PeriodicGraph.quadForm S u := by
    have hden : 0 < 2 * (‖z‖ ^ 2 + 1) := by positivity
    rw [show ε * ‖z‖ ^ 2 = (-PeriodicGraph.quadForm S u) * (‖z‖ ^ 2 / (2 * (‖z‖ ^ 2 + 1))) by
      simp only [ε]; ring]
    have hfrac : ‖z‖ ^ 2 / (2 * (‖z‖ ^ 2 + 1)) < 1 := by
      rw [div_lt_one hden]
      nlinarith [sq_nonneg ‖z‖]
    nlinarith
  linarith

/-- At a local minimum `X` with `U X = 0` where `U` is twice differentiable with Hessian `S`,
`S` is positive semidefinite (Theorem 1.2). -/
theorem posSemidef_of_nonneg (h : IsTwiceDifferentiableAt U X S) (hU0 : U X = 0)
    (hnonneg : ∀ᶠ Y in 𝓝 X, 0 ≤ U Y) : S.PosSemidef := by
  have hq := (quadForm_nonneg_and_isLittleO_of_nonneg h hU0 hnonneg).1
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simpa [Matrix.IsHermitian] using h.1.eq, fun u => ?_⟩
  have h1 := hq u
  simp only [PeriodicGraph.quadForm] at h1
  simp only [star_trivial]
  linarith

/-- At a Lebesgue density point `X` of `{U = 0}` where `U ≥ 0` near `X` and `U` is twice
differentiable with Hessian `S`, we have `S = 0` (Theorem 1.2). -/
theorem eq_zero_of_nonneg_of_tendsto_density (h : IsTwiceDifferentiableAt U X S) (hU0 : U X = 0)
    (hnonneg : ∀ᶠ Y in 𝓝 X, 0 ≤ U Y)
    (hdens : Tendsto (fun r => volume ({Y | U Y = 0} ∩ Metric.closedBall X r) /
      volume (Metric.closedBall X r)) (𝓝[>] 0) (𝓝 1)) : S = 0 := by
  obtain ⟨hq_nonneg, ho⟩ := quadForm_nonneg_and_isLittleO_of_nonneg h hU0 hnonneg
  by_contra hSne
  have hex : ∃ u₀ : Fin d → ℝ, PeriodicGraph.quadForm S u₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hSne (eq_zero_of_isSymm_of_quadForm_eq_zero h.1 hall)
  obtain ⟨u₀, hu₀ne⟩ := hex
  have hu₀pos : 0 < PeriodicGraph.quadForm S u₀ := lt_of_le_of_ne (hq_nonneg u₀) hu₀ne.symm
  set z₀ : Space d := WithLp.toLp 2 u₀
  have hz₀ne : z₀ ≠ 0 := by
    intro hz0
    have hu0 : u₀ = 0 := by simpa [z₀] using congrArg WithLp.ofLp hz0
    simp [PeriodicGraph.quadForm, hu0] at hu₀ne
  have hz₀pos : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀ne
  set e₀ : Space d := ‖z₀‖⁻¹ • z₀
  have he₀ : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz₀pos.le), inv_mul_cancel₀ hz₀pos.ne']
  set q : Space d → ℝ := fun V => PeriodicGraph.quadForm S (WithLp.ofLp V)
  have hq_smul : ∀ (t : ℝ) (V : Space d), q (t • V) = t ^ 2 * q V := by
    intro t V
    simp only [q, PeriodicGraph.quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  set c : ℝ := q e₀
  have hc : 0 < c := by
    have hc_eq : c = (‖z₀‖⁻¹) ^ 2 * PeriodicGraph.quadForm S u₀ := by
      simpa [c, e₀, q, z₀] using hq_smul ‖z₀‖⁻¹ z₀
    rw [hc_eq]
    positivity
  have hq_cont : Continuous q := by
    have hq_eq : q = fun V : Space d =>
        (∑ i : Fin d, WithLp.ofLp V i * ∑ j : Fin d, S i j * WithLp.ofLp V j) / 2 := by
      funext V
      simp only [q, PeriodicGraph.quadForm, dotProduct, Matrix.mulVec]
    rw [hq_eq]
    fun_prop
  set V₀ : Space d := (1 / 2 : ℝ) • e₀
  have hqV₀ : q V₀ = c / 4 := by
    rw [hq_smul]
    ring
  obtain ⟨η₀, hη₀, hη₀q⟩ := Metric.isOpen_iff.1 (isOpen_Ioi.preimage hq_cont) V₀
    (show c / 8 < q V₀ by rw [hqV₀]; linarith)
  set η : ℝ := min (η₀ / 2) (1 / 4)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_lt : η < η₀ := (min_le_left _ _).trans_lt (by linarith)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hq_ball : ∀ V ∈ Metric.closedBall V₀ η, c / 8 < q V := fun V hV =>
    hη₀q (lt_of_le_of_lt (Metric.mem_closedBall.1 hV) hη_lt)
  have hε : 0 < c / 16 := by positivity
  obtain ⟨r₀, hr₀, hr₀bd⟩ := Metric.eventually_nhds_iff.1 (ho.bound hε)
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      volume ({Y | U Y = 0} ∩ Metric.closedBall X r) / volume (Metric.closedBall X r) ≤
        1 - ENNReal.ofReal (η ^ d) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    have hrpos : 0 < r := hr.1
    set B : Set (Space d) := Metric.closedBall (X + (r / 2) • e₀) (η * r)
    have hB_sub_ball : B ⊆ Metric.ball X r := by
      intro Y hY
      rw [Metric.mem_ball]
      have h1 : dist Y (X + (r / 2) • e₀) ≤ η * r := Metric.mem_closedBall.1 hY
      have h2 : dist (X + (r / 2) • e₀) X = r / 2 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          he₀, mul_one]
      have h3 := dist_triangle Y (X + (r / 2) • e₀) X
      nlinarith
    have hB_sub : B ⊆ Metric.closedBall X r := hB_sub_ball.trans Metric.ball_subset_closedBall
    have hB_pos : ∀ Y ∈ B, 0 < U Y := by
      intro Y hY
      have hYball : dist Y X < r := Metric.mem_ball.1 (hB_sub_ball hY)
      have hYnorm : ‖Y - X‖ ≤ r := by rw [← dist_eq_norm]; exact hYball.le
      have hYbd := hr₀bd (hYball.trans hr.2)
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)] at hYbd
      set V : Space d := r⁻¹ • (Y - X)
      have hVmem : V ∈ Metric.closedBall V₀ η := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdiff : V - V₀ = r⁻¹ • (Y - (X + (r / 2) • e₀)) := by
          simp only [V, V₀, smul_sub, smul_add, smul_smul]
          have hr2 : r⁻¹ * (r / 2) = 1 / 2 := by field_simp
          rw [hr2]
          abel
        rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le)]
        have h1 : ‖Y - (X + (r / 2) • e₀)‖ ≤ η * r := by
          simpa [dist_eq_norm] using Metric.mem_closedBall.1 hY
        calc r⁻¹ * ‖Y - (X + (r / 2) • e₀)‖ ≤ r⁻¹ * (η * r) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hrpos.le)
          _ = η := by field_simp
      have hqV : c / 8 < q V := hq_ball V hVmem
      have hqYX : q (Y - X) = r ^ 2 * q V := by
        have hYX : Y - X = r • V := by simp [V, smul_smul, hrpos.ne']
        conv_lhs => rw [hYX]
        exact hq_smul r V
      have hsq : ‖Y - X‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hYnorm 2
      have habs : |U Y - q (Y - X)| ≤ c / 16 * r ^ 2 :=
        hYbd.trans (mul_le_mul_of_nonneg_left hsq hε.le)
      have hlower := (abs_le.1 habs).1
      nlinarith [sq_pos_of_pos hrpos]
    have hsub_diff : {Y | U Y = 0} ∩ Metric.closedBall X r ⊆ Metric.closedBall X r \ B := by
      rintro Y ⟨hY0, hYr⟩
      refine ⟨hYr, fun hYB => (hB_pos Y hYB).ne' hY0⟩
    have hvolB : volume B = ENNReal.ofReal (η ^ d) * volume (Metric.closedBall X r) := by
      have h1 := Measure.addHaar_closedBall_mul (volume : Measure (Space d)) (X + (r / 2) • e₀)
        hη.le hrpos.le
      rw [finrank_euclideanSpace_fin] at h1
      rw [h1, Measure.addHaar_closedBall_center volume X r]
    have hpos_ball : volume (Metric.closedBall X r) ≠ 0 :=
      (Metric.measure_closedBall_pos volume X hrpos).ne'
    have htop_ball : volume (Metric.closedBall X r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hle_diff : volume ({Y | U Y = 0} ∩ Metric.closedBall X r) ≤
        volume (Metric.closedBall X r) -
          ENNReal.ofReal (η ^ d) * volume (Metric.closedBall X r) := by
      calc volume ({Y | U Y = 0} ∩ Metric.closedBall X r)
          ≤ volume (Metric.closedBall X r \ B) := measure_mono hsub_diff
        _ = volume (Metric.closedBall X r) - volume B :=
            measure_sdiff hB_sub Metric.isClosed_closedBall.nullMeasurableSet
              measure_closedBall_lt_top.ne
        _ = volume (Metric.closedBall X r) -
              ENNReal.ofReal (η ^ d) * volume (Metric.closedBall X r) := by rw [hvolB]
    calc volume ({Y | U Y = 0} ∩ Metric.closedBall X r) / volume (Metric.closedBall X r)
        ≤ (volume (Metric.closedBall X r) -
            ENNReal.ofReal (η ^ d) * volume (Metric.closedBall X r)) /
            volume (Metric.closedBall X r) := ENNReal.div_le_div_right hle_diff _
      _ = volume (Metric.closedBall X r) / volume (Metric.closedBall X r) -
            (ENNReal.ofReal (η ^ d) * volume (Metric.closedBall X r)) /
            volume (Metric.closedBall X r) := ENNReal.sub_div fun _ _ => hpos_ball
      _ = 1 - ENNReal.ofReal (η ^ d) := by
          rw [ENNReal.div_self hpos_ball htop_ball,
            ENNReal.mul_div_cancel_right hpos_ball htop_ball]
  have h1le : (1 : ENNReal) ≤ 1 - ENNReal.ofReal (η ^ d) := le_of_tendsto hdens hev
  have hlt1 : 1 - ENNReal.ofReal (η ^ d) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hη d)).ne'
  exact not_lt_of_ge h1le hlt1

end IsTwiceDifferentiableAt

/-- **Theorem 1.2, Hessian on the zero set.** If `U ≥ 0` off `0`, then for almost every `X ≠ 0`
with `U X = 0`, every symmetric Hessian `S` with `IsTwiceDifferentiableAt U X S` is `0`. -/
theorem ae_eq_zero_of_isTwiceDifferentiableAt_of_nonneg {U : Space d → ℝ}
    (hU : ∀ X : Space d, X ≠ 0 → 0 ≤ U X) :
    ∀ᵐ X ∂volume, X ≠ 0 → U X = 0 → ∀ S, IsTwiceDifferentiableAt U X S → S = 0 := by
  have hdens_restrict :=
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (volume : Measure (Space d))
      {Y | U Y = 0} 1
  have hdens_ae := ae_imp_of_ae_restrict hdens_restrict
  filter_upwards [hdens_ae] with X hXdens hXne hU0 S hS
  have hdens : Tendsto (fun r => volume ({Y | U Y = 0} ∩ Metric.closedBall X r) /
      volume (Metric.closedBall X r)) (𝓝[>] 0) (𝓝 1) := by
    have h := (hXdens hU0) (fun _ : ℝ => X) id (tendsto_id : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[>] 0))
      (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact Metric.mem_closedBall_self (by simpa using (Set.mem_Ioi.1 hr).le))
    simpa only [id] using h
  have hnonneg : ∀ᶠ Y in 𝓝 X, 0 ≤ U Y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hXne] with Y hY
    exact hU Y hY
  exact hS.eq_zero_of_nonneg_of_tendsto_density hU0 hnonneg hdens

/-- **Theorem 1.2, Hessian on the zero set for a limit potential.** If `(U, f)` satisfies
`IsLimitPotential hB K U f`, then for almost every `X ≠ 0` with `U X = 0`, every symmetric Hessian
`S` with `IsTwiceDifferentiableAt U X S` is `0`. -/
theorem IsLimitPotential.ae_eq_zero_of_isTwiceDifferentiableAt {B : Matrix (Fin d) (Fin d) ℝ}
    {hB : B.PosDef} {K : ℝ} {U f : Space d → ℝ} (h : IsLimitPotential hB K U f) :
    ∀ᵐ X ∂volume, X ≠ 0 → U X = 0 → ∀ S, IsTwiceDifferentiableAt U X S → S = 0 :=
  ae_eq_zero_of_isTwiceDifferentiableAt_of_nonneg h.2.2.2.2.2.1

end RandomSandpile
