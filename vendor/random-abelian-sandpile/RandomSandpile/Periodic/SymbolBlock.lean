/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/SymbolBlock.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Symbol
import RandomSandpile.Periodic.Coordinates
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic


open SandpileBall

/-!
# The symbol near the origin: phases and block form

Let `G` be a connected, balanced `ℤ^d`-periodic directed multigraph with zero drift, finite
nonempty set of types `F` of cardinality `m`, harmonic offsets `c`, and the matrix
`B = bMatrix c`. Set `p θ = θ ⬝ᵥ B *ᵥ θ` and let `J₀` be the all-ones matrix on `F`.

Near `θ = 0` we conjugate the symbol `T θ` by the diagonal phase matrix
`D_θ = diag (e^{i ⟪c i, θ⟫})`. The entries of `D_θ⁻¹ T(θ) D_θ` carry the phases
`e^{-i ⟪v a, θ⟫}` along the harmonic arrow increments `v a`, and because `h` is `L`-harmonic the
linear term in each row sum cancels, leaving `½ ∑_{tgt a = i} ⟪v a, θ⟫² + O(‖θ‖³)`.
Splitting `F → ℂ` into the constants and the zero-sum functions puts `D_θ⁻¹ T(θ) D_θ` into a
`1 + (m - 1)` block form whose corner is `p θ / m + O(‖θ‖³)`, whose off-diagonal blocks are
`O(‖θ‖)` and `O(‖θ‖²)`, and whose zero-sum block `H θ` is invertible at `θ = 0`.

Matrix norms throughout use `Matrix.Norms.Elementwise` (the entrywise sup norm); entrywise
versions independent of the matrix norm are also provided.

## Main definitions

* `PeriodicGraph.conjDiag`, `PeriodicGraph.conjSymbol`: the diagonal phase matrix `D_θ` and the
  conjugated symbol `D_θ⁻¹ T(θ) D_θ`.
* `PeriodicGraph.conjBlockA`, `PeriodicGraph.conjBlockB`, `PeriodicGraph.conjBlockC`,
  `PeriodicGraph.conjBlockH`, `PeriodicGraph.schurComp`, `PeriodicGraph.schurInvMatrix`: the
  constants ⊕ zero-sum blocks, Schur complement, and explicit inverse matrix.

## Main results

* `PeriodicGraph.conjSymbol_apply`, `PeriodicGraph.exists_norm_sum_conjSymbol_row_sub_quad_le`:
  arrow-phase formula and cubic row-sum expansion of `D_θ⁻¹ T(θ) D_θ`.
* `PeriodicGraph.det_conjBlockH_zero_ne_zero`, `PeriodicGraph.exists_norm_schurComp_sub_le`,
  `PeriodicGraph.symbol_inv_eq_conj_schurInvMatrix`: invertibility of `H(0)`, Schur complement
  expansion `p/m + O(‖θ‖³)`, and block inverse formula.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Complex
open scoped Matrix Matrix.Norms.Elementwise

variable {d : ℕ} {F A : Type*}

/-! ### Analytic Taylor remainders of the complex exponential -/

/-- The shifted exponential power series `∑' n, z^n / (n + k)!`, so that
`exp z = ∑_{j < k} z^j / j! + z^k * expTail k z`. -/
noncomputable def expTail (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ n / ((n + k).factorial : ℂ)

theorem summable_expTail_norm (k : ℕ) (z : ℂ) :
    Summable fun n : ℕ => ‖z ^ n / ((n + k).factorial : ℂ)‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (Real.summable_pow_div_factorial ‖z‖)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hle : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n)
    (Nat.cast_pos.2 (Nat.factorial_pos n)) hle

theorem summable_expTail (k : ℕ) (z : ℂ) :
    Summable fun n : ℕ => z ^ n / ((n + k).factorial : ℂ) :=
  (summable_expTail_norm k z).of_norm

theorem expTail_zero (z : ℂ) : expTail 0 z = Complex.exp z := by
  rw [expTail, Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  simp

theorem expTail_succ (k : ℕ) (z : ℂ) :
    expTail k z = ((k.factorial : ℂ)⁻¹) + z * expTail (k + 1) z := by
  rw [expTail, (summable_expTail k z).tsum_eq_zero_add]
  simp only [pow_zero, zero_add, one_div]
  congr 1
  rw [expTail, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hnk : n + 1 + k = n + (k + 1) := by omega
  rw [hnk, pow_succ']
  ring

theorem one_sub_exp_eq (z : ℂ) : 1 - Complex.exp z = -z * expTail 1 z := by
  have h := expTail_succ 0 z
  rw [expTail_zero] at h
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, zero_add] at h
  linear_combination -h

theorem one_sub_exp_add_eq (z : ℂ) : 1 - Complex.exp z + z = -z ^ 2 * expTail 2 z := by
  have h0 := one_sub_exp_eq z
  have h1 := expTail_succ 1 z
  simp only [Nat.factorial_one, Nat.cast_one, inv_one] at h1
  linear_combination h0 - z * h1

theorem one_sub_exp_add_add_eq (z : ℂ) :
    1 - Complex.exp z + z + z ^ 2 / 2 = -z ^ 3 * expTail 3 z := by
  have h1 := one_sub_exp_add_eq z
  have h2 := expTail_succ 2 z
  norm_num [Nat.factorial] at h2
  linear_combination h1 - z ^ 2 * h2

theorem norm_expTail_le (k : ℕ) (z : ℂ) : ‖expTail k z‖ ≤ Real.exp ‖z‖ := by
  refine (norm_tsum_le_tsum_norm (summable_expTail_norm k z)).trans ?_
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_expTail_norm k z)
    (Real.summable_pow_div_factorial ‖z‖)
  rw [norm_div, norm_pow, Complex.norm_natCast]
  have hle : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
  exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) n)
    (Nat.cast_pos.2 (Nat.factorial_pos n)) hle

theorem hasFPowerSeriesOnBall_expTail (k : ℕ) :
    HasFPowerSeriesOnBall (expTail k)
      (FormalMultilinearSeries.ofScalars ℂ fun n => ((n + k).factorial : ℂ)⁻¹) 0 ⊤ := by
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n => ((n + k).factorial : ℂ)⁻¹
  have hnorm : ∀ n, ‖p n‖ ≤ (n.factorial : ℝ)⁻¹ := by
    intro n
    have h1 : ‖p n‖ = ‖((n + k).factorial : ℂ)⁻¹‖ := by
      simp [p]
    rw [h1, norm_inv, Complex.norm_natCast]
    have hle : (n.factorial : ℝ) ≤ ((n + k).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right n k)
    exact inv_anti₀ (Nat.cast_pos.2 (Nat.factorial_pos n)) hle
  have hrad : p.radius = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine p.le_radius_of_summable_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial (r : ℝ))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (hnorm n) (pow_nonneg r.coe_nonneg n)
  refine ⟨by rw [hrad], ENNReal.zero_lt_top, fun {y} _ => ?_⟩
  rw [zero_add]
  have hsum : HasSum (fun n : ℕ => y ^ n / ((n + k).factorial : ℂ)) (expTail k y) :=
    (summable_expTail k y).hasSum
  refine hsum.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_eq_inv_mul, mul_comm]

theorem analyticAt_expTail (k : ℕ) (z₀ : ℂ) : AnalyticAt ℂ (expTail k) z₀ :=
  (hasFPowerSeriesOnBall_expTail k).analyticAt_of_mem (by simp)

theorem contDiff_expTail_real (k : ℕ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => expTail k (-(s : ℂ) * I)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (expTail k) :=
    (contDiff_iff_contDiffAt.2 fun z =>
      ((analyticAt_expTail k z).restrictScalars (𝕜 := ℝ)).contDiffAt).of_le le_top
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun s : ℝ => -(s : ℂ) * I) :=
    (Complex.ofRealCLM.contDiff.neg).mul contDiff_const
  exact h1.comp h2

/-- Smooth remainder factors for `1 - e^{-is}`:
`1 - e^{-is} = s * expRem1 s`, `1 - e^{-is} - i s = s² * expRem2 s`,
`1 - e^{-is} - i s - s²/2 = s³ * expRem3 s`. -/
noncomputable def expRem1 (s : ℝ) : ℂ := I * expTail 1 (-(s : ℂ) * I)
noncomputable def expRem2 (s : ℝ) : ℂ := expTail 2 (-(s : ℂ) * I)
noncomputable def expRem3 (s : ℝ) : ℂ := -I * expTail 3 (-(s : ℂ) * I)

theorem one_sub_exp_neg_mul_I (s : ℝ) :
    1 - Complex.exp (-(s : ℂ) * I) = (s : ℂ) * expRem1 s := by
  rw [one_sub_exp_eq, expRem1]
  ring

theorem one_sub_exp_neg_mul_I_sub_linear (s : ℝ) :
    1 - Complex.exp (-(s : ℂ) * I) - I * (s : ℂ) = (s : ℂ) ^ 2 * expRem2 s := by
  have h := one_sub_exp_add_eq (-(s : ℂ) * I)
  rw [expRem2]
  have hI : -(-(s : ℂ) * I) ^ 2 = (s : ℂ) ^ 2 := by
    calc -(-(s : ℂ) * I) ^ 2 = -(s : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  linear_combination h + (expTail 2 (-(s : ℂ) * I)) * hI

theorem one_sub_exp_neg_mul_I_sub_quad (s : ℝ) :
    1 - Complex.exp (-(s : ℂ) * I) - I * (s : ℂ) - (s : ℂ) ^ 2 / 2 =
      (s : ℂ) ^ 3 * expRem3 s := by
  have h := one_sub_exp_add_add_eq (-(s : ℂ) * I)
  rw [expRem3]
  have hI2 : (-(s : ℂ) * I) ^ 2 = -(s : ℂ) ^ 2 := by
    calc (-(s : ℂ) * I) ^ 2 = (s : ℂ) ^ 2 * I ^ 2 := by ring
      _ = -(s : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hI3 : -(-(s : ℂ) * I) ^ 3 = (s : ℂ) ^ 3 * (-I) := by
    calc -(-(s : ℂ) * I) ^ 3 = (s : ℂ) ^ 3 * I ^ 2 * I := by ring
      _ = (s : ℂ) ^ 3 * (-I) := by rw [Complex.I_sq]; ring
  rw [hI2, hI3] at h
  linear_combination h

theorem norm_expRem1_le (s : ℝ) : ‖expRem1 s‖ ≤ Real.exp |s| := by
  rw [expRem1, norm_mul, Complex.norm_I, one_mul]
  simpa [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real] using
    norm_expTail_le 1 (-(s : ℂ) * I)

theorem norm_expRem2_le (s : ℝ) : ‖expRem2 s‖ ≤ Real.exp |s| := by
  rw [expRem2]
  simpa [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real] using
    norm_expTail_le 2 (-(s : ℂ) * I)

theorem norm_expRem3_le (s : ℝ) : ‖expRem3 s‖ ≤ Real.exp |s| := by
  rw [expRem3, norm_mul, norm_neg, Complex.norm_I, one_mul]
  simpa [norm_neg, norm_mul, Complex.norm_I, Complex.norm_real] using
    norm_expTail_le 3 (-(s : ℂ) * I)

theorem contDiff_expRem1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expRem1 :=
  contDiff_const.mul (contDiff_expTail_real 1)

theorem contDiff_expRem2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expRem2 :=
  contDiff_expTail_real 2

theorem contDiff_expRem3 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) expRem3 :=
  contDiff_const.mul (contDiff_expTail_real 3)

/-! ### Conjugation by harmonic offset phases and row sums -/

/-- The quadratic form `p θ = θ ⬝ᵥ B *ᵥ θ` of the matrix `B = bMatrix c`. -/
noncomputable def symbolQuadForm [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : ℝ :=
  θ ⬝ᵥ G.bMatrix c *ᵥ θ

/-- The all-ones matrix `J₀` indexed by the types `F`. -/
def allOnesMatrix (F : Type*) : Matrix F F ℂ :=
  Matrix.of fun _ _ => 1

/-- The offset phase `e^{i ⟪c i, θ⟫}`. -/
noncomputable def offsetPhase (c : F → Fin d → ℝ) (i : F) (θ : Fin d → ℝ) : ℂ :=
  Complex.exp (((c i ⬝ᵥ θ : ℝ) : ℂ) * I)

/-- The diagonal conjugation matrix `D_θ = diag (e^{i ⟪c i, θ⟫})`. -/
noncomputable def conjDiag [DecidableEq F] (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : Matrix F F ℂ :=
  Matrix.diagonal fun i => offsetPhase c i θ

/-- The inverse diagonal matrix `D_θ⁻¹ = diag (e^{-i ⟪c i, θ⟫})`. -/
noncomputable def conjDiagInv [DecidableEq F] (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : Matrix F F ℂ :=
  Matrix.diagonal fun i => offsetPhase c i (-θ)

/-- The arrow phase `e^{-i ⟪v a, θ⟫}` along the harmonic increment `v a = arrowVec c a`. -/
noncomputable def arrowPhase (G : PeriodicGraph d F A) (c : F → Fin d → ℝ) (a : A)
    (θ : Fin d → ℝ) : ℂ :=
  Complex.exp (-((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * I)

/-- The conjugated symbol `D_θ⁻¹ T(θ) D_θ`. -/
noncomputable def conjSymbol [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : Matrix F F ℂ :=
  conjDiagInv c θ * G.symbol θ * conjDiag c θ

theorem offsetPhase_mul_neg (c : F → Fin d → ℝ) (i : F) (θ : Fin d → ℝ) :
    offsetPhase c i θ * offsetPhase c i (-θ) = 1 := by
  unfold offsetPhase
  rw [← Complex.exp_add, dotProduct_neg]
  push_cast
  have : (((c i ⬝ᵥ θ : ℝ) : ℂ) * I + -((c i ⬝ᵥ θ : ℝ) : ℂ) * I) = 0 := by ring
  rw [this, Complex.exp_zero]

theorem offsetPhase_neg_mul (c : F → Fin d → ℝ) (i : F) (θ : Fin d → ℝ) :
    offsetPhase c i (-θ) * offsetPhase c i θ = 1 := by
  rw [mul_comm, offsetPhase_mul_neg]

theorem norm_offsetPhase (c : F → Fin d → ℝ) (i : F) (θ : Fin d → ℝ) :
    ‖offsetPhase c i θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem offsetPhase_zero (c : F → Fin d → ℝ) (i : F) : offsetPhase c i 0 = 1 := by
  simp [offsetPhase]

theorem conjDiagInv_mul_conjDiag [Fintype F] [DecidableEq F] (c : F → Fin d → ℝ) (θ : Fin d → ℝ) :
    conjDiagInv c θ * conjDiag c θ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [conjDiagInv, conjDiag, offsetPhase_neg_mul]
  · simp [conjDiagInv, conjDiag, h]

theorem conjDiag_mul_conjDiagInv [Fintype F] [DecidableEq F] (c : F → Fin d → ℝ) (θ : Fin d → ℝ) :
    conjDiag c θ * conjDiagInv c θ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [conjDiagInv, conjDiag, offsetPhase_mul_neg]
  · simp [conjDiagInv, conjDiag, h]

theorem conjDiag_zero [DecidableEq F] (c : F → Fin d → ℝ) : conjDiag c 0 = 1 := by
  ext i j
  simp [conjDiag, offsetPhase_zero, Matrix.diagonal_apply, Matrix.one_apply]

theorem conjDiagInv_zero [DecidableEq F] (c : F → Fin d → ℝ) : conjDiagInv c 0 = 1 := by
  ext i j
  simp [conjDiagInv, offsetPhase_zero, Matrix.diagonal_apply, Matrix.one_apply]

theorem conjSymbol_zero [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) : G.conjSymbol c 0 = G.symbol 0 := by
  simp [conjSymbol, conjDiag_zero, conjDiagInv_zero]

theorem conjSymbol_apply [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) (θ : Fin d → ℝ) (i j : F) :
    G.conjSymbol c θ i j =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((if j = i then (1 : ℂ) else 0) - if j = G.src a then G.arrowPhase c a θ else 0) := by
  have hmul : G.conjSymbol c θ i j =
      offsetPhase c i (-θ) * G.symbol θ i j * offsetPhase c j θ := by
    simp [conjSymbol, conjDiagInv, conjDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [hmul, symbol, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have htgt : G.tgt a = i := (Finset.mem_filter.1 ha).2
  rw [mul_sub, sub_mul]
  congr 1
  · by_cases hji : j = i
    · subst hji
      simp [offsetPhase_neg_mul]
    · simp [hji]
  · by_cases hj : j = G.src a
    · subst hj
      simp only [↓reduceIte, offsetPhase, phase, arrowPhase]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have hdot : (-(c i ⬝ᵥ θ) + pairing (-G.shift a) θ + c (G.src a) ⬝ᵥ θ : ℝ) =
          -(G.arrowVec c a ⬝ᵥ θ) := by
        simp only [dotProduct, pairing, arrowVec, htgt, Pi.neg_apply]
        push_cast
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      have hdotC :
          ((c i ⬝ᵥ (-θ) : ℝ) : ℂ) * I + (pairing (-G.shift a) θ : ℂ) * I +
            ((c (G.src a) ⬝ᵥ θ : ℝ) : ℂ) * I =
          -((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * I := by
        rw [dotProduct_neg]
        have := congrArg (fun r : ℝ => (r : ℂ) * I) hdot
        push_cast at this ⊢
        linear_combination this
      exact hdotC
    · simp [hj]

theorem conjSymbol_mulVec_apply [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) (θ : Fin d → ℝ) (v : F → ℂ) (i : F) :
    (G.conjSymbol c θ).mulVec v i =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        (v i - G.arrowPhase c a θ * v (G.src a)) := by
  simp only [Matrix.mulVec, dotProduct, conjSymbol_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- The row sums of the conjugated symbol are `∑_{tgt a = i} (1 - e^{-i ⟪v a, θ⟫})`. -/
theorem sum_conjSymbol_row [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (c : F → Fin d → ℝ) (θ : Fin d → ℝ) (i : F) :
    ∑ j, G.conjSymbol c θ i j =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), (1 - G.arrowPhase c a θ) := by
  have h := G.conjSymbol_mulVec_apply c θ (fun _ => 1) i
  simpa [Matrix.mulVec, dotProduct] using h

/-- For a harmonic offset `c`, the linear term vanishes in every row sum of `D_θ⁻¹ T(θ) D_θ`,
leaving a quadratic remainder `∑_{tgt a = i} ⟪v a, θ⟫² * expRem2 ⟪v a, θ⟫`. -/
theorem sum_conjSymbol_row_eq_quadRem [Fintype F] [Fintype A] [DecidableEq F]
    (G : PeriodicGraph d F A) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (θ : Fin d → ℝ)
    (i : F) :
    ∑ j, G.conjSymbol c θ i j =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ) := by
  rw [G.sum_conjSymbol_row c θ i]
  have hlin : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
      I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) = 0 := by
    rw [← Finset.mul_sum]
    have hreal : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), G.arrowVec c a ⬝ᵥ θ = 0 := by
      rw [← sum_dotProduct, (G.isHarmonicOffset_iff c).1 hh i, zero_dotProduct]
    have : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) = 0 := by
      exact_mod_cast hreal
    rw [this, mul_zero]
  have hsub : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), (1 - G.arrowPhase c a θ) =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        (1 - G.arrowPhase c a θ - I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ)) := by
    symm
    rw [Finset.sum_sub_distrib, hlin, sub_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact one_sub_exp_neg_mul_I_sub_linear (G.arrowVec c a ⬝ᵥ θ)

/-- Exact cubic remainder formula for the row sums of `D_θ⁻¹ T(θ) D_θ` when `c` is harmonic:
`∑_j (D_θ⁻¹ T(θ) D_θ)_{ij} = ½ ∑_{tgt a = i} ⟪v a, θ⟫² + ∑_{tgt a = i} ⟪v a, θ⟫³ expRem3`. -/
theorem sum_conjSymbol_row_sub_quad [Fintype F] [Fintype A] [DecidableEq F]
    (G : PeriodicGraph d F A) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (θ : Fin d → ℝ)
    (i : F) :
    (∑ j, G.conjSymbol c θ i j) -
        ((1 / 2 : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2) =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ) := by
  rw [G.sum_conjSymbol_row c θ i]
  have hlin : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
      I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) = 0 := by
    rw [← Finset.mul_sum]
    have hreal : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i), G.arrowVec c a ⬝ᵥ θ = 0 := by
      rw [← sum_dotProduct, (G.isHarmonicOffset_iff c).1 hh i, zero_dotProduct]
    have : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) = 0 := by
      exact_mod_cast hreal
    rw [this, mul_zero]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsub : ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
      (1 - G.arrowPhase c a θ - (1 / 2 : ℂ) * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2) =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        (1 - G.arrowPhase c a θ - I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) -
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 / 2) := by
    have h1 : ∀ a, (1 - G.arrowPhase c a θ - I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) -
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 / 2) =
        (1 - G.arrowPhase c a θ - (1 / 2 : ℂ) * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2) -
          I * ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) := fun a => by ring
    simp_rw [h1]
    symm
    rw [Finset.sum_sub_distrib, hlin, sub_zero]
  rw [hsub]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact one_sub_exp_neg_mul_I_sub_quad (G.arrowVec c a ⬝ᵥ θ)

/-- Bound on `|v ⬝ᵥ θ|` in terms of `‖θ‖`: `|v ⬝ᵥ θ| ≤ (∑ j, |v j|) * ‖θ‖`. -/
theorem abs_dotProduct_le_sum_abs_mul_norm (v θ : Fin d → ℝ) :
    |v ⬝ᵥ θ| ≤ (∑ j, |v j|) * ‖θ‖ := by
  calc |v ⬝ᵥ θ| = |∑ j, v j * θ j| := rfl
    _ ≤ ∑ j, |v j * θ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, |v j| * |θ j| := Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j, |v j| * ‖θ‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm θ j) (abs_nonneg _)
    _ = (∑ j, |v j|) * ‖θ‖ := (Finset.sum_mul _ _ _).symm

/-- The row sums of `D_θ⁻¹ T(θ) D_θ` are `½ ∑_{tgt a = i} ⟪v a, θ⟫² + O(‖θ‖³)` for `‖θ‖ ≤ 1`. -/
theorem exists_norm_sum_conjSymbol_row_sub_quad_le [Fintype F] [Fintype A] [DecidableEq F]
    (G : PeriodicGraph d F A) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ 1 → ∀ i : F,
      ‖(∑ j, G.conjSymbol c θ i j) -
        ((1 / 2 : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2)‖ ≤ C * ‖θ‖ ^ 3 := by
  let L : A → ℝ := fun a => ∑ k : Fin d, |G.arrowVec c a k|
  refine ⟨1 + ∑ a : A, L a ^ 3 * Real.exp (L a), by positivity, fun θ hθ i => ?_⟩
  rw [G.sum_conjSymbol_row_sub_quad hh θ i]
  calc ‖∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)‖
      ≤ ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
          ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ a : A,
          ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => norm_nonneg _
    _ ≤ ∑ a : A, (L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by
        refine Finset.sum_le_sum fun a _ => ?_
        have hdot : |G.arrowVec c a ⬝ᵥ θ| ≤ L a * ‖θ‖ :=
          abs_dotProduct_le_sum_abs_mul_norm (G.arrowVec c a) θ
        have hdot1 : |G.arrowVec c a ⬝ᵥ θ| ≤ L a :=
          hdot.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) hθ)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        calc |G.arrowVec c a ⬝ᵥ θ| ^ 3 * ‖expRem3 (G.arrowVec c a ⬝ᵥ θ)‖
            ≤ (L a * ‖θ‖) ^ 3 * Real.exp (L a) := by
              refine mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdot 3)
                ((norm_expRem3_le _).trans (Real.exp_le_exp.2 hdot1))
                (norm_nonneg _) (by positivity)
          _ = (L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by ring
    _ = (∑ a : A, L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + ∑ a : A, L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by
        nlinarith [pow_nonneg (norm_nonneg θ) 3]

/-! ### Block form in constants ⊕ zero-sum and Schur complement -/

/-- The average `(∑ i, u i) / card F` of a function on the types. -/
noncomputable def avgType [Fintype F] (u : F → ℂ) : ℂ :=
  (∑ i : F, u i) / (Fintype.card F : ℂ)

/-- Embed `w : {i : F // i ≠ i₀} → ℂ` into the zero-sum functions on `F` by setting its value at
`i₀` to `-∑ j, w j`. -/
def zeroSumEmbed [Fintype F] [DecidableEq F] (i₀ : F) (w : {i : F // i ≠ i₀} → ℂ) (i : F) : ℂ :=
  if h : i = i₀ then -∑ j : {i : F // i ≠ i₀}, w j else w ⟨i, h⟩

theorem zeroSumEmbed_self [Fintype F] [DecidableEq F] (i₀ : F) (w : {i : F // i ≠ i₀} → ℂ) :
    zeroSumEmbed i₀ w i₀ = -∑ j : {i : F // i ≠ i₀}, w j := by
  simp [zeroSumEmbed]

theorem zeroSumEmbed_ne [Fintype F] [DecidableEq F] {i₀ i : F} (h : i ≠ i₀)
    (w : {i : F // i ≠ i₀} → ℂ) :
    zeroSumEmbed i₀ w i = w ⟨i, h⟩ := by
  simp [zeroSumEmbed, h]

theorem sum_erase_eq_sum_subtype [Fintype F] [DecidableEq F] {M : Type*} [AddCommMonoid M]
    (i₀ : F) (f : F → M) :
    ∑ i ∈ Finset.univ.erase i₀, f i = ∑ j : {i : F // i ≠ i₀}, f j.1 := by
  refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.1 hi).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun j _ => ⟨j.1, Finset.mem_erase.2 ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
    (fun _ _ => rfl)

theorem sum_zeroSumEmbed [Fintype F] [DecidableEq F] (i₀ : F) (w : {i : F // i ≠ i₀} → ℂ) :
    ∑ i : F, zeroSumEmbed i₀ w i = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), zeroSumEmbed_self,
    sum_erase_eq_sum_subtype]
  have hsub : ∑ j : {i : F // i ≠ i₀}, zeroSumEmbed i₀ w j.1 =
      ∑ j : {i : F // i ≠ i₀}, w j :=
    Finset.sum_congr rfl fun j _ => zeroSumEmbed_ne j.2 w
  rw [hsub, neg_add_cancel]

theorem zeroSumEmbed_injective [Fintype F] [DecidableEq F] (i₀ : F) :
    Function.Injective (zeroSumEmbed i₀) := by
  intro w₁ w₂ h
  funext j
  have := congrFun h j.1
  simpa [zeroSumEmbed_ne j.2] using this

theorem zeroSumEmbed_zero [Fintype F] [DecidableEq F] (i₀ : F) :
    zeroSumEmbed i₀ 0 = 0 := by
  funext i
  by_cases h : i = i₀
  · subst h; simp [zeroSumEmbed]
  · simp [zeroSumEmbed, h]

theorem avgType_const [Fintype F] [Nonempty F] (α : ℂ) :
    avgType (fun _ : F => α) = α := by
  have hm : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [avgType, hm]

theorem avgType_add [Fintype F] (u v : F → ℂ) :
    avgType (u + v) = avgType u + avgType v := by
  simp [avgType, Finset.sum_add_distrib, add_div]

theorem avgType_smul [Fintype F] (α : ℂ) (u : F → ℂ) :
    avgType (α • u) = α * avgType u := by
  simp only [avgType, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

theorem avgType_zeroSumEmbed [Fintype F] [DecidableEq F] (i₀ : F) (w : {i : F // i ≠ i₀} → ℂ) :
    avgType (zeroSumEmbed i₀ w) = 0 := by
  simp [avgType, sum_zeroSumEmbed]

/-- Decomposition of any `u : F → ℂ` into a constant plus a zero-sum vector. -/
theorem eq_avgType_add_zeroSumEmbed [Fintype F] [Nonempty F] [DecidableEq F] (i₀ : F)
    (u : F → ℂ) :
    u = (fun _ => avgType u) + zeroSumEmbed i₀ (fun j => u j.1 - avgType u) := by
  funext i
  simp only [Pi.add_apply]
  by_cases h : i = i₀
  · rw [h, zeroSumEmbed_self, ← sum_erase_eq_sum_subtype i₀ (fun k => u k - avgType u)]
    have hsum : ∑ k : F, (u k - avgType u) = 0 := by
      have hm : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avgType]
      field_simp [hm]
      ring
    have herase := Finset.add_sum_erase Finset.univ (fun k => u k - avgType u) (Finset.mem_univ i₀)
    rw [hsum] at herase
    linear_combination herase
  · rw [zeroSumEmbed_ne h]
    ring

/-- Matrix-vector product with an embedded zero-sum vector. -/
theorem mulVec_zeroSumEmbed [Fintype F] [DecidableEq F] (M : Matrix F F ℂ) (i₀ : F)
    (w : {i : F // i ≠ i₀} → ℂ) (i : F) :
    (M *ᵥ zeroSumEmbed i₀ w) i = ∑ k : {j : F // j ≠ i₀}, (M i k.1 - M i i₀) * w k := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), zeroSumEmbed_self,
    sum_erase_eq_sum_subtype]
  have hsub : ∑ k : {j : F // j ≠ i₀}, M i k.1 * zeroSumEmbed i₀ w k.1 =
      ∑ k : {j : F // j ≠ i₀}, M i k.1 * w k :=
    Finset.sum_congr rfl fun k _ => by rw [zeroSumEmbed_ne k.2]
  rw [hsub, mul_neg, Finset.mul_sum, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- Under balance, the sum of all entries of `M(θ) *ᵥ u` is `∑_a (1 - e^{-i ⟪v a, θ⟫}) u (src a)`.
-/
theorem sum_conjSymbol_mulVec [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)
    (hb : G.IsBalanced) (c : F → Fin d → ℝ) (θ : Fin d → ℝ) (u : F → ℂ) :
    ∑ i : F, (G.conjSymbol c θ *ᵥ u) i =
      ∑ a : A, (1 - G.arrowPhase c a θ) * u (G.src a) := by
  have h1 : ∑ i : F, (G.conjSymbol c θ *ᵥ u) i =
      ∑ a : A, (u (G.tgt a) - G.arrowPhase c a θ * u (G.src a)) := by
    simp_rw [G.conjSymbol_mulVec_apply c θ u]
    exact sum_fiber G.tgt fun a i => u i - G.arrowPhase c a θ * u (G.src a)
  have h2 : ∑ a : A, u (G.tgt a) = ∑ a : A, u (G.src a) := by
    have e1 := sum_fiber G.src (fun _ i => u i)
    have e2 := sum_fiber G.tgt (fun _ i => u i)
    simp only [Finset.sum_const] at e1 e2
    rw [← e1, ← e2]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • u i) (hb i)
  rw [h1, Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => by ring

section BlockForm

variable [Fintype F] [Fintype A] [DecidableEq F] (G : PeriodicGraph d F A)

/-- The top-left (constant-to-constant) scalar block `a(θ)` of `D_θ⁻¹ T(θ) D_θ`. -/
noncomputable def conjBlockA (c : F → Fin d → ℝ) (θ : Fin d → ℝ) : ℂ :=
  avgType fun i => ∑ j, G.conjSymbol c θ i j

/-- The top-right (zero-sum-to-constant) row block `b(θ)` of `D_θ⁻¹ T(θ) D_θ`. -/
noncomputable def conjBlockB (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ) :
    {i : F // i ≠ i₀} → ℂ :=
  fun k => avgType fun i => G.conjSymbol c θ i k.1 - G.conjSymbol c θ i i₀

/-- The bottom-left (constant-to-zero-sum) column block `c_blk(θ)` of `D_θ⁻¹ T(θ) D_θ`. -/
noncomputable def conjBlockC (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ) :
    {i : F // i ≠ i₀} → ℂ :=
  fun j => (∑ k, G.conjSymbol c θ j.1 k) - G.conjBlockA c θ

/-- The bottom-right (zero-sum-to-zero-sum) block `H(θ)` of `D_θ⁻¹ T(θ) D_θ`. -/
noncomputable def conjBlockH (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ) :
    Matrix {i : F // i ≠ i₀} {i : F // i ≠ i₀} ℂ :=
  Matrix.of fun j k =>
    (G.conjSymbol c θ j.1 k.1 - G.conjSymbol c θ j.1 i₀) - G.conjBlockB c i₀ θ k

/-- The scalar Schur complement `s(θ) = a(θ) - b(θ) ⬝ᵥ H(θ)⁻¹ *ᵥ c_blk(θ)`. -/
noncomputable def schurComp (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ) : ℂ :=
  G.conjBlockA c θ - G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ)

/-- Explicit inverse matrix of `D_θ⁻¹ T(θ) D_θ` built from the Schur complement and `H(θ)⁻¹`. -/
noncomputable def schurInvMatrix (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ) : Matrix F F ℂ :=
  Matrix.of fun i j =>
    let y : {k : F // k ≠ i₀} → ℂ :=
      fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
    let α : ℂ :=
      (G.schurComp c i₀ θ)⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ - G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))
    let w : {k : F // k ≠ i₀} → ℂ :=
      (G.conjBlockH c i₀ θ)⁻¹ *ᵥ (y - α • G.conjBlockC c i₀ θ)
    α + zeroSumEmbed i₀ w i

theorem conjBlockB_dotProduct (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (w : {i : F // i ≠ i₀} → ℂ) :
    G.conjBlockB c i₀ θ ⬝ᵥ w = avgType (G.conjSymbol c θ *ᵥ zeroSumEmbed i₀ w) := by
  simp only [dotProduct, conjBlockB, avgType, mulVec_zeroSumEmbed, div_mul_eq_mul_div,
    ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

theorem conjBlockH_mulVec_apply (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (w : {i : F // i ≠ i₀} → ℂ) (j : {i : F // i ≠ i₀}) :
    (G.conjBlockH c i₀ θ *ᵥ w) j =
      (G.conjSymbol c θ *ᵥ zeroSumEmbed i₀ w) j.1 - G.conjBlockB c i₀ θ ⬝ᵥ w := by
  rw [mulVec_zeroSumEmbed]
  simp only [Matrix.mulVec, dotProduct, conjBlockH, Matrix.of_apply, sub_mul,
    Finset.sum_sub_distrib]

/-- Block action of `D_θ⁻¹ T(θ) D_θ` on `α • 1 + zeroSumEmbed i₀ w`: constant component. -/
theorem avgType_conjSymbol_mulVec_decomp (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (α : ℂ) (w : {i : F // i ≠ i₀} → ℂ) :
    avgType (G.conjSymbol c θ *ᵥ ((fun _ => α) + zeroSumEmbed i₀ w)) =
      G.conjBlockA c θ * α + G.conjBlockB c i₀ θ ⬝ᵥ w := by
  have h1 : (fun _ : F => α) = α • (fun _ : F => (1 : ℂ)) := by funext _; simp
  rw [Matrix.mulVec_add, avgType_add, h1, Matrix.mulVec_smul, avgType_smul,
    G.conjBlockB_dotProduct]
  have hrow : (G.conjSymbol c θ *ᵥ fun _ => (1 : ℂ)) = fun i => ∑ j, G.conjSymbol c θ i j := by
    funext i; simp [Matrix.mulVec, dotProduct]
  rw [hrow, mul_comm]
  rfl

/-- Block action of `D_θ⁻¹ T(θ) D_θ` on `α • 1 + zeroSumEmbed i₀ w`: zero-sum component. -/
theorem conjSymbol_mulVec_decomp_sub_avg (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (α : ℂ) (w : {i : F // i ≠ i₀} → ℂ) (j : {i : F // i ≠ i₀}) :
    (G.conjSymbol c θ *ᵥ ((fun _ => α) + zeroSumEmbed i₀ w)) j.1 -
        avgType (G.conjSymbol c θ *ᵥ ((fun _ => α) + zeroSumEmbed i₀ w)) =
      α * G.conjBlockC c i₀ θ j + (G.conjBlockH c i₀ θ *ᵥ w) j := by
  rw [G.avgType_conjSymbol_mulVec_decomp c i₀ θ α w, G.conjBlockH_mulVec_apply c i₀ θ w j]
  have h1 : (fun _ : F => α) = α • (fun _ : F => (1 : ℂ)) := by funext _; simp
  rw [Matrix.mulVec_add, Pi.add_apply, h1, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hrow : (G.conjSymbol c θ *ᵥ fun _ => (1 : ℂ)) j.1 = ∑ k, G.conjSymbol c θ j.1 k := by
    simp [Matrix.mulVec, dotProduct]
  rw [hrow, conjBlockC]
  ring

/-- Exact formula for the corner block `a(θ) - p(θ)/m`. -/
theorem conjBlockA_sub_quadForm {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (θ : Fin d → ℝ) :
    G.conjBlockA c θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ) =
      (∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)) /
        (Fintype.card F : ℂ) := by
  unfold conjBlockA avgType
  rw [← sub_div]
  congr 1
  have hp : (G.symbolQuadForm c θ : ℂ) =
      ∑ i : F, (1 / 2 : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 := by
    have hreal : G.symbolQuadForm c θ =
        (1 / 2 : ℝ) * ∑ a : A, (G.arrowVec c a ⬝ᵥ θ) ^ 2 := by
      rw [symbolQuadForm, G.dotProduct_bMatrix_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [dotProduct_comm, sq]
    rw [hreal]
    push_cast
    rw [← Finset.mul_sum]
    congr 1
    exact (sum_fiber G.tgt fun a _ => ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2).symm
  rw [hp, ← Finset.sum_sub_distrib]
  have hrow : ∀ i : F, (∑ j, G.conjSymbol c θ i j) -
      (1 / 2 : ℂ) * ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a => G.tgt a = i),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ) :=
    fun i => G.sum_conjSymbol_row_sub_quad hh θ i
  simp_rw [hrow]
  exact sum_fiber G.tgt fun a _ =>
    ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)

/-- Exact formula for `a(θ)` in terms of `expRem2`. -/
theorem conjBlockA_eq_quadRem {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (θ : Fin d → ℝ) :
    G.conjBlockA c θ =
      (∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) /
        (Fintype.card F : ℂ) := by
  unfold conjBlockA avgType
  congr 1
  simp_rw [G.sum_conjSymbol_row_eq_quadRem hh θ]
  exact sum_fiber G.tgt fun a _ =>
    ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)

/-- Exact formula for the top-right block `b(θ)` using balance and `expRem1`. -/
theorem conjBlockB_apply_eq (hb : G.IsBalanced) (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (k : {i : F // i ≠ i₀}) :
    G.conjBlockB c i₀ θ k =
      (∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * expRem1 (G.arrowVec c a ⬝ᵥ θ) *
        zeroSumEmbed i₀ (Pi.single k 1) (G.src a)) / (Fintype.card F : ℂ) := by
  have h1 : G.conjBlockB c i₀ θ k = G.conjBlockB c i₀ θ ⬝ᵥ Pi.single k 1 := by
    simp [dotProduct_single]
  rw [h1, G.conjBlockB_dotProduct, avgType, G.sum_conjSymbol_mulVec hb c θ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [arrowPhase, one_sub_exp_neg_mul_I]

/-- Exact formula for the bottom-left block `c_blk(θ)` using harmonic offsets and `expRem2`. -/
theorem conjBlockC_apply_eq {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F)
    (θ : Fin d → ℝ) (j : {i : F // i ≠ i₀}) :
    G.conjBlockC c i₀ θ j =
      (∑ a ∈ Finset.univ.filter (fun a => G.tgt a = j.1),
        ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) -
      (∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) /
        (Fintype.card F : ℂ) := by
  rw [conjBlockC, G.sum_conjSymbol_row_eq_quadRem hh θ j.1, G.conjBlockA_eq_quadRem hh θ]

theorem conjBlockB_zero (hb : G.IsBalanced) (c : F → Fin d → ℝ) (i₀ : F) :
    G.conjBlockB c i₀ 0 = 0 := by
  funext k
  rw [G.conjBlockB_apply_eq hb c i₀ 0 k]
  simp

theorem conjBlockC_zero {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F) :
    G.conjBlockC c i₀ 0 = 0 := by
  funext j
  rw [G.conjBlockC_apply_eq hh i₀ 0 j]
  simp

/-- The corner block is `p(θ)/m + O(‖θ‖³)` for `‖θ‖ ≤ 1`. -/
theorem exists_norm_conjBlockA_sub_le [Nonempty F] {c : F → Fin d → ℝ}
    (hh : G.IsHarmonicOffset c) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ 1 →
      ‖G.conjBlockA c θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ ≤ C * ‖θ‖ ^ 3 := by
  let L : A → ℝ := fun a => ∑ k : Fin d, |G.arrowVec c a k|
  have hm : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨(1 + ∑ a : A, L a ^ 3 * Real.exp (L a)) / (Fintype.card F : ℝ), by positivity,
    fun θ hθ => ?_⟩
  rw [G.conjBlockA_sub_quadForm hh θ, norm_div, Complex.norm_natCast]
  have hnum : ‖∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 *
      expRem3 (G.arrowVec c a ⬝ᵥ θ)‖ ≤ (1 + ∑ a : A, L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by
    calc ‖∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)‖
        ≤ ∑ a : A, ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 3 * expRem3 (G.arrowVec c a ⬝ᵥ θ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : A, (L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hdot := abs_dotProduct_le_sum_abs_mul_norm (G.arrowVec c a) θ
          have hdot1 : |G.arrowVec c a ⬝ᵥ θ| ≤ L a :=
            hdot.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) hθ)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          calc |G.arrowVec c a ⬝ᵥ θ| ^ 3 * ‖expRem3 (G.arrowVec c a ⬝ᵥ θ)‖
              ≤ (L a * ‖θ‖) ^ 3 * Real.exp (L a) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdot 3)
                  ((norm_expRem3_le _).trans (Real.exp_le_exp.2 hdot1))
                  (norm_nonneg _) (by positivity)
            _ = (L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by ring
      _ = (∑ a : A, L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ a : A, L a ^ 3 * Real.exp (L a)) * ‖θ‖ ^ 3 := by
          nlinarith [pow_nonneg (norm_nonneg θ) 3]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hm.le

/-- The top-right block `b(θ)` is `O(‖θ‖)` for `‖θ‖ ≤ 1`. -/
theorem exists_norm_conjBlockB_le [Nonempty F] (hb : G.IsBalanced) (c : F → Fin d → ℝ) (i₀ : F) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ 1 → ‖G.conjBlockB c i₀ θ‖ ≤ C * ‖θ‖ := by
  let L : A → ℝ := fun a => ∑ k : Fin d, |G.arrowVec c a k|
  have hm : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨(1 + ∑ a : A, L a * Real.exp (L a)) / (Fintype.card F : ℝ), by positivity,
    fun θ hθ => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro k
  rw [G.conjBlockB_apply_eq hb c i₀ θ k, norm_div, Complex.norm_natCast]
  have hsingle : ∀ i : F, ‖zeroSumEmbed i₀ (Pi.single k (1 : ℂ)) i‖ ≤ 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [zeroSumEmbed_self, norm_neg]
      simp
    · rw [zeroSumEmbed_ne hi, Pi.single_apply]
      split_ifs <;> simp
  have hnum : ‖∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * expRem1 (G.arrowVec c a ⬝ᵥ θ) *
      zeroSumEmbed i₀ (Pi.single k 1) (G.src a)‖ ≤
      (1 + ∑ a : A, L a * Real.exp (L a)) * ‖θ‖ := by
    calc ‖∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * expRem1 (G.arrowVec c a ⬝ᵥ θ) *
            zeroSumEmbed i₀ (Pi.single k 1) (G.src a)‖
        ≤ ∑ a : A, ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) * expRem1 (G.arrowVec c a ⬝ᵥ θ) *
            zeroSumEmbed i₀ (Pi.single k 1) (G.src a)‖ := norm_sum_le _ _
      _ ≤ ∑ a : A, (L a * Real.exp (L a)) * ‖θ‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hdot := abs_dotProduct_le_sum_abs_mul_norm (G.arrowVec c a) θ
          have hdot1 : |G.arrowVec c a ⬝ᵥ θ| ≤ L a :=
            hdot.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) hθ)
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |G.arrowVec c a ⬝ᵥ θ| * ‖expRem1 (G.arrowVec c a ⬝ᵥ θ)‖ *
                  ‖zeroSumEmbed i₀ (Pi.single k (1 : ℂ)) (G.src a)‖
              ≤ (L a * ‖θ‖) * Real.exp (L a) * 1 := by
                refine mul_le_mul ?_ (hsingle _) (norm_nonneg _) (by positivity)
                exact mul_le_mul hdot ((norm_expRem1_le _).trans (Real.exp_le_exp.2 hdot1))
                  (norm_nonneg _) (by positivity)
            _ = (L a * Real.exp (L a)) * ‖θ‖ := by ring
      _ = (∑ a : A, L a * Real.exp (L a)) * ‖θ‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ a : A, L a * Real.exp (L a)) * ‖θ‖ := by nlinarith [norm_nonneg θ]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hnum hm.le

/-- The bottom-left block `c_blk(θ)` is `O(‖θ‖²)` for `‖θ‖ ≤ 1`. -/
theorem exists_norm_conjBlockC_le [Nonempty F] {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    (i₀ : F) :
    ∃ C > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ 1 → ‖G.conjBlockC c i₀ θ‖ ≤ C * ‖θ‖ ^ 2 := by
  let L : A → ℝ := fun a => ∑ k : Fin d, |G.arrowVec c a k|
  have hm : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨2 * (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)), by positivity, fun θ hθ => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [G.conjBlockC_apply_eq hh i₀ θ j]
  have hsum_all : ∑ a : A, ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 *
      expRem2 (G.arrowVec c a ⬝ᵥ θ)‖ ≤ (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by
    calc ∑ a : A, ‖((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)‖
        ≤ ∑ a : A, (L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hdot := abs_dotProduct_le_sum_abs_mul_norm (G.arrowVec c a) θ
          have hdot1 : |G.arrowVec c a ⬝ᵥ θ| ≤ L a :=
            hdot.trans (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => abs_nonneg _) hθ)
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
          calc |G.arrowVec c a ⬝ᵥ θ| ^ 2 * ‖expRem2 (G.arrowVec c a ⬝ᵥ θ)‖
              ≤ (L a * ‖θ‖) ^ 2 * Real.exp (L a) :=
                mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hdot 2)
                  ((norm_expRem2_le _).trans (Real.exp_le_exp.2 hdot1))
                  (norm_nonneg _) (by positivity)
            _ = (L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by ring
      _ = (∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by
          nlinarith [sq_nonneg ‖θ‖]
  have h1 : ‖∑ a ∈ Finset.univ.filter (fun a => G.tgt a = j.1),
      ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)‖ ≤
      (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 :=
    (norm_sum_le _ _).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        norm_nonneg _).trans hsum_all)
  have h2 : ‖(∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) /
      (Fintype.card F : ℂ)‖ ≤ (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hm).trans ((norm_sum_le _ _).trans hsum_all)
  calc ‖(∑ a ∈ Finset.univ.filter (fun a => G.tgt a = j.1),
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) -
        (∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) /
          (Fintype.card F : ℂ)‖
      ≤ ‖∑ a ∈ Finset.univ.filter (fun a => G.tgt a = j.1),
          ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)‖ +
        ‖(∑ a : A, ((G.arrowVec c a ⬝ᵥ θ : ℝ) : ℂ) ^ 2 * expRem2 (G.arrowVec c a ⬝ᵥ θ)) /
          (Fintype.card F : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * (1 + ∑ a : A, L a ^ 2 * Real.exp (L a)) * ‖θ‖ ^ 2 := by linarith

/-- The zero-sum block `H(0)` is invertible: its determinant does not vanish. -/
theorem det_conjBlockH_zero_ne_zero [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (c : F → Fin d → ℝ) (i₀ : F) :
    (G.conjBlockH c i₀ 0).det ≠ 0 := by
  intro hdet
  obtain ⟨w, hw_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hsum : ∑ i : F, (G.symbol 0 *ᵥ zeroSumEmbed i₀ w) i = 0 := by
    rw [← G.conjSymbol_zero c, G.sum_conjSymbol_mulVec hb c 0]
    simp [arrowPhase]
  have hne : ∀ j : {i : F // i ≠ i₀}, (G.symbol 0 *ᵥ zeroSumEmbed i₀ w) j.1 = 0 := by
    intro j
    have h0 := congrFun hmul j
    rw [G.conjBlockH_mulVec_apply, G.conjBlockB_zero hb c i₀, zero_dotProduct, sub_zero,
      G.conjSymbol_zero] at h0
    exact h0
  have hsym : G.symbol 0 *ᵥ zeroSumEmbed i₀ w = 0 := by
    funext i
    by_cases hi : i = i₀
    · rw [hi]
      have herase := Finset.add_sum_erase Finset.univ
        (fun k => (G.symbol 0 *ᵥ zeroSumEmbed i₀ w) k) (Finset.mem_univ i₀)
      have hrest : ∑ k ∈ Finset.univ.erase i₀, (G.symbol 0 *ᵥ zeroSumEmbed i₀ w) k = 0 :=
        Finset.sum_eq_zero fun k hk => hne ⟨k, (Finset.mem_erase.1 hk).1⟩
      rw [hrest, add_zero] at herase
      exact herase.trans hsum
    · exact hne ⟨i, hi⟩
  obtain ⟨α, hα⟩ := (G.symbol_zero_mulVec_eq_zero_iff hc hb hd).1 hsym
  have hm : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hα0 : α = 0 := by
    have hs := sum_zeroSumEmbed i₀ w
    rw [hα, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.1 hs).resolve_left hm
  rw [hα0] at hα
  have hw0 : w = 0 := zeroSumEmbed_injective i₀ (hα.trans (zeroSumEmbed_zero i₀).symm)
  exact hw_ne hw0

theorem isUnit_conjBlockH_zero [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (c : F → Fin d → ℝ) (i₀ : F) :
    IsUnit (G.conjBlockH c i₀ 0) :=
  (Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 (G.det_conjBlockH_zero_ne_zero hc hb hd c i₀))

/-- When `H(θ)` is invertible and the Schur complement `s(θ)` is nonzero, `schurInvMatrix` is the
right (hence two-sided) inverse of `D_θ⁻¹ T(θ) D_θ`. -/
theorem conjSymbol_mul_schurInvMatrix [Nonempty F] (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (hH : (G.conjBlockH c i₀ θ).det ≠ 0) (hs : G.schurComp c i₀ θ ≠ 0) :
    G.conjSymbol c θ * G.schurInvMatrix c i₀ θ = 1 := by
  have hH_unit : IsUnit (G.conjBlockH c i₀ θ) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hH)
  have hH_mul : G.conjBlockH c i₀ θ * (G.conjBlockH c i₀ θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hH)
  have hm : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  ext i j
  have hcol : G.conjSymbol c θ *ᵥ (fun k => G.schurInvMatrix c i₀ θ k j) = Pi.single j 1 := by
    set y : {k : F // k ≠ i₀} → ℂ :=
      fun k => (if k.1 = j then (1 : ℂ) else 0) - (Fintype.card F : ℂ)⁻¹
    set α : ℂ :=
      (G.schurComp c i₀ θ)⁻¹ *
        ((Fintype.card F : ℂ)⁻¹ - G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y))
    set w : {k : F // k ≠ i₀} → ℂ :=
      (G.conjBlockH c i₀ θ)⁻¹ *ᵥ (y - α • G.conjBlockC c i₀ θ)
    have hvec : (fun k => G.schurInvMatrix c i₀ θ k j) = (fun _ => α) + zeroSumEmbed i₀ w := rfl
    set v := G.conjSymbol c θ *ᵥ ((fun _ => α) + zeroSumEmbed i₀ w)
    have hHw : G.conjBlockH c i₀ θ *ᵥ w = y - α • G.conjBlockC c i₀ θ := by
      simp only [w, Matrix.mulVec_mulVec, hH_mul, Matrix.one_mulVec]
    have havg : avgType v = (Fintype.card F : ℂ)⁻¹ := by
      rw [G.avgType_conjSymbol_mulVec_decomp c i₀ θ α w]
      have hbw : G.conjBlockB c i₀ θ ⬝ᵥ w =
          G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y) -
            α * (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ)) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
          smul_eq_mul]
      rw [hbw]
      have hcalc : G.conjBlockA c θ * α +
          (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y) -
            α * (G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ))) =
          G.schurComp c i₀ θ * α +
            G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ y) := by
        rw [schurComp]; ring
      rw [hcalc]
      simp only [α]
      rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
      ring
    have hsub : ∀ k : {k : F // k ≠ i₀}, v k.1 - avgType v = y k := by
      intro k
      rw [G.conjSymbol_mulVec_decomp_sub_avg c i₀ θ α w k, hHw]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvec]
    change v = Pi.single j 1
    rw [eq_avgType_add_zeroSumEmbed i₀ v, eq_avgType_add_zeroSumEmbed i₀ (Pi.single j 1)]
    have havg_single : avgType (Pi.single j (1 : ℂ)) = (Fintype.card F : ℂ)⁻¹ := by
      simp [avgType, one_div]
    rw [havg, havg_single]
    congr 1
    congr 1
    funext k
    have hk := hsub k
    rw [havg] at hk
    exact hk.trans (by simp [y, Pi.single_apply])
  have h1 : (G.conjSymbol c θ * G.schurInvMatrix c i₀ θ) i j =
      (G.conjSymbol c θ *ᵥ fun k => G.schurInvMatrix c i₀ θ k j) i := rfl
  rw [h1, hcol, Pi.single_apply, Matrix.one_apply]

theorem conjSymbol_inv_eq_schurInvMatrix [Nonempty F] (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (hH : (G.conjBlockH c i₀ θ).det ≠ 0) (hs : G.schurComp c i₀ θ ≠ 0) :
    (G.conjSymbol c θ)⁻¹ = G.schurInvMatrix c i₀ θ :=
  Matrix.inv_eq_right_inv (G.conjSymbol_mul_schurInvMatrix c i₀ θ hH hs)

theorem symbol_inv_eq_conj_schurInvMatrix [Nonempty F] (c : F → Fin d → ℝ) (i₀ : F) (θ : Fin d → ℝ)
    (hH : (G.conjBlockH c i₀ θ).det ≠ 0) (hs : G.schurComp c i₀ θ ≠ 0) :
    (G.symbol θ)⁻¹ = conjDiag c θ * G.schurInvMatrix c i₀ θ * conjDiagInv c θ := by
  refine Matrix.inv_eq_right_inv ?_
  have hmul := G.conjSymbol_mul_schurInvMatrix c i₀ θ hH hs
  calc G.symbol θ * (conjDiag c θ * G.schurInvMatrix c i₀ θ * conjDiagInv c θ)
      = conjDiag c θ * ((conjDiagInv c θ * G.symbol θ * conjDiag c θ) *
          G.schurInvMatrix c i₀ θ) * conjDiagInv c θ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (conjDiag c θ) (conjDiagInv c θ), conjDiag_mul_conjDiagInv,
          Matrix.one_mul]
    _ = conjDiag c θ * 1 * conjDiagInv c θ := by rw [← conjSymbol, hmul]
    _ = 1 := by rw [Matrix.mul_one, conjDiag_mul_conjDiagInv]

theorem continuous_conjSymbol (c : F → Fin d → ℝ) :
    Continuous fun θ : Fin d → ℝ => G.conjSymbol c θ := by
  have hD : Continuous fun θ : Fin d → ℝ => conjDiag c θ := by
    refine continuous_matrix fun i j => ?_
    by_cases h : i = j
    · subst h
      simp only [conjDiag, Matrix.diagonal_apply_eq, offsetPhase]
      have hdot : Continuous fun θ : Fin d → ℝ => c i ⬝ᵥ θ :=
        continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)
      exact (Complex.continuous_ofReal.comp hdot).mul continuous_const |>.cexp
    · simp only [conjDiag, Matrix.diagonal_apply_ne _ h]
      exact continuous_const
  have hDi : Continuous fun θ : Fin d → ℝ => conjDiagInv c θ := by
    have : (fun θ : Fin d → ℝ => conjDiagInv c θ) = fun θ => conjDiag c (-θ) := rfl
    rw [this]
    exact hD.comp continuous_neg
  exact (hDi.mul G.continuous_symbol).mul hD

theorem continuous_conjBlockH (c : F → Fin d → ℝ) (i₀ : F) :
    Continuous fun θ : Fin d → ℝ => G.conjBlockH c i₀ θ := by
  have hcs := G.continuous_conjSymbol c
  have hentry : ∀ i j : F, Continuous fun θ : Fin d → ℝ => G.conjSymbol c θ i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hcs)
  have hB : ∀ k : {i : F // i ≠ i₀}, Continuous fun θ : Fin d → ℝ => G.conjBlockB c i₀ θ k := by
    intro k
    unfold conjBlockB avgType
    exact (continuous_finsetSum _ fun i _ => (hentry i k.1).sub (hentry i i₀)).div_const _
  refine continuous_matrix fun j k => ?_
  simp only [conjBlockH, Matrix.of_apply]
  exact ((hentry j.1 k.1).sub (hentry j.1 i₀)).sub (hB k)

/-- Near `θ = 0`, `H(θ)` stays invertible with uniformly bounded inverse. -/
theorem exists_conjBlockH_inv_bound [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) (c : F → Fin d → ℝ) (i₀ : F) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ M > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ δ →
      (G.conjBlockH c i₀ θ).det ≠ 0 ∧ ‖(G.conjBlockH c i₀ θ)⁻¹‖ ≤ M := by
  have hdet0 : (G.conjBlockH c i₀ 0).det ≠ 0 := G.det_conjBlockH_zero_ne_zero hc hb hd c i₀
  have hcont_det : Continuous fun θ : Fin d → ℝ => (G.conjBlockH c i₀ θ).det :=
    (G.continuous_conjBlockH c i₀).matrix_det
  have hopen : IsOpen {θ : Fin d → ℝ | (G.conjBlockH c i₀ θ).det ≠ 0} :=
    isOpen_ne.preimage hcont_det
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 hopen 0 hdet0
  let δ := min 1 (r / 2)
  have hδ_pos : 0 < δ := lt_min one_pos (half_pos hr_pos)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hne : ∀ θ ∈ Metric.closedBall (0 : Fin d → ℝ) δ, (G.conjBlockH c i₀ θ).det ≠ 0 := by
    intro θ hθ
    apply hr_sub
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hθ
    exact hθ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))
  have hcont_inv : ContinuousOn (fun θ : Fin d → ℝ => (G.conjBlockH c i₀ θ)⁻¹)
      (Metric.closedBall 0 δ) := by
    have heq : Set.EqOn (fun θ => (G.conjBlockH c i₀ θ)⁻¹)
        (fun θ => ((G.conjBlockH c i₀ θ).det)⁻¹ • (G.conjBlockH c i₀ θ).adjugate)
        (Metric.closedBall 0 δ) := by
      intro θ _
      dsimp only
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    refine ContinuousOn.congr ?_ heq
    have hcont_adj : Continuous fun θ : Fin d → ℝ => (G.conjBlockH c i₀ θ).adjugate :=
      (G.continuous_conjBlockH c i₀).matrix_adjugate
    exact (hcont_det.continuousOn.inv₀ hne).smul hcont_adj.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Fin d → ℝ) δ).exists_bound_of_continuousOn hcont_inv
  refine ⟨δ, hδ_pos, hδ_le1, max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun θ hθ => ?_⟩
  have hmem : θ ∈ Metric.closedBall (0 : Fin d → ℝ) δ := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact ⟨hne θ hmem, (hM θ hmem).trans (le_max_left _ _)⟩

/-- The Schur complement satisfies `s(θ) = p(θ)/m + O(‖θ‖³)` near `θ = 0`. -/
theorem exists_norm_schurComp_sub_le [Nonempty F] (hc : G.IsConnected) (hb : G.IsBalanced)
    (hd : G.HasZeroDrift) {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ C > 0, ∀ θ : Fin d → ℝ, ‖θ‖ ≤ δ →
      (G.conjBlockH c i₀ θ).det ≠ 0 ∧
      ‖G.schurComp c i₀ θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ ≤ C * ‖θ‖ ^ 3 := by
  obtain ⟨δ, hδ_pos, hδ_le1, M, hM_pos, hH⟩ := G.exists_conjBlockH_inv_bound hc hb hd c i₀
  obtain ⟨CA, hCA_pos, hA⟩ := G.exists_norm_conjBlockA_sub_le hh
  obtain ⟨CB, hCB_pos, hB⟩ := G.exists_norm_conjBlockB_le hb c i₀
  obtain ⟨CC, hCC_pos, hC⟩ := G.exists_norm_conjBlockC_le hh i₀
  let n : ℝ := (Fintype.card {i : F // i ≠ i₀} : ℝ)
  refine ⟨δ, hδ_pos, hδ_le1, CA + n ^ 2 * CB * M * CC, by positivity, fun θ hθ => ?_⟩
  have hθ1 : ‖θ‖ ≤ 1 := hθ.trans hδ_le1
  obtain ⟨hdet, hHinv⟩ := hH θ hθ
  refine ⟨hdet, ?_⟩
  have hsub : G.schurComp c i₀ θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ) =
      (G.conjBlockA c θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)) -
        G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ) := by
    rw [schurComp]; ring
  rw [hsub]
  have hmulVec : ‖(G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ‖ ≤ n * M * (CC * ‖θ‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro j
    calc ‖∑ k : {i : F // i ≠ i₀}, (G.conjBlockH c i₀ θ)⁻¹ j k * G.conjBlockC c i₀ θ k‖
        ≤ ∑ k : {i : F // i ≠ i₀}, ‖(G.conjBlockH c i₀ θ)⁻¹ j k * G.conjBlockC c i₀ θ k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k : {i : F // i ≠ i₀}, M * (CC * ‖θ‖ ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans hHinv))
            ((norm_le_pi_norm _ k).trans (hC θ hθ1)) (norm_nonneg _) hM_pos.le
      _ = n * M * (CC * ‖θ‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hdot : ‖G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ)‖ ≤
      n ^ 2 * CB * M * CC * ‖θ‖ ^ 3 := by
    calc ‖∑ j : {i : F // i ≠ i₀},
            G.conjBlockB c i₀ θ j * ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ) j‖
        ≤ ∑ j : {i : F // i ≠ i₀},
            ‖G.conjBlockB c i₀ θ j * ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ) j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : {i : F // i ≠ i₀}, (CB * ‖θ‖) * (n * M * (CC * ‖θ‖ ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          exact mul_le_mul ((norm_le_pi_norm _ j).trans (hB θ hθ1))
            ((norm_le_pi_norm _ j).trans hmulVec) (norm_nonneg _) (by positivity)
      _ = n ^ 2 * CB * M * CC * ‖θ‖ ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc ‖(G.conjBlockA c θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)) -
          G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ)‖
      ≤ ‖G.conjBlockA c θ - (G.symbolQuadForm c θ : ℂ) / (Fintype.card F : ℂ)‖ +
        ‖G.conjBlockB c i₀ θ ⬝ᵥ ((G.conjBlockH c i₀ θ)⁻¹ *ᵥ G.conjBlockC c i₀ θ)‖ :=
        norm_sub_le _ _
    _ ≤ CA * ‖θ‖ ^ 3 + n ^ 2 * CB * M * CC * ‖θ‖ ^ 3 := add_le_add (hA θ hθ1) hdot
    _ = (CA + n ^ 2 * CB * M * CC) * ‖θ‖ ^ 3 := by ring

end BlockForm

end PeriodicGraph

end RandomSandpile
