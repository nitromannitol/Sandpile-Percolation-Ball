import SandpilePercolationBall.Continuum.VisibleKernel

/-!
# The pair kernel is not a polynomial

Let `d ≥ 2`, `a ≠ 0` and let `K` be the pair kernel with parameters `(z, n, σ, B₁, w)`
(`dipolePairKernel`), with `n ≠ 0` and `(B₁, w) ≠ 0`. Then `K` agrees on no nonempty open set
avoiding the poles `z` and `z + σ n` with a function analytic on the whole space, in particular
with no polynomial and no harmonic polynomial
(`not_exists_analyticOnNhd_eqOn_dipolePairKernel`).

* For `σ ≠ 0`, `K = A₁ · ∇_z Γ(|X - z|) + A₂ · ∇_z Γ(|X - z - σ n|)` with `A₂ = w / σ` and
  `A₁ = B₁ - A₂`; the two poles are distinct and `(A₁, A₂) ≠ 0`, so the several-poles result
  `not_exists_analyticOnNhd_eqOn_sum_dipoleHessianKernel` applies.
* For `σ = 0`, `K = B₁ · ∇_z Γ(|X - z|) + (w ⊗ n) : D_z² Γ(|X - z|)`. Since `D_z² Γ` is
  trace-free off the pole, `w ⊗ n` may be replaced by its trace-free symmetric part
  `H = (w ⊗ n + n ⊗ w)/2 - (⟪w, n⟫/d) I` (`traceFreeSymmOuter`,
  `dipoleDerivKernel_eq_dipoleHessianKernel`), and `H = 0` forces `w = 0` for `n ≠ 0`, `d ≥ 2`
  (`eq_zero_of_traceFreeSymmOuter_eq_zero`). The dipole-plus-Hessian result
  `not_exists_analyticOnNhd_eqOn_dipoleHessianKernel` applies to `(B₁, H) ≠ 0`.
-/

open Set Filter Topology Metric InnerProductSpace

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The trace-free symmetric part of an outer product -/

/-- The trace-free symmetric part `(w ⊗ n + n ⊗ w)/2 - (⟪w, n⟫/d) I` of the outer product
`w ⊗ n`. -/
noncomputable def traceFreeSymmOuter (d : ℕ) (w n : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => (w i * n j + n i * w j) / 2 - if i = j then ⟪w, n⟫_ℝ / d else 0

theorem traceFreeSymmOuter_isSymm (w n : Space d) : (traceFreeSymmOuter d w n).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [traceFreeSymmOuter, Matrix.of_apply, eq_comm (a := j)]
  ring

private theorem inner_eq_sum (u v : Space d) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem traceFreeSymmOuter_trace (hd : d ≠ 0) (w n : Space d) :
    (traceFreeSymmOuter d w n).trace = 0 := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  simp only [Matrix.trace, Matrix.diag, traceFreeSymmOuter, Matrix.of_apply, ↓reduceIte,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inner_eq_sum w n]
  field_simp
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The quadratic form of `traceFreeSymmOuter d w n` is `⟪w, Y⟫ ⟪n, Y⟫ - ⟪w, n⟫ |Y|² / d`. -/
theorem inner_traceFreeSymmOuter (w n Y : Space d) :
    ⟪Y, (traceFreeSymmOuter d w n).toEuclideanLin Y⟫_ℝ =
      ⟪w, Y⟫_ℝ * ⟪n, Y⟫_ℝ - ⟪w, n⟫_ℝ * ‖Y‖ ^ 2 / d := by
  have hQ : ⟪Y, (traceFreeSymmOuter d w n).toEuclideanLin Y⟫_ℝ =
      ∑ i, ∑ j, traceFreeSymmOuter d w n i j * Y i * Y j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hterm : ∀ i j, traceFreeSymmOuter d w n i j * Y i * Y j =
      2⁻¹ * ((w i * Y i) * (n j * Y j)) + 2⁻¹ * ((n i * Y i) * (w j * Y j)) -
        if i = j then ⟪w, n⟫_ℝ / d * (Y i * Y j) else 0 := by
    intro i j
    simp only [traceFreeSymmOuter, Matrix.of_apply]
    split_ifs <;> ring
  rw [hQ, ← real_inner_self_eq_norm_sq, inner_eq_sum w Y, inner_eq_sum n Y, inner_eq_sum Y Y]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The Hessian term `(w ⊗ n) : D_z² Γ` with velocity `n` and moment `w` is the dipole-plus-Hessian
kernel with Hessian functional `traceFreeSymmOuter d w n`: since `D_z² Γ` is symmetric and
trace-free off the pole, only the trace-free symmetric part of `w ⊗ n` contributes. -/
theorem dipoleDerivKernel_eq_dipoleHessianKernel (hd : d ≠ 0) (z w n X : Space d) :
    dipoleDerivKernel d a z w n X = dipoleHessianKernel d a z 0 (traceFreeSymmOuter d w n) X := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  rw [dipoleDerivKernel, dipoleHessianKernel, inner_traceFreeSymmOuter, inner_zero_left,
    zero_div, zero_add]
  rcases eq_or_ne ‖X - z‖ 0 with h0 | h0
  · simp [h0, zero_pow hd]
  · field_simp
    ring

/-- For `n ≠ 0` and `d ≥ 2`, the trace-free symmetric part of `w ⊗ n` vanishes only for
`w = 0`. -/
theorem eq_zero_of_traceFreeSymmOuter_eq_zero (hd : 2 ≤ d) {w n : Space d} (hn : n ≠ 0)
    (h : traceFreeSymmOuter d w n = 0) : w = 0 := by
  have hQ : ∀ Y : Space d, ⟪w, Y⟫_ℝ * ⟪n, Y⟫_ℝ - ⟪w, n⟫_ℝ * ‖Y‖ ^ 2 / d = 0 := fun Y => by
    rw [← inner_traceFreeSymmOuter, h]
    simp
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hn' : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  -- Testing with `Y = n` gives `⟪w, n⟫ = 0`.
  have hwn : ⟪w, n⟫_ℝ = 0 := by
    have h1 := hQ n
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ⟪w, n⟫_ℝ * ‖n‖ ^ 2 * ((d - 1) / d) = 0 := by
      rw [← h1]
      field_simp
    simpa [hn', hd1, hd'] using h2
  -- Testing with `Y = w + n` gives `|w|² |n|² = 0`.
  have h3 := hQ (w + n)
  rw [inner_add_right, inner_add_right, hwn, real_inner_comm w n, hwn, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h3
  have h4 : ‖w‖ ^ 2 * ‖n‖ ^ 2 = 0 := by simpa using h3
  simpa [hn'] using h4

/-! ### The pair kernel is not a polynomial -/

/-- **The pair kernel is not analytic across its poles.** For `n ≠ 0` and `(B₁, w) ≠ 0`, the
pair kernel agrees on no nonempty open set `U` avoiding `z` and `z + σ n` with a function
analytic on the whole space (in particular with no polynomial). -/
theorem not_exists_analyticOnNhd_eqOn_dipolePairKernel (hd : 2 ≤ d) (ha : a ≠ 0)
    {z n B₁ w : Space d} {σ : ℝ} (hn : n ≠ 0) (h : (B₁, w) ≠ 0) {U : Set (Space d)}
    (hU : IsOpen U) (hne : U.Nonempty) (hz : z ∉ U) (hz' : z + σ • n ∉ U) :
    ¬ ∃ P : Space d → ℝ, AnalyticOnNhd ℝ P univ ∧
      EqOn (dipolePairKernel d a z n σ B₁ w) P U := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · -- The merged limit: a dipole plus a Hessian functional at `z`.
    have hK : dipolePairKernel d a z n 0 B₁ w =
        dipoleHessianKernel d a z B₁ (traceFreeSymmOuter d w n) := by
      funext X
      rw [dipolePairKernel_zero, dipoleDerivKernel_eq_dipoleHessianKernel (by omega),
        ← dipoleHessianKernel_zero_right, ← dipoleHessianKernel_add, add_zero, zero_add]
    rw [hK]
    refine not_exists_analyticOnNhd_eqOn_dipoleHessianKernel hd ha (traceFreeSymmOuter_isSymm w n)
      (fun h0 => h ?_) hU hne hz
    obtain ⟨hB₁, hH⟩ := Prod.mk_eq_zero.mp h0
    rw [hB₁, eq_zero_of_traceFreeSymmOuter_eq_zero hd hn hH, Prod.mk_zero_zero]
  · -- Two distinct poles `z` and `z + σ n`.
    set zs : Fin 2 → Space d := ![z, z + σ • n]
    set As : Fin 2 → Space d := ![B₁ - σ⁻¹ • w, σ⁻¹ • w]
    have hK : dipolePairKernel d a z n σ B₁ w = fun X =>
        ∑ k ∈ Finset.univ, dipoleHessianKernel d a (zs k) (As k) 0 X := by
      funext X
      simp [Fin.sum_univ_two, zs, As, dipolePairKernel_of_ne_zero _ _ hσ,
        dipoleHessianKernel_zero_right]
    have hne' : z ≠ z + σ • n := by
      intro h'
      have : σ • n = 0 := by simpa using h'.symm
      exact (smul_ne_zero hσ hn) this
    rw [hK]
    refine not_exists_analyticOnNhd_eqOn_sum_dipoleHessianKernel (B := fun _ => 0) hd ha ?_
      (fun _ _ => Matrix.isSymm_zero) ?_ hU hne ?_
    · intro i _ j _ hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij hne'
      · exact absurd hij.symm hne'
      · rfl
    · by_contra hall
      push Not at hall
      have h1 : σ⁻¹ • w = 0 := by
        simpa [As] using congrArg Prod.fst (hall 1 (Finset.mem_univ _))
      have hw : w = 0 := by simpa [hσ] using h1
      have h0 : B₁ - σ⁻¹ • w = 0 := by
        simpa [As] using congrArg Prod.fst (hall 0 (Finset.mem_univ _))
      rw [hw, smul_zero, sub_zero] at h0
      exact h (by rw [h0, hw, Prod.mk_zero_zero])
    · intro k _
      fin_cases k
      · exact hz
      · exact hz'

end SandpileBall
