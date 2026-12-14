import SandpilePercolationBall.Continuum.SecondOrderQuadratic
import SandpilePercolationBall.Lattice.Basic
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Harmonic quadratics in coordinates and their rational approximations

For coefficients `c ∈ ℝ`, `ℓ ∈ ℝ^d` and `b ∈ ℝ^{d × d}`, the function
`harmonicQuadratic c ℓ b` is the harmonic part of the quadratic polynomial
`c + ∑ᵢ ℓᵢ Xᵢ + ∑ᵢⱼ bᵢⱼ Xᵢ Xⱼ / 2` on `ℝ^d`: the trace of `b` is removed through the multiple
`(∑ᵢ bᵢᵢ / d) |X|²` of `|X|²`, so that the result is harmonic.

* `isHarmonicQuadratic_harmonicQuadratic`: `harmonicQuadratic c ℓ b` is a harmonic quadratic.
* `IsHarmonicQuadratic.exists_eq_harmonicQuadratic`: conversely, every harmonic quadratic on
  `ℝ^d` is of the form `harmonicQuadratic c ℓ b`.
* `RatQuadratic`: the countable family of coefficients `(c, ℓ, b)` with rational entries, and
  `RatQuadratic.toFun` the corresponding harmonic quadratics.
* `IsHarmonicQuadratic.exists_ratQuadratic_abs_sub_le`: every harmonic quadratic is approximated
  uniformly on bounded sets by harmonic quadratics with rational coefficients.
* `exists_dist_ratPoint_lt`: points with rational coordinates are dense in `ℝ^d`.
-/

open InnerProductSpace Set Filter Topology Laplacian

namespace SandpileBall

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A function `c + ℓ(X) + b(X, X) / 2`, with `b` symmetric of trace zero in some orthonormal
basis, is a harmonic quadratic. -/
theorem isHarmonicQuadratic_of_sum_eq_zero {Q : E → ℝ} {c : ℝ} {ℓ : E →L[ℝ] ℝ}
    {b : E →L[ℝ] E →L[ℝ] ℝ} (hb : ∀ u v, b u v = b v u) (hQ : ∀ X, Q X = c + ℓ X + b X X / 2)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (htr : ∑ i, b (e i) (e i) = 0) :
    IsHarmonicQuadratic Q := by
  refine ⟨fun x _ => ⟨?_, Eventually.of_forall fun y => ?_⟩, c, ℓ, b, hb, hQ⟩
  · rw [show Q = fun Y => c + ℓ Y + b Y Y / 2 from funext hQ]
    fun_prop
  · rw [laplacian_eq_sum_fderiv_fderiv e, fderiv_fderiv_quadratic hb hQ]
    exact htr

end General

variable {d : ℕ}

/-! ### Harmonic quadratics in coordinates -/

/-- The harmonic part of the quadratic with coefficients `c, ℓ, b`:
`c + ∑ᵢ ℓᵢ Xᵢ + (∑ᵢⱼ bᵢⱼ Xᵢ Xⱼ - (∑ᵢ bᵢᵢ / d) |X|²) / 2`. -/
noncomputable def harmonicQuadratic (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (X : Space d) : ℝ :=
  c + ∑ i, ℓ i * X i + (∑ i, ∑ j, b i j * X i * X j - (∑ i, b i i) / d * ‖X‖ ^ 2) / 2

/-- The linear form `u ↦ ∑ᵢ ℓᵢ uᵢ` of `harmonicQuadratic c ℓ b`. -/
noncomputable def harmonicQuadraticLin (ℓ : Fin d → ℝ) : Space d →L[ℝ] ℝ :=
  ∑ i, ℓ i • (EuclideanSpace.proj i : Space d →L[ℝ] ℝ)

theorem harmonicQuadraticLin_apply (ℓ : Fin d → ℝ) (u : Space d) :
    harmonicQuadraticLin ℓ u = ∑ i, ℓ i * u i := by
  simp [harmonicQuadraticLin]

/-- The symmetric bilinear form of `harmonicQuadratic c ℓ b`:
`(u, v) ↦ ∑ᵢⱼ (bᵢⱼ + bⱼᵢ) / 2 uᵢ vⱼ - (∑ᵢ bᵢᵢ / d) ∑ᵢ uᵢ vᵢ`. -/
noncomputable def harmonicQuadraticBilin (b : Fin d → Fin d → ℝ) :
    Space d →L[ℝ] Space d →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((b i j + b j i) / 2) • (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj j : Space d →L[ℝ] ℝ) -
    ((∑ i, b i i) / d) • ∑ i, (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).smulRight
      (EuclideanSpace.proj i : Space d →L[ℝ] ℝ)

theorem harmonicQuadraticBilin_apply (b : Fin d → Fin d → ℝ) (u v : Space d) :
    harmonicQuadraticBilin b u v =
      ∑ i, ∑ j, (b i j + b j i) / 2 * (u i * v j) - (∑ i, b i i) / d * ∑ i, u i * v i := by
  simp [harmonicQuadraticBilin, ContinuousLinearMap.smulRight_apply]

theorem harmonicQuadraticBilin_comm (b : Fin d → Fin d → ℝ) (u v : Space d) :
    harmonicQuadraticBilin b u v = harmonicQuadraticBilin b v u := by
  rw [harmonicQuadraticBilin_apply, harmonicQuadraticBilin_apply,
    Finset.sum_comm (f := fun i j => (b i j + b j i) / 2 * (v i * u j))]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)

theorem harmonicQuadratic_eq (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (X : Space d) :
    harmonicQuadratic c ℓ b X =
      c + harmonicQuadraticLin ℓ X + harmonicQuadraticBilin b X X / 2 := by
  have h1 : ∑ i, ∑ j, (b i j + b j i) / 2 * (X i * X j) = ∑ i, ∑ j, b i j * X i * X j := by
    have h2 : ∑ i, ∑ j, b j i * X j * X i = ∑ i, ∑ j, b i j * X i * X j := Finset.sum_comm
    have h3 : ∑ i, ∑ j, (b i j + b j i) / 2 * (X i * X j) =
        (∑ i, ∑ j, b i j * X i * X j + ∑ i, ∑ j, b j i * X j * X i) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h3, h2]
    ring
  have h4 : ‖X‖ ^ 2 = ∑ i, X i * X i := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [sq]
  rw [harmonicQuadratic, harmonicQuadraticBilin_apply, h1, h4, harmonicQuadraticLin_apply]

/-- The bilinear form of `harmonicQuadratic c ℓ b` has trace zero. -/
theorem sum_harmonicQuadraticBilin_basisFun (b : Fin d → Fin d → ℝ) :
    ∑ k, harmonicQuadraticBilin b (EuclideanSpace.basisFun (Fin d) ℝ k)
      (EuclideanSpace.basisFun (Fin d) ℝ k) = 0 := by
  simp only [harmonicQuadraticBilin_apply, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    add_self_div_two, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd), sub_self]

theorem isHarmonicQuadratic_harmonicQuadratic (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    IsHarmonicQuadratic (harmonicQuadratic c ℓ b) :=
  isHarmonicQuadratic_of_sum_eq_zero (harmonicQuadraticBilin_comm b) (harmonicQuadratic_eq c ℓ b)
    (EuclideanSpace.basisFun (Fin d) ℝ) (sum_harmonicQuadraticBilin_basisFun b)

theorem continuous_harmonicQuadratic (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) :
    Continuous (harmonicQuadratic c ℓ b) :=
  continuousOn_univ.mp (isHarmonicQuadratic_harmonicQuadratic c ℓ b).1.contDiffOn.continuousOn

/-- Every harmonic quadratic on `ℝ^d` is of the form `harmonicQuadratic c ℓ b`. -/
theorem IsHarmonicQuadratic.exists_eq_harmonicQuadratic {Q : Space d → ℝ}
    (hQ : IsHarmonicQuadratic Q) :
    ∃ (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ), Q = harmonicQuadratic c ℓ b := by
  obtain ⟨hh, c, ℓ, b, hb, hQ⟩ := hQ
  set e := EuclideanSpace.basisFun (Fin d) ℝ
  have htr : ∑ i, b (e i) (e i) = 0 := sum_eq_zero_of_harmonicOnNhd_quadratic hh hb hQ e
  refine ⟨c, fun i => ℓ (e i), fun i j => b (e i) (e j), funext fun X => ?_⟩
  have hX : ∑ i, X i • e i = X := e.sum_repr X
  have hℓ : ℓ X = ∑ i, ℓ (e i) * X i := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hbX : b X X = ∑ i, ∑ j, b (e i) (e j) * X i * X j := by
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hQ, harmonicQuadratic, htr, zero_div, zero_mul, sub_zero, hℓ, hbX]

/-! ### Approximation by rational coefficients -/

theorem harmonicQuadratic_sub (c c' : ℝ) (ℓ ℓ' : Fin d → ℝ) (b b' : Fin d → Fin d → ℝ)
    (X : Space d) :
    harmonicQuadratic c ℓ b X - harmonicQuadratic c' ℓ' b' X =
      harmonicQuadratic (c - c') (ℓ - ℓ') (b - b') X := by
  simp only [harmonicQuadratic, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- A bound on `harmonicQuadratic c ℓ b` on the ball of radius `K` in terms of a bound `ε` on
its coefficients. -/
theorem abs_harmonicQuadratic_le {c : ℝ} {ℓ : Fin d → ℝ} {b : Fin d → Fin d → ℝ} {ε K : ℝ}
    (hc : |c| ≤ ε) (hℓ : ∀ i, |ℓ i| ≤ ε) (hb : ∀ i j, |b i j| ≤ ε) {X : Space d}
    (hX : ‖X‖ ≤ K) :
    |harmonicQuadratic c ℓ b X| ≤ ε * (1 + d * K + d ^ 2 * K ^ 2 + K ^ 2) := by
  have hε : 0 ≤ ε := (abs_nonneg c).trans hc
  have hK : 0 ≤ K := (norm_nonneg X).trans hX
  have hXi : ∀ i, |X i| ≤ K := fun i => by
    have := PiLp.norm_apply_le X i
    rw [Real.norm_eq_abs] at this
    exact this.trans hX
  have h1 : |∑ i, ℓ i * X i| ≤ d * (ε * K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |ℓ i * X i| ≤ ∑ _i : Fin d, ε * K := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hℓ i) (hXi i) (abs_nonneg _) hε
      _ = d * (ε * K) := by simp
  have h2 : |∑ i, ∑ j, b i j * X i * X j| ≤ d * (d * (ε * K * K)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |∑ j, b i j * X i * X j| ≤ ∑ _i : Fin d, d * (ε * K * K) :=
          Finset.sum_le_sum fun i _ => by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc ∑ j, |b i j * X i * X j| ≤ ∑ _j : Fin d, ε * K * K :=
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_mul, abs_mul]
                    exact mul_le_mul (mul_le_mul (hb i j) (hXi i) (abs_nonneg _) hε) (hXi j)
                      (abs_nonneg _) (by positivity)
              _ = d * (ε * K * K) := by simp
      _ = d * (d * (ε * K * K)) := by simp
  have h3 : |(∑ i, b i i) / d * ‖X‖ ^ 2| ≤ ε * K ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖X‖ ^ 2)]
    have htr : |(∑ i, b i i) / d| ≤ ε := by
      rcases eq_or_ne d 0 with rfl | hd
      · simpa using hε
      · rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
        calc |∑ i, b i i| ≤ ∑ i, |b i i| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin d, ε := Finset.sum_le_sum fun i _ => hb i i
          _ = ε * d := by simp [mul_comm]
    exact mul_le_mul htr (pow_le_pow_left₀ (norm_nonneg _) hX 2) (by positivity) hε
  have hp : 0 ≤ (d : ℝ) * (d * (ε * K * K)) := by positivity
  have hq : 0 ≤ ε * K ^ 2 := by positivity
  rw [harmonicQuadratic]
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hc
  obtain ⟨h1₁, h1₂⟩ := abs_le.mp h1
  obtain ⟨h2₁, h2₂⟩ := abs_le.mp h2
  obtain ⟨h3₁, h3₂⟩ := abs_le.mp h3
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- A real number is approximated by rationals. -/
private theorem exists_rat_abs_sub_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ, |x - q| < ε := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩

/-- A quadratic polynomial with rational coefficients. -/
structure RatQuadratic (d : ℕ) where
  /-- The constant coefficient. -/
  c : ℚ
  /-- The linear coefficients. -/
  ℓ : Fin d → ℚ
  /-- The quadratic coefficients. -/
  b : Fin d → Fin d → ℚ

instance : Countable (RatQuadratic d) := by
  refine Function.Injective.countable (f := fun q : RatQuadratic d => (q.c, q.ℓ, q.b)) ?_
  rintro ⟨c, ℓ, b⟩ ⟨c', ℓ', b'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The harmonic quadratic with the rational coefficients `q`. -/
noncomputable def RatQuadratic.toFun (q : RatQuadratic d) : Space d → ℝ :=
  harmonicQuadratic q.c (fun i => q.ℓ i) (fun i j => q.b i j)

theorem RatQuadratic.isHarmonicQuadratic (q : RatQuadratic d) : IsHarmonicQuadratic q.toFun :=
  isHarmonicQuadratic_harmonicQuadratic _ _ _

theorem RatQuadratic.continuous_toFun (q : RatQuadratic d) : Continuous q.toFun :=
  continuous_harmonicQuadratic _ _ _

/-- The harmonic quadratic `harmonicQuadratic c ℓ b` is approximated uniformly on the ball of
radius `K` by harmonic quadratics with rational coefficients. -/
theorem exists_ratQuadratic_abs_sub_le (c : ℝ) (ℓ : Fin d → ℝ) (b : Fin d → Fin d → ℝ) (K : ℝ)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : RatQuadratic d, ∀ X : Space d, ‖X‖ ≤ K →
      |harmonicQuadratic c ℓ b X - q.toFun X| ≤ τ := by
  set K' := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  set M := 1 + d * K' + d ^ 2 * K' ^ 2 + K' ^ 2
  have hM : 0 < M := by positivity
  have hε : 0 < τ / M := div_pos hτ hM
  obtain ⟨qc, hqc⟩ := exists_rat_abs_sub_lt c hε
  choose qℓ hqℓ using fun i => exists_rat_abs_sub_lt (ℓ i) hε
  choose qb hqb using fun i j => exists_rat_abs_sub_lt (b i j) hε
  refine ⟨⟨qc, qℓ, qb⟩, fun X hX => ?_⟩
  rw [RatQuadratic.toFun, harmonicQuadratic_sub]
  calc _ ≤ τ / M * M := abs_harmonicQuadratic_le hqc.le (fun i => (hqℓ i).le)
        (fun i j => (hqb i j).le) (hX.trans (le_max_left K 0))
    _ = τ := div_mul_cancel₀ τ hM.ne'

/-- Every harmonic quadratic on `ℝ^d` is approximated uniformly on the ball of radius `K` by
harmonic quadratics with rational coefficients. -/
theorem IsHarmonicQuadratic.exists_ratQuadratic_abs_sub_le {Q : Space d → ℝ}
    (hQ : IsHarmonicQuadratic Q) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : RatQuadratic d, ∀ X : Space d, ‖X‖ ≤ K → |Q X - q.toFun X| ≤ τ := by
  obtain ⟨c, ℓ, b, rfl⟩ := hQ.exists_eq_harmonicQuadratic
  exact SandpileBall.exists_ratQuadratic_abs_sub_le c ℓ b K hτ

/-! ### Points with rational coordinates -/

/-- The point of `ℝ^d` with the rational coordinates `q`. -/
noncomputable def ratPoint (q : Fin d → ℚ) : Space d := WithLp.toLp 2 (fun i => (q i : ℝ))

theorem ratPoint_apply (q : Fin d → ℚ) (i : Fin d) : ratPoint q i = q i := rfl

theorem denseRange_ratPoint : DenseRange (ratPoint (d := d)) :=
  (WithLp.toLp_surjective 2).denseRange.comp
    (DenseRange.piMap fun _ => Rat.denseRange_cast) (PiLp.continuous_toLp 2 _)

theorem exists_dist_ratPoint_lt (X : Space d) {η : ℝ} (hη : 0 < η) :
    ∃ q : Fin d → ℚ, dist (ratPoint q) X < η := by
  obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp denseRange_ratPoint X η hη
  exact ⟨q, by rwa [dist_comm]⟩

end SandpileBall
