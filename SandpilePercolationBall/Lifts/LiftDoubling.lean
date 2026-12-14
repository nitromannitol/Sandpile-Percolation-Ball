import SandpilePercolationBall.Lifts.LiftHom
import SandpilePercolationBall.Lifts.LiftNormEquiv

/-!
# Norm equivalence and doubling for lifts

Fix lifts `L k` of the homogeneous harmonic polynomials of degree `k ≤ j` at the center `z`
beyond the scale `T₀` (`IsHomLift`, exponent `δ > 0`). Section 2.1 of the proof uses that "their
norm at `s` is equivalent to the maximum absolute coefficient weighted by `s^k`, by (ii)".

* `exists_sum_pow_mul_polyNorm_le_ballSup_liftOf`: at scales `t ≥ T₀` where the density estimate
  holds and `t` is large, `∑_{k ≤ j} t^k ‖P_k‖ ≤ C N_t(liftOf L j P)`. Indeed the polynomial
  `P(· - z)` itself has `∑_k t^k ‖P_k‖ ≤ C' N_t(P(· - z))`
  (`exists_pow_mul_polyNorm_homComponent_le`), and the lift differs from it on `B_t` by at most
  `C_L t^{-δ} ∑_k t^k ‖P_k‖`, which is absorbed for large `t`.
* `exists_ballSup_liftOf_le_mul_ballSup`: the doubling property
  `N_r(liftOf L j P) ≤ C (r / t)^j N_t(liftOf L j P)` for `T₀ ≤ t ≤ r`, combining the above with
  the upper bound `N_r(liftOf L j P) ≤ (1 + C_L) ∑_k r^k ‖P_k‖ ≤ (1 + C_L) (r / t)^j ∑_k t^k ‖P_k‖`.
* `eq_zero_of_sum_pow_mul_polyNorm_le`: a polynomial whose weighted coefficients
  `∑_k t^k ‖P_k‖` vanish is zero; with the above, a lift vanishing on `V ∩ B_t(z)` is the lift of
  zero (uniqueness of coefficients).
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

private lemma rpow_natCast_sub_eq {t : ℝ} (ht : 0 < t) (k : ℕ) (δ : ℝ) :
    t ^ ((k : ℝ) - δ) = t ^ k * t ^ (-δ) := by
  rw [sub_eq_add_neg, Real.rpow_add ht, Real.rpow_natCast]

/-- `D t^{-δ} ≤ 1/2` once `t ≥ (2 D + 1)^{1/δ}`. -/
private lemma mul_rpow_neg_le_half {D δ t : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ)
    (ht : (2 * D + 1) ^ δ⁻¹ ≤ t) : D * t ^ (-δ) ≤ 1 / 2 := by
  have hpos : 0 < (2 * D + 1) ^ δ⁻¹ := Real.rpow_pos_of_pos (by linarith) _
  have ht0 : 0 < t := hpos.trans_le ht
  have h₁ : 2 * D + 1 ≤ t ^ δ := by
    calc 2 * D + 1 = ((2 * D + 1) ^ δ⁻¹) ^ δ := by
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ t ^ δ := Real.rpow_le_rpow hpos.le ht hδ.le
  have h₂ : 0 < t ^ δ := Real.rpow_pos_of_pos ht0 δ
  rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, div_le_iff₀ h₂]
  linarith

/-- **Coefficients of a lift.** There are `C` and `S`, depending only on `d`, `θ`, `C₀`, `j`, the
lift constant `C_L` and the exponent `δ`, such that at every scale `t ≥ max T₀ S` where the density
estimate holds, `∑_{k ≤ j} t^k ‖P_k‖ ≤ C N_t(liftOf L j P)`. -/
theorem exists_sum_pow_mul_polyNorm_le_ballSup_liftOf {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ) (j : ℕ)
    {CL δ : ℝ} (hCL : 0 ≤ CL) (hδ : 0 < δ) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ω : Config d) (z : Site d) (T₀ : ℝ)
      (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)),
      (∀ k ≤ j, IsHomLift ω z T₀ CL δ k (L k)) →
      ∀ t, T₀ ≤ t → S ≤ t → HasDensityAt ω θ 10 C₀ z t → ∀ P : harmonicPolys d j,
        ∑ k ∈ Finset.range (j + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) ≤
          C * ballSup ω z t (liftOf L j P) := by
  obtain ⟨Ce, Se, hCe0, hSe1, hCe⟩ := exists_pow_mul_polyNorm_homComponent_le (d := d) hθ C₀ j
  set D : ℝ := (j + 1) * Ce * CL with hD
  have hD0 : 0 ≤ D := by positivity
  refine ⟨2 * ((j + 1) * Ce), max Se (max ((2 * D + 1) ^ δ⁻¹) 1), by positivity,
    le_max_of_le_left hSe1, ?_⟩
  intro ω z T₀ L hL t hT₀t hSt hdens P
  have hSe : Se ≤ t := le_trans (le_max_left _ _) hSt
  have hS₂ : (2 * D + 1) ^ δ⁻¹ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hSt
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hSt
  have ht0 : 0 < t := by linarith
  set Wt : ℝ := ∑ k ∈ Finset.range (j + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ))
    with hWt
  have hW0 : 0 ≤ Wt := Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg ht0.le k)
    (polyNorm_nonneg _)
  set p : Site d → ℝ := fun x => (P : Space d → ℝ) (toEuclidean x - toEuclidean z) with hp
  -- the polynomial controls its coefficients
  have h₁ : Wt ≤ (j + 1) * Ce * ballSup ω z t p := by
    calc Wt ≤ ∑ _k ∈ Finset.range (j + 1), Ce * ballSup ω z t p :=
          Finset.sum_le_sum fun k hk => hCe ω z t hSe hdens P P.2 k
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      _ = (j + 1) * Ce * ballSup ω z t p := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  -- the lift is close to the polynomial
  have h₂ : ballSup ω z t (p - liftOf L j P) ≤ CL * t ^ (-δ) * Wt := by
    refine ballSup_le (mul_nonneg (mul_nonneg hCL (Real.rpow_nonneg ht0.le _)) hW0)
      fun x hx => ?_
    rw [Pi.sub_apply, abs_sub_comm]
    refine (abs_liftOf_sub_le hL P hT₀t hx).trans (le_of_eq ?_)
    rw [hWt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rpow_natCast_sub_eq ht0]
    ring
  have h₃ : ballSup ω z t p ≤ ballSup ω z t (liftOf L j P) + CL * t ^ (-δ) * Wt :=
    ballSup_le_add_sub.trans (add_le_add le_rfl h₂)
  have h₄ : D * t ^ (-δ) ≤ 1 / 2 := mul_rpow_neg_le_half hD0 hδ hS₂
  have h₅ : Wt ≤ (j + 1) * Ce * ballSup ω z t (liftOf L j P) + D * t ^ (-δ) * Wt := by
    calc Wt ≤ (j + 1) * Ce * ballSup ω z t p := h₁
      _ ≤ (j + 1) * Ce * (ballSup ω z t (liftOf L j P) + CL * t ^ (-δ) * Wt) :=
          mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = (j + 1) * Ce * ballSup ω z t (liftOf L j P) + D * t ^ (-δ) * Wt := by
          rw [hD]
          ring
  have h₆ : D * t ^ (-δ) * Wt ≤ 1 / 2 * Wt := mul_le_mul_of_nonneg_right h₄ hW0
  linarith

/-- **Uniqueness of coefficients.** At a scale `t` as in
`exists_sum_pow_mul_polyNorm_le_ballSup_liftOf`, a harmonic polynomial whose lift vanishes on
`V ∩ B_t(z)` is zero. -/
theorem eq_zero_of_sum_pow_mul_polyNorm_le {j : ℕ} {t C : ℝ} (ht : 0 < t)
    (P : harmonicPolys d j)
    (hP : ∑ k ∈ Finset.range (j + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) ≤
      C * 0) : P = 0 := by
  rw [mul_zero] at hP
  have hk : ∀ k ∈ Finset.range (j + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (pow_nonneg ht.le k)
      (polyNorm_nonneg _)).1 (le_antisymm hP (Finset.sum_nonneg fun k _ =>
        mul_nonneg (pow_nonneg ht.le k) (polyNorm_nonneg _)))
  refine Subtype.ext (funext fun X => ?_)
  rw [eq_sum_homComponent P.2 X, Submodule.coe_zero, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hkj => ?_
  have h₁ : polyNorm (homComponent k (P : Space d → ℝ)) = 0 := by
    have := hk k hkj
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (pow_ne_zero k ht.ne')
    · exact h
  have h₂ := eq_zero_of_polyNorm_eq_zero
    (homComponent_mem_homHarmonicPolys (P.2.1 0 (Set.mem_univ 0)) k) h₁
  rw [h₂, Pi.zero_apply]

/-- **Doubling for lifts.** There are `C` and `S`, depending only on `d`, `θ`, `C₀`, `j`, `C_L`
and `δ`, such that `N_r(liftOf L j P) ≤ C (r / t)^j N_t(liftOf L j P)` whenever
`max T₀ S ≤ t ≤ r` and the density estimate holds at the scale `t`. -/
theorem exists_ballSup_liftOf_le_mul_ballSup {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ) (j : ℕ)
    {CL δ : ℝ} (hCL : 0 ≤ CL) (hδ : 0 < δ) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ω : Config d) (z : Site d) (T₀ : ℝ)
      (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)),
      (∀ k ≤ j, IsHomLift ω z T₀ CL δ k (L k)) →
      ∀ t r, T₀ ≤ t → S ≤ t → t ≤ r → HasDensityAt ω θ 10 C₀ z t → ∀ P : harmonicPolys d j,
        ballSup ω z r (liftOf L j P) ≤ C * (r / t) ^ j * ballSup ω z t (liftOf L j P) := by
  obtain ⟨C, S, hC0, hS1, hC⟩ :=
    exists_sum_pow_mul_polyNorm_le_ballSup_liftOf (d := d) hθ C₀ j hCL hδ
  refine ⟨(1 + CL) * C, S, mul_nonneg (by linarith) hC0, hS1, ?_⟩
  intro ω z T₀ L hL t r hT₀t hSt htr hdens P
  have ht0 : 0 < t := by linarith
  have hrt : 1 ≤ r / t := (one_le_div ht0).2 htr
  have hrtj : 0 ≤ (r / t) ^ j := pow_nonneg (by linarith) j
  have hCL1 : 0 ≤ 1 + CL := by linarith
  have hsum := hC ω z T₀ L hL t hT₀t hSt hdens P
  have hup : ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) * r ^ k ≤
      (r / t) ^ j * ∑ k ∈ Finset.range (j + 1),
        t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hr : r ^ k = (r / t) ^ k * t ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero k ht0.ne')]
    rw [hr]
    have : (r / t) ^ k ≤ (r / t) ^ j := pow_le_pow_right₀ hrt hkj
    calc polyNorm (homComponent k (P : Space d → ℝ)) * ((r / t) ^ k * t ^ k)
        = (r / t) ^ k * (t ^ k * polyNorm (homComponent k (P : Space d → ℝ))) := by ring
      _ ≤ (r / t) ^ j * (t ^ k * polyNorm (homComponent k (P : Space d → ℝ))) :=
          mul_le_mul_of_nonneg_right this (mul_nonneg (pow_nonneg ht0.le k) (polyNorm_nonneg _))
  refine ballSup_le (mul_nonneg (mul_nonneg (mul_nonneg hCL1 hC0) hrtj) ballSup_nonneg)
    fun x hx => ?_
  refine (abs_liftOf_le hL hCL hδ.le P (hT₀t.trans htr) (by linarith) hx).trans ?_
  calc (1 + CL) * ∑ k ∈ Finset.range (j + 1), polyNorm (homComponent k (P : Space d → ℝ)) * r ^ k
      ≤ (1 + CL) * ((r / t) ^ j * (C * ballSup ω z t (liftOf L j P))) :=
        mul_le_mul_of_nonneg_left (hup.trans (mul_le_mul_of_nonneg_left hsum hrtj)) hCL1
    _ = (1 + CL) * C * (r / t) ^ j * ballSup ω z t (liftOf L j P) := by ring

end SandpileBall
