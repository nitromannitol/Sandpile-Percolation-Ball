import SandpilePercolationBall.LinearAlgebra.JetsTraceFree
import Mathlib.Order.ConditionallyCompleteLattice.Indexed

/-!
# The jets seen by one or two dipoles

Section 4.3 of the proof, display `(jets)`, in abstract form. Let `a₁, a₂ ∈ ℝ` and
`ξ₁, ξ₂, Δ ∈ ℝ^d` with `|Δ| = s`. For each trace-free symmetric matrix `H` of operator norm at most
one let `D₁(H), D₂(H) ∈ ℝ` be numbers with
`|D₁(H)| ≤ η s |ξ₁|` and `|D₂(H) - ⟪ξ₂, H Δ⟫| ≤ η s |ξ₂|`.
(In the application `D_i(H) = D_i Q_H` for the lifts `Q_H` of `(X - x₁)ᵀ H (X - x₁) / 2`,
`Δ = x₂ - x₁`.) Put `B₁ = a₁ ξ₁ + a₂ ξ₂`, `B₂(H) = a₁ D₁(H) + a₂ D₂(H)` and
`‖B₂‖ = sup_H |B₂(H)|` (`traceFreeDualNorm`). If `η ≤ 1/12`, `0 < l` and `s ≤ K l`, then
`|B₁| / l + ‖B₂‖ / l² ≍ |B₁| / l + s (|a₁ ξ₁| + |a₂ ξ₂|) / l²`
with the constants `1 / (13 + 2 K)` and `2` (`jets_equiv`).

The upper bound is direct: `|B₂(H)| ≤ η s |a₁ ξ₁| + |a₂| (s |ξ₂| + η s |ξ₂|)`. For the lower bound,
take `w = a₂ ξ₂ / |a₂ ξ₂|` and `H` with `H Δ = (s / 3) w` (the bounded right inverse of
`H ↦ H (Δ / s)`, `exists_mem_traceFreeUnitBall_apply_eq`). Then `a₂ ⟪ξ₂, H Δ⟫ = s |a₂ ξ₂| / 3`, so
`s |a₂ ξ₂| ≤ 3 |B₂(H)| + 3 η s Σ` with `Σ = |a₁ ξ₁| + |a₂ ξ₂|`. Since `|a₁ ξ₁| ≤ |B₁| + |a₂ ξ₂|`,
`s Σ ≤ s |B₁| + 2 s |a₂ ξ₂| ≤ s |B₁| + 6 |B₂(H)| + s Σ / 2`, which absorbs the errors:
`s Σ ≤ 2 s |B₁| + 12 |B₂(H)|` (`exists_mem_traceFreeUnitBall_mul_le`).

With a single dipole (`B₁ = a₁ ξ₁`, `B₂(H) = a₁ D₁(H)`) the comparison is trivial
(`jets_equiv_single`).

## Main definitions

* `traceFreeDualNorm d B`: `sup |B(H)|` over trace-free symmetric `H` of operator norm at most one.

## Main results

* `abs_jets_le`, `exists_mem_traceFreeUnitBall_mul_le`: the two bounds on `B₂(H)`.
* `jets_equiv`: the display `(jets)` for a pair of dipoles.
* `jets_equiv_single`: the same for a single dipole.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- The dual norm `sup_H |B(H)|` of a function `B` of matrices, the supremum over the trace-free
symmetric matrices `H` of operator norm at most one. -/
noncomputable def traceFreeDualNorm (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ → ℝ) : ℝ :=
  ⨆ H : traceFreeUnitBall d, |B H|

theorem traceFreeDualNorm_nonneg (B : Matrix (Fin d) (Fin d) ℝ → ℝ) :
    0 ≤ traceFreeDualNorm d B :=
  Real.iSup_nonneg fun _ => abs_nonneg _

theorem traceFreeDualNorm_le {B : Matrix (Fin d) (Fin d) ℝ → ℝ} {M : ℝ}
    (hB : ∀ H ∈ traceFreeUnitBall d, |B H| ≤ M) : traceFreeDualNorm d B ≤ M :=
  have : Nonempty (traceFreeUnitBall d) := ⟨⟨0, zero_mem_traceFreeUnitBall⟩⟩
  ciSup_le fun H => hB H H.2

theorem abs_le_traceFreeDualNorm {B : Matrix (Fin d) (Fin d) ℝ → ℝ} {M : ℝ}
    (hB : ∀ H ∈ traceFreeUnitBall d, |B H| ≤ M) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H ∈ traceFreeUnitBall d) : |B H| ≤ traceFreeDualNorm d B :=
  le_ciSup (f := fun H : traceFreeUnitBall d => |B H|)
    ⟨M, by rintro _ ⟨H', rfl⟩; exact hB H' H'.2⟩ ⟨H, hH⟩

section Pair

variable {s η a₁ a₂ : ℝ} {ξ₁ ξ₂ Δ : Space d} {D₁ D₂ : Matrix (Fin d) (Fin d) ℝ → ℝ}

/-- **Upper bound on the second-order jet.** If `|D₁(H)| ≤ η s |ξ₁|` and
`|D₂(H) - ⟪ξ₂, H Δ⟫| ≤ η s |ξ₂|` with `|Δ| = s`, then
`|a₁ D₁(H) + a₂ D₂(H)| ≤ (1 + η) s (|a₁ ξ₁| + |a₂ ξ₂|)` for every trace-free symmetric `H` of
operator norm at most one. -/
theorem abs_jets_le (hs : ‖Δ‖ = s)
    (hD₁ : ∀ H ∈ traceFreeUnitBall d, |D₁ H| ≤ η * s * ‖ξ₁‖)
    (hD₂ : ∀ H ∈ traceFreeUnitBall d, |D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ| ≤ η * s * ‖ξ₂‖)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceFreeUnitBall d) :
    |a₁ * D₁ H + a₂ * D₂ H| ≤ (1 + η) * s * (‖a₁ • ξ₁‖ + ‖a₂ • ξ₂‖) := by
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg Δ
  have h₁ : |⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ| ≤ ‖ξ₂‖ * s :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hs ▸ hH.2.2 Δ) (norm_nonneg _))
  have h₂ : |D₂ H| ≤ ‖ξ₂‖ * s + η * s * ‖ξ₂‖ := by
    have := abs_sub_abs_le_abs_sub (D₂ H) ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ
    linarith [hD₂ H hH]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h₃ : |a₁ * D₁ H| ≤ |a₁| * (η * s * ‖ξ₁‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hD₁ H hH) (abs_nonneg _)
  have h₄ : |a₂ * D₂ H| ≤ |a₂| * (‖ξ₂‖ * s + η * s * ‖ξ₂‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)
  have h₅ : 0 ≤ |a₁| * ‖ξ₁‖ * s := by positivity
  calc |a₁ * D₁ H + a₂ * D₂ H| ≤ |a₁ * D₁ H| + |a₂ * D₂ H| := abs_add_le _ _
    _ ≤ |a₁| * (η * s * ‖ξ₁‖) + |a₂| * (‖ξ₂‖ * s + η * s * ‖ξ₂‖) := add_le_add h₃ h₄
    _ ≤ (1 + η) * s * (|a₁| * ‖ξ₁‖ + |a₂| * ‖ξ₂‖) := by nlinarith

/-- **Lower bound on the second-order jet.** Let `d ≥ 2` and `|Δ| = s`. If `η ≤ 1/12`,
`|D₁(H)| ≤ η s |ξ₁|` and `|D₂(H) - ⟪ξ₂, H Δ⟫| ≤ η s |ξ₂|` for every trace-free symmetric `H` of
operator norm at most one, then for some such `H`,
`s (|a₁ ξ₁| + |a₂ ξ₂|) ≤ 2 s |a₁ ξ₁ + a₂ ξ₂| + 12 |a₁ D₁(H) + a₂ D₂(H)|`. -/
theorem exists_mem_traceFreeUnitBall_mul_le (hd : 2 ≤ d) (hs : ‖Δ‖ = s) (hη : η ≤ 1 / 12)
    (hD₁ : ∀ H ∈ traceFreeUnitBall d, |D₁ H| ≤ η * s * ‖ξ₁‖)
    (hD₂ : ∀ H ∈ traceFreeUnitBall d, |D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ| ≤ η * s * ‖ξ₂‖) :
    ∃ H ∈ traceFreeUnitBall d, s * (‖a₁ • ξ₁‖ + ‖a₂ • ξ₂‖) ≤
      2 * s * ‖a₁ • ξ₁ + a₂ • ξ₂‖ + 12 * |a₁ * D₁ H + a₂ * D₂ H| := by
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg Δ
  set m := ‖a₂ • ξ₂‖ with hm
  have htri : ‖a₁ • ξ₁‖ ≤ ‖a₁ • ξ₁ + a₂ • ξ₂‖ + m := by
    have := norm_sub_le (a₁ • ξ₁ + a₂ • ξ₂) (a₂ • ξ₂)
    rwa [add_sub_cancel_right] at this
  rcases (norm_nonneg (a₂ • ξ₂)).eq_or_lt with h0 | hpos
  · refine ⟨0, zero_mem_traceFreeUnitBall, ?_⟩
    have hm0 : m = 0 := hm.trans h0.symm
    rw [hm0] at htri ⊢
    have : 0 ≤ 12 * |a₁ * D₁ 0 + a₂ * D₂ 0| := by positivity
    nlinarith [norm_nonneg (a₁ • ξ₁ + a₂ • ξ₂)]
  set w : Space d := m⁻¹ • (a₂ • ξ₂) with hw
  have hw1 : ‖w‖ = 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨H, hH, hHΔ⟩ := exists_mem_traceFreeUnitBall_apply_eq hd Δ hw1.le
  refine ⟨H, hH, ?_⟩
  -- the main term `a₂ ⟪ξ₂, H Δ⟫ = s |a₂ ξ₂| / 3`
  have hmain : a₂ * ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ = s * m / 3 := by
    have hm2 : m ^ 2 = a₂ ^ 2 * ‖ξ₂‖ ^ 2 := by
      rw [hm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hHΔ, hw, hs, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    have h₀ : a₂ ^ 2 * ‖ξ₂‖ ^ 2 = m * m := by rw [← hm2]; ring
    rw [div_eq_iff hpos.ne']
    linear_combination s * h₀
  have h₁ : |a₁ * D₁ H| ≤ η * s * ‖a₁ • ξ₁‖ := by
    rw [abs_mul, norm_smul, Real.norm_eq_abs]
    nlinarith [hD₁ H hH, abs_nonneg a₁]
  have h₂ : |a₂ * (D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ)| ≤ η * s * m := by
    rw [abs_mul, hm, norm_smul, Real.norm_eq_abs]
    nlinarith [hD₂ H hH, abs_nonneg a₂]
  have h₃ : s * m / 3 ≤ |a₁ * D₁ H + a₂ * D₂ H| + η * s * (‖a₁ • ξ₁‖ + m) := by
    have he : s * m / 3 = (a₁ * D₁ H + a₂ * D₂ H) - a₁ * D₁ H -
        a₂ * (D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ) := by
      rw [← hmain]
      ring
    rw [he]
    have := abs_sub (a₁ * D₁ H + a₂ * D₂ H - a₁ * D₁ H)
      (a₂ * (D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ))
    have := abs_sub (a₁ * D₁ H + a₂ * D₂ H) (a₁ * D₁ H)
    have := le_abs_self (a₁ * D₁ H + a₂ * D₂ H - a₁ * D₁ H -
      a₂ * (D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ))
    linarith
  have hS : 0 ≤ s * (‖a₁ • ξ₁‖ + m) := by positivity
  have h₄ : η * (s * (‖a₁ • ξ₁‖ + m)) ≤ s * (‖a₁ • ξ₁‖ + m) / 12 := by nlinarith
  nlinarith

/-- **`(jets)` for a pair of dipoles.** Let `d ≥ 2`, `0 < l`, `|Δ| = s ≤ K l` and `η ≤ 1/12`.
Suppose that for every trace-free symmetric `H` of operator norm at most one,
`|D₁(H)| ≤ η s |ξ₁|` and `|D₂(H) - ⟪ξ₂, H Δ⟫| ≤ η s |ξ₂|`. Let `B₁ = a₁ ξ₁ + a₂ ξ₂`,
`B₂(H) = a₁ D₁(H) + a₂ D₂(H)` and `‖B₂‖ = sup_H |B₂(H)|`. Then, with
`R = |B₁| / l + s (|a₁ ξ₁| + |a₂ ξ₂|) / l²`,
`R / (13 + 2 K) ≤ |B₁| / l + ‖B₂‖ / l² ≤ 2 R`. -/
theorem jets_equiv (hd : 2 ≤ d) {l K : ℝ} (hl : 0 < l) (hs : ‖Δ‖ = s) (hsl : s ≤ K * l)
    (hη : η ≤ 1 / 12) (hD₁ : ∀ H ∈ traceFreeUnitBall d, |D₁ H| ≤ η * s * ‖ξ₁‖)
    (hD₂ : ∀ H ∈ traceFreeUnitBall d, |D₂ H - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ| ≤ η * s * ‖ξ₂‖) :
    (‖a₁ • ξ₁ + a₂ • ξ₂‖ / l + s * (‖a₁ • ξ₁‖ + ‖a₂ • ξ₂‖) / l ^ 2) / (13 + 2 * K) ≤
        ‖a₁ • ξ₁ + a₂ • ξ₂‖ / l +
          traceFreeDualNorm d (fun H => a₁ * D₁ H + a₂ * D₂ H) / l ^ 2 ∧
      ‖a₁ • ξ₁ + a₂ • ξ₂‖ / l + traceFreeDualNorm d (fun H => a₁ * D₁ H + a₂ * D₂ H) / l ^ 2 ≤
        2 * (‖a₁ • ξ₁ + a₂ • ξ₂‖ / l + s * (‖a₁ • ξ₁‖ + ‖a₂ • ξ₂‖) / l ^ 2) := by
  have hs0 : 0 ≤ s := hs ▸ norm_nonneg Δ
  have hK : 0 ≤ K := by
    by_contra hK
    push Not at hK
    nlinarith
  set S := s * (‖a₁ • ξ₁‖ + ‖a₂ • ξ₂‖) with hS
  set x := ‖a₁ • ξ₁ + a₂ • ξ₂‖ with hx
  set N := traceFreeDualNorm d (fun H => a₁ * D₁ H + a₂ * D₂ H) with hN
  have hS0 : 0 ≤ S := by positivity
  have hup : ∀ H ∈ traceFreeUnitBall d, |a₁ * D₁ H + a₂ * D₂ H| ≤ (1 + η) * S := fun H hH => by
    rw [hS, ← mul_assoc]
    exact abs_jets_le hs hD₁ hD₂ hH
  have hN0 : 0 ≤ N := traceFreeDualNorm_nonneg _
  have hl2 : 0 < l ^ 2 := by positivity
  constructor
  · obtain ⟨H, hH, hle⟩ := exists_mem_traceFreeUnitBall_mul_le (a₁ := a₁) (a₂ := a₂) hd hs hη hD₁
      hD₂
    have hHN : |a₁ * D₁ H + a₂ * D₂ H| ≤ N := abs_le_traceFreeDualNorm hup hH
    have h₁ : S ≤ 2 * s * x + 12 * N := by linarith
    have hsl' : s / l ≤ K := (div_le_iff₀ hl).2 hsl
    have hx0 : 0 ≤ x / l := by positivity
    have h₂ : S / l ^ 2 ≤ 2 * (s / l) * (x / l) + 12 * (N / l ^ 2) := by
      calc S / l ^ 2 ≤ (2 * s * x + 12 * N) / l ^ 2 := div_le_div_of_nonneg_right h₁ hl2.le
        _ = 2 * (s / l) * (x / l) + 12 * (N / l ^ 2) := by field_simp
    have h₃ : 2 * (s / l) * (x / l) ≤ 2 * K * (x / l) := by nlinarith
    have hNl : 0 ≤ N / l ^ 2 := by positivity
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have h₁ : N ≤ (1 + η) * S := traceFreeDualNorm_le hup
    have h₂ : N / l ^ 2 ≤ 2 * (S / l ^ 2) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) hl2.le
    have hx0 : 0 ≤ x / l := by positivity
    linarith

end Pair

/-- **`(jets)` for a single dipole.** Let `0 < l`, `0 ≤ s ≤ K l` and `η ≤ 1`, and suppose that
`|D₁(H)| ≤ η s |ξ₁|` for every trace-free symmetric `H` of operator norm at most one. With
`B₁ = a₁ ξ₁`, `B₂(H) = a₁ D₁(H)` and `R = |B₁| / l + s |a₁ ξ₁| / l²`,
`R / (1 + K) ≤ |B₁| / l + ‖B₂‖ / l² ≤ 2 R`. -/
theorem jets_equiv_single {l s K η a₁ : ℝ} {ξ₁ : Space d} {D₁ : Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hl : 0 < l) (hs : 0 ≤ s) (hsl : s ≤ K * l) (hη : η ≤ 1)
    (hD₁ : ∀ H ∈ traceFreeUnitBall d, |D₁ H| ≤ η * s * ‖ξ₁‖) :
    (‖a₁ • ξ₁‖ / l + s * ‖a₁ • ξ₁‖ / l ^ 2) / (1 + K) ≤
        ‖a₁ • ξ₁‖ / l + traceFreeDualNorm d (fun H => a₁ * D₁ H) / l ^ 2 ∧
      ‖a₁ • ξ₁‖ / l + traceFreeDualNorm d (fun H => a₁ * D₁ H) / l ^ 2 ≤
        2 * (‖a₁ • ξ₁‖ / l + s * ‖a₁ • ξ₁‖ / l ^ 2) := by
  have hK : 0 ≤ K := by
    by_contra hK
    push Not at hK
    nlinarith
  set x := ‖a₁ • ξ₁‖ with hx
  set N := traceFreeDualNorm d (fun H => a₁ * D₁ H) with hN
  have hx0 : 0 ≤ x := norm_nonneg _
  have hN0 : 0 ≤ N := traceFreeDualNorm_nonneg _
  have hl2 : 0 < l ^ 2 := by positivity
  have hxl : 0 ≤ x / l := by positivity
  have hNl : 0 ≤ N / l ^ 2 := by positivity
  constructor
  · have hsl' : s / l ≤ K := (div_le_iff₀ hl).2 hsl
    have h₁ : s * x / l ^ 2 = (s / l) * (x / l) := by field_simp
    have h₂ : (s / l) * (x / l) ≤ K * (x / l) := mul_le_mul_of_nonneg_right hsl' hxl
    rw [div_le_iff₀ (by linarith), h₁]
    nlinarith
  · have hup : ∀ H ∈ traceFreeUnitBall d, |a₁ * D₁ H| ≤ s * x := fun H hH => by
      rw [abs_mul, hx, norm_smul, Real.norm_eq_abs]
      have h' : η * s * ‖ξ₁‖ ≤ s * ‖ξ₁‖ := by nlinarith [mul_nonneg hs (norm_nonneg ξ₁)]
      calc |a₁| * |D₁ H| ≤ |a₁| * (s * ‖ξ₁‖) :=
            mul_le_mul_of_nonneg_left ((hD₁ H hH).trans h') (abs_nonneg _)
        _ = s * (|a₁| * ‖ξ₁‖) := by ring
    have h₁ : N ≤ s * x := traceFreeDualNorm_le hup
    have h₂ : N / l ^ 2 ≤ s * x / l ^ 2 := div_le_div_of_nonneg_right h₁ hl2.le
    linarith

end SandpileBall
