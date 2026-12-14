import SandpilePercolationBall.Green.Observation
import SandpilePercolationBall.Lifts.LiftLiouville

/-!
# Observations against lifts are observations against rescaled harmonic polynomials

Section 4.3 of the proof ("Seeing one or two changes"), the space comparison. The observation
`O h` at the occupied sites `S = V ∩ B_s(o)` of an observation ball is `h - a` on `S` for some
`a` in the space `A_j` of functions harmonic on `V` with growth `O(s^j)`
(`exists_mem_observe_eq_sub`). By Liouville, `a` is the lift of a harmonic polynomial `P` of
degree at most `j`, and the lift error of `IsLift` at scale `s` is at most
`C ∑_k ‖P_k‖ s^{k - 1/8}`. In the rescaled variable `X = (x - o) / l`, `l ≥ s`, the polynomial
is `q(X) = P(l X)`, again a harmonic polynomial of degree at most `j`, and
`∑_k l^k ‖P_k‖ ≤ C_j sup_{B_l} |P| ≤ C_j ‖q‖` with `‖q‖ = sup_{B̄₁} |q|` (`polyNorm`). Hence
(`IsLift.exists_abs_sub_le_polyNorm`)

  `|a(x) - q((x - o) / l)| ≤ C C_j s^{-1/8} ‖q‖` on `V ∩ B_s(o)`,

a relative error which is small at large scales.

## Main definitions

* `polyScaleConst d j`: the constant `C_j = ∑_{k ≤ j} (k!)⁻¹ C(d, k)` of
  `sum_pow_mul_polyNorm_le`.

## Main statements

* `exists_mem_harmonicPolys_eq_comp_smul`: `X ↦ P(l X)` is a harmonic polynomial of degree at
  most `j`.
* `IsLift.exists_abs_sub_le_polyNorm`: the transfer from `A_j` to rescaled polynomials.
* `exists_mem_observe_eq_sub`: the observation residual is `h - a` on `S` for some `a ∈ A`.
-/

open Metric

namespace SandpileBall

variable {d j : ℕ}

/-- The constant `C_j = ∑_{k ≤ j} (k!)⁻¹ C(d, k)`: if `|P| ≤ B` on the ball of radius `s`, then
`∑_{k ≤ j} s^k ‖P_k‖ ≤ C_j B` (`sum_pow_mul_polyNorm_le`). -/
noncomputable def polyScaleConst (d j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k

theorem polyScaleConst_nonneg (d j : ℕ) : 0 ≤ polyScaleConst d j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (by positivity) (harmonicDerivConst_nonneg d k)

/-- **Rescaling a harmonic polynomial.** For `P` harmonic of degree at most `j` and `l ∈ ℝ`, the
function `X ↦ P(l X) = ∑_k l^k P_k(X)` is harmonic of degree at most `j`. -/
theorem exists_mem_harmonicPolys_eq_comp_smul {P : Space d → ℝ} (hP : P ∈ harmonicPolys d j)
    (l : ℝ) : ∃ q ∈ harmonicPolys d j, ∀ Y, q Y = P (l • Y) := by
  refine ⟨∑ k ∈ Finset.range (j + 1), l ^ k • homComponent k P,
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (homComponent_mem_harmonicPolys hP k),
    fun Y => ?_⟩
  rw [eq_sum_homComponent hP (l • Y), Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, homComponent_smul_apply]

/-- **The space comparison at one observation ball.** Let `L` lift the harmonic polynomials of
degree at most `j` at `o` beyond `T₀ > 0` with constant `C`, and let `T₀ ≤ s ≤ l`. For every
`f ∈ A_j` there is a harmonic polynomial `q` of degree at most `j` with
`|f(x) - q((x - o) / l)| ≤ C C_j s^{-1/8} ‖q‖` on `V ∩ B_s(o)`, where `‖q‖ = sup_{B̄₁} |q|`. -/
theorem IsLift.exists_abs_sub_le_polyNorm {ω : Config d} {o : Site d} {T₀ C : ℝ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω o T₀ C j L)
    (hT₀ : 0 < T₀) {s l : ℝ} (hs : T₀ ≤ s) (hsl : s ≤ l) {f : Site d → ℝ}
    (hf : f ∈ harmonicGrowth ω o j) :
    ∃ q ∈ harmonicPolys d j, ∀ x ∈ clusterBall ω o s,
      |f x - q (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤
        C * polyScaleConst d j * s ^ (-(1 / 8 : ℝ)) * polyNorm q := by
  obtain ⟨P, hP⟩ := hL.exists_eq_liftOf hT₀ hf
  obtain ⟨q, hq, hqP⟩ := exists_mem_harmonicPolys_eq_comp_smul P.2 l
  have hs0 : 0 < s := hT₀.trans_le hs
  have hl : 0 < l := hs0.trans_le hsl
  have hqc : Continuous q := (contDiff_of_mem_harmonicPolys hq (n := 0)).continuous
  -- `∑_k l^k ‖P_k‖ ≤ C_j ‖q‖`
  have hPq : ∀ X ∈ ball (0 : Space d) l, |(P : Space d → ℝ) X| ≤ polyNorm q := by
    intro X hX
    have hX' : ‖l⁻¹ • X‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl, inv_mul_le_iff₀ hl, mul_one]
      exact (mem_ball_zero_iff.1 hX).le
    rw [← smul_inv_smul₀ hl.ne' X, ← hqP]
    exact abs_le_polyNorm hqc hX'
  have hsum := SandpileBall.sum_pow_mul_polyNorm_le P.2 hl hPq
  refine ⟨q, hq, fun x hx => ?_⟩
  rw [hP x (mem_clusterBall.1 hx).1, hqP, smul_inv_smul₀ hl.ne']
  refine (abs_liftOf_sub_le hL.isHomLift P hs hx).trans ?_
  have hC := hL.nonneg
  have hs8 : 0 ≤ s ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hs0.le _
  have hterm : ∀ k ∈ Finset.range (j + 1),
      polyNorm (homComponent k (P : Space d → ℝ)) * s ^ ((k : ℝ) - 1 / 8) ≤
        s ^ (-(1 / 8 : ℝ)) * (l ^ k * polyNorm (homComponent k (P : Space d → ℝ))) := by
    intro k _
    have e : s ^ ((k : ℝ) - 1 / 8) = s ^ k * s ^ (-(1 / 8 : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_natCast]
    rw [e]
    have hsk : s ^ k ≤ l ^ k := pow_le_pow_left₀ hs0.le hsl k
    have hp := polyNorm_nonneg (homComponent k (P : Space d → ℝ))
    calc polyNorm (homComponent k (P : Space d → ℝ)) * (s ^ k * s ^ (-(1 / 8 : ℝ)))
        = s ^ (-(1 / 8 : ℝ)) * (s ^ k * polyNorm (homComponent k (P : Space d → ℝ))) := by
          ring
      _ ≤ s ^ (-(1 / 8 : ℝ)) * (l ^ k * polyNorm (homComponent k (P : Space d → ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsk hp) hs8
  calc C * ∑ k ∈ Finset.range (j + 1),
        polyNorm (homComponent k (P : Space d → ℝ)) * s ^ ((k : ℝ) - 1 / 8)
      ≤ C * (s ^ (-(1 / 8 : ℝ)) * ∑ k ∈ Finset.range (j + 1),
          l ^ k * polyNorm (homComponent k (P : Space d → ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
    _ ≤ C * (s ^ (-(1 / 8 : ℝ)) * (polyScaleConst d j * polyNorm q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hs8) hC
    _ = C * polyScaleConst d j * s ^ (-(1 / 8 : ℝ)) * polyNorm q := by ring

/-- **The observation residual is a difference.** The residual `O h` of the observation on `S`
is `h - a` on `S` for some `a ∈ A`. -/
theorem exists_mem_observe_eq_sub (S : Finset (Site d)) (A : Submodule ℝ (Site d → ℝ))
    (h : Site d → ℝ) : ∃ a ∈ A, ∀ x : S, observe S A h x = h x - a x := by
  obtain ⟨a, ha, hEq⟩ := Submodule.mem_map.1
    (Submodule.starProjection_apply_mem (obsRange S A) (obsRestrict S h))
  refine ⟨a, ha, fun x => ?_⟩
  rw [observe_eq_sub, ← hEq, PiLp.sub_apply, obsRestrict_apply, obsRestrict_apply]

end SandpileBall
