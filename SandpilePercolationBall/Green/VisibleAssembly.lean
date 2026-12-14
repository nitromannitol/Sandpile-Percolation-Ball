import SandpilePercolationBall.Green.VisibleAssemblyPoly
import SandpilePercolationBall.Green.VisibleAssemblyDensity
import SandpilePercolationBall.Green.VisibleAssemblyLift

/-!
# A lower bound for the norm of a field close to a pair kernel

Let `S = V ∩ B_{l/10}(o)`, and let `A = A_{d+3}` consist of the harmonic functions of growth
`O(s^{d+3})`. Suppose that `l^{d-2} u` is within `ε N` of `N K((· - o) / l)` on `S`, where `K` is
a pair kernel with parameters in `dipolePairParams d (1/10) R`. Then the norm `obsNorm` of `u`
on `S`, taken orthogonally to `A`, is at least `c l^{2-d} N` if `ε` is small and `l` is large.
This is a step towards a form of Lemma 4.6(a).

The proof writes the residual as `u - a` with `a ∈ A`, replaces `a` by a harmonic polynomial of
degree at most `d + 3`, uses that `N K` stays away from that polynomial on a ball, and counts the
vertices of `V` in the ball by a form of Lemma 2.1(c).
-/

open Metric Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-- If `|t U - N K| ≤ (c₀/4) N`, `|A - Q| ≤ (c₀/2) p` and `c₀ (1 + (t / N) p) ≤ |K - (t / N) Q|`
with `c₀, N, t > 0`, `p ≥ 0`, then `c₀ N / 2 ≤ t |U - A|`. -/
private lemma half_mul_le_abs_sub {c₀ N t p U A K Q : ℝ} (hc₀ : 0 < c₀) (hN : 0 < N)
    (ht : 0 < t) (hp : 0 ≤ p) (h₁ : |t * U - N * K| ≤ c₀ / 4 * N)
    (h₂ : |A - Q| ≤ c₀ / 2 * p) (h₃ : c₀ * (1 + t / N * p) ≤ |K - t / N * Q|) :
    c₀ * N / 2 ≤ t * |U - A| := by
  have h₃' : c₀ * (N + t * p) ≤ |N * K - t * Q| := by
    have e : N * K - t * Q = N * (K - t / N * Q) := by field_simp
    have e' : c₀ * (N + t * p) = N * (c₀ * (1 + t / N * p)) := by field_simp
    rw [e, abs_mul, abs_of_pos hN, e']
    exact mul_le_mul_of_nonneg_left h₃ hN.le
  have h₄ : |N * K - t * Q| ≤ |t * U - N * K| + t * |U - A| + t * |A - Q| := by
    have e : N * K - t * Q = -(t * U - N * K) + t * (U - A) + t * (A - Q) := by ring
    rw [e]
    calc |-(t * U - N * K) + t * (U - A) + t * (A - Q)|
        ≤ |-(t * U - N * K) + t * (U - A)| + |t * (A - Q)| := abs_add_le _ _
      _ ≤ |-(t * U - N * K)| + |t * (U - A)| + |t * (A - Q)| := by
          gcongr
          exact abs_add_le _ _
      _ = |t * U - N * K| + t * |U - A| + t * |A - Q| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos ht]
  have h₅ : t * |A - Q| ≤ t * (c₀ / 2 * p) := mul_le_mul_of_nonneg_left h₂ ht.le
  have h₆ : 0 ≤ c₀ * (t * p) := mul_nonneg hc₀.le (mul_nonneg ht.le hp)
  have h₇ : 0 < c₀ * N := mul_pos hc₀ hN
  linarith

/-- **A field close to a pair kernel.** If `|l^{d-2} u(x) - N K((x - o) / l)| ≤ ε N` on
`V ∩ B_{l/10}(o)`, then the norm `obsNorm` of `u`, taken orthogonally to `A_{d+3}`, is at least
`c l^{2-d} N`, for small `ε` and large `l`. It assumes lifts of the harmonic polynomials at `o`
and the density of `V` at scale `l`. -/
theorem exists_mul_rpow_le_obsNorm {a θ : ℝ} (hd : 2 ≤ d) (ha : a ≠ 0) (hθ : 0 < θ)
    (C₀ R CL : ℝ) :
    ∃ c ε l₀ : ℝ, 0 < c ∧ 0 < ε ∧ ∀ (ω : Config d) (o : Site d) (l T₀ : ℝ)
      (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)) (u : Site d → ℝ) (N : ℝ)
      (z n : Space d) (σ : ℝ) (B₁ w : Space d), l₀ ≤ l → IsLift ω o T₀ CL (d + 3) L →
      0 < T₀ → T₀ ≤ l / 10 → HasDensityAt ω θ 10 C₀ o l →
      (z, n, σ, B₁, w) ∈ dipolePairParams d (1 / 10) R → 0 ≤ N →
      (∀ x ∈ clusterBall ω o (l / 10), |l ^ ((d : ℝ) - 2) * u x -
        N * dipolePairKernel d a z n σ B₁ w (l⁻¹ • (toEuclidean x - toEuclidean o))| ≤ ε * N) →
      c * l ^ (2 - (d : ℝ)) * N ≤
        obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3)) u := by
  obtain ⟨c₀, hc₀, δ, hδ, hδρ, hK⟩ :=
    exists_ball_le_abs_dipolePairKernel_sub_polyNorm (a := a) hd ha (ρ := 1 / 10)
      (by norm_num) R (d + 3)
  obtain ⟨κ, l₁, hκ, -, hdens⟩ := exists_mul_le_sum_of_hasDensityAt (d := d) hθ C₀ hδ
  have hCj := polyScaleConst_nonneg d (d + 3)
  set η : ℝ := c₀ / 2 / (|CL| * polyScaleConst d (d + 3) + 1) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8))).2 η hη0)
  refine ⟨Real.sqrt κ * c₀ / 2, c₀ / 4, max l₁ (max 10 (10 * S₀)),
    by positivity, by positivity, ?_⟩
  intro ω o l T₀ L u N z n σ B₁ w hl hL hT₀ hT₀l hD hp hN hfield
  have hl₁ : l₁ ≤ l := (le_max_left _ _).trans hl
  have hl10 : 10 ≤ l := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hlS : S₀ ≤ l / 10 := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
    linarith
  have hl0 : 0 < l := by linarith
  rcases hN.eq_or_lt with rfl | hNpos
  · rw [mul_zero]
    exact obsNorm_nonneg _
  set S := clusterBall ω o (l / 10) with hSdef
  set A := harmonicGrowth ω o (d + 3)
  obtain ⟨a', ha', hobs⟩ := exists_mem_observe_eq_sub S A u
  obtain ⟨q, hq, hqe⟩ := hL.exists_abs_sub_le_polyNorm (l := l) hT₀ hT₀l (by linarith) ha'
  set t : ℝ := l ^ ((d : ℝ) - 2) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hl0 _
  have hqc : Continuous q := (contDiff_of_mem_harmonicPolys hq (n := 0)).continuous
  obtain ⟨Y, hYsub, hY⟩ := hK z n σ B₁ w hp ((t / N) • q) (Submodule.smul_mem _ _ hq)
  have hYn : ‖Y‖ + δ ≤ 10 := by
    have := mem_ball_zero_iff.1 (hYsub (mem_ball_self hδ))
    linarith
  -- the lift error is at most `(c₀ / 2) ‖q‖`
  have hlift : CL * polyScaleConst d (d + 3) * (l / 10) ^ (-(1 / 8 : ℝ)) ≤ c₀ / 2 := by
    have h₁ := (hS₀ (l / 10) hlS).le
    have h₂ : 0 ≤ (l / 10) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg (by positivity) _
    have h₃ : CL * polyScaleConst d (d + 3) ≤ |CL| * polyScaleConst d (d + 3) + 1 := by
      have := mul_le_mul_of_nonneg_right (le_abs_self CL) hCj
      linarith
    calc CL * polyScaleConst d (d + 3) * (l / 10) ^ (-(1 / 8 : ℝ))
        ≤ (|CL| * polyScaleConst d (d + 3) + 1) * (l / 10) ^ (-(1 / 8 : ℝ)) :=
          mul_le_mul_of_nonneg_right h₃ h₂
      _ ≤ (|CL| * polyScaleConst d (d + 3) + 1) * η :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = c₀ / 2 := by
          rw [hη]
          field_simp
  -- the pointwise lower bound on the ball `B_δ(Y)`
  have key : ∀ x ∈ infiniteCluster ω, l⁻¹ • (toEuclidean x - toEuclidean o) ∈ ball Y δ →
      x ∈ S ∧ (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2 ≤ (u x - a' x) ^ 2 := by
    intro x hxV hxY
    have hxS : x ∈ S := by
      refine mem_clusterBall.2 ⟨hxV, ?_⟩
      have h₁ := mem_ball_zero_iff.1 (hYsub hxY)
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl0, inv_mul_lt_iff₀ hl0] at h₁
      rw [dist_eq_norm]
      linarith
    refine ⟨hxS, ?_⟩
    have h₁ := hfield x hxS
    have h₂ := (hqe x hxS).trans (mul_le_mul_of_nonneg_right hlift (polyNorm_nonneg q))
    have h₃ := hY _ hxY
    rw [polyNorm_smul hqc, abs_of_pos (div_pos ht0 hNpos), Pi.smul_apply, smul_eq_mul] at h₃
    have h₄ := half_mul_le_abs_sub hc₀ hNpos ht0 (polyNorm_nonneg q) h₁ h₂ h₃
    have e : l ^ (2 - (d : ℝ)) = t⁻¹ := by
      rw [ht, ← Real.rpow_neg hl0.le]
      congr 1
      ring
    have h₅ : c₀ * N / 2 * l ^ (2 - (d : ℝ)) ≤ |u x - a' x| := by
      rw [e, ← div_eq_mul_inv, div_le_iff₀ ht0]
      linarith
    have h₆ : 0 ≤ c₀ * N / 2 * l ^ (2 - (d : ℝ)) := by positivity
    calc (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2 ≤ |u x - a' x| ^ 2 := pow_le_pow_left₀ h₆ h₅ 2
      _ = (u x - a' x) ^ 2 := sq_abs _
  -- counting the vertices of the ball
  have hsum := hdens ω o l hl₁ hD Y hYn S (fun x => (u x - a' x) ^ 2) _ (sq_nonneg _)
    (fun x _ => sq_nonneg _) key
  have hobs2 : ∑ x : S, observe S A u x ^ 2 = ∑ x ∈ S, (u x - a' x) ^ 2 := by
    calc ∑ x : S, observe S A u x ^ 2 = ∑ x : S, (u x - a' x) ^ 2 :=
          Finset.sum_congr rfl fun x _ => by rw [hobs x]
      _ = ∑ x ∈ S, (u x - a' x) ^ 2 := Finset.sum_coe_sort S (fun x => (u x - a' x) ^ 2)
  have hscale : (l / 10) ^ (-(d : ℝ)) * l ^ d = 10 ^ d := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow]
    field_simp
  have hroot : Real.sqrt κ * c₀ / 2 * l ^ (2 - (d : ℝ)) * N =
      Real.sqrt (κ * (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2) := by
    rw [Real.sqrt_mul hκ.le, Real.sqrt_sq (by positivity)]
    ring
  rw [obsNorm, hobs2, hroot]
  refine Real.sqrt_le_sqrt ?_
  have hpow : 0 ≤ (l / 10) ^ (-(d : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hm : 0 ≤ κ * (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2 := by positivity
  calc κ * (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2
      ≤ 10 ^ d * (κ * (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2) :=
        le_mul_of_one_le_left hm (one_le_pow₀ (by norm_num))
    _ = (l / 10) ^ (-(d : ℝ)) * (κ * l ^ d * (c₀ * N / 2 * l ^ (2 - (d : ℝ))) ^ 2) := by
        rw [← hscale]
        ring
    _ ≤ (l / 10) ^ (-(d : ℝ)) * ∑ x ∈ S, (u x - a' x) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hpow

end SandpileBall
