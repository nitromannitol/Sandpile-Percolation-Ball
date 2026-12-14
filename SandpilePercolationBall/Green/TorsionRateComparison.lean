import SandpilePercolationBall.Green.TorsionRateKernel
import SandpilePercolationBall.Green.PotentialLimitDiscrete
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# Green potentials of unit charges on balls, with explicit errors

Two deterministic steps of the torsion estimate `(torsion)` with a rate. Let `V` be the infinite
cluster, `D = V ∩ B_l(z)` and `g_l = shiftedGreen d a l g` the Green function at scale `l`.

* `exists_abs_inv_sq_mul_sum_shiftedGreen_sub_integral_le`: for `x ∈ V` with `|x - z| ≤ 2 l`
  and `X = (x - z) / l`, the scaled Green potential `l^{-2} ∑_{y ∈ D} g_l(x, y)` of the unit
  charges on `D` is within an explicit error of `θ ∫_{B_1} Γ_ε(X - Y) dY`, where `Γ_ε` is the
  kernel truncated at the scaled radius `ε`. The error is the sum of the error of
  `exists_abs_sum_shiftedGreen_sub_le` (the bound `(dg)` away from the poles, lattice shells, and
  the bound on `g` in the threshold balls) and of the density step
  `abs_inv_pow_mul_sum_truncated_sub_integral_le`.
* `abs_torsion_clusterBall_sub_le_of_potential`: matching the constant on the stencil by the
  maximum principle. If `L P = 1` on `D`, `l^{-2} P` is within `e` of
  `c + (1 - |X|²) / k` on `D` and within `e'` of `c` on the exit set of `D`, then
  `|τ_D - max(0, l² - |· - z|²) / k| ≤ (e + e') l²` on `V`.
-/

open MeasureTheory Metric Real

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### The scaled Green potential of the unit charges -/

/-- **Green potential of the unit charges on a ball, with explicit errors.** In dimension
`d ≥ 2` with `a > 0` there are constants `C', B ≥ 0`, depending only on `d`, `a` and the constant
`C_g` of `(dg)`, with the following property. Let `g` be the normalized Green function with `(dg)`
beyond the thresholds `T`, let `l ≥ 1`, `0 < ε ≤ 1`, `1 ≤ t ≤ ε l`, `3 ≤ ε l`, suppose that
`T ≤ t` on `D = V ∩ B_l(z)` and that the cluster has density `θ` at the center `z` and scale `l`
with radius `K ≥ 2` and constant `C₀`. Then for `x ∈ V` with `|x - z| ≤ 2 l`, writing
`X = (x - z) / l`, `|l^{-2} ∑_{y ∈ D} g_l(x, y) - θ ∫_{B_1} Γ_ε(X - Y) dY|` is at most
`(2l + 3)^d l^{-2} |C_g| (ε l)^{3/2 - d} + B ε^{3/2}
+ (2t + 3)^d l^{-2} (C' (1 + t)^d + 1_{d=2} |log l| / (2π a))
+ |C₀| (1 / (d ω_d a ε^{d-1}) + 2 (|Γ(ε)| + |Γ(4)|)) l^{-1/8}`. -/
theorem exists_abs_inv_sq_mul_sum_shiftedGreen_sub_integral_le (hd : 2 ≤ d) (ha : 0 < a)
    (Cg : ℝ) :
    ∃ C' B : ℝ, 0 ≤ C' ∧ 0 ≤ B ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (l t ε θ K C₀ : ℝ), 1 ≤ l → 0 < ε → ε ≤ 1 → 1 ≤ t → t ≤ ε * l →
      3 ≤ ε * l → 2 ≤ K → (∀ y ∈ clusterBall ω z l, T y ≤ t) →
      HasDensityAt ω θ K C₀ z l →
      ∀ x ∈ infiniteCluster ω, dist (toEuclidean x) (toEuclidean z) ≤ 2 * l →
      |l⁻¹ ^ 2 * ∑ y ∈ clusterBall ω z l, shiftedGreen d a l g x y -
          θ * ∫ Y in ball (0 : Space d) 1,
            truncatedFundamentalSolution d a ε (l⁻¹ • (toEuclidean x - toEuclidean z) - Y)| ≤
        (2 * l + 3) ^ d * (l⁻¹ ^ 2 * |Cg| * (ε * l) ^ ((3 / 2 : ℝ) - d)) +
          B * ε ^ (3 / 2 : ℝ) +
          (2 * t + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + t) ^ d +
            |if d = 2 then log l / (2 * π * a) else 0|)) +
          |C₀| * (1 / (d * unitBallVolume d * a * ε ^ (d - 1)) +
            2 * (|fundamentalSolution d a ε| + |fundamentalSolution d a 4|)) *
            l ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C', B, hC', hB, hdisc⟩ := exists_abs_sum_shiftedGreen_sub_le hd ha Cg
  refine ⟨C', B, hC', hB, ?_⟩
  intro ω g T hg hasym z l t ε θ K C₀ hl hε hε₁ ht htε h3 hK hT hdens x hx hxz
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  set D := clusterBall ω z l with hD
  set f : Site d → ℝ := fun y => if y ∈ D then 1 else 0 with hf
  have hfM : ∀ y, |f y| ≤ 1 := fun y => by
    by_cases hy : y ∈ D <;> simp [f, hy]
  have hfD : ∀ y, f y ≠ 0 → y ∈ D := fun y hy => by
    by_contra h
    exact hy (by simp [f, h])
  have h₁ := hdisc ω g T hg hasym l t ε 1 1 z x f hl hε hε₁ ht htε h3 zero_le_one hfM
    (fun y hy => by
      obtain ⟨hyV, hyz⟩ := mem_clusterBall.1 (hfD y hy)
      exact ⟨hyV, by rw [one_mul]; exact hyz.le, hT y (hfD y hy)⟩) hx
  set X := l⁻¹ • (toEuclidean x - toEuclidean z) with hX
  have hsum₁ : ∑ᶠ y, shiftedGreen d a l g x y * f y = ∑ y ∈ D, shiftedGreen d a l g x y := by
    rw [← finsum_ite_mem_mul D]
    exact finsum_congr fun y => mul_comm _ _
  have hsum₂ : ∑ᶠ y, f y * truncatedFundamentalSolution d a ε
      (l⁻¹ • (toEuclidean x - toEuclidean y)) =
      ∑ y ∈ D, truncatedFundamentalSolution d a ε
        (X - l⁻¹ • (toEuclidean y - toEuclidean z)) := by
    rw [finsum_ite_mem_mul D]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hX, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hsum₁, hsum₂, show (2 * 1 * l + 3) = 2 * l + 3 by ring, one_mul] at h₁
  have hXn : ‖X‖ ≤ 2 := by
    rw [hX, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl₀), ← dist_eq_norm,
      inv_mul_le_iff₀ hl₀]
    linarith
  have h₂ := abs_inv_pow_mul_sum_truncated_sub_integral_le (a := a) hd ha hl₀ hε hε₁ hK hdens hXn
  have h₃ := abs_sub_le (l⁻¹ ^ 2 * ∑ y ∈ D, shiftedGreen d a l g x y)
    (l⁻¹ ^ d * ∑ y ∈ D, truncatedFundamentalSolution d a ε
      (X - l⁻¹ • (toEuclidean y - toEuclidean z)))
    (θ * ∫ Y in ball (0 : Space d) 1, truncatedFundamentalSolution d a ε (X - Y))
  linarith

/-! ### Matching the constant by the maximum principle -/

/-- Scalar core of the interior estimate. -/
private lemma abs_sub_div_le_of_abs_le {l r k P c τ H e e' : ℝ} (hl : 0 < l)
    (hP : |l⁻¹ ^ 2 * P - (c + (1 - (l⁻¹ * r) ^ 2) / k)| ≤ e) (hτ : τ = P - l ^ 2 * c - H)
    (hH : |H| ≤ e' * l ^ 2) : |τ - (l ^ 2 - r ^ 2) / k| ≤ (e + e') * l ^ 2 := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hid : τ - (l ^ 2 - r ^ 2) / k =
      l ^ 2 * (l⁻¹ ^ 2 * P - (c + (1 - (l⁻¹ * r) ^ 2) / k)) - H := by
    rw [hτ]
    field_simp
    ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hl2]
  have := mul_le_mul_of_nonneg_left hP hl2.le
  have e₁ : (e + e') * l ^ 2 = l ^ 2 * e + e' * l ^ 2 := by ring
  rw [e₁]
  exact add_le_add this hH

/-- **Matching the constant on the stencil by the maximum principle.** Let `D = V ∩ B_l(z)`,
`l > 0`, `k > 0`, and let `P` satisfy `L P = 1` on `D`. Suppose that
`|l^{-2} P(x) - (c + (1 - |x - z|² / l²) / k)| ≤ e` on `D` and `|l^{-2} P(y) - c| ≤ e'` on the
exit set of `D`, with `e, e' ≥ 0`. Then for every `x ∈ V`,
`|τ_D(x) - max(0, l² - |x - z|²) / k| ≤ (e + e') l²`. -/
theorem abs_torsion_clusterBall_sub_le_of_potential {ω : Config d} {z : Site d}
    {l k c e e' : ℝ} (hl : 0 < l) (he : 0 ≤ e) (he' : 0 ≤ e') {P : Site d → ℝ}
    (hLP : ∀ x ∈ clusterBall ω z l, laplacian ω P x = 1)
    (hin : ∀ x ∈ clusterBall ω z l,
      |l⁻¹ ^ 2 * P x - (c + (1 - (l⁻¹ * dist (toEuclidean x) (toEuclidean z)) ^ 2) / k)| ≤ e)
    (hbd : ∀ y ∈ exitSet ω (clusterBall ω z l), |l⁻¹ ^ 2 * P y - c| ≤ e')
    {x : Site d} (hx : x ∈ infiniteCluster ω) :
    |torsion ω (clusterBall ω z l) x -
        max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) / k| ≤ (e + e') * l ^ 2 := by
  set D := clusterBall ω z l with hD
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset _ _
  have hl2 : 0 < l ^ 2 := by positivity
  by_cases hxD : x ∈ D
  · set H : Site d → ℝ := fun w => P w - l ^ 2 * c - torsion ω D w with hH
    have hLH : ∀ w ∈ D, laplacian ω H w = 0 := fun w hw => by
      rw [hH, laplacian_sub_apply, laplacian_sub_apply, laplacian_const, hLP w hw,
        laplacian_torsion hDV hw]
      ring
    have hbH : ∀ w ∈ exitSet ω D, |H w| ≤ e' * l ^ 2 := fun w hw => by
      have hτ : torsion ω D w = 0 := torsion_eq_zero_of_notMem (notMem_of_mem_exitSet hw)
      have hid : H w = l ^ 2 * (l⁻¹ ^ 2 * P w - c) := by
        rw [hH]
        simp only [hτ, sub_zero]
        field_simp
      rw [hid, abs_mul, abs_of_pos hl2, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbd w hw) hl2.le
    have hup := le_of_laplacian_le_of_le_on_exitSet hDV (u := H) (v := fun _ => e' * l ^ 2)
      (fun w hw => by rw [hLH w hw, laplacian_const])
      (fun w hw => (abs_le.1 (hbH w hw)).2) hxD
    have hlow := le_of_laplacian_le_of_le_on_exitSet hDV (u := fun _ => -(e' * l ^ 2)) (v := H)
      (fun w hw => by rw [hLH w hw, laplacian_const])
      (fun w hw => (abs_le.1 (hbH w hw)).1) hxD
    have hxs : dist (toEuclidean x) (toEuclidean z) < l := (mem_clusterBall.1 hxD).2
    have hmax : max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) =
        l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2 :=
      max_eq_right (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg hxs.le 2))
    rw [hmax]
    exact abs_sub_div_le_of_abs_le hl (hin x hxD) (H := H x) (by rw [hH]; ring)
      (abs_le.2 ⟨hlow, hup⟩)
  · have hxs : l ≤ dist (toEuclidean x) (toEuclidean z) := by
      by_contra h
      exact hxD (mem_clusterBall.2 ⟨hx, lt_of_not_ge h⟩)
    have hmax : max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) = 0 :=
      max_eq_left (sub_nonpos.2 (pow_le_pow_left₀ hl.le hxs 2))
    rw [hmax, torsion_eq_zero_of_notMem hxD, zero_div, sub_zero, abs_zero]
    positivity

end SandpileBall
