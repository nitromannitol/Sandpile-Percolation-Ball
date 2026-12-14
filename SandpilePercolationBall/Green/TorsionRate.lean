import SandpilePercolationBall.Green.TorsionRateComparison
import SandpilePercolationBall.Shape.TorsionEstimateSequence

/-!
# The torsion function of large balls at a power rate

Display `(torsion)` of the linear estimates, in deterministic form with a power rate. Let `V` be
the infinite cluster, `g` its normalized Green function for the conductivity `a = θ κ`, with the
bound `(dg)` beyond the thresholds `T`, and let `τ_D` be the torsion function of
`D = V ∩ B_l(z)` (zero exterior solution of `L τ = 1` on `D`). If the thresholds are at most
`l^{1/(4d)}` on `D` and the cluster has density `θ` at the center `z` and scale `l` in the sense
of `HasDensityAt`, then for `l ≥ 9` and all `x ∈ V`,
`|τ_D(x) - max(0, l² - |x - z|²) / (2 d κ)| ≤ C l^{2 - 1/(16 d)}`,
with `C` depending only on `d`, `θ`, `κ`, the constant of `(dg)` and the density constant.

## Proof

Take unit charges on `D` and their Green potential `P = ∑_{y ∈ D} g_l(·, y)`, so that `L P = 1`
on `D`. Cut the kernel off at the scaled radius `ε = l^{-δ}`, `δ = 1/(16 d)`.

* Away from the cutoff, `(dg)` costs `O(l^{-1/2} ε^{3/2 - d})`; up to the cutoff, the lattice
  shells cost `O(ε^{3/2})`; near the poles, the bound on `g` in the threshold balls costs
  `O(l^{-2} t^{2d} + l^{-1} t^d)` for thresholds `t = l^{1/(4d)}`
  (`exists_abs_sum_shiftedGreen_sub_le`).
* The Lipschitz norm of the truncated kernel is `O(ε^{1-d})`, so the density estimate costs
  `O(ε^{1-d} l^{-1/8})` (`abs_inv_pow_mul_sum_truncated_sub_integral_le`).
* The continuum truncation costs `θ ∫_{B̄_ε} |Γ| = O(ε)`, and the Newtonian potential of
  `θ 1_{B_1}` is `c + (1 - |X|²) / (2 d κ)` on the closed unit ball
  (`newtonPotential_indicator_ball_of_norm_le`).
* The truncated potential is Lipschitz with constant `O(ε^{1-d})`, so at the exit sites of `D`,
  within `1 / l` of the unit sphere in scaled coordinates, it is within `O(ε^{1-d} / l)` of `c`.
  The constant is matched on the stencil by the maximum principle
  (`abs_torsion_clusterBall_sub_le_of_potential`).

All errors are `O(l^{-δ})`.

## Main statements

* `exists_abs_torsion_clusterBall_sub_le_of_truncation`: the estimate with explicit errors, for
  any truncation radius `ε` and threshold bound `t`.
* `exists_abs_torsion_clusterBall_sub_le_rpow`: the power rate `l^{2 - 1/(16 d)}` for thresholds
  at most `l^{1/(4d)}`, at scales `l ≥ 9`.
* `exists_rate_abs_torsion_clusterBall_sub_le`: the same with unspecified exponents `δ, μ > 0`.
* `exists_torsion_clusterBall_le_mul_sq_of_hasDensityAt`: the upper bound `τ_D ≤ C l²`.
-/

open MeasureTheory Metric Real

namespace SandpileBall

variable {d : ℕ}

/-! ### Scaled positions -/

private lemma norm_inv_smul_sub_eq {l : ℝ} (hl : 0 < l) (x y : Space d) :
    ‖l⁻¹ • (x - y)‖ = l⁻¹ * dist x y := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl), dist_eq_norm]

private lemma norm_sub_inv_norm_smul {Y : Space d} (hY : 1 ≤ ‖Y‖) :
    ‖Y - ‖Y‖⁻¹ • Y‖ = ‖Y‖ - 1 := by
  have hY₀ : 0 < ‖Y‖ := zero_lt_one.trans_le hY
  have h₁ : 0 ≤ 1 - ‖Y‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hY)
  rw [show Y - ‖Y‖⁻¹ • Y = (1 - ‖Y‖⁻¹) • Y by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, abs_of_nonneg h₁, sub_mul, one_mul, inv_mul_cancel₀ hY₀.ne']

private lemma norm_inv_norm_smul {Y : Space d} (hY : Y ≠ 0) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hY)]

/-! ### The estimate with explicit errors -/

/-- The integral of the uniform density `θ 1_{B_1}`, `θ > 0`, is `θ ω_d`. -/
private lemma integral_abs_indicator_ball {θ : ℝ} (hθ : 0 < θ) :
    ∫ Y, |(ball (0 : Space d) 1).indicator (fun _ => θ) Y| = θ * unitBallVolume d := by
  have h : (fun Y => |(ball (0 : Space d) 1).indicator (fun _ => θ) Y|) =
      (ball (0 : Space d) 1).indicator fun _ => θ := funext fun Y => by
    by_cases hY : Y ∈ ball (0 : Space d) 1
    · simp [hY, abs_of_pos hθ]
    · simp [hY]
  rw [h, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, unitBallVolume,
    measureReal_def, mul_comm]

/-- Scalar identity for the projection error: `(1 / l) / (d ω a ε^{d-1}) · θ ω = 1 / (d κ ε^{d-1}
l)` with `a = θ κ`. -/
private lemma projection_error_eq {θ κ ω l E : ℝ} {d : ℕ} (hθ : 0 < θ) (hκ : 0 < κ) (hω : 0 < ω)
    (hl : 0 < l) (hE : 0 < E) (hd : (0 : ℝ) < d) :
    l⁻¹ / (d * ω * (θ * κ) * E) * (θ * ω) = 1 / (d * κ * E * l) := by
  field_simp

/-- **Torsion of a ball, with explicit errors.** Let `d ≥ 2`, `θ, κ > 0`, `a = θ κ`. There are
constants `C', B, A ≥ 0`, depending only on `d`, `θ`, `κ` and the constant `C_g` of `(dg)`, with
the following property. Let `g` be the normalized Green function for the conductivity `a` with
`(dg)` beyond the thresholds `T`, let `l ≥ 1`, `0 < ε ≤ 1` (the truncation radius),
`1 ≤ t ≤ ε l` and `3 ≤ ε l`. Suppose that `T ≤ t` on `D = V ∩ B_l(z)` and that the cluster has
density `θ` at the center `z` and scale `l` with radius `K ≥ 2` and constant `C₀`. Then for every
`x ∈ V`, `|τ_D(x) - max(0, l² - |x - z|²) / (2 d κ)| ≤ (2 (E + A ε) + 1 / (d κ ε^{d-1} l)) l²`,
where `E` is the error of `exists_abs_inv_sq_mul_sum_shiftedGreen_sub_integral_le`. -/
theorem exists_abs_torsion_clusterBall_sub_le_of_truncation (hd : 2 ≤ d) {θ κ : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (Cg : ℝ) :
    ∃ C' B A : ℝ, 0 ≤ C' ∧ 0 ≤ B ∧ 0 ≤ A ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (z : Site d) (l t ε K C₀ : ℝ), 1 ≤ l → 0 < ε → ε ≤ 1 → 1 ≤ t → t ≤ ε * l →
      3 ≤ ε * l → 2 ≤ K → (∀ y ∈ clusterBall ω z l, T y ≤ t) →
      HasDensityAt ω θ K C₀ z l → ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω z l) x -
            max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤
          (2 * ((2 * l + 3) ^ d * (l⁻¹ ^ 2 * |Cg| * (ε * l) ^ ((3 / 2 : ℝ) - d)) +
            B * ε ^ (3 / 2 : ℝ) +
            (2 * t + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + t) ^ d +
              |if d = 2 then log l / (2 * π * (θ * κ)) else 0|)) +
            |C₀| * (1 / (d * unitBallVolume d * (θ * κ) * ε ^ (d - 1)) +
              2 * (|fundamentalSolution d (θ * κ) ε| + |fundamentalSolution d (θ * κ) 4|)) *
              l ^ (-(1 / 8 : ℝ)) + A * ε) +
            1 / (d * κ * ε ^ (d - 1) * l)) * l ^ 2 := by
  set a := θ * κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  have hω := unitBallVolume_pos d
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  obtain ⟨C', B, hC', hB, hgreen⟩ :=
    exists_abs_inv_sq_mul_sum_shiftedGreen_sub_integral_le hd ha Cg
  obtain ⟨A₀, hA₀, hint⟩ := exists_setIntegral_closedBall_abs_fundamentalSolution_le (a := a) hd ha
  refine ⟨C', B, θ * A₀, hC', hB, by positivity, ?_⟩
  intro ω g T hg hasym z l t ε K C₀ hl hε hε₁ ht htε h3 hK hT hdens x hx
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  set E := (2 * l + 3) ^ d * (l⁻¹ ^ 2 * |Cg| * (ε * l) ^ ((3 / 2 : ℝ) - d)) +
      B * ε ^ (3 / 2 : ℝ) +
      (2 * t + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + t) ^ d +
        |if d = 2 then log l / (2 * π * a) else 0|)) +
      |C₀| * (1 / (d * unitBallVolume d * a * ε ^ (d - 1)) +
        2 * (|fundamentalSolution d a ε| + |fundamentalSolution d a 4|)) *
        l ^ (-(1 / 8 : ℝ)) with hE
  have hE₀ : 0 ≤ E := by positivity
  set D := clusterBall ω z l with hD
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset _ _
  -- the Green potential of the unit charges on `D`
  set P : Site d → ℝ := fun w => ∑ y ∈ D, shiftedGreen d a l g w y with hP
  have hLP : ∀ w ∈ D, laplacian ω P w = 1 := by
    intro w hw
    have hfun : P = fun w => ∑ y ∈ D, g w y * (fun _ => (1 : ℝ)) y +
        D.card * (if d = 2 then log l / (2 * π * a) else 0) := funext fun w => by
      simp only [hP, shiftedGreen, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hfun, laplacian_add_apply, laplacian_const, add_zero,
      hg.laplacian_sum_mul hDV _ (hDV hw)]
    simp [hw]
  -- the density `θ 1_{B_1}`, its Newtonian potential `N` and the truncated potential `I`
  set σ : Space d → ℝ := (ball (0 : Space d) 1).indicator fun _ => θ with hσ_def
  have hσ : Measurable σ := measurable_const.indicator measurableSet_ball
  have hσb : ∀ Y, |σ Y| ≤ θ := fun Y => by
    by_cases hY : Y ∈ ball (0 : Space d) 1 <;> simp [σ, hY, abs_of_pos hθ, hθ.le]
  have hσc : HasCompactSupport σ :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun Y hY =>
      Set.indicator_of_notMem (fun h => hY (ball_subset_closedBall h)) _
  set N := newtonPotential d a σ with hN
  set I : Space d → ℝ := fun X =>
    θ * ∫ Y in ball (0 : Space d) 1, truncatedFundamentalSolution d a ε (X - Y) with hI
  have hIσ : ∀ X, ∫ Y, truncatedFundamentalSolution d a ε (X - Y) * σ Y = I X := fun X =>
    integral_mul_indicator_ball θ fun Y => truncatedFundamentalSolution d a ε (X - Y)
  have hNI : ∀ X, |N X - I X| ≤ θ * A₀ * ε := fun X => by
    have h := abs_newtonPotential_sub_integral_truncated_le hd ha hσ hσb hσc hε hε₁ X
    rw [hIσ] at h
    refine h.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hint ε hε hε₁) hθ.le
  have hIL : ∀ X X', |I X - I X'| ≤
      ‖X - X'‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) * (θ * unitBallVolume d) := by
    intro X X'
    have h := abs_integral_truncatedFundamentalSolution_sub_le hd ha hσ ⟨θ, hσb⟩ hσc hε X X'
    rwa [hIσ, hIσ, integral_abs_indicator_ball hθ] at h
  set cs := θ * (unitBallVolume d * fundamentalSolution d a 1) with hcs
  have hNin : ∀ X : Space d, ‖X‖ ≤ 1 → N X = cs + (1 - ‖X‖ ^ 2) / (2 * d * κ) := by
    intro X hX
    rw [hN, hσ_def, newtonPotential_indicator_ball_of_norm_le hd ha θ hX, hcs, ha_def]
    field_simp
  -- the comparison at observation sites within `2 l` of the center
  have hcomp : ∀ w ∈ infiniteCluster ω, dist (toEuclidean w) (toEuclidean z) ≤ 2 * l →
      |l⁻¹ ^ 2 * P w - I (l⁻¹ • (toEuclidean w - toEuclidean z))| ≤ E :=
    fun w hw hwz => hgreen ω g T hg hasym z l t ε θ K C₀ hl hε hε₁ ht htε h3 hK hT hdens w hw hwz
  refine (abs_torsion_clusterBall_sub_le_of_potential hl₀ (c := cs) (k := 2 * d * κ)
    (e := E + θ * A₀ * ε) (e' := E + θ * A₀ * ε + 1 / (d * κ * ε ^ (d - 1) * l))
    (by positivity) (by positivity) hLP ?_ ?_ hx).trans_eq (by ring)
  · -- inside `D`
    intro w hw
    have hwz : dist (toEuclidean w) (toEuclidean z) < l := (mem_clusterBall.1 hw).2
    have h₁ := hcomp w (hDV hw) (by linarith)
    have hWn := norm_inv_smul_sub_eq hl₀ (toEuclidean w) (toEuclidean z)
    have hW1 : ‖l⁻¹ • (toEuclidean w - toEuclidean z)‖ ≤ 1 := by
      rw [hWn, inv_mul_le_iff₀ hl₀, mul_one]
      exact hwz.le
    have h₂ := hNI (l⁻¹ • (toEuclidean w - toEuclidean z))
    rw [hNin _ hW1, hWn] at h₂
    have h₃ := abs_sub_le (l⁻¹ ^ 2 * P w) (I (l⁻¹ • (toEuclidean w - toEuclidean z)))
      (cs + (1 - (l⁻¹ * dist (toEuclidean w) (toEuclidean z)) ^ 2) / (2 * d * κ))
    rw [abs_sub_comm (I _)] at h₃
    linarith
  · -- on the exit set of `D`
    intro y hy
    have hyV : y ∈ infiniteCluster ω := coe_exitSet_subset_infiniteCluster hDV hy
    have hy₁ : dist (toEuclidean y) (toEuclidean z) < l + 1 :=
      dist_lt_of_mem_exitSet_clusterBall hy
    have hy₀ : l ≤ dist (toEuclidean y) (toEuclidean z) := by
      by_contra h
      exact notMem_of_mem_exitSet hy (mem_clusterBall.2 ⟨hyV, lt_of_not_ge h⟩)
    have h₁ := hcomp y hyV (by linarith)
    set Y := l⁻¹ • (toEuclidean y - toEuclidean z) with hY
    have hYn : ‖Y‖ = l⁻¹ * dist (toEuclidean y) (toEuclidean z) :=
      norm_inv_smul_sub_eq hl₀ _ _
    have hY1 : 1 ≤ ‖Y‖ := by
      rw [hYn, le_inv_mul_iff₀ hl₀, mul_one]
      exact hy₀
    have hY2 : ‖Y‖ - 1 ≤ l⁻¹ := by
      have h₁ : l⁻¹ * dist (toEuclidean y) (toEuclidean z) ≤ l⁻¹ * (l + 1) :=
        mul_le_mul_of_nonneg_left hy₁.le (inv_nonneg.2 hl₀.le)
      rw [mul_add, inv_mul_cancel₀ hl₀.ne', mul_one] at h₁
      rw [hYn]
      linarith
    have hY0 : Y ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    set Y'' := ‖Y‖⁻¹ • Y with hY''
    have hY''n : ‖Y''‖ = 1 := norm_inv_norm_smul hY0
    have hN'' : N Y'' = cs := by
      rw [hNin Y'' hY''n.le, hY''n]
      ring
    have h₂ := hNI Y''
    rw [hN''] at h₂
    have h₃ := hIL Y Y''
    have hproj : ‖Y - Y''‖ / (d * unitBallVolume d * a * ε ^ (d - 1)) *
        (θ * unitBallVolume d) ≤ 1 / (d * κ * ε ^ (d - 1) * l) := by
      rw [← projection_error_eq hθ hκ hω hl₀ (by positivity : (0 : ℝ) < ε ^ (d - 1)) hd₀]
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
        (by positivity)
      rw [hY'', norm_sub_inv_norm_smul hY1]
      exact hY2
    have h₄ := abs_sub_le (l⁻¹ ^ 2 * P y) (I Y) cs
    have h₅ := abs_sub_le (I Y) (I Y'') cs
    rw [abs_sub_comm] at h₂
    linarith

/-! ### Exponent bookkeeping -/

section Scalar

variable {l δ : ℝ}

private lemma inv_sq_eq_rpow (hl : 0 < l) : l⁻¹ ^ 2 = l ^ (-2 : ℝ) := by
  rw [rpow_neg hl.le, rpow_two, inv_pow]

/-- `ε^{d-1} = F⁻¹` for `ε = l^{-δ}` and `F = l^{δ (d - 1)}`. -/
private lemma rpow_neg_pow_eq (hl : 0 < l) (hd : 1 ≤ d) :
    (l ^ (-δ)) ^ (d - 1) = (l ^ (δ * ((d : ℝ) - 1)))⁻¹ := by
  rw [← rpow_natCast, ← rpow_mul hl.le, Nat.cast_sub hd, Nat.cast_one, ← rpow_neg hl.le]
  ring_nf

/-- The error of `(dg)` away from the cutoff, `(2l + 3)^d l^{-2} c (ε l)^{3/2 - d}` with
`ε = l^{-δ}`, is at most `3^d c l^{-δ}` when `δ d = 1/16`. -/
private lemma far_error_le (hl : 3 ≤ l) (hδ : 0 < δ) (hδd : δ * d = 1 / 16) {c : ℝ}
    (hc : 0 ≤ c) :
    (2 * l + 3) ^ d * (l⁻¹ ^ 2 * c * (l ^ (-δ) * l) ^ ((3 / 2 : ℝ) - d)) ≤
      3 ^ d * c * l ^ (-δ) := by
  have hl0 : 0 < l := by linarith
  have h1 : (2 * l + 3) ^ d ≤ 3 ^ d * l ^ (d : ℝ) := by
    rw [rpow_natCast, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h2 : l ^ (-δ) * l = l ^ (1 - δ) := by
    rw [sub_eq_neg_add, rpow_add hl0, rpow_one]
  rw [h2, ← rpow_mul hl0.le, inv_sq_eq_rpow hl0]
  have hexp : (d : ℝ) + (-2 + (1 - δ) * (3 / 2 - d)) ≤ -δ := by
    have : (1 - δ) * (3 / 2 - (d : ℝ)) = 3 / 2 - d - 3 / 2 * δ + δ * d := by ring
    rw [this, hδd]
    linarith
  calc (2 * l + 3) ^ d * (l ^ (-2 : ℝ) * c * l ^ ((1 - δ) * (3 / 2 - d)))
      ≤ 3 ^ d * l ^ (d : ℝ) * (l ^ (-2 : ℝ) * c * l ^ ((1 - δ) * (3 / 2 - d))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 3 ^ d * c * l ^ ((d : ℝ) + (-2 + (1 - δ) * (3 / 2 - d))) := by
        rw [rpow_add hl0, rpow_add hl0]
        ring
    _ ≤ 3 ^ d * c * l ^ (-δ) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by linarith) hexp)
          (by positivity)

/-- The shell error `B ε^{3/2}` with `ε = l^{-δ}` is at most `B l^{-δ}`. -/
private lemma shell_error_le (hl : 1 ≤ l) (hδ : 0 < δ) {B : ℝ} (hB : 0 ≤ B) :
    B * (l ^ (-δ)) ^ (3 / 2 : ℝ) ≤ B * l ^ (-δ) := by
  rw [← rpow_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hl (by linarith)) hB

/-- The error near the poles, `(2t + 3)^d l^{-2} (C' (1 + t)^d + |s|)` with `t = l^μ`,
`μ d = 1/4` and `|s| ≤ l / c`, is at most `(5^d 2^d C' + 5^d / c) l^{-δ}` for `δ ≤ 3/4`. -/
private lemma near_error_le (hl : 1 ≤ l) (hδ : δ ≤ 3 / 4) {μ : ℝ} (hμ : 0 ≤ μ)
    (hμd : μ * d = 1 / 4) {C' c s : ℝ} (hC' : 0 ≤ C') (hc : 0 < c) (hs : |s| ≤ l / c) :
    (2 * l ^ μ + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + l ^ μ) ^ d + |s|)) ≤
      (5 ^ d * 2 ^ d * C' + 5 ^ d / c) * l ^ (-δ) := by
  have hl0 : 0 < l := by linarith
  have ht : 1 ≤ l ^ μ := one_le_rpow hl hμ
  have htd : (l ^ μ) ^ d = l ^ (1 / 4 : ℝ) := by
    rw [← rpow_natCast, ← rpow_mul hl0.le, hμd]
  have h1 : (2 * l ^ μ + 3) ^ d ≤ 5 ^ d * l ^ (1 / 4 : ℝ) := by
    rw [← htd, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h2 : (1 + l ^ μ) ^ d ≤ 2 ^ d * l ^ (1 / 4 : ℝ) := by
    rw [← htd, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h3 : C' * (1 + l ^ μ) ^ d + |s| ≤ C' * (2 ^ d * l ^ (1 / 4 : ℝ)) + l / c := by
    have := mul_le_mul_of_nonneg_left h2 hC'
    linarith
  have hX₁ : l ^ (1 / 4 : ℝ) * (l ^ (-2 : ℝ) * l ^ (1 / 4 : ℝ)) ≤ l ^ (-δ) := by
    rw [← rpow_add hl0, ← rpow_add hl0]
    exact rpow_le_rpow_of_exponent_le hl (by linarith)
  have hX₂ : l ^ (1 / 4 : ℝ) * (l ^ (-2 : ℝ) * l) ≤ l ^ (-δ) := by
    have h : l ^ (1 / 4 : ℝ) * (l ^ (-2 : ℝ) * l) = l ^ ((1 / 4 : ℝ) + (-2 + 1)) := by
      rw [rpow_add hl0, rpow_add hl0, rpow_one]
    rw [h]
    exact rpow_le_rpow_of_exponent_le hl (by linarith)
  calc (2 * l ^ μ + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + l ^ μ) ^ d + |s|))
      ≤ 5 ^ d * l ^ (1 / 4 : ℝ) *
          (l ^ (-2 : ℝ) * (C' * (2 ^ d * l ^ (1 / 4 : ℝ)) + l / c)) := by
        rw [inv_sq_eq_rpow hl0]
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
          (by positivity)
    _ = 5 ^ d * 2 ^ d * C' * (l ^ (1 / 4 : ℝ) * (l ^ (-2 : ℝ) * l ^ (1 / 4 : ℝ))) +
          5 ^ d / c * (l ^ (1 / 4 : ℝ) * (l ^ (-2 : ℝ) * l)) := by ring
    _ ≤ 5 ^ d * 2 ^ d * C' * l ^ (-δ) + 5 ^ d / c * l ^ (-δ) :=
        add_le_add (mul_le_mul_of_nonneg_left hX₁ (by positivity))
          (mul_le_mul_of_nonneg_left hX₂ (by positivity))
    _ = (5 ^ d * 2 ^ d * C' + 5 ^ d / c) * l ^ (-δ) := by ring

/-- The error of the density step,
`|C₀| (1 / (d ω a ε^{d-1}) + 2 (|Γ(ε)| + |G|)) l^{-1/8}` with `ε = l^{-δ}`,
`|Γ(ε)| ≤ A ε^{3/2 - d}` and `δ d = 1/16`, is at most
`|C₀| (1 / (d ω a) + 2 A + 2 |G|) l^{-δ}`. -/
private lemma density_error_le (hd : 2 ≤ d) (hl : 1 ≤ l) (hδ : 0 < δ) (hδd : δ * d = 1 / 16)
    {C₀ ω a A Γε G : ℝ} (hω : 0 < ω) (ha : 0 < a) (hA : 0 ≤ A)
    (hΓ : |Γε| ≤ A * (l ^ (-δ)) ^ ((3 / 2 : ℝ) - d)) :
    |C₀| * (1 / (d * ω * a * (l ^ (-δ)) ^ (d - 1)) + 2 * (|Γε| + |G|)) * l ^ (-(1 / 8 : ℝ)) ≤
      |C₀| * (1 / (d * ω * a) + 2 * A + 2 * |G|) * l ^ (-δ) := by
  have hl0 : 0 < l := by linarith
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set F := l ^ (δ * ((d : ℝ) - 1)) with hF
  have hF1 : 1 ≤ F := one_le_rpow hl (mul_nonneg hδ.le (by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith))
  have hF0 : 0 < F := by linarith
  have h1 : 1 / (d * ω * a * (l ^ (-δ)) ^ (d - 1)) = 1 / (d * ω * a) * F := by
    rw [rpow_neg_pow_eq hl0 (by omega), ← hF]
    field_simp
  have h2 : |Γε| ≤ A * F := by
    refine hΓ.trans (mul_le_mul_of_nonneg_left ?_ hA)
    rw [← rpow_mul hl0.le]
    refine rpow_le_rpow_of_exponent_le hl ?_
    have e₁ : -δ * ((3 / 2 : ℝ) - d) = δ * d - 3 / 2 * δ := by ring
    have e₂ : δ * ((d : ℝ) - 1) = δ * d - δ := by ring
    rw [e₁, e₂]
    linarith
  have h3 : |G| ≤ |G| * F := le_mul_of_one_le_right (abs_nonneg _) hF1
  have hFl : F * l ^ (-(1 / 8 : ℝ)) ≤ l ^ (-δ) := by
    rw [hF, ← rpow_add hl0]
    refine rpow_le_rpow_of_exponent_le hl ?_
    have : δ * ((d : ℝ) - 1) = δ * d - δ := by ring
    rw [this, hδd]
    linarith
  rw [h1]
  calc |C₀| * (1 / (d * ω * a) * F + 2 * (|Γε| + |G|)) * l ^ (-(1 / 8 : ℝ))
      ≤ |C₀| * (1 / (d * ω * a) * F + 2 * (A * F + |G| * F)) * l ^ (-(1 / 8 : ℝ)) := by
        gcongr
    _ = |C₀| * (1 / (d * ω * a) + 2 * A + 2 * |G|) * (F * l ^ (-(1 / 8 : ℝ))) := by ring
    _ ≤ |C₀| * (1 / (d * ω * a) + 2 * A + 2 * |G|) * l ^ (-δ) :=
        mul_le_mul_of_nonneg_left hFl (by positivity)

/-- The projection error `1 / (k ε^{d-1} l)` with `ε = l^{-δ}` and `δ d = 1/16` is at most
`l^{-δ} / k`. -/
private lemma projection_error_le (hd : 1 ≤ d) (hl : 1 ≤ l) (hδd : δ * d = 1 / 16) {k : ℝ}
    (hk : 0 < k) : 1 / (k * (l ^ (-δ)) ^ (d - 1) * l) ≤ 1 / k * l ^ (-δ) := by
  have hl0 : 0 < l := by linarith
  have hF : 0 < l ^ (δ * ((d : ℝ) - 1)) := rpow_pos_of_pos hl0 _
  have h1 : 1 / (k * (l ^ (-δ)) ^ (d - 1) * l) =
      1 / k * (l ^ (δ * ((d : ℝ) - 1)) * l ^ (-1 : ℝ)) := by
    rw [rpow_neg_pow_eq hl0 hd, rpow_neg_one]
    field_simp
  rw [h1, ← rpow_add hl0]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hl ?_) (by positivity)
  have : δ * ((d : ℝ) - 1) = δ * d - δ := by ring
  rw [this, hδd]
  linarith

/-- `3 ≤ l^{1 - δ}` for `l ≥ 9` and `δ ≤ 1/2`. -/
private lemma three_le_rpow (hl : 9 ≤ l) (hδ : δ ≤ 1 / 2) : 3 ≤ l ^ (1 - δ) := by
  have h9 : (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
    norm_num
  calc (3 : ℝ) = (9 : ℝ) ^ (1 / 2 : ℝ) := h9
    _ ≤ l ^ (1 / 2 : ℝ) := rpow_le_rpow (by norm_num) hl (by norm_num)
    _ ≤ l ^ (1 - δ) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

/-- The logarithmic shift `1_{d=2} log l / (2π a)` is at most `l / (2π a)` for `l ≥ 1`. -/
private lemma abs_shift_le (hl : 1 ≤ l) {a : ℝ} (ha : 0 < a) :
    |if d = 2 then log l / (2 * π * a) else 0| ≤ l / (2 * π * a) := by
  have hc : 0 < 2 * π * a := by positivity
  split_ifs
  · rw [abs_of_nonneg (div_nonneg (log_nonneg hl) hc.le)]
    exact div_le_div_of_nonneg_right (log_le_self (by linarith)) hc.le
  · rw [abs_zero]
    exact div_nonneg (by linarith) hc.le

end Scalar

/-! ### The torsion estimate at a power rate -/

/-- **`(torsion)` with a power rate.** Let `d ≥ 2` and `θ, κ > 0`. There is a constant `C ≥ 0`,
depending only on `d`, `θ`, `κ`, the constant `C_g` of `(dg)` and the density constant `C₀`, with
the following property. Let `g` be the normalized Green function for the conductivity `θ κ`
with `(dg)` beyond the thresholds `T`. Let `z` be a site and `l ≥ 9` a scale such that the
thresholds are at most `l^{1/(4d)}` on `D = V ∩ B_l(z)` and the cluster has density `θ` at the
center `z` and scale `l` with radius `K ≥ 2` and constant `C₀`. Then for every `x ∈ V`,
`|τ_D(x) - max(0, l² - |x - z|²) / (2 d κ)| ≤ C l^{2 - 1/(16 d)}`. -/
theorem exists_abs_torsion_clusterBall_sub_le_rpow (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (Cg C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (z : Site d) (l K : ℝ), 9 ≤ l → 2 ≤ K →
      (∀ y ∈ clusterBall ω z l, T y ≤ l ^ (1 / (4 * d : ℝ))) → HasDensityAt ω θ K C₀ z l →
      ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω z l) x -
            max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤
          C * l ^ (2 - 1 / (16 * d : ℝ)) := by
  set a := θ * κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  have hω := unitBallVolume_pos d
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd₂ : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C', B, A, hC', hB, hA, hmain⟩ :=
    exists_abs_torsion_clusterBall_sub_le_of_truncation hd hθ hκ Cg
  obtain ⟨A₁, hA₁, hΓ⟩ := exists_abs_fundamentalSolution_le_rpow (a := a) hd ha
  set δ : ℝ := 1 / (16 * d) with hδ_def
  set μ : ℝ := 1 / (4 * d) with hμ_def
  have hδd : δ * d = 1 / 16 := by
    rw [hδ_def]
    field_simp
  have hμd : μ * d = 1 / 4 := by
    rw [hμ_def]
    field_simp
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 32 := by
    rw [hδ_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hμ : 0 ≤ μ := by positivity
  have hμ₁ : μ ≤ 1 / 8 := by
    rw [hμ_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set Ctot := 2 * (3 ^ d * |Cg| + B + (5 ^ d * 2 ^ d * C' + 5 ^ d / (2 * π * a)) +
      |C₀| * (1 / (d * unitBallVolume d * a) + 2 * A₁ + 2 * |fundamentalSolution d a 4|) + A) +
      1 / (d * κ) with hCtot
  refine ⟨Ctot, by positivity, ?_⟩
  intro ω g T hg hasym z l K hl hK hT hdens x hx
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hε : 0 < l ^ (-δ) := rpow_pos_of_pos hl0 _
  have hε₁ : l ^ (-δ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
  have hεl : l ^ (-δ) * l = l ^ (1 - δ) := by
    rw [sub_eq_neg_add, rpow_add hl0, rpow_one]
  have ht : 1 ≤ l ^ μ := one_le_rpow hl1 hμ
  have htε : l ^ μ ≤ l ^ (-δ) * l := by
    rw [hεl]
    exact rpow_le_rpow_of_exponent_le hl1 (by linarith)
  have h3 : 3 ≤ l ^ (-δ) * l := by
    rw [hεl]
    exact three_le_rpow hl (by linarith)
  have hT' : ∀ y ∈ clusterBall ω z l, T y ≤ l ^ μ := fun y hy => by
    rw [hμ_def]
    exact hT y hy
  refine (hmain ω g T hg hasym z l (l ^ μ) (l ^ (-δ)) K C₀ hl1 hε hε₁ ht htε h3 hK hT' hdens x
    hx).trans ?_
  rw [← ha_def]
  -- the six errors
  have e₁ := far_error_le (by linarith : (3 : ℝ) ≤ l) hδ hδd (abs_nonneg Cg)
  have e₂ := shell_error_le hl1 hδ hB
  have e₃ := near_error_le hl1 (δ := δ) (by linarith) hμ hμd hC'
    (by positivity : 0 < 2 * π * a) (s := if d = 2 then log l / (2 * π * a) else 0)
    (abs_shift_le (d := d) hl1 ha)
  have e₄ := density_error_le hd hl1 hδ hδd (C₀ := C₀) (G := fundamentalSolution d a 4) hω ha
    hA₁ (hΓ (l ^ (-δ)) hε hε₁)
  have e₆ := projection_error_le (by omega) hl1 hδd (by positivity : (0 : ℝ) < d * κ)
  have hsum : 2 * ((2 * l + 3) ^ d * (l⁻¹ ^ 2 * |Cg| * (l ^ (-δ) * l) ^ ((3 / 2 : ℝ) - d)) +
        B * (l ^ (-δ)) ^ (3 / 2 : ℝ) +
        (2 * l ^ μ + 3) ^ d * (l⁻¹ ^ 2 * (C' * (1 + l ^ μ) ^ d +
          |if d = 2 then log l / (2 * π * a) else 0|)) +
        |C₀| * (1 / (d * unitBallVolume d * a * (l ^ (-δ)) ^ (d - 1)) +
          2 * (|fundamentalSolution d a (l ^ (-δ))| + |fundamentalSolution d a 4|)) *
          l ^ (-(1 / 8 : ℝ)) + A * l ^ (-δ)) +
        1 / (d * κ * (l ^ (-δ)) ^ (d - 1) * l) ≤ Ctot * l ^ (-δ) := by
    rw [hCtot]
    linarith
  calc _ ≤ Ctot * l ^ (-δ) * l ^ 2 := mul_le_mul_of_nonneg_right hsum (sq_nonneg l)
    _ = Ctot * l ^ (2 - 1 / (16 * d : ℝ)) := by
        rw [mul_assoc, ← rpow_two, ← rpow_add hl0, hδ_def]
        ring_nf

/-- **`(torsion)` with a power rate, exponents unspecified.** There are exponents `δ, μ > 0`
and constants `C ≥ 0`, `l₁ ≥ 1`, depending only on `d`, `θ`, `κ`, `C_g` and `C₀`, such that
`|τ_D(x) - max(0, l² - |x - z|²) / (2 d κ)| ≤ C l^{2 - δ}` for all `x ∈ V`, whenever `l ≥ l₁`,
the thresholds are at most `l^μ` on `D = V ∩ B_l(z)` and the cluster has density `θ` at the
center `z` and scale `l` with radius `K ≥ 2` and constant `C₀`. One may take `δ = 1/(16 d)`,
`μ = 1/(4 d)` and `l₁ = 9` (`exists_abs_torsion_clusterBall_sub_le_rpow`). -/
theorem exists_rate_abs_torsion_clusterBall_sub_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (Cg C₀ : ℝ) :
    ∃ δ μ C l₁ : ℝ, 0 < δ ∧ 0 < μ ∧ 0 ≤ C ∧ 1 ≤ l₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (z : Site d) (l K : ℝ), l₁ ≤ l → 2 ≤ K → (∀ y ∈ clusterBall ω z l, T y ≤ l ^ μ) →
      HasDensityAt ω θ K C₀ z l → ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω z l) x -
            max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) / (2 * d * κ)| ≤
          C * l ^ (2 - δ) := by
  obtain ⟨C, hC, h⟩ := exists_abs_torsion_clusterBall_sub_le_rpow hd hθ hκ Cg C₀
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  exact ⟨1 / (16 * d), 1 / (4 * d), C, 9, by positivity, by positivity, hC, by norm_num, h⟩

/-- **Upper bound for the torsion function.** Under the hypotheses of
`exists_abs_torsion_clusterBall_sub_le_rpow`, `τ_D ≤ C l²` everywhere, with `C ≥ 0` depending
only on `d`, `θ`, `κ`, `C_g` and `C₀`. -/
theorem exists_torsion_clusterBall_le_mul_sq_of_hasDensityAt (hd : 2 ≤ d) {θ κ : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (Cg C₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ (z : Site d) (l K : ℝ), 9 ≤ l → 2 ≤ K →
      (∀ y ∈ clusterBall ω z l, T y ≤ l ^ (1 / (4 * d : ℝ))) → HasDensityAt ω θ K C₀ z l →
      ∀ x, torsion ω (clusterBall ω z l) x ≤ C * l ^ 2 := by
  obtain ⟨C₁, hC₁, h⟩ := exists_abs_torsion_clusterBall_sub_le_rpow hd hθ hκ Cg C₀
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hk : 0 < 2 * d * κ := by positivity
  refine ⟨1 / (2 * d * κ) + C₁, by positivity, ?_⟩
  intro ω g T hg hasym z l K hl hK hT hdens x
  have hl1 : 1 ≤ l := by linarith
  by_cases hx : x ∈ clusterBall ω z l
  · have hb := abs_le.1 (h ω g T hg hasym z l K hl hK hT hdens x (mem_clusterBall.1 hx).1)
    have hmax : max 0 (l ^ 2 - dist (toEuclidean x) (toEuclidean z) ^ 2) / (2 * d * κ) ≤
        1 / (2 * d * κ) * l ^ 2 := by
      rw [div_eq_mul_one_div, mul_comm]
      refine mul_le_mul_of_nonneg_left (max_le (by positivity) ?_) (by positivity)
      linarith [sq_nonneg (dist (toEuclidean x) (toEuclidean z))]
    have hpow : l ^ (2 - 1 / (16 * d : ℝ)) ≤ l ^ 2 := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_le hl1 (by
        have : 0 ≤ 1 / (16 * d : ℝ) := by positivity
        linarith)
    have := mul_le_mul_of_nonneg_left hpow hC₁
    linarith
  · rw [torsion_eq_zero_of_notMem hx]
    positivity

end SandpileBall
