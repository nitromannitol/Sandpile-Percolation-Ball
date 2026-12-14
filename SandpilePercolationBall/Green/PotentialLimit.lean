import SandpilePercolationBall.Green.PotentialLimitDiscrete
import SandpilePercolationBall.Green.PotentialLimitContinuum

/-!
# Scaled Green potentials of weakly convergent bounded charges

Let `g` be the normalized Green function of the infinite cluster `V` with the bound `(dg)`
beyond the thresholds `T`, and `g_l = shiftedGreen d a l g` the Green function at scale `l`.
Let `l_k → ∞` be scales, `z_k` centers and `f_k` charges bounded by `M`, carried by sites of `V`
in the balls `|y - z_k| ≤ K l_k`, with thresholds `T(y) ≤ τ_k` at the charged sites, where
`τ_k^d / l_k → 0`. If the scaled charges converge weakly to a bounded measurable density `σ`
with compact support, then the scaled potentials converge to the Newtonian potential `Γ ⋆ σ`,
uniformly over observation sites `x ∈ V` in bounded scaled sets:
`l_k^{-2} ∑_y g_{l_k}(x, y) f_k(y) - (Γ ⋆ σ)((x - z_k) / l_k) → 0`.

This is the convolution assertion of the paragraph "Potentials" of the linear estimates. The
proof truncates the kernel at a small scaled radius `ε` (`truncatedFundamentalSolution`).

* Discrete side (`exists_abs_sum_shiftedGreen_sub_le`): replacing `l^{d-2} g_l` by the
  truncated kernel costs `O(l^{-1/2})` at distances `≥ ε l` by `(dg)`, `O(ε^{3/2})` at
  distances between the threshold and `ε l` by lattice shell counting, and
  `O(l^{-2} τ^{2d} + l^{-2} τ^d log l)` near the poles by the bound on `g` in the threshold
  ball. The last term is where the growth condition `τ_k^d / l_k → 0` is used.
* Weak convergence (`eventually_forall_abs_sub_le_of_lipschitz`): the Riemann sums of the
  truncated kernels `Γ_ε(X - ·)` converge uniformly over `X` in a compact set, since these
  kernels are uniformly Lipschitz in `X` and the scaled charges have bounded total variation.
* Continuum side (`abs_newtonPotential_sub_integral_truncated_le`): truncating the Newtonian
  potential costs at most `‖σ‖_∞ ∫_{B_ε} |Γ|`, which tends to zero with `ε`.

## Main statements

* `eventually_abs_sum_shiftedGreen_sub_newtonPotential_le`: the convergence, for thresholds
  `T(y) ≤ τ_k` with `τ_k^d / l_k → 0`.
* `eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow`: the same for thresholds
  `T(y) ≤ l_k^μ` with `μ < 1 / d`.
-/

open MeasureTheory Filter Topology Real Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Uniform convergence on compact sets -/

/-- **Uniform convergence on compact sets.** If functions `F_i` converge pointwise to `G` on a
compact set `S`, and the `F_i` (eventually) and `G` are `L`-Lipschitz on `S`, then the
convergence is uniform on `S`. -/
theorem eventually_forall_abs_sub_le_of_lipschitz {ι P : Type*} [PseudoMetricSpace P]
    {l : Filter ι} {S : Set P} (hS : IsCompact S) {F : ι → P → ℝ} {G : P → ℝ} {L : ℝ}
    (hF : ∀ᶠ i in l, ∀ p ∈ S, ∀ q ∈ S, |F i p - F i q| ≤ L * dist p q)
    (hG : ∀ p ∈ S, ∀ q ∈ S, |G p - G q| ≤ L * dist p q)
    (hlim : ∀ p ∈ S, Tendsto (fun i => F i p) l (𝓝 (G p))) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ p ∈ S, |F i p - G p| ≤ η := by
  set δ := η / (3 * (|L| + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hLδ : |L| * δ ≤ η / 3 := by
    have h₁ : δ * (3 * (|L| + 1)) = η := div_mul_cancel₀ _ (by positivity)
    have h₂ : 0 ≤ δ := hδ.le
    linarith
  obtain ⟨t, htS, htf, hcover⟩ := finite_cover_balls_of_compact hS hδ
  have hpt : ∀ᶠ i in l, ∀ q ∈ t, |F i q - G q| ≤ η / 3 := by
    refine htf.eventually_all.2 fun q hq => ?_
    filter_upwards [Metric.tendsto_nhds.1 (hlim q (htS hq)) (η / 3) (by positivity)] with i hi
    rw [Real.dist_eq] at hi
    exact hi.le
  filter_upwards [hF, hpt] with i hFi hpti p hp
  obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcover hp)
  have hpq' : dist p q ≤ δ := (mem_ball.1 hpq).le
  have hLpq : L * dist p q ≤ η / 3 :=
    (mul_le_mul_of_nonneg_right (le_abs_self L) dist_nonneg).trans
      ((mul_le_mul_of_nonneg_left hpq' (abs_nonneg L)).trans hLδ)
  have h₁ := hFi p hp q (htS hq)
  have h₂ := hpti q hq
  have h₃ := hG q (htS hq) p hp
  rw [dist_comm] at h₃
  have h₄ := abs_sub_le (F i p) (F i q) (G p)
  have h₅ := abs_sub_le (F i q) (G q) (G p)
  linarith

/-! ### Weak convergence tested on truncated kernels -/

section Weak

variable {l : ℕ → ℝ} {z : ℕ → Site d} {f : ℕ → Site d → ℝ} {σ : Space d → ℝ}

/-- Weak convergence of the scaled charges applies to the truncated kernel `Γ_ε(X - ·)`, which
is continuous but not compactly supported: the charges and the density are carried by a fixed
scaled ball, on which the kernel agrees with a compactly supported continuous function. -/
theorem tendsto_inv_pow_mul_finsum_truncatedFundamentalSolution (hl : Tendsto l atTop atTop)
    {K₀ : ℝ} (hf : ∀ᶠ k in atTop, ∀ y, f k y ≠ 0 →
      dist (toEuclidean y) (toEuclidean (z k)) ≤ K₀ * l k)
    (hσc : HasCompactSupport σ)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (l k)⁻¹ ^ d *
        ∑ᶠ y, f k y * φ ((l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
        atTop (𝓝 (∫ Y, φ Y * σ Y)))
    {ε : ℝ} (hε : 0 < ε) (X : Space d) :
    Tendsto (fun k => (l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a ε
        (X - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
      atTop (𝓝 (∫ Y, truncatedFundamentalSolution d a ε (X - Y) * σ Y)) := by
  obtain ⟨R₀, hR₀⟩ := hσc.isCompact.isBounded.subset_closedBall (0 : Space d)
  set R₁ := max K₀ R₀
  set χ := radialBump (0 : Space d) R₁ (R₁ + 1)
  have hR₁ : R₁ < R₁ + 1 := lt_add_one R₁
  have hψ : Continuous fun Y => truncatedFundamentalSolution d a ε (X - Y) :=
    (continuous_truncatedFundamentalSolution hε).comp (continuous_const.sub continuous_id)
  have h := hweak (fun Y => χ Y * truncatedFundamentalSolution d a ε (X - Y))
    ((continuous_radialBump _ _ _).mul hψ) (hasCompactSupport_radialBump _ hR₁).mul_right
  have hlim : ∫ Y, χ Y * truncatedFundamentalSolution d a ε (X - Y) * σ Y =
      ∫ Y, truncatedFundamentalSolution d a ε (X - Y) * σ Y := by
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    by_cases hY : σ Y = 0
    · simp [hY]
    · have hYR : dist Y 0 ≤ R₁ :=
        (mem_closedBall.1 (hR₀ (subset_tsupport σ hY))).trans (le_max_right _ _)
      simp only [radialBump_eq_one hR₁ hYR, χ, one_mul]
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [hf, hl.eventually_gt_atTop 0] with k hk hk₀
  congr 1
  refine finsum_congr fun y => ?_
  by_cases hy : f k y = 0
  · simp [hy]
  · have hK : K₀ * l k ≤ R₁ * l k := mul_le_mul_of_nonneg_right (le_max_left _ _) hk₀.le
    have hYR : dist ((l k)⁻¹ • (toEuclidean y - toEuclidean (z k))) 0 ≤ R₁ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk₀),
        ← dist_eq_norm, inv_mul_le_iff₀ hk₀]
      exact (hk y hy).trans (hK.trans_eq (mul_comm _ _))
    simp only [χ, radialBump_eq_one hR₁ hYR, one_mul]

end Weak

/-! ### The vanishing error terms -/

/-- `max(τ, 1)^d / l → 0` when `τ^d / l → 0` and `l → ∞`. -/
lemma tendsto_max_one_pow_div {l τ : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun k => τ k ^ d / l k) atTop (𝓝 0)) :
    Tendsto (fun k => max (τ k) 1 ^ d / l k) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => |τ k ^ d / l k| + (l k)⁻¹) atTop (𝓝 0) := by
    simpa using hτ.abs.add (tendsto_inv_atTop_zero.comp hl)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hl.eventually_gt_atTop 0] with k hk
    exact div_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ _)) d) hk.le
  · filter_upwards [hl.eventually_gt_atTop 0] with k hk
    have hpow : max (τ k) 1 ^ d ≤ |τ k ^ d| + 1 := by
      rcases le_total (τ k) 1 with h | h
      · rw [max_eq_right h, one_pow]
        linarith [abs_nonneg (τ k ^ d)]
      · rw [max_eq_left h]
        linarith [le_abs_self (τ k ^ d)]
    calc max (τ k) 1 ^ d / l k ≤ (|τ k ^ d| + 1) / l k := div_le_div_of_nonneg_right hpow hk.le
      _ = |τ k ^ d / l k| + (l k)⁻¹ := by rw [abs_div, abs_of_pos hk, add_div, one_div]

/-- `l^d · l^{-2} (δ l)^{3/2-d} = δ^{3/2-d} l^{-1/2}`. -/
private lemma pow_mul_inv_pow_mul_rpow_eq {L δ : ℝ} (hL : 0 < L) (hδ : 0 ≤ δ) :
    L ^ d * (L⁻¹ ^ 2 * (δ * L) ^ ((3 / 2 : ℝ) - d)) =
      δ ^ ((3 / 2 : ℝ) - d) * L ^ (-(1 / 2 : ℝ)) := by
  rw [mul_rpow hδ hL.le, inv_pow, ← rpow_natCast L d, ← rpow_natCast L 2, ← rpow_neg hL.le]
  have h : L ^ (d : ℝ) * (L ^ (-((2 : ℕ) : ℝ)) * L ^ ((3 / 2 : ℝ) - d)) = L ^ (-(1 / 2 : ℝ)) := by
    rw [← rpow_add hL, ← rpow_add hL]
    congr 1
    push_cast
    ring
  rw [← h]
  ring

/-- The far-range error `M (2K₀ l + 3)^d l^{-2} |C| (δ l)^{3/2-d} = O(l^{-1/2})` tends to zero. -/
lemma tendsto_far_error {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) {M K₀ δ : ℝ} (hM : 0 ≤ M)
    (hK₀ : 0 ≤ K₀) (hδ : 0 < δ) (C : ℝ) :
    Tendsto (fun k => M * ((2 * K₀ * l k + 3) ^ d *
      ((l k)⁻¹ ^ 2 * |C| * (δ * l k) ^ ((3 / 2 : ℝ) - d)))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => M * (2 * K₀ + 3) ^ d * |C| *
      (δ ^ ((3 / 2 : ℝ) - d) * l k ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hl).const_mul
      (δ ^ ((3 / 2 : ℝ) - d))).const_mul (M * (2 * K₀ + 3) ^ d * |C|)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hl.eventually_gt_atTop 0] with k hk
    positivity
  · filter_upwards [hl.eventually_ge_atTop 1] with k hk
    have hk₀ : 0 < l k := zero_lt_one.trans_le hk
    have hpow : (2 * K₀ * l k + 3) ^ d ≤ (2 * K₀ + 3) ^ d * l k ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hk hK₀]) d
    rw [← pow_mul_inv_pow_mul_rpow_eq hk₀ hδ.le]
    have hnn : 0 ≤ (l k)⁻¹ ^ 2 * |C| * (δ * l k) ^ ((3 / 2 : ℝ) - d) := by positivity
    calc M * ((2 * K₀ * l k + 3) ^ d * ((l k)⁻¹ ^ 2 * |C| * (δ * l k) ^ ((3 / 2 : ℝ) - d)))
        ≤ M * ((2 * K₀ + 3) ^ d * l k ^ d *
          ((l k)⁻¹ ^ 2 * |C| * (δ * l k) ^ ((3 / 2 : ℝ) - d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow hnn) hM
      _ = M * (2 * K₀ + 3) ^ d * |C| *
          (l k ^ d * ((l k)⁻¹ ^ 2 * (δ * l k) ^ ((3 / 2 : ℝ) - d))) := by ring

/-- Scalar core of `tendsto_near_error`. -/
private lemma near_error_le {M C' t L P s lg c : ℝ} (hM : 0 ≤ M) (hC' : 0 ≤ C') (ht : 1 ≤ t)
    (hL : 0 < L) (hP : P = t ^ d) (hc : 0 < c) (hs : |s| ≤ lg / c) :
    M * ((2 * t + 3) ^ d * (L⁻¹ ^ 2 * (C' * (1 + t) ^ d + |s|))) ≤
      M * 5 ^ d * (C' * 2 ^ d * (P / L) ^ 2 + P / L * (lg / L) / c) := by
  have h₁ : (2 * t + 3) ^ d ≤ 5 ^ d * P := by
    rw [hP, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have h₂ : (1 + t) ^ d ≤ 2 ^ d * P := by
    rw [hP, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) d
  have hP₀ : 0 ≤ P := hP ▸ pow_nonneg (zero_le_one.trans ht) d
  have h₃ : C' * (1 + t) ^ d + |s| ≤ C' * (2 ^ d * P) + lg / c := by
    have := mul_le_mul_of_nonneg_left h₂ hC'
    linarith
  have h₄ : 0 ≤ C' * (1 + t) ^ d + |s| := by positivity
  calc M * ((2 * t + 3) ^ d * (L⁻¹ ^ 2 * (C' * (1 + t) ^ d + |s|)))
      ≤ M * (5 ^ d * P * (L⁻¹ ^ 2 * (C' * (2 ^ d * P) + lg / c))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h₁ ?_ (by positivity) (by positivity)) hM
        exact mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = M * 5 ^ d * (C' * 2 ^ d * (P / L) ^ 2 + P / L * (lg / L) / c) := by
        field_simp

/-- The near-pole error `M (2t + 3)^d l^{-2} (C' (1 + t)^d + 1_{d=2} |log l| / (2π a))` tends to
zero when `t ≥ 1` and `t^d / l → 0`. -/
lemma tendsto_near_error (ha : 0 < a) {l t : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (ht₁ : ∀ k, 1 ≤ t k) (ht : Tendsto (fun k => t k ^ d / l k) atTop (𝓝 0)) {M C' : ℝ}
    (hM : 0 ≤ M) (hC' : 0 ≤ C') :
    Tendsto (fun k => M * ((2 * t k + 3) ^ d * ((l k)⁻¹ ^ 2 *
      (C' * (1 + t k) ^ d + |if d = 2 then log (l k) / (2 * π * a) else 0|)))) atTop (𝓝 0) := by
  have hv : Tendsto (fun k => log (l k) / l k) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl
    simpa [Function.comp_def] using this
  have hlim : Tendsto (fun k => M * 5 ^ d * (C' * 2 ^ d * (t k ^ d / l k) ^ 2 +
      t k ^ d / l k * (log (l k) / l k) / (2 * π * a))) atTop (𝓝 0) := by
    simpa using (((ht.pow 2).const_mul (C' * 2 ^ d)).add
      ((ht.mul hv).div_const (2 * π * a))).const_mul (M * 5 ^ d)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hl.eventually_gt_atTop 0] with k hk
    have := ht₁ k
    positivity
  · filter_upwards [hl.eventually_ge_atTop 1] with k hk
    refine near_error_le hM hC' (ht₁ k) (zero_lt_one.trans_le hk) rfl (by positivity) ?_
    have hlog : 0 ≤ log (l k) / (2 * π * a) := div_nonneg (log_nonneg hk) (by positivity)
    split_ifs
    · rw [abs_of_nonneg hlog]
    · rw [abs_zero]
      exact hlog

/-! ### The convergence theorem -/

/-- **Scaled Green potentials of weakly convergent bounded charges.** Let `d ≥ 2`, `a > 0`, and
let `g` be the normalized Green function of the infinite cluster `V` satisfying `(dg)` with
constant `C` beyond the thresholds `T`. Let `l_k → ∞`, and let `f_k` be charges bounded by `M`,
carried by sites `y ∈ V` with `|y - z_k| ≤ K l_k` at which (eventually) `T(y) ≤ τ_k`, where
`τ_k^d / l_k → 0`. Suppose that the scaled charges converge weakly to a bounded measurable
density `σ` with compact support: `l_k^{-d} ∑_y f_k(y) φ((y - z_k) / l_k) → ∫ φ σ` for every
continuous `φ` with compact support. Then for every `K'` and `ε > 0`, eventually in `k`, for
all `x ∈ V` with `|x - z_k| ≤ K' l_k`,
`|l_k^{-2} ∑_y g_{l_k}(x, y) f_k(y) - (Γ ⋆ σ)((x - z_k) / l_k)| ≤ ε`. -/
theorem eventually_abs_sum_shiftedGreen_sub_newtonPotential_le (hd : 2 ≤ d) (ha : 0 < a)
    {C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {l τ : ℕ → ℝ} (hl : Tendsto l atTop atTop)
    (hτ : Tendsto (fun k => τ k ^ d / l k) atTop (𝓝 0))
    {z : ℕ → Site d} {f : ℕ → Site d → ℝ} {M K : ℝ} (hfM : ∀ k y, |f k y| ≤ M)
    (hfsupp : ∀ k y, f k y ≠ 0 → y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k)
    (hfT : ∀ᶠ k in atTop, ∀ y, f k y ≠ 0 → T y ≤ τ k)
    {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ)
    (hσc : HasCompactSupport σ)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (l k)⁻¹ ^ d *
        ∑ᶠ y, f k y * φ ((l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
        atTop (𝓝 (∫ Y, φ Y * σ Y)))
    (K' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      dist (toEuclidean x) (toEuclidean (z k)) ≤ K' * l k →
      |(l k)⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (l k) g x y * f k y -
        newtonPotential d a σ ((l k)⁻¹ • (toEuclidean x - toEuclidean (z k)))| ≤ ε := by
  obtain ⟨Cσ, hCσ⟩ := hσb
  have hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ := ⟨Cσ, hCσ⟩
  have hCσ₀ : 0 ≤ Cσ := (abs_nonneg _).trans (hCσ 0)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0 0)
  set K₀ := |K|
  have hK₀ : 0 ≤ K₀ := abs_nonneg K
  have hsupp : ∀ k, 0 ≤ l k → ∀ y, f k y ≠ 0 →
      dist (toEuclidean y) (toEuclidean (z k)) ≤ K₀ * l k := fun k hk y hy =>
    (hfsupp k y hy).2.trans (mul_le_mul_of_nonneg_right (le_abs_self K) hk)
  obtain ⟨C', B, hC', hB, hdisc⟩ := exists_abs_sum_shiftedGreen_sub_le hd ha C
  -- the truncation radius `δ`
  obtain ⟨δ, hδ, hδ₁, hδB, hδΓ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ M * (B * δ ^ (3 / 2 : ℝ)) ≤ ε / 4 ∧
      Cσ * ∫ Z in closedBall (0 : Space d) δ, |fundamentalSolution d a ‖Z‖| ≤ ε / 4 := by
    have h₁ : Tendsto (fun n : ℕ => M * (B * (1 / ((n : ℝ) + 1)) ^ (3 / 2 : ℝ))) atTop
        (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
        (p := 3 / 2) (Or.inr (by norm_num))
      rw [zero_rpow (by norm_num)] at this
      simpa using (this.const_mul B).const_mul M
    have h₂ := (tendsto_setIntegral_abs_fundamentalSolution (a := a) hd).const_mul Cσ
    rw [mul_zero] at h₂
    obtain ⟨n, hn₁, hn₂⟩ := ((h₁.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4))).and
      (h₂.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))).exists
    refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_, hn₁, hn₂⟩
    rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  -- uniform convergence of the truncated Riemann sums
  set c := (d : ℝ) * unitBallVolume d * a * δ ^ (d - 1)
  have hc : 0 < c := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  set Lu := (M * (2 * K₀ + 3) ^ d + ∫ Y, |σ Y|) / c
  have hσ₁ : 0 ≤ ∫ Y, |σ Y| := integral_nonneg fun Y => abs_nonneg _
  have hf₀ : ∀ᶠ k in atTop, ∀ y, f k y ≠ 0 →
      dist (toEuclidean y) (toEuclidean (z k)) ≤ K₀ * l k := by
    filter_upwards [hl.eventually_ge_atTop 0] with k hk using hsupp k hk
  have hunif : ∀ᶠ k in atTop, ∀ X ∈ closedBall (0 : Space d) K',
      |(l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a δ
          (X - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k))) -
        ∫ Y, truncatedFundamentalSolution d a δ (X - Y) * σ Y| ≤ ε / 4 := by
    refine eventually_forall_abs_sub_le_of_lipschitz (L := Lu) (isCompact_closedBall _ _) ?_ ?_
      (fun X _ => tendsto_inv_pow_mul_finsum_truncatedFundamentalSolution hl hf₀ hσc hweak hδ X)
      (by positivity)
    · filter_upwards [hl.eventually_ge_atTop 1] with k hk X _ X' _
      have h := abs_inv_pow_mul_finsum_sub_le hk hK₀ (by positivity : 0 ≤ ‖X - X'‖ / c)
        (z := z k) (f := f k) (hfM k) (hsupp k (zero_le_one.trans hk))
        (u₁ := fun y => truncatedFundamentalSolution d a δ
          (X - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
        (u₂ := fun y => truncatedFundamentalSolution d a δ
          (X' - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
        fun y _ => by
          have := abs_truncatedFundamentalSolution_sub_le hd ha hδ
            (X - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k)))
            (X' - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k)))
          rwa [sub_sub_sub_cancel_right] at this
      refine h.trans ?_
      rw [dist_eq_norm, show Lu * ‖X - X'‖ =
        (M * (2 * K₀ + 3) ^ d + ∫ Y, |σ Y|) * (‖X - X'‖ / c) by ring]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hσ₁) (by positivity)
    · intro X _ X' _
      refine (abs_integral_truncatedFundamentalSolution_sub_le hd ha hσ hσb hσc hδ X X').trans ?_
      rw [dist_eq_norm, show Lu * ‖X - X'‖ =
        (M * (2 * K₀ + 3) ^ d + ∫ Y, |σ Y|) * (‖X - X'‖ / c) by ring, mul_comm (‖X - X'‖ / c)]
      exact mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by positivity : 0 ≤ M * (2 * K₀ + 3) ^ d)) (by positivity)
  -- the thresholds `t_k = max(τ_k, 1)` and the vanishing errors
  set t : ℕ → ℝ := fun k => max (τ k) 1 with ht_def
  have ht₁ : ∀ k, 1 ≤ t k := fun k => le_max_right _ _
  have ht := tendsto_max_one_pow_div hl hτ
  have htδ : ∀ᶠ k in atTop, t k ≤ δ * l k := by
    filter_upwards [ht.eventually (ge_mem_nhds hδ), hl.eventually_gt_atTop 0] with k hk hk₀
    have h₁ : t k ≤ t k ^ d := le_self_pow₀ (ht₁ k) (by omega)
    rw [div_le_iff₀ hk₀] at hk
    linarith
  have hfar := (tendsto_far_error (d := d) hl hM hK₀ hδ C).eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  have hnear := (tendsto_near_error ha hl ht₁ ht hM hC').eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 8))
  filter_upwards [hunif, hl.eventually_ge_atTop 1, hl.eventually_ge_atTop (3 / δ), htδ, hfar,
    hnear, hfT] with k hk hk₁ hk₃ hkt hkfar hknear hkT x hx hxz
  have hk₀ : 0 < l k := zero_lt_one.trans_le hk₁
  set X := (l k)⁻¹ • (toEuclidean x - toEuclidean (z k)) with hX_def
  have hX : X ∈ closedBall (0 : Space d) K' := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk₀),
      ← dist_eq_norm, inv_mul_le_iff₀ hk₀]
    rwa [mul_comm]
  have h3δ : 3 ≤ δ * l k := by rwa [div_le_iff₀ hδ, mul_comm] at hk₃
  -- the three comparisons
  have h₁ := hdisc ω g T hg hasym (l k) (t k) δ M K₀ (z k) x (f k) hk₁ hδ hδ₁ (ht₁ k) hkt h3δ
    hK₀ (hfM k) (fun y hy => ⟨(hfsupp k y hy).1, hsupp k hk₀.le y hy,
      (hkT y hy).trans (le_max_left _ _)⟩) hx
  have hFX : (l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a δ
        (X - (l k)⁻¹ • (toEuclidean y - toEuclidean (z k))) =
      (l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a δ
        ((l k)⁻¹ • (toEuclidean x - toEuclidean y)) := by
    congr 1
    refine finsum_congr fun y => ?_
    rw [hX_def, ← smul_sub, sub_sub_sub_cancel_right]
  have h₂ := hk X hX
  rw [hFX] at h₂
  have h₃ := abs_newtonPotential_sub_integral_truncated_le hd ha hσ hCσ hσc hδ hδ₁ X
  rw [abs_sub_comm] at h₃
  rw [mul_add, mul_add] at h₁
  have e₁ := abs_sub_le ((l k)⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (l k) g x y * f k y)
    ((l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a δ
      ((l k)⁻¹ • (toEuclidean x - toEuclidean y))) (newtonPotential d a σ X)
  have e₂ := abs_sub_le ((l k)⁻¹ ^ d * ∑ᶠ y, f k y * truncatedFundamentalSolution d a δ
      ((l k)⁻¹ • (toEuclidean x - toEuclidean y)))
    (∫ Y, truncatedFundamentalSolution d a δ (X - Y) * σ Y) (newtonPotential d a σ X)
  linarith

/-- `(l^μ)^d / l → 0` when `μ < 1 / d` and `l → ∞`. -/
lemma tendsto_rpow_pow_div {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (hd : 0 < d) {μ : ℝ}
    (hμ : μ < 1 / d) : Tendsto (fun k => (l k ^ μ) ^ d / l k) atTop (𝓝 0) := by
  have hμd : μ * d < 1 := by rwa [lt_div_iff₀ (by exact_mod_cast hd)] at hμ
  refine ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - μ * d)).comp hl).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with k hk
  rw [Function.comp_apply, neg_sub, rpow_sub_one hk.ne', rpow_mul hk.le, rpow_natCast]

/-- **Scaled Green potentials, thresholds below a small power of the scale.** The convergence
theorem `eventually_abs_sum_shiftedGreen_sub_newtonPotential_le` when the thresholds at the
charged sites satisfy (eventually) `T(y) ≤ l_k^μ` for a fixed `μ < 1 / d`: then
`(l_k^μ)^d / l_k = l_k^{μd - 1} → 0`. -/
theorem eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow (hd : 2 ≤ d)
    (ha : 0 < a) {C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) {μ : ℝ} (hμ : μ < 1 / d)
    {z : ℕ → Site d} {f : ℕ → Site d → ℝ} {M K : ℝ} (hfM : ∀ k y, |f k y| ≤ M)
    (hfsupp : ∀ k y, f k y ≠ 0 → y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k)
    (hfT : ∀ᶠ k in atTop, ∀ y, f k y ≠ 0 → T y ≤ l k ^ μ)
    {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ)
    (hσc : HasCompactSupport σ)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (l k)⁻¹ ^ d *
        ∑ᶠ y, f k y * φ ((l k)⁻¹ • (toEuclidean y - toEuclidean (z k))))
        atTop (𝓝 (∫ Y, φ Y * σ Y)))
    (K' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      dist (toEuclidean x) (toEuclidean (z k)) ≤ K' * l k →
      |(l k)⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (l k) g x y * f k y -
        newtonPotential d a σ ((l k)⁻¹ • (toEuclidean x - toEuclidean (z k)))| ≤ ε :=
  eventually_abs_sum_shiftedGreen_sub_newtonPotential_le hd ha hg hasym hl
    (tendsto_rpow_pow_div hl (by omega) hμ) hfM hfsupp hfT hσ hσb hσc hweak K' hε

end SandpileBall
