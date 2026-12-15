import SandpilePercolationBall.Percolation.BondSupplyDeletion
import SandpilePercolationBall.Percolation.FiniteEnergyMixing

/-!
# Auxiliary facts for closing a bond

The elementary inputs of `BondSupplyPerturb`, which follows Step 3 in the proof of Lemma 8.2.

* The quadratic form `pairForm ξ ξ' n = ξᵀ (I - d n nᵀ) ξ'` of the mixed kernel, its continuity,
  and the existence of directions `n` with `pairForm a₁ a₂ n ≠ 0` for nonzero `a₁, a₂`
  (`exists_pairForm_ne_zero`).
* Lattice points `x_k` along a direction `-n₀`: `|x_k| → ∞`, `-x_k / |x_k| → n₀`, and the
  threshold of good scales is negligible along them.
* Elementary bounds on the kernel `K₁₂` and on `K₁₂ / (1 - K₂₂)`.
* Mixing of the shift for null measurable events (`tendsto_measure_inter_shift₀`).
* An event of probability close to one meets every null measurable event of probability bounded
  below (`nonempty_inter_of_lt_measure`), for outer measures.
* For a nonzero support point, a bounded length of the open path around the bond has positive
  probability (`exists_measure_dropEvent_hasBypass_pos`).
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

namespace SandpileBall

variable {d : ℕ}

/-! ### The quadratic form of the mixed kernel -/

/-- The form `ξᵀ (I - d n nᵀ) ξ' = ⟪ξ, ξ'⟫ - d ⟪ξ, n⟫ ⟪ξ', n⟫`. -/
noncomputable def pairForm (ξ ξ' n : Space d) : ℝ :=
  ⟪ξ, ξ'⟫_ℝ - d * ⟪ξ, n⟫_ℝ * ⟪ξ', n⟫_ℝ

/-- The form is even in `n`. -/
theorem pairForm_neg_right (ξ ξ' n : Space d) : pairForm ξ ξ' (-n) = pairForm ξ ξ' n := by
  simp only [pairForm, inner_neg_right]
  ring

/-- The form is continuous in `(ξ, ξ', n)`. -/
theorem continuous_pairForm :
    Continuous fun q : Space d × Space d × Space d => pairForm q.1 q.2.1 q.2.2 := by
  unfold pairForm
  fun_prop

/-- Near a point where the form does not vanish, it stays within a factor two of its value. -/
theorem exists_pairForm_near {a₁ a₂ n₀ : Space d} (h : pairForm a₁ a₂ n₀ ≠ 0) :
    ∃ ρ > 0, ∀ ξ₁ ξ₂ n : Space d, dist ξ₁ a₁ < ρ → dist ξ₂ a₂ < ρ → dist n n₀ < ρ →
      |pairForm a₁ a₂ n₀| / 2 ≤ |pairForm ξ₁ ξ₂ n| ∧
        |pairForm ξ₁ ξ₂ n| ≤ 2 * |pairForm a₁ a₂ n₀| := by
  have hpos : 0 < |pairForm a₁ a₂ n₀| / 2 := by positivity
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1
    ((continuous_pairForm (d := d)).continuousAt (x := (a₁, a₂, n₀))) _ hpos
  refine ⟨ρ, hρ, fun ξ₁ ξ₂ n h₁ h₂ h₃ => ?_⟩
  have hd : dist (ξ₁, ξ₂, n) (a₁, a₂, n₀) < ρ := by
    simp only [Prod.dist_eq]
    exact max_lt h₁ (max_lt h₂ h₃)
  have h₄ := hball hd
  rw [Real.dist_eq] at h₄
  simp only at h₄
  constructor
  · linarith [abs_sub_abs_le_abs_sub (pairForm a₁ a₂ n₀) (pairForm ξ₁ ξ₂ n),
      abs_sub_comm (pairForm a₁ a₂ n₀) (pairForm ξ₁ ξ₂ n)]
  · linarith [abs_sub_abs_le_abs_sub (pairForm ξ₁ ξ₂ n) (pairForm a₁ a₂ n₀)]

/-- **Directions with a nonvanishing form.** In dimension `d ≥ 2`, for nonzero `a₁, a₂` there is a
unit vector `n` with `a₁ᵀ (I - d n nᵀ) a₂ ≠ 0`: take `n = a₁ / |a₁|` if `⟪a₁, a₂⟫ ≠ 0`, and the
normalized sum of `a₁ / |a₁|` and `a₂ / |a₂|` otherwise. -/
theorem exists_pairForm_ne_zero (hd : 2 ≤ d) {a₁ a₂ : Space d} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) :
    ∃ n : Space d, ‖n‖ = 1 ∧ pairForm a₁ a₂ n ≠ 0 := by
  have hn₁ : 0 < ‖a₁‖ := norm_pos_iff.2 h₁
  have hn₂ : 0 < ‖a₂‖ := norm_pos_iff.2 h₂
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  by_cases h₀ : ⟪a₁, a₂⟫_ℝ = 0
  · set u : Space d := ‖a₁‖⁻¹ • a₁ + ‖a₂‖⁻¹ • a₂
    have hu₁ : ⟪a₁, u⟫_ℝ = ‖a₁‖ := by
      simp only [u, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, h₀, mul_zero,
        add_zero]
      field_simp
    have hu₂ : ⟪a₂, u⟫_ℝ = ‖a₂‖ := by
      simp only [u, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm a₁ a₂, h₀, mul_zero, zero_add]
      field_simp
    have hu : 0 < ‖u‖ := by
      refine norm_pos_iff.2 fun hu0 => ?_
      rw [hu0, inner_zero_right] at hu₁
      exact hn₁.ne' hu₁.symm
    refine ⟨‖u‖⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hu.ne'], ?_⟩
    simp only [pairForm, inner_smul_right, hu₁, hu₂, h₀]
    have : (0 : ℝ) < d * (‖u‖⁻¹ * ‖a₁‖) * (‖u‖⁻¹ * ‖a₂‖) := by positivity
    linarith
  · refine ⟨‖a₁‖⁻¹ • a₁, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn₁.ne'], ?_⟩
    simp only [pairForm, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm a₁ a₂]
    have e : ⟪a₁, a₂⟫_ℝ - d * (‖a₁‖⁻¹ * ‖a₁‖ ^ 2) * (‖a₁‖⁻¹ * ⟪a₁, a₂⟫_ℝ) =
        (1 - d) * ⟪a₁, a₂⟫_ℝ := by
      field_simp
    rw [e]
    exact mul_ne_zero (by linarith) h₀

/-! ### Lattice points along a direction -/

/-- The lattice point obtained by rounding the coordinates of `X`. -/
noncomputable def roundSite (X : Space d) : Site d := fun i => round (X i)

/-- Rounding moves a point by at most `d`. -/
theorem norm_toEuclidean_roundSite_sub_le (X : Space d) :
    ‖toEuclidean (roundSite X) - X‖ ≤ d := by
  calc ‖toEuclidean (roundSite X) - X‖ ≤ ∑ i, |(toEuclidean (roundSite X) - X) i| := by
        rw [EuclideanSpace.norm_eq]
        calc √(∑ i, ‖(toEuclidean (roundSite X) - X) i‖ ^ 2)
            ≤ √((∑ i, ‖(toEuclidean (roundSite X) - X) i‖) ^ 2) :=
              Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
          _ = ∑ i, |(toEuclidean (roundSite X) - X) i| := by
              rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)]
              simp only [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        simp only [PiLp.sub_apply, toEuclidean_apply, roundSite]
        rw [abs_sub_comm]
        linarith [abs_sub_round (X i)]
    _ = d := by simp

/-- Normalization is stable: `|u / |u| - n₀| ≤ 2 |u - k n₀| / k` for a unit vector `n₀`. -/
theorem norm_normalize_sub_le {u n₀ : Space d} (hn₀ : ‖n₀‖ = 1) {k : ℝ} (hk : 0 < k)
    (hu : u ≠ 0) : ‖‖u‖⁻¹ • u - n₀‖ ≤ 2 * ‖u - k • n₀‖ / k := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h₁ : ‖u‖⁻¹ • u - n₀ = (‖u‖⁻¹ - k⁻¹) • u + k⁻¹ • (u - k • n₀) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul, sub_smul]
    abel
  have h₂ : |‖u‖ - k| ≤ ‖u - k • n₀‖ := by
    have := abs_norm_sub_norm_le u (k • n₀)
    rwa [norm_smul, hn₀, mul_one, Real.norm_of_nonneg hk.le] at this
  rw [h₁]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hk]
  have h₃ : |‖u‖⁻¹ - k⁻¹| * ‖u‖ = |‖u‖ - k| / k := by
    rw [inv_sub_inv hu'.ne' hk.ne', abs_div, abs_mul, abs_of_pos hu', abs_of_pos hk,
      abs_sub_comm]
    field_simp
  rw [h₃]
  have : k⁻¹ * ‖u - k • n₀‖ = ‖u - k • n₀‖ / k := by rw [inv_mul_eq_div]
  rw [this]
  have h₄ : |‖u‖ - k| / k ≤ ‖u - k • n₀‖ / k := div_le_div_of_nonneg_right h₂ hk.le
  have h₅ : 2 * ‖u - k • n₀‖ / k = ‖u - k • n₀‖ / k + ‖u - k • n₀‖ / k := by ring
  linarith

/-- The lattice points `x_k` near `-k n₀`. -/
noncomputable def rayPoint (n₀ : Space d) (k : ℕ) : Site d := roundSite ((k : ℝ) • -n₀)

/-- `|-x_k - k n₀| ≤ d`. -/
theorem norm_neg_rayPoint_sub_le (n₀ : Space d) (k : ℕ) :
    ‖-toEuclidean (rayPoint n₀ k) - (k : ℝ) • n₀‖ ≤ d := by
  have h := norm_toEuclidean_roundSite_sub_le ((k : ℝ) • -n₀)
  rw [← norm_neg] at h
  convert h using 2
  simp only [rayPoint, smul_neg, sub_neg_eq_add]
  abel

/-- `|x_k| ≥ k - d`. -/
theorem sub_le_norm_rayPoint {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) (k : ℕ) :
    (k : ℝ) - d ≤ ‖toEuclidean (rayPoint n₀ k)‖ := by
  have h := norm_neg_rayPoint_sub_le n₀ k
  have h₂ := norm_sub_norm_le ((k : ℝ) • n₀) (-toEuclidean (rayPoint n₀ k))
  rw [norm_smul, hn₀, mul_one, Real.norm_of_nonneg (Nat.cast_nonneg k), norm_neg,
    norm_sub_rev] at h₂
  linarith

/-- The coordinates of `x_k` are at most `k + 1` in absolute value. -/
theorem abs_rayPoint_le {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) (k : ℕ) (i : Fin d) :
    |(rayPoint n₀ k i : ℝ)| ≤ k + 1 := by
  have h₁ := abs_sub_round ((k : ℝ) • -n₀ i)
  have h₂ : |n₀ i| ≤ 1 := by
    have := PiLp.norm_apply_le n₀ i
    rwa [hn₀, Real.norm_eq_abs] at this
  have h₃ : |(k : ℝ) • -n₀ i| ≤ k := by
    rw [smul_eq_mul, abs_mul, abs_neg, Nat.abs_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have h₄ := abs_sub_abs_le_abs_sub ((round ((k : ℝ) • -n₀ i) : ℤ) : ℝ) ((k : ℝ) • -n₀ i)
  rw [abs_sub_comm] at h₄
  simp only [rayPoint, roundSite, PiLp.smul_apply, PiLp.neg_apply] at h₁ h₃ h₄ ⊢
  linarith

/-- `|x_k| → ∞`. -/
theorem tendsto_norm_rayPoint {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) :
    Tendsto (fun k : ℕ => ‖toEuclidean (rayPoint n₀ k)‖) atTop atTop :=
  tendsto_atTop_mono (sub_le_norm_rayPoint hn₀)
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- **The scale threshold is negligible along the ray.** For every `m` and `μ > 0`,
`max(T₁, T(m + k + 1))² |x_k|^{-μ} → 0`, where `T(l) = log(l + 2)^{C₁ + 1}` is the threshold of
good scales in the cube of side `l`. -/
theorem tendsto_threshold_sq_mul_rpow_rayPoint {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) (C₁ T₁ : ℝ)
    (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun k : ℕ => max T₁ (goodScaleThreshold C₁ ((m + k + 1 : ℕ) : ℝ)) ^ 2 *
      ‖toEuclidean (rayPoint n₀ k)‖ ^ (-μ)) atTop (𝓝 0) := by
  set r := fun k : ℕ => ‖toEuclidean (rayPoint n₀ k)‖
  set R := fun k : ℕ => ((m + k + 1 : ℕ) : ℝ)
  have hR : Tendsto R atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
    simp only [R]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h₁ : Tendsto (fun k => T₁ ^ 2 * r k ^ (-μ)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hμ).comp (tendsto_norm_rayPoint hn₀)).const_mul (T₁ ^ 2)
    rw [mul_zero] at this
    exact this
  have h₂ : Tendsto (fun k => (1 / 2 : ℝ) ^ (-μ) *
      (goodScaleThreshold C₁ (R k) ^ 2 * R k ^ (-μ))) atTop (𝓝 0) := by
    have := ((tendsto_goodScaleThreshold_pow_mul_rpow C₁ 2 hμ).comp hR).const_mul
      ((1 / 2 : ℝ) ^ (-μ))
    rw [mul_zero] at this
    exact this
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_
    (by simpa only [add_zero] using h₁.add h₂)
  filter_upwards [eventually_ge_atTop (m + 2 * d + 1)] with k hk
  have hk' : ((m + 2 * d + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
  push_cast at hk'
  have hRpos : 0 < R k := by positivity
  have hrR : R k / 2 ≤ r k := by
    have := sub_le_norm_rayPoint hn₀ k
    simp only [R, r]
    push_cast
    linarith
  have hr : r k ^ (-μ) ≤ (1 / 2 : ℝ) ^ (-μ) * R k ^ (-μ) := by
    rw [← Real.mul_rpow (by norm_num) hRpos.le, one_div_mul_eq_div]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hrR (by linarith)
  have hsq : max T₁ (goodScaleThreshold C₁ (R k)) ^ 2 ≤
      T₁ ^ 2 + goodScaleThreshold C₁ (R k) ^ 2 := by
    rcases max_choice T₁ (goodScaleThreshold C₁ (R k)) with h | h <;> rw [h] <;>
      nlinarith [sq_nonneg T₁, sq_nonneg (goodScaleThreshold C₁ (R k))]
  have hr0 : 0 ≤ r k ^ (-μ) := Real.rpow_nonneg (norm_nonneg _) _
  calc max T₁ (goodScaleThreshold C₁ (R k)) ^ 2 * r k ^ (-μ)
      ≤ (T₁ ^ 2 + goodScaleThreshold C₁ (R k) ^ 2) * r k ^ (-μ) :=
        mul_le_mul_of_nonneg_right hsq hr0
    _ ≤ T₁ ^ 2 * r k ^ (-μ) + goodScaleThreshold C₁ (R k) ^ 2 *
        ((1 / 2 : ℝ) ^ (-μ) * R k ^ (-μ)) := by
        rw [add_mul]
        gcongr
    _ = _ := by ring

/-! ### Elementary kernel bounds -/

/-- If `K` is within `E / W` of `q / (D W)`, where `q` is comparable to `q₀ ≠ 0` and
`E ≤ |q₀| / (4 D)`, then `K ≠ 0` and `|K| ≤ 3 |q₀| / (D W)`. -/
theorem kernel_ne_zero_and_abs_le {K q q₀ D W E : ℝ} (hq₀ : q₀ ≠ 0) (hD : 0 < D) (hW : 0 < W)
    (hq₁ : |q₀| / 2 ≤ |q|) (hq₂ : |q| ≤ 2 * |q₀|) (hE : E ≤ |q₀| / (4 * D))
    (hK : |K - q / (D * W)| ≤ E / W) : K ≠ 0 ∧ |K| ≤ 3 * |q₀| / (D * W) := by
  have hDW : 0 < D * W := mul_pos hD hW
  have hu : |q / (D * W)| = |q| / (D * W) := by rw [abs_div, abs_of_pos hDW]
  have hE' : E / W ≤ |q₀| / (D * W) / 4 := by
    calc E / W ≤ |q₀| / (4 * D) / W := div_le_div_of_nonneg_right hE hW.le
      _ = |q₀| / (D * W) / 4 := by ring
  have hlo : |q₀| / (D * W) / 2 ≤ |q / (D * W)| := by
    rw [hu, div_right_comm]
    exact div_le_div_of_nonneg_right hq₁ hDW.le
  have hhi : |q / (D * W)| ≤ 2 * (|q₀| / (D * W)) := by
    rw [hu, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hq₂ hDW.le
  have hpos : 0 < |q₀| / (D * W) := div_pos (abs_pos.2 hq₀) hDW
  have h₁ := abs_sub_abs_le_abs_sub (q / (D * W)) K
  have h₂ := abs_sub_abs_le_abs_sub K (q / (D * W))
  rw [abs_sub_comm (q / (D * W)) K] at h₁
  refine ⟨abs_pos.1 (by linarith), ?_⟩
  rw [mul_div_assoc]
  linarith

/-- If `K₂ ≤ B / (1 + B)`, then `1 - K₂ > 0` and `|K / (1 - K₂)| ≤ (1 + B) |K|`. -/
theorem abs_div_one_sub_le {K K₂ B : ℝ} (hB : 0 ≤ B) (hK₂ : K₂ ≤ B / (1 + B)) :
    0 < 1 - K₂ ∧ |K / (1 - K₂)| ≤ (1 + B) * |K| := by
  have h₁ : 1 / (1 + B) ≤ 1 - K₂ := by
    have : 1 / (1 + B) = 1 - B / (1 + B) := by field_simp; ring
    linarith
  have h₀ : 0 < 1 / (1 + B) := by positivity
  refine ⟨h₀.trans_le h₁, ?_⟩
  rw [abs_div, abs_of_pos (h₀.trans_le h₁)]
  calc |K| / (1 - K₂) ≤ |K| / (1 / (1 + B)) := div_le_div_of_nonneg_left (abs_nonneg K) h₀ h₁
    _ = (1 + B) * |K| := by field_simp

/-- `-x_k / |x_k| → n₀`. -/
theorem tendsto_normalize_rayPoint {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) :
    Tendsto (fun k : ℕ => (‖toEuclidean (rayPoint n₀ k)‖)⁻¹ •
      (toEuclidean (0 : Site d) - toEuclidean (rayPoint n₀ k))) atTop (𝓝 n₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ => 2 * (d : ℝ) / k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_div_atTop_nhds_zero_nat (2 * (d : ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [(tendsto_norm_rayPoint hn₀).eventually_gt_atTop 0,
    eventually_gt_atTop 0] with k hk hk0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  set u := -toEuclidean (rayPoint n₀ k)
  have hu : u ≠ 0 := by
    simp only [u, ne_eq, neg_eq_zero]
    exact norm_pos_iff.1 hk
  have h := norm_normalize_sub_le hn₀ hk' hu
  rw [toEuclidean_zero, zero_sub, ← norm_neg (toEuclidean (rayPoint n₀ k))]
  refine h.trans ?_
  have := norm_neg_rayPoint_sub_le n₀ k
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this hk'.le) (by norm_num)

/-- `x_k → ∞` in `ℤ^d`. -/
theorem tendsto_rayPoint_cofinite {n₀ : Space d} (hn₀ : ‖n₀‖ = 1) :
    Tendsto (rayPoint n₀) atTop cofinite := by
  rw [← comap_norm_atTop_eq_cofinite, tendsto_comap_iff]
  refine tendsto_atTop_mono (f := fun k => ‖toEuclidean (rayPoint n₀ k)‖ / (d + 1))
    (fun k => ?_) ((tendsto_norm_rayPoint hn₀).atTop_div_const (by positivity))
  rw [Function.comp_apply, div_le_iff₀ (by positivity)]
  set x := rayPoint n₀ k
  have h₁ : ‖toEuclidean x‖ ≤ ∑ i, |(x i : ℝ)| := by
    rw [EuclideanSpace.norm_eq]
    calc √(∑ i, ‖toEuclidean x i‖ ^ 2) ≤ √((∑ i, ‖toEuclidean x i‖) ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)
      _ = ∑ i, |(x i : ℝ)| := by
          rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _)]
          simp only [toEuclidean_apply, Real.norm_eq_abs]
  have h₂ : ∑ i, |(x i : ℝ)| ≤ ∑ _i : Fin d, ‖x‖ := Finset.sum_le_sum fun i _ => by
    have := norm_le_pi_norm x i
    rwa [Int.norm_eq_abs] at this
  have h₃ : ∑ _i : Fin d, ‖x‖ = d * ‖x‖ := by simp
  nlinarith [norm_nonneg x]

/-! ### Mixing for null measurable events -/

/-- **The shift is mixing**, for null measurable events. -/
theorem tendsto_measure_inter_shift₀ (p : unitInterval) {A B : Set (Config d)}
    (hA : NullMeasurableSet A (percolation d p)) (hB : NullMeasurableSet B (percolation d p)) :
    Tendsto (fun v => percolation d p (A ∩ shiftConfig v ⁻¹' B)) cofinite
      (𝓝 (percolation d p A * percolation d p B)) := by
  set μ := percolation d p
  have h := tendsto_measure_inter_shift p (measurableSet_toMeasurable μ A)
    (measurableSet_toMeasurable μ B)
  rw [measure_toMeasurable, measure_toMeasurable] at h
  refine h.congr fun v => measure_congr (ae_eq_set_inter hA.toMeasurable_ae_eq ?_)
  exact (measurePreserving_shiftConfig p v).quasiMeasurePreserving.preimage_ae_eq
    hB.toMeasurable_ae_eq

/-- An event of probability more than `1 - c` meets every null measurable event of probability
more than `c`. -/
theorem nonempty_inter_of_lt_measure {p : unitInterval} {F D : Set (Config d)}
    (hF : NullMeasurableSet F (percolation d p)) {c : ℝ≥0∞} (hc : c ≤ 1)
    (hFc : c < percolation d p F) (hD : 1 - c < percolation d p D) : (F ∩ D).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h₁ : D ⊆ Fᶜ := fun ω hω hωF => (Set.eq_empty_iff_forall_notMem.1 h) ω ⟨hωF, hω⟩
  have h₂ := (measure_mono h₁).trans_eq (prob_compl_eq_one_sub₀ hF)
  have h₃ : 1 - c + c < 1 - percolation d p F + percolation d p F :=
    ENNReal.add_lt_add (hD.trans_le h₂) hFc
  rw [tsub_add_cancel_of_le hc, tsub_add_cancel_of_le prob_le_one] at h₃
  exact lt_irrefl _ h₃

/-! ### Bounded paths around a bond near nonzero support points -/

/-- The drop events are null measurable. -/
theorem nullMeasurableSet_dropEvent (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) (i : Fin d) {U : Set (Space d)}
    (hU : MeasurableSet U) : NullMeasurableSet (dropEvent i U) (percolation d p) := by
  have hm := (aemeasurable_liftDrop p (ae_coordinateLiftsUnique hd hκ hgood hdens hgreen)
    (0, i)).nullMeasurable hU
  have h₁ : MeasurableSet {ω : Config d | ω (0, i) = true} :=
    measurableSet_eq_fun (measurable_pi_apply (0, i)) measurable_const
  exact h₁.nullMeasurableSet.inter
    ((measurableSet_mem_infiniteCluster 0).nullMeasurableSet.inter hm)

/-- **A bounded path around the bond has positive probability near a nonzero support point.** If
`a ∈ 𝔖_i` and `0 < ρ ≤ |a|`, then for some `B` the event that `(0, i)` is open, the origin lies
in the infinite cluster, the drop lies within `ρ` of `a`, and the endpoints of `(0, i)` are joined
by an open path of at most `B` bonds avoiding it, has positive probability. -/
theorem exists_measure_dropEvent_hasBypass_pos (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : DensityTail d p) (hgreen : GreenFunctionEstimate d p κ) {i : Fin d}
    {a : Space d} (ha : a ∈ dropSupport p i) {ρ : ℝ} (hρ : 0 < ρ) (hρa : ρ ≤ ‖a‖) :
    ∃ B : ℕ, 0 < percolation d p (dropEvent i (ball a ρ) ∩ {ω | HasBypass ω (0, i) B}) := by
  by_contra hcon
  push Not at hcon
  have h₀ : percolation d p (⋃ B : ℕ, dropEvent i (ball a ρ) ∩ {ω | HasBypass ω (0, i) B}) = 0 :=
    measure_iUnion_null_iff.2 fun B => nonpos_iff_eq_zero.1 (hcon B)
  have hae := ae_exists_hasBypass_of_liftDrop_ne_zero hd hp₁ hκ hgood hdens hgreen
  have hsub : dropEvent i (ball a ρ) ⊆ (⋃ B : ℕ, dropEvent i (ball a ρ) ∩
      {ω | HasBypass ω (0, i) B}) ∪ {ω | ¬ ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω →
        liftDrop ω e ≠ 0 → ∃ B : ℕ, HasBypass ω e B} := by
    intro ω hω
    by_cases hG : ∀ e : Bond d, ω e = true → e.1 ∈ infiniteCluster ω →
        liftDrop ω e ≠ 0 → ∃ B : ℕ, HasBypass ω e B
    · refine Or.inl ?_
      have hne : liftDrop ω (0, i) ≠ 0 := by
        intro h0
        have := hω.2.2
        rw [h0, mem_ball, dist_zero_left] at this
        linarith
      obtain ⟨B, hB⟩ := hG (0, i) hω.1 hω.2.1 hne
      exact Set.mem_iUnion.2 ⟨B, hω, hB⟩
    · exact Or.inr hG
  have h₁ := measure_mono_null hsub (measure_union_null h₀ (ae_iff.1 hae))
  exact (ha ρ hρ).ne' h₁

end SandpileBall
