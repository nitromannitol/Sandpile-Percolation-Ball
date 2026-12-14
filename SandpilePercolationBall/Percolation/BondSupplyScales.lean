import SandpilePercolationBall.Lifts.ApproximationScale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Good scales beyond a polylogarithmic threshold

Let the Green thresholds `T` and the density thresholds `TD` be at most `(log l)^{C₁}` on the
boxes `|y_i| ≤ l`, for all large `l`, and let the density estimate hold at every center `z` and
scale `s ≥ TD z`. Write `L = log (l + 2)`. Then for all large `l`, every scale
`s ≥ L^{C₁ + 1}` is good (`IsGoodScale`) at every center `z` of the box `|z_i| ≤ l`.

* Density: `TD z ≤ (log l)^{C₁} ≤ L^{C₁} ≤ L^{C₁ + 1} ≤ s` once `L ≥ 1`.
* Green: a site `y` with `|y - z| ≤ 10 s` lies in the box of radius `l' = ⌈l + 10 s⌉`, so
  `T y ≤ (log l')^{C₁}` with `l' < l + 10 s + 1`. If `s ≤ l`, then
  `log (l + 10 s + 1) ≤ log 12 + L ≤ 2 L` and `(2 L)^{C₁} ≤ L^{C₁ + 1} / 10 ≤ s / 10` once
  `L ≥ max (log 12) (10 · 2^{C₁})`. If `s ≥ l`, then `log (l + 10 s + 1) ≤ log (12 s)` and
  `(log (12 s))^{C₁} ≤ s / 10` for `s` beyond a constant depending only on `C₁`.

The threshold `L^{C₁ + 1}` is negligible against every power of `l`
(`tendsto_goodScaleThreshold_pow_mul_rpow`).

## Main statements

* `goodScaleThreshold C₁ l = (log (l + 2))^{C₁ + 1}` and its monotonicity.
* `tendsto_goodScaleThreshold_pow_mul_rpow`: `(log (r + 2))^{(C₁ + 1) k} r^{-μ} → 0`.
* `exists_isGoodScale_of_polylog`: all scales beyond the threshold are good in large boxes.
-/

open Filter Asymptotics

namespace SandpileBall

/-- The polylogarithmic threshold `(log (l + 2))^{C₁ + 1}` beyond which all scales are good in
the box of radius `l`. -/
noncomputable def goodScaleThreshold (C₁ l : ℝ) : ℝ := Real.log (l + 2) ^ (C₁ + 1)

/-- For `C₁ ≥ 0` the threshold is monotone in the radius `l ≥ 0`. -/
theorem goodScaleThreshold_mono {C₁ : ℝ} (hC₁ : 0 ≤ C₁) {l l' : ℝ} (hl : 0 ≤ l) (hll' : l ≤ l') :
    goodScaleThreshold C₁ l ≤ goodScaleThreshold C₁ l' :=
  Real.rpow_le_rpow (Real.log_nonneg (by linarith))
    (Real.log_le_log (by linarith) (by linarith)) (by linarith)

/-- The threshold is negligible against every power. -/
theorem tendsto_goodScaleThreshold_pow_mul_rpow (C₁ : ℝ) (k : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun r : ℝ => goodScaleThreshold C₁ r ^ k * r ^ (-μ)) Filter.atTop
      (nhds 0) := by
  have h₁ : (fun r : ℝ => Real.log (r + 2) ^ ((C₁ + 1) * k)) =o[atTop]
      (fun r : ℝ => (r + 2) ^ μ) :=
    (isLittleO_log_rpow_rpow_atTop ((C₁ + 1) * k) hμ).comp_tendsto
      (tendsto_atTop_add_const_right _ 2 tendsto_id)
  have h₂ : (fun r : ℝ => (r + 2) ^ μ) =O[atTop] (fun r : ℝ => r ^ μ) := by
    refine IsBigO.of_bound (2 ^ μ) ?_
    filter_upwards [eventually_ge_atTop 2] with r hr
    have hr₀ : (0 : ℝ) ≤ r := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hr₀ _), ← Real.mul_rpow (by norm_num) hr₀]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hμ.le
  refine (h₁.trans_isBigO h₂).tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [goodScaleThreshold, ← Real.rpow_mul_natCast (Real.log_nonneg (by linarith)),
    Real.rpow_neg hr.le, div_eq_mul_inv]

/-- For `s` beyond a constant depending only on `C₁`, `(log (12 s))^{C₁} ≤ s / 10`. -/
lemma exists_log_twelve_mul_rpow_le (C₁ : ℝ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, Real.log (12 * s) ^ C₁ ≤ s / 10 := by
  have h := ((isLittleO_log_rpow_rpow_atTop C₁ one_pos).bound
    (by norm_num : (0 : ℝ) < 1 / 120))
  have h' := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).eventually h
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 (h'.and (eventually_ge_atTop 0))
  refine ⟨s₀, fun s hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := hs₀ s hs
  simp only [id, Real.rpow_one] at h₁
  rw [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 12 * s)] at h₁
  linarith [Real.le_norm_self (Real.log (12 * s) ^ C₁)]

/-- The scalar core of the Green part: with `L = log (l + 2) ≥ max (log 12) (10 · 2^{C₁})`,
`1 ≤ l`, `s₀ ≤ l` and `s ≥ L^{C₁ + 1}`, every `1 ≤ x ≤ l + 10 s + 1` has
`(log x)^{C₁} ≤ s / 10`. -/
lemma log_rpow_le_div_ten_of_goodScaleThreshold_le {C₁ s₀ l s x : ℝ} (hC₁ : 0 < C₁)
    (hs₀ : ∀ s ≥ s₀, Real.log (12 * s) ^ C₁ ≤ s / 10) (hl : 1 ≤ l) (hls₀ : s₀ ≤ l)
    (hL₁ : Real.log 12 ≤ Real.log (l + 2)) (hL₂ : 10 * 2 ^ C₁ ≤ Real.log (l + 2))
    (hs : goodScaleThreshold C₁ l ≤ s) (hx : 1 ≤ x) (hxs : x ≤ l + 10 * s + 1) :
    Real.log x ^ C₁ ≤ s / 10 := by
  set L := Real.log (l + 2) with hL
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL₂
  have hs0 : 0 ≤ s := (Real.rpow_nonneg hL₀.le _).trans hs
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx
  rcases le_total s l with hsl | hls
  · have h₁ : Real.log x ≤ 2 * L := by
      calc Real.log x ≤ Real.log (12 * (l + 2)) :=
            Real.log_le_log (by linarith) (by linarith)
        _ = Real.log 12 + L := Real.log_mul (by norm_num) (by linarith)
        _ ≤ 2 * L := by linarith
    have h₂ : Real.log x ^ C₁ ≤ 2 ^ C₁ * L ^ C₁ := by
      rw [← Real.mul_rpow (by norm_num) hL₀.le]
      exact Real.rpow_le_rpow hlogx h₁ hC₁.le
    have h₃ : L ^ (C₁ + 1) = L ^ C₁ * L := Real.rpow_add_one hL₀.ne' C₁
    have h₄ := mul_le_mul_of_nonneg_left hL₂ (Real.rpow_nonneg hL₀.le C₁)
    rw [goodScaleThreshold, ← hL, h₃] at hs
    linarith
  · have h₁ : Real.log x ≤ Real.log (12 * s) := Real.log_le_log (by linarith) (by linarith)
    exact (Real.rpow_le_rpow hlogx h₁ hC₁.le).trans (hs₀ s (by linarith))

/-- **All scales beyond a polylogarithmic threshold are good in large boxes.** If the Green
thresholds `T` and the density thresholds `TD` are at most `(log l)^{C₁}` on the boxes
`|y_i| ≤ l` for all large `l`, and the density estimate holds at every center `z` beyond
`TD z`, then for all large `l`, at every center `z` of the box `|z_i| ≤ l`, every scale
`s ≥ (log (l + 2))^{C₁ + 1}` is good. -/
theorem exists_isGoodScale_of_polylog {d : ℕ} {ω : Config d} {θ C₀ C₁ : ℝ} (hC₁ : 0 < C₁)
    {T TD : Site d → ℝ}
    (hT : ∀ᶠ l : ℕ in Filter.atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ l) →
      T y ≤ Real.log l ^ C₁)
    (hTD : ∀ᶠ l : ℕ in Filter.atTop, ∀ y : Site d, (∀ i, (|y i| : ℝ) ≤ l) →
      TD y ≤ Real.log l ^ C₁)
    (hD : ∀ z : Site d, ∀ s ≥ TD z, HasDensityAt ω θ 10 C₀ z s) :
    ∃ l₀ : ℕ, ∀ l : ℕ, l₀ ≤ l → ∀ z : Site d, (∀ i, (|z i| : ℝ) ≤ l) →
      ∀ s ≥ goodScaleThreshold C₁ l, IsGoodScale ω θ C₀ T z s := by
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hT
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hTD
  obtain ⟨s₀, hs₀⟩ := exists_log_twelve_mul_rpow_le C₁
  set M := max (Real.log 12) (10 * 2 ^ C₁) with hM
  refine ⟨max (max N₁ N₂) (max ⌈Real.exp M⌉₊ ⌈s₀⌉₊), fun l hl z hz s hs => ?_⟩
  have hl₁ : N₁ ≤ l := le_of_max_le_left (le_of_max_le_left hl)
  have hl₂ : N₂ ≤ l := le_of_max_le_right (le_of_max_le_left hl)
  have hlexp : Real.exp M ≤ l := (Nat.le_ceil _).trans
    (by exact_mod_cast le_of_max_le_left (le_of_max_le_right hl))
  have hls₀ : s₀ ≤ l := (Nat.le_ceil _).trans
    (by exact_mod_cast le_of_max_le_right (le_of_max_le_right hl))
  have h2C₁ : (1 : ℝ) ≤ 2 ^ C₁ := Real.one_le_rpow (by norm_num) hC₁.le
  have hM₁ : 10 ≤ M := (by linarith : (10 : ℝ) ≤ 10 * 2 ^ C₁).trans (le_max_right _ _)
  have hl1 : (1 : ℝ) ≤ l := by linarith [Real.add_one_le_exp M]
  have hLM : M ≤ Real.log (l + 2) := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith)
  have hL₁ : Real.log 12 ≤ Real.log (l + 2) := (le_max_left _ _).trans hLM
  have hL₂ : 10 * 2 ^ C₁ ≤ Real.log (l + 2) := (le_max_right _ _).trans hLM
  refine ⟨hD z s ?_, fun y _ hyz => ?_⟩
  · -- The density part: `TD z ≤ (log l)^{C₁} ≤ L^{C₁} ≤ L^{C₁ + 1} ≤ s`.
    have h₁ : Real.log l ^ C₁ ≤ Real.log (l + 2) ^ C₁ :=
      Real.rpow_le_rpow (Real.log_nonneg hl1) (Real.log_le_log (by linarith) (by linarith))
        hC₁.le
    have h₂ : Real.log (l + 2) ^ C₁ ≤ Real.log (l + 2) ^ (C₁ + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact ((hN₂ l hl₂ z hz).trans h₁).trans (h₂.trans hs)
  · -- The Green part, in the box of radius `⌈l + 10 s⌉`.
    have hs0 : 0 ≤ s :=
      (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _).trans hs
    have hceil := Nat.le_ceil ((l : ℝ) + 10 * s)
    have hy : ∀ i, (|y i| : ℝ) ≤ (⌈(l : ℝ) + 10 * s⌉₊ : ℕ) := fun i => by
      have h₁ : |(y i : ℝ) - z i| ≤ dist (toEuclidean y) (toEuclidean z) := by
        simpa [Real.dist_eq] using PiLp.dist_apply_le (toEuclidean y) (toEuclidean z) i
      have h₂ := abs_sub_abs_le_abs_sub (y i : ℝ) (z i)
      linarith [hz i]
    have hll' : l ≤ ⌈(l : ℝ) + 10 * s⌉₊ := by
      exact_mod_cast (show (l : ℝ) ≤ ⌈(l : ℝ) + 10 * s⌉₊ by linarith)
    have hlt := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ l + 10 * s)
    refine (hN₁ _ (hl₁.trans hll') y hy).trans ?_
    exact log_rpow_le_div_ten_of_goodScaleThreshold_le hC₁ hs₀ hl1 hls₀ hL₁ hL₂ hs
      (by linarith) hlt.le

end SandpileBall
