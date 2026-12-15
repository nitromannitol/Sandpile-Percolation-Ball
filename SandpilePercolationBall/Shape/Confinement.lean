import SandpilePercolationBall.Shape.ConfinementDensity
import SandpilePercolationBall.Shape.GrowthEstimate
import SandpilePercolationBall.Shape.RepresentationPole
import SandpilePercolationBall.Green.PotentialLimit

/-!
# Confinement of the sandpile

Let `u n` be the odometer function and `η` the stabilization of the sandpile with `n` grains at a
vertex `o n ∈ V` with `|o n| ≤ C R`, `R = n^{1/d}`, and let `w = u + (2 d + 1)⁻¹ η`. Equation (4.4)
says that the set `{w > 0}` lies within distance `K R` of `o n` for some `K` and all large `n`
(`IsGoodEnvironment.confinement`).

The proof is by contradiction, as in Section 4.2. Suppose that the farthest vertex with `w > 0` is
at distance `l` from the source, with `l / R → ∞` along a subsequence. A form of Lemma 4.2 gives a
vertex `y` with `l / 2 ≤ |y - o| ≤ l` and `w y ≥ c l²`, so `l^{-2} u(y)` is bounded below. On the
other hand, the scaled form of (4.1) reads
`l^{-2} u(y) = (n / l^d) l^{d-2} g_l(y, o) - l^{-2} ∑_z g_l(y, z) η(z)`. The term
`l^{d-2} g_l(y, o)` is bounded for `|y - o| ≥ l / 2` by (2.4), and `n / l^d → 0`. The second term
tends to zero by Lemma 2.6, since `0 ≤ η ≤ 2 d` and `∑ η = n`. This contradicts the lower bound
(`IsGoodEnvironment.false_of_forall_dist_le`).
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### The stabilization and the positive set of `w` -/

section Odometer

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ}

/-- On `V` the stabilization is at most `2 d` if `o ∈ V`. -/
theorem IsOdometer.heights_le_two_mul (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω)
    (y : Site d) : (heights ω o n u y : ℝ) ≤ 2 * d := by
  by_cases hy : y ∈ infiniteCluster ω
  · have h₁ := hu.heights_lt_degree hy
    have h₂ := degree_le ω y
    have h₃ : heights ω o n u y ≤ 2 * d := by omega
    exact_mod_cast h₃
  · rw [hu.heights_eq_zero_of_notMem ho hy, Int.cast_zero]
    positivity

/-- On `V` the stabilization lies between `0` and `2 d` if `o ∈ V`. -/
theorem IsOdometer.abs_heights_le (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω)
    (y : Site d) : |(heights ω o n u y : ℝ)| ≤ 2 * d := by
  rw [abs_of_nonneg (by exact_mod_cast hu.heights_nonneg y)]
  exact hu.heights_le_two_mul ho y

/-- Where the stabilization is nonzero, `w = u + (2 d + 1)⁻¹ η` is positive. -/
theorem IsOdometer.pos_of_heights_ne_zero (hu : IsOdometer ω o n u) {y : Site d}
    (hy : heights ω o n u y ≠ 0) :
    0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := by
  have h₁ : (0 : ℝ) < heights ω o n u y := by
    exact_mod_cast lt_of_le_of_ne (hu.heights_nonneg y) (Ne.symm hy)
  exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (by positivity) h₁)

/-- Where a vertex topples, `w = u + (2 d + 1)⁻¹ η` is positive. -/
theorem IsOdometer.pos_of_pos (hu : IsOdometer ω o n u) {y : Site d} (hy : 0 < u y) :
    0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := by
  have h₁ : (0 : ℝ) ≤ heights ω o n u y := by exact_mod_cast hu.heights_nonneg y
  exact add_pos_of_pos_of_nonneg (by exact_mod_cast hy) (mul_nonneg (by positivity) h₁)

/-- If `o ∈ V`, the vertices where `w = u + (2 d + 1)⁻¹ η` is positive lie in `V`. -/
theorem IsOdometer.mem_infiniteCluster_of_pos_add (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) {y : Site d}
    (hy : 0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) : y ∈ infiniteCluster ω := by
  by_cases huy : 0 < u y
  · exact hu.mem_infiniteCluster_of_pos huy
  · refine hu.mem_infiniteCluster_of_heights_ne_zero ho fun hs => ?_
    rw [hs, Int.cast_zero, mul_zero, add_zero] at hy
    exact huy (by exact_mod_cast hy)

/-- **The farthest vertex.** If `w = u + (2 d + 1)⁻¹ η` is positive at `x₀`, there is a vertex `x`
with `w x > 0` that is at least as far from the source as `x₀` and as every `y` with `w y > 0`. -/
theorem IsOdometer.exists_forall_dist_le (hu : IsOdometer ω o n u) {x₀ : Site d}
    (hx₀ : 0 < (u x₀ : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x₀) :
    ∃ x, 0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x ∧
      dist (toEuclidean x₀) (toEuclidean o) ≤ dist (toEuclidean x) (toEuclidean o) ∧
      ∀ y, 0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y →
        dist (toEuclidean y) (toEuclidean o) ≤ dist (toEuclidean x) (toEuclidean o) := by
  set S := {y | 0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y}
  have hS : S.Finite := by
    refine (hu.finite_support.union hu.finite_support_heights).subset fun y hy => ?_
    by_cases huy : u y = 0
    · refine Or.inr fun hs => ?_
      have h : (0 : ℝ) < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := hy
      rw [huy, hs] at h
      simp at h
    · exact Or.inl huy
  obtain ⟨x, hx, hmax⟩ :=
    Set.exists_max_image S (fun y => dist (toEuclidean y) (toEuclidean o)) hS ⟨x₀, hx₀⟩
  exact ⟨x, hx, hmax x₀ hx₀, fun y hy => hmax y hy⟩

/-- A sum of the stabilization against test values bounded by `B` is at most `n B`. -/
theorem IsOdometer.abs_finsum_heights_mul_le (hu : IsOdometer ω o n u) {F : Site d → ℝ}
    {B : ℝ} (hF : ∀ y, |F y| ≤ B) :
    |∑ᶠ y, (heights ω o n u y : ℝ) * F y| ≤ n * B := by
  set S := hu.finite_support_heights.toFinset
  have hsS : ∀ y ∉ S, heights ω o n u y = 0 := fun y hy => by
    by_contra h
    exact hy ((Set.Finite.mem_toFinset _).2 h)
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    by_contra h
    exact hy (by simp [hsS y h])]
  have hsum : ∑ y ∈ S, (heights ω o n u y : ℝ) = n := by
    rw [← Int.cast_sum, hu.sum_heights hsS, Int.cast_natCast]
  calc |∑ y ∈ S, (heights ω o n u y : ℝ) * F y|
      ≤ ∑ y ∈ S, |(heights ω o n u y : ℝ) * F y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ S, (heights ω o n u y : ℝ) * B := by
        refine Finset.sum_le_sum fun y _ => ?_
        have h₀ : (0 : ℝ) ≤ heights ω o n u y := by exact_mod_cast hu.heights_nonneg y
        rw [abs_mul, abs_of_nonneg h₀]
        exact mul_le_mul_of_nonneg_left (hF y) h₀
    _ = n * B := by rw [← Finset.sum_mul, hsum]

end Odometer

/-! ### Minimal scales at scale `l` -/

/-- `((log ⌊l⌋)^{C₁})^d / l → 0` as `l → ∞`. -/
theorem tendsto_log_floor_rpow_pow_div {l : ℕ → ℝ} (hl : Tendsto l atTop atTop) (C₁ : ℝ) :
    Tendsto (fun k => (Real.log ⌊l k⌋₊ ^ C₁) ^ d / l k) atTop (𝓝 0) := by
  have hL : Tendsto (fun k => (⌊l k⌋₊ : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hl)
  have h₁ := ((isLittleO_log_rpow_rpow_atTop (C₁ * d) one_pos).tendsto_div_nhds_zero).comp hL
  refine squeeze_zero' ?_ ?_ h₁
  · filter_upwards [hl.eventually_ge_atTop 1] with k hk
    have : 0 ≤ Real.log ⌊l k⌋₊ := Real.log_natCast_nonneg _
    have : 0 < l k := zero_lt_one.trans_le hk
    positivity
  · filter_upwards [hl.eventually_ge_atTop 1] with k hk
    have hL₁ : (1 : ℝ) ≤ ⌊l k⌋₊ := by exact_mod_cast Nat.floor_pos.2 hk
    have hlog : 0 ≤ Real.log ⌊l k⌋₊ := Real.log_nonneg hL₁
    have hpow : (Real.log ⌊l k⌋₊ ^ C₁) ^ d = Real.log ⌊l k⌋₊ ^ (C₁ * d) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]
    rw [Function.comp_apply, hpow, Real.rpow_one]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hlog _) (by linarith)
      (Nat.floor_le (by linarith))

/-! ### The contradiction at the scale of the farthest point -/

/-- **The contradiction at scale `l`.** Let `u k` be odometer functions for `N k` grains at
sources `o k ∈ V`, and let `x k` maximize `|x - o k|` over the vertices with `w x > 0`, with
`l k = |x k - o k|`. If `|o k| ≤ C l k`, `l k → ∞` and `N k / l_k^d → 0`, then we reach a
contradiction.
Only the Green function input with the conductivity `θ κ` and the density input with the
density `θ` are used. -/
theorem false_of_forall_dist_le_of_hasGreenInput (hd : 2 ≤ d) {θ κ : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) {ω : Config d}
    (hgreen : HasGreenInput d (θ * κ) ω) (hdensity : HasDensityInput d θ ω)
    {o x : ℕ → Site d} {N : ℕ → ℕ}
    {u : ℕ → Site d → ℕ} {C : ℝ} (ho : ∀ k, o k ∈ infiniteCluster ω)
    (hu : ∀ k, IsOdometer ω (o k) (N k) (u k))
    (hoC : ∀ k, ‖toEuclidean (o k)‖ ≤ C * dist (toEuclidean (x k)) (toEuclidean (o k)))
    (hx : ∀ k, 0 < (u k (x k) : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) (x k))
    (hmax : ∀ k y, 0 < (u k y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) y →
      dist (toEuclidean y) (toEuclidean (o k)) ≤ dist (toEuclidean (x k)) (toEuclidean (o k)))
    (hl : Tendsto (fun k => dist (toEuclidean (x k)) (toEuclidean (o k))) atTop atTop)
    (hN : Tendsto (fun k => (N k : ℝ) / dist (toEuclidean (x k)) (toEuclidean (o k)) ^ d)
      atTop (𝓝 0)) : False := by
  set l : ℕ → ℝ := fun k => dist (toEuclidean (x k)) (toEuclidean (o k))
  set a := θ * κ
  have ha : 0 < a := mul_pos hθ hκ
  obtain ⟨c, hc, hgrowth⟩ := growth_of_hasGreenInput hd hκ hθ hgreen hdensity
  obtain ⟨CG, C₁, hCG, -, TG, -, hTG, ⟨g, hg⟩, hasym⟩ := hgreen
  have hasym' : HasGreenAsymptotics d a CG ω g TG := hasym g hg
  set L : ℕ → ℕ := fun k => ⌊l k⌋₊ with hL_def
  have hL : Tendsto L atTop atTop := tendsto_nat_floor_atTop.comp hl
  set Cb : ℝ := 2 * (|C| + 1) with hCb_def
  set τ : ℕ → ℝ := fun k => Real.log (L k) ^ C₁
  -- the vertices within distance `l` of `o` lie in the boxes of radii `Cb L` and `L²`
  have hbox : ∀ᶠ k in atTop, ∀ y, dist (toEuclidean y) (toEuclidean (o k)) ≤ l k →
      ∀ i, |(y i : ℝ)| ≤ Cb * L k ∧ |(y i : ℝ)| ≤ (L k : ℝ) ^ (2 : ℝ) := by
    filter_upwards [hl.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop.comp hL).eventually_ge_atTop Cb] with k hk₁ hkC y hy i
    have hkC' : Cb ≤ (L k : ℝ) := hkC
    have hL₁ : (1 : ℝ) ≤ L k := by exact_mod_cast Nat.floor_pos.2 hk₁
    have hlL : l k ≤ 2 * L k := by
      have := Nat.lt_floor_add_one (l k)
      simp only [hL_def] at hL₁ ⊢
      linarith
    have h₁ := abs_apply_le_norm_toEuclidean y i
    have h₂ : ‖toEuclidean y‖ ≤ ‖toEuclidean (o k)‖ + dist (toEuclidean y) (toEuclidean (o k)) := by
      rw [dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    have h₃ : ‖toEuclidean (o k)‖ ≤ |C| * l k :=
      (hoC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) dist_nonneg)
    have h₄ : (|C| + 1) * l k ≤ (|C| + 1) * (2 * L k) :=
      mul_le_mul_of_nonneg_left hlL (by positivity)
    have h₅ : |(y i : ℝ)| ≤ Cb * L k := by
      rw [hCb_def]
      linarith
    refine ⟨h₅, ?_⟩
    rw [Real.rpow_two, sq]
    exact h₅.trans (mul_le_mul_of_nonneg_right hkC' (by positivity))
  -- minimal scales near the source
  have hT : ∀ᶠ k in atTop, ∀ y, dist (toEuclidean y) (toEuclidean (o k)) ≤ l k → TG y ≤ τ k := by
    filter_upwards [hL.eventually (hTG 2), hbox] with k hk hbk y hy
    exact hk y fun i => (hbk y hy i).2
  have hτ : Tendsto (fun k => τ k ^ d / l k) atTop (𝓝 0) := tendsto_log_floor_rpow_pow_div hl C₁
  have hτl : ∀ᶠ k in atTop, τ k ≤ l k / 2 := by
    have h := tendsto_max_one_pow_div hl hτ
    filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hl.eventually_gt_atTop 0] with k hk hk₀
    have h₁ : τ k ≤ max (τ k) 1 := le_max_left _ _
    have h₂ : max (τ k) 1 ≤ max (τ k) 1 ^ d := le_self_pow₀ (le_max_right _ _) (by omega)
    rw [div_le_iff₀ hk₀] at hk
    linarith
  -- the charges converge weakly to zero
  set f : ℕ → Site d → ℝ := fun k y => (heights ω (o k) (N k) (u k) y : ℝ) with hf_def
  have hfM : ∀ k y, |f k y| ≤ 2 * d := fun k y => (hu k).abs_heights_le (ho k) y
  have hfsupp : ∀ k y, f k y ≠ 0 → y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean (o k)) ≤ 1 * l k := by
    intro k y hy
    have hs : heights ω (o k) (N k) (u k) y ≠ 0 := fun h => hy (by simp [hf_def, h])
    refine ⟨(hu k).mem_infiniteCluster_of_heights_ne_zero (ho k) hs, ?_⟩
    rw [one_mul]
    exact hmax k y ((hu k).pos_of_heights_ne_zero hs)
  have hfT : ∀ᶠ k in atTop, ∀ y, f k y ≠ 0 → TG y ≤ τ k := by
    filter_upwards [hT] with k hk y hy
    exact hk y (by simpa using (hfsupp k y hy).2)
  have hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (l k)⁻¹ ^ d *
        ∑ᶠ y, f k y * φ ((l k)⁻¹ • (toEuclidean y - toEuclidean (o k))))
        atTop (𝓝 (∫ Y, φ Y * (0 : Space d → ℝ) Y)) := by
    intro φ hφ hφc
    obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hφc
    simp only [Pi.zero_apply, mul_zero, integral_zero]
    have hlim : Tendsto (fun k => B * ((N k : ℝ) / l k ^ d)) atTop (𝓝 0) := by
      simpa using hN.const_mul B
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hl.eventually_gt_atTop 0] with k hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    calc (l k)⁻¹ ^ d * |∑ᶠ y, f k y * φ ((l k)⁻¹ • (toEuclidean y - toEuclidean (o k)))|
        ≤ (l k)⁻¹ ^ d * (N k * B) :=
          mul_le_mul_of_nonneg_left ((hu k).abs_finsum_heights_mul_le fun y => by
            rw [← Real.norm_eq_abs]
            exact hB _) (by positivity)
      _ = B * ((N k : ℝ) / l k ^ d) := by
          rw [inv_pow, div_eq_mul_inv]
          ring
  have hPL := eventually_abs_sum_shiftedGreen_sub_newtonPotential_le hd ha hg hasym' hl hτ hfM
    hfsupp hfT (σ := (0 : Space d → ℝ)) measurable_const
    ⟨0, fun Y => by rw [Pi.zero_apply, abs_zero]⟩ HasCompactSupport.zero hweak 1
    (ε := c / 32) (by positivity)
  -- the term `l^{d-2} g_l(y, o)` is bounded at distance at least `l / 2`
  have hfarlim : Tendsto (fun k => CG * ((1 / 2 : ℝ) ^ (2 - (d : ℝ)) *
      (1 / 2 * l k) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (hl.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))).const_mul
      (CG * (1 / 2 : ℝ) ^ (2 - (d : ℝ)))
    rw [mul_zero] at this
    exact this.congr fun k => by rw [Function.comp_apply, mul_assoc]
  set Γ₀ := max (fundamentalSolution d a (1 / 2) + 1) 0
  have hfirst : ∀ᶠ k in atTop, (N k : ℝ) / l k ^ d * Γ₀ ≤ c / 32 := by
    have := hN.mul_const Γ₀
    rw [zero_mul] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  have hev : ∀ᶠ k : ℕ in atTop, False := by
    filter_upwards [hL.eventually (hgrowth Cb 1 one_pos), hbox, hT, hPL,
      hfarlim.eventually (ge_mem_nhds one_pos), hτl, hfirst,
      hl.eventually_ge_atTop (8 / c + 2)] with k hkG hkbox hkT hkPL hkfar hkτ hkfirst hkl
    have h8c : 0 < 8 / c := by positivity
    have hl₀ : 0 < l k := by linarith
    have hl₁ : 1 ≤ l k := by linarith
    have hL₁ : (1 : ℝ) ≤ L k := by exact_mod_cast Nat.floor_pos.2 hl₁
    have hLl : (L k : ℝ) ≤ l k := Nat.floor_le hl₀.le
    have hlL : l k < L k + 1 := Nat.lt_floor_add_one _
    -- growth (a form of Lemma 4.2) at the farthest vertex
    obtain ⟨y, hyx, hyw⟩ := hkG (o k) (N k) (u k) (hu k) (x k)
      (fun i => (hkbox (x k) le_rfl i).1) (by rw [one_mul]; exact hLl) (hx k)
    rw [one_mul] at hyx hyw
    have hwy : 0 < (u k y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) y :=
      lt_of_lt_of_le (by positivity) hyw
    have hyV := (hu k).mem_infiniteCluster_of_pos_add (ho k) hwy
    have hyo : dist (toEuclidean y) (toEuclidean (o k)) ≤ l k := hmax k y hwy
    have hyo' : l k / 2 ≤ dist (toEuclidean y) (toEuclidean (o k)) := by
      have := dist_triangle (toEuclidean (x k)) (toEuclidean y) (toEuclidean (o k))
      rw [dist_comm (toEuclidean (x k)) (toEuclidean y)] at this
      have : l k = dist (toEuclidean (x k)) (toEuclidean (o k)) := rfl
      linarith
    -- lower bound `u y ≥ c l² / 4 - 1`
    have hsy := (hu k).heights_le_two_mul (ho k) y
    have hη : (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) y ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    have hLsq : (l k / 2) ^ 2 ≤ (L k : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hulow : c * l k ^ 2 / 4 - 1 ≤ (u k y : ℝ) := by
      have := mul_le_mul_of_nonneg_left hLsq hc.le
      have e : c * (l k / 2) ^ 2 = c * l k ^ 2 / 4 := by ring
      linarith
    -- the scaled form of (4.1)
    have hrep := (hu k).natCast_eq hd hg (ho k) (l k) hyV
    have h0 : newtonPotential d a (0 : Space d → ℝ)
        ((l k)⁻¹ • (toEuclidean y - toEuclidean (o k))) = 0 := by
      simp [newtonPotential]
    have hQ' := hkPL y hyV (by rw [one_mul]; exact hyo)
    rw [h0, sub_zero] at hQ'
    have hQ : |(l k)⁻¹ ^ 2 * ∑ᶠ z, shiftedGreen d a (l k) g y z *
        (heights ω (o k) (N k) (u k) z : ℝ)| ≤ c / 32 := hQ'
    -- the term `g_l(y, o)`
    have hTo : TG (o k) ≤ dist (toEuclidean y) (toEuclidean (o k)) :=
      (hkT (o k) (by rw [dist_self]; exact hl₀.le)).trans (hkτ.trans hyo')
    have hfar := hasym'.abs_rpow_mul_shiftedGreen_sub_le_of_le_dist hd hCG.le (ho k) hyV hTo
      (ε := 1 / 2) (by norm_num) hl₀ (by linarith)
    have hΓ : fundamentalSolution d a (dist (toEuclidean y) (toEuclidean (o k)) / l k) ≤
        fundamentalSolution d a (1 / 2) :=
      antitoneOn_fundamentalSolution hd ha (Set.mem_Ioi.2 (by norm_num))
        (Set.mem_Ioi.2 (div_pos (by linarith) hl₀)) (by rw [le_div_iff₀ hl₀]; linarith)
    have hP : l k ^ ((d : ℝ) - 2) * shiftedGreen d a (l k) g y (o k) ≤ Γ₀ := by
      have := (abs_le.1 hfar).2
      linarith [le_max_left (fundamentalSolution d a (1 / 2) + 1) 0]
    have hNl : 0 ≤ (N k : ℝ) / l k ^ d := by positivity
    have hfirst' : (N k : ℝ) / l k ^ d * (l k ^ ((d : ℝ) - 2) *
        shiftedGreen d a (l k) g y (o k)) ≤ c / 32 :=
      (mul_le_mul_of_nonneg_left hP hNl).trans hkfirst
    have hid : (N k : ℝ) * shiftedGreen d a (l k) g y (o k) * (l k ^ 2)⁻¹ =
        (N k : ℝ) / l k ^ d * (l k ^ ((d : ℝ) - 2) * shiftedGreen d a (l k) g y (o k)) := by
      rw [inv_sq_eq_inv_pow_mul_rpow (d := d) hl₀]
      ring
    have hdiv : (u k y : ℝ) * (l k ^ 2)⁻¹ =
        (N k : ℝ) * shiftedGreen d a (l k) g y (o k) * (l k ^ 2)⁻¹ -
          (l k)⁻¹ ^ 2 * ∑ᶠ z, shiftedGreen d a (l k) g y z *
            (heights ω (o k) (N k) (u k) z : ℝ) := by
      rw [hrep, inv_pow]
      ring
    have hup : (u k y : ℝ) * (l k ^ 2)⁻¹ ≤ c / 16 := by
      have := (abs_le.1 hQ).1
      linarith
    have hup' : (u k y : ℝ) ≤ c / 16 * l k ^ 2 := by
      rwa [← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hup
    have hcl : 8 ≤ c * l k ^ 2 := by
      have h₁ : 8 ≤ c * l k := by
        have : 8 / c ≤ l k := by linarith
        rwa [div_le_iff₀ hc, mul_comm] at this
      have h₂ : l k ≤ l k ^ 2 := le_self_pow₀ hl₁ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left h₂ hc.le]
    linarith
  obtain ⟨_, h⟩ := hev.exists
  exact h

/-- `false_of_forall_dist_le_of_hasGreenInput` for a good environment, with `θ = θ(p)`. -/
theorem IsGoodEnvironment.false_of_forall_dist_le (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {o x : ℕ → Site d} {N : ℕ → ℕ}
    {u : ℕ → Site d → ℕ} {C : ℝ} (ho : ∀ k, o k ∈ infiniteCluster ω)
    (hu : ∀ k, IsOdometer ω (o k) (N k) (u k))
    (hoC : ∀ k, ‖toEuclidean (o k)‖ ≤ C * dist (toEuclidean (x k)) (toEuclidean (o k)))
    (hx : ∀ k, 0 < (u k (x k) : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) (x k))
    (hmax : ∀ k y, 0 < (u k y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o k) (N k) (u k) y →
      dist (toEuclidean y) (toEuclidean (o k)) ≤ dist (toEuclidean (x k)) (toEuclidean (o k)))
    (hl : Tendsto (fun k => dist (toEuclidean (x k)) (toEuclidean (o k))) atTop atTop)
    (hN : Tendsto (fun k => (N k : ℝ) / dist (toEuclidean (x k)) (toEuclidean (o k)) ^ d)
      atTop (𝓝 0)) : False :=
  false_of_forall_dist_le_of_hasGreenInput hd hκ hθ hω.green hω.density ho hu hoC hx hmax hl hN

/-! ### Confinement -/

/-- **Confinement (4.4).** There is `K` such that for all large `n`, every vertex `x` with
`w x > 0`, `w = u n + (2 d + 1)⁻¹ η`, has `|X_x| = |x - o n| / R ≤ K`. Here `u n` is the odometer
function for `n` grains at `o n`, where eventually `o n ∈ V` and `|o n| ≤ C R`.
Only the Green function input with the conductivity `θ κ` and the density input with the
density `θ` are used. -/
theorem confinement_of_hasGreenInput (hd : 2 ≤ d) {θ κ : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) {ω : Config d}
    (hgreen : HasGreenInput d (θ * κ) ω) (hdensity : HasDensityInput d θ ω)
    {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K := by
  by_contra hcon
  push Not at hcon
  have hfreq : ∀ k : ℕ, ∃ᶠ n in atTop, (o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) ∧ 0 < n ∧
      ∃ x, 0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x ∧
        (k : ℝ) + 1 < ‖scaledPosition d (o n) n x‖ := fun k =>
    ((hcon ((k : ℝ) + 1)).and_eventually (hseq.and (eventually_gt_atTop 0))).mono
      fun n h => ⟨h.2.1, h.2.2, h.1⟩
  obtain ⟨φ, -, hP⟩ := extraction_forall_of_frequently hfreq
  choose hP₁ hn x₀ hx₀ hx₀K using hP
  choose hoV hoC hu using hP₁
  choose x hx hxx₀ hmax using fun k => (hu k).exists_forall_dist_le (hx₀ k)
  have hR₁ : ∀ k : ℕ, 1 ≤ scale d (φ k) := fun k => by
    rw [scale]
    exact Real.one_le_rpow (by exact_mod_cast hn k) (by positivity)
  have hR₀ : ∀ k : ℕ, 0 < scale d (φ k) := fun k => zero_lt_one.trans_le (hR₁ k)
  -- the farthest distance exceeds `(k + 1) R`
  have hlR : ∀ k : ℕ, ((k : ℝ) + 1) * scale d (φ k) ≤
      dist (toEuclidean (x k)) (toEuclidean (o (φ k))) := fun k => by
    have h := hx₀K k
    rw [norm_scaledPosition, lt_div_iff₀ (hR₀ k)] at h
    exact h.le.trans (hxx₀ k)
  have hl : Tendsto (fun k => dist (toEuclidean (x k)) (toEuclidean (o (φ k)))) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_) (tendsto_atTop_add_const_right _ 1
      tendsto_natCast_atTop_atTop)
    have := hR₁ k
    nlinarith [hlR k]
  have hN : Tendsto (fun k => (φ k : ℝ) / dist (toEuclidean (x k)) (toEuclidean (o (φ k))) ^ d)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hl₀ : 0 < dist (toEuclidean (x k)) (toEuclidean (o (φ k))) :=
      (mul_pos (by positivity) (hR₀ k)).trans_le (hlR k)
    have hq : scale d (φ k) / dist (toEuclidean (x k)) (toEuclidean (o (φ k))) ≤
        1 / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ hl₀ (by positivity), one_mul, mul_comm]
      exact hlR k
    have hq₀ : 0 ≤ scale d (φ k) / dist (toEuclidean (x k)) (toEuclidean (o (φ k))) :=
      div_nonneg (hR₀ k).le hl₀.le
    have hq₁ : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    calc (φ k : ℝ) / dist (toEuclidean (x k)) (toEuclidean (o (φ k))) ^ d
        = (scale d (φ k) / dist (toEuclidean (x k)) (toEuclidean (o (φ k)))) ^ d := by
          rw [div_pow, scale_pow (by omega)]
      _ ≤ scale d (φ k) / dist (toEuclidean (x k)) (toEuclidean (o (φ k))) :=
          pow_le_of_le_one hq₀ (hq.trans hq₁) (by omega)
      _ ≤ 1 / ((k : ℝ) + 1) := hq
  refine false_of_forall_dist_le_of_hasGreenInput hd hκ hθ hgreen hdensity
    (o := fun k => o (φ k)) (N := φ)
    (u := fun k => u (φ k)) (C := |C|) hoV hu (fun k => ?_) hx hmax hl hN
  calc ‖toEuclidean (o (φ k))‖ ≤ C * scale d (φ k) := hoC k
    _ ≤ |C| * scale d (φ k) := mul_le_mul_of_nonneg_right (le_abs_self C) (hR₀ k).le
    _ ≤ |C| * dist (toEuclidean (x k)) (toEuclidean (o (φ k))) := by
        refine mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left (hR₀ k).le ?_).trans (hlR k))
          (abs_nonneg C)
        linarith [k.cast_nonneg (α := ℝ)]

/-- `confinement_of_hasGreenInput` for a good environment, with `θ = θ(p)`. -/
theorem IsGoodEnvironment.confinement (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) :
    ∃ K : ℝ, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K :=
  confinement_of_hasGreenInput hd hκ hθ hω.green hω.density hseq

end SandpileBall
