import SandpilePercolationBall.Lifts.ApproximationCharge
import SandpilePercolationBall.Lifts.ForcingLimitScale
import SandpilePercolationBall.Lifts.ForcingLimitWeak

/-!
# Scaled limits of discrete harmonic functions are harmonic

Let `V` be the infinite cluster, `g` a normalized Green function satisfying `(dg)` beyond
thresholds `T` that are below every positive power of the scale on balls of radius `K R_k`
(`R_k → ∞`), and suppose that the scaled cluster `R_k⁻¹ V` is dense. Let `h_k` be harmonic on the
cluster sites `x` whose scaled positions `x / R_k` lie in an open set `U`, and suppose that
`h_k(x) / R_k² → H(x / R_k)` uniformly on cluster sites with `x / R_k` in compact subsets of `U`,
for a function `H` continuous on `U`. Then `H` is harmonic on `U`
(`harmonicOnNhd_of_tendsto_scaled`).

## Proof

Harmonicity is local. Fix `Z₀ ∈ U` and `r > 0` with `B̄_r(Z₀) ⊆ U`, a lattice site `z_k` within
distance `d` of `R_k Z₀` and the scale `s_k = r R_k / 2`. The function `h_k` is harmonic on
`V ∩ B_{s_k}(z_k)` and bounded there by `B R_k²`. By the harmonic approximation of Section 2.1
(`exists_cutoffCharge_approximation`) there is a continuum harmonic function `H_k` on the ball of
radius `s_k / 4` about `z_k`, bounded by `C B R_k²`, with `|h_k - H_k| ≤ C B R_k² s_k^{-1/2}` on
the cluster sites of that ball. The rescaled functions `G_k(X) = R_k^{-2} H_k(R_k X)` are weakly
harmonic on `B_ρ(Z₀)`, `ρ = r / 64` (`IsWeakHarmonicOn.comp_smul`), uniformly Lipschitz there by
the interior gradient estimate, and close to `H` at the scaled cluster sites. Since the scaled
cluster is dense, `G_k → H` uniformly on `B_ρ(Z₀)`, so `H` is weakly harmonic there
(`IsWeakHarmonicOn.of_tendsto`), hence harmonic by Weyl's lemma.
-/

open MeasureTheory Filter Topology Metric Function InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- `R^{1/2} ≤ c R` eventually, when `R → ∞` and `c > 0`. -/
lemma eventually_rpow_half_le_mul {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ k in atTop, R k ^ (1 / 2 : ℝ) ≤ c * R k := by
  filter_upwards [((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    hR).eventually_ge_atTop c⁻¹, hR.eventually_gt_atTop 0] with k hk hk₀
  rw [Function.comp_apply] at hk
  have hsq : R k ^ (1 / 2 : ℝ) * R k ^ (1 / 2 : ℝ) = R k := by
    rw [← Real.rpow_add hk₀]
    norm_num
  have h₁ : 1 ≤ c * R k ^ (1 / 2 : ℝ) := by
    rwa [← div_le_iff₀' hc, one_div]
  have h₂ : 0 ≤ R k ^ (1 / 2 : ℝ) := Real.rpow_nonneg hk₀.le _
  calc R k ^ (1 / 2 : ℝ) ≤ c * R k ^ (1 / 2 : ℝ) * R k ^ (1 / 2 : ℝ) :=
        le_mul_of_one_le_left h₂ h₁
    _ = c * R k := by rw [mul_assoc, hsq]

/-- Distances to a rescaled point: `dist (R⁻¹ u) X = R⁻¹ dist u (R X)` for `R > 0`. -/
lemma dist_inv_smul_eq {R : ℝ} (hR : 0 < R) (u X : Space d) :
    dist (R⁻¹ • u) X = R⁻¹ * dist u (R • X) := by
  conv_lhs => rw [← inv_smul_smul₀ hR.ne' X]
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]

/-- **Local harmonicity of scaled limits.** Let `d ≥ 2`, `a > 0`, `g` a normalized Green function
with `(dg)` beyond thresholds `T` below every positive power of the scale on balls of radius
`K R_k`, and suppose the scaled cluster `R_k⁻¹ V` is dense. If `h_k` is eventually harmonic on the
cluster sites `x` with `x / R_k ∈ B̄_r(Z₀)` and `h_k(x) / R_k² → H(x / R_k)` uniformly there, with
`H` continuous on `B̄_r(Z₀)`, then `H` is weakly harmonic on `B_{r/64}(Z₀)`. -/
theorem isWeakHarmonicOn_ball_of_tendsto_scaled (hd : 2 ≤ d) {a C : ℝ} (ha : 0 < a)
    {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hT : ∀ K μ : ℝ, 0 < μ → ∀ᶠ k in atTop, ∀ y : Site d, ‖toEuclidean y‖ ≤ K * R k →
      T y ≤ R k ^ μ)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖(R k)⁻¹ • toEuclidean x - Y‖ < δ)
    {Z₀ : Space d} {r : ℝ} (hr : 0 < r) {H : Space d → ℝ}
    (hH : ContinuousOn H (closedBall Z₀ r)) {h : ℕ → Site d → ℝ}
    (hharm : ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ closedBall Z₀ r → laplacian ω (h k) x = 0)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ closedBall Z₀ r →
        |h k x / R k ^ 2 - H ((R k)⁻¹ • toEuclidean x)| < ε) :
    IsWeakHarmonicOn H (ball Z₀ (r / 64)) := by
  classical
  -- a bound for `H` on the closed ball
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall Z₀ r).exists_bound_of_continuousOn hH
  set B : ℝ := max B₀ 0 + 1 with hB_def
  have hB : 0 < B := by positivity
  have hHB : ∀ X ∈ closedBall Z₀ r, |H X| + 1 ≤ B := fun X hX => by
    have h₁ := hB₀ X hX
    rw [Real.norm_eq_abs] at h₁
    have h₂ := le_max_left B₀ 0
    linarith
  -- the harmonic approximation
  obtain ⟨C₀, hC₀, happrox⟩ := exists_cutoffCharge_approximation hd ha C
  choose z hz using fun k => exists_dist_toEuclidean_le (R k • Z₀)
  set s : ℕ → ℝ := fun k => r / 2 * R k with hs_def
  set Hc : ℕ → Space d → ℝ := fun k => cutoffPotential d a ω (z k) (s k) (h k) with hHc_def
  set G : ℕ → Space d → ℝ := fun k X => (R k)⁻¹ ^ 2 * Hc k (R k • X) with hG_def
  set ρ : ℝ := r / 64 with hρ_def
  have hρ : 0 < ρ := by positivity
  set c₁ : ℝ := harmonicDerivConst (Module.finrank ℝ (Space d)) 1 with hc₁_def
  have hc₁ : 0 ≤ c₁ := harmonicDerivConst_nonneg _ _
  set Lc : ℝ := 16 * c₁ * C₀ * B / r with hLc_def
  have hLc : 0 ≤ Lc := by positivity
  have hs : Tendsto s atTop atTop := hR.const_mul_atTop (by positivity)
  -- the good scales
  set K₁ : ℝ := ‖Z₀‖ + 6 * r with hK₁_def
  have hgood : ∀ᶠ k in atTop, max (max 1 (80 / r)) (64 * d / r) ≤ R k ∧
      (∀ y : Site d, ‖toEuclidean y‖ ≤ K₁ * R k → T y ≤ R k ^ (1 / 2 : ℝ)) ∧
      R k ^ (1 / 2 : ℝ) ≤ r / 20 * R k ∧
      (∀ x ∈ infiniteCluster ω,
        (R k)⁻¹ • toEuclidean x ∈ closedBall Z₀ r → laplacian ω (h k) x = 0) ∧
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ closedBall Z₀ r →
        |h k x / R k ^ 2 - H ((R k)⁻¹ • toEuclidean x)| < 1 := by
    filter_upwards [hR.eventually_ge_atTop (max (max 1 (80 / r)) (64 * d / r)),
      hT K₁ (1 / 2) (by norm_num), eventually_rpow_half_le_mul hR (by positivity : 0 < r / 20),
      hharm, hconv 1 one_pos] with k h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  -- consequences at a good scale
  have hkey : ∀ᶠ k in atTop, 0 < R k ∧ (d : ℝ) ≤ r / 64 * R k ∧
      HarmonicOnNhd (Hc k) (ball (toEuclidean (z k)) (s k / 4)) ∧
      (∀ y ∈ ball (toEuclidean (z k)) (s k / 4), |Hc k y| ≤ C₀ * (B * R k ^ 2)) ∧
      ∀ x ∈ clusterBall ω (z k) (s k / 4),
        |h k x - Hc k (toEuclidean x)| ≤ C₀ * (B * R k ^ 2) * s k ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [hgood] with k hk
    obtain ⟨hk₁, hkT, hkhalf, hkharm, hkconv⟩ := hk
    have hR1 : 1 ≤ R k := (le_max_left _ _).trans ((le_max_left _ _).trans hk₁)
    have hR0 : 0 < R k := zero_lt_one.trans_le hR1
    have hR80 : 80 / r ≤ R k := (le_max_right _ _).trans ((le_max_left _ _).trans hk₁)
    have hRd : 64 * d / r ≤ R k := (le_max_right _ _).trans hk₁
    have hdR : (d : ℝ) ≤ r / 64 * R k := by
      rw [div_le_iff₀ hr] at hRd
      linarith
    have hs40 : 40 ≤ s k := by
      rw [div_le_iff₀ hr] at hR80
      simp only [hs_def]
      linarith
    have hzZ : dist (toEuclidean (z k)) (R k • Z₀) ≤ r / 64 * R k := (hz k).trans hdR
    -- the cluster ball of radius `s` is mapped into the closed ball
    have hmem : ∀ x : Site d, dist (toEuclidean x) (toEuclidean (z k)) < s k →
        (R k)⁻¹ • toEuclidean x ∈ closedBall Z₀ r := fun x hx => by
      rw [mem_closedBall, dist_inv_smul_eq hR0]
      have h₁ := dist_triangle (toEuclidean x) (toEuclidean (z k)) (R k • Z₀)
      rw [inv_mul_le_iff₀ hR0]
      simp only [hs_def] at hx
      linarith
    have hL : ∀ x ∈ clusterBall ω (z k) (s k), laplacian ω (h k) x = 0 := fun x hx =>
      hkharm x (mem_clusterBall.1 hx).1 (hmem x (mem_clusterBall.1 hx).2)
    have hM : ∀ x ∈ clusterBall ω (z k) (s k), |h k x| ≤ B * R k ^ 2 := fun x hx => by
      have h₁ := hkconv x (mem_clusterBall.1 hx).1 (hmem x (mem_clusterBall.1 hx).2)
      have h₂ := hHB _ (hmem x (mem_clusterBall.1 hx).2)
      have h₃ : |h k x / R k ^ 2| < B := by
        have := abs_sub_abs_le_abs_sub (h k x / R k ^ 2) (H ((R k)⁻¹ • toEuclidean x))
        linarith
      rw [abs_div, abs_of_pos (by positivity : 0 < R k ^ 2), div_lt_iff₀ (by positivity)] at h₃
      exact h₃.le
    have hTs : GreenScaleAt ω T (z k) (s k) := fun y _ hy => by
      have h₁ : ‖toEuclidean y‖ ≤ K₁ * R k := by
        have e₁ := norm_le_norm_add_norm_sub' (toEuclidean y) (toEuclidean (z k))
        have e₂ := norm_le_norm_add_norm_sub' (toEuclidean (z k)) (R k • Z₀)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0] at e₂
        rw [← dist_eq_norm] at e₁ e₂
        simp only [hs_def] at hy
        simp only [hK₁_def]
        have hrR : 0 ≤ r * R k := by positivity
        linarith
      calc T y ≤ R k ^ (1 / 2 : ℝ) := hkT y h₁
        _ ≤ r / 20 * R k := hkhalf
        _ = s k / 10 := by simp only [hs_def]; ring
    obtain ⟨-, -, -, -, hHarm, hHb, hHclose⟩ :=
      happrox ω g T hg hasym (z k) (s k) (B * R k ^ 2) (h k) hs40 (by positivity) hTs hL hM
    exact ⟨hR0, hdR, hHarm.mono (ball_subset_ball (by linarith)), hHb, hHclose⟩
  -- the rescaled continuum functions are weakly harmonic on the small ball
  have hball : ∀ k, 0 < R k → (d : ℝ) ≤ r / 64 * R k → ∀ X ∈ ball Z₀ ρ,
      dist (R k • X) (toEuclidean (z k)) < s k / 8 := fun k hR0 hdR X hX => by
    have h₁ := dist_triangle (R k • X) (R k • Z₀) (toEuclidean (z k))
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR0] at h₁
    have h₂ : dist (R k • Z₀) (toEuclidean (z k)) ≤ r / 64 * R k := by
      rw [dist_comm]
      exact (hz k).trans hdR
    have h₃ : R k * dist X Z₀ < R k * ρ := mul_lt_mul_of_pos_left (mem_ball.1 hX) hR0
    simp only [hs_def, hρ_def] at h₃ ⊢
    linarith
  have hGharm : ∀ᶠ k in atTop, IsWeakHarmonicOn (G k) (ball Z₀ ρ) ∧
      ContinuousOn (G k) (ball Z₀ ρ) := by
    filter_upwards [hkey] with k hk
    obtain ⟨hR0, hdR, hHarm, -, -⟩ := hk
    have hmaps : Set.MapsTo (fun X => R k • X) (ball Z₀ ρ)
        (ball (toEuclidean (z k)) (s k / 4)) :=
      fun X hX => by
        have h₁ := hball k hR0 hdR X hX
        have h₂ : 0 < s k := by simp only [hs_def]; positivity
        rw [mem_ball]
        linarith
    refine ⟨?_, ?_⟩
    · have hw := ((HarmonicOnNhd.isWeakHarmonicOn isOpen_ball hHarm (μ := volume)).comp_smul
        hR0).const_mul ((R k)⁻¹ ^ 2)
      exact hw.mono fun X hX => hmaps hX
    · exact continuousOn_const.mul (hHarm.continuousOn.comp
        (continuous_const_smul (R k)).continuousOn hmaps)
  -- uniform convergence on the small ball
  have hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ X ∈ ball Z₀ ρ, |G k X - H X| ≤ ε := by
    intro ε hε
    obtain ⟨δH, hδH, hHδ⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall Z₀ r).uniformContinuousOn_of_continuous hH) (ε / 4) (by positivity)
    set η : ℝ := min (min ρ δH) (ε / (4 * (Lc + 1))) with hη_def
    have hη : 0 < η := lt_min (lt_min hρ hδH) (by positivity)
    have hηρ : η ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
    have hηδ : η ≤ δH := (min_le_left _ _).trans (min_le_right _ _)
    have hLη : Lc * η ≤ ε / 4 := by
      have h₁ : η ≤ ε / (4 * (Lc + 1)) := min_le_right _ _
      have h₂ : Lc * η ≤ (Lc + 1) * η := by
        rw [add_mul, one_mul]
        linarith
      have h₃ : (Lc + 1) * η ≤ (Lc + 1) * (ε / (4 * (Lc + 1))) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      have h₄ : (Lc + 1) * (ε / (4 * (Lc + 1))) = ε / 4 := by
        field_simp
      linarith
    have hsmall : ∀ᶠ k in atTop, C₀ * B * s k ^ (-(1 / 2 : ℝ)) ≤ ε / 4 := by
      have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hs).const_mul
        (C₀ * B)
      rw [mul_zero] at h₁
      exact h₁.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hkey, hsmall, hdense (‖Z₀‖ + r) η hη, hconv (ε / 4) (by positivity)] with
      k hk hks hkdense hkconv X hX
    obtain ⟨hR0, hdR, hHarm, hHb, hHclose⟩ := hk
    have hX' : ‖X‖ ≤ ‖Z₀‖ + r := by
      have h₁ := norm_le_norm_add_norm_sub' X Z₀
      rw [← dist_eq_norm] at h₁
      have h₂ : dist X Z₀ < ρ := mem_ball.1 hX
      simp only [hρ_def] at h₂
      linarith
    obtain ⟨x, hxV, hxX⟩ := hkdense X hX'
    set Y := (R k)⁻¹ • toEuclidean x with hY_def
    -- positions
    have hXz := hball k hR0 hdR X hX
    have hxRX : dist (toEuclidean x) (R k • X) = R k * ‖Y - X‖ := by
      rw [← dist_eq_norm, dist_inv_smul_eq hR0, ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
    have hxz : dist (toEuclidean x) (toEuclidean (z k)) < s k / 8 := by
      have h₁ := dist_triangle (toEuclidean x) (R k • X) (toEuclidean (z k))
      have h₂ : R k * ‖Y - X‖ < R k * η := mul_lt_mul_of_pos_left hxX hR0
      have h₃ : R k * η ≤ R k * ρ := mul_le_mul_of_nonneg_left hηρ hR0.le
      have h₄ := hball k hR0 hdR X hX
      have h₅ : dist (R k • Z₀) (toEuclidean (z k)) ≤ r / 64 * R k := by
        rw [dist_comm]
        exact (hz k).trans hdR
      have h₆ : dist (R k • X) (toEuclidean (z k)) < r / 32 * R k := by
        have e := dist_triangle (R k • X) (R k • Z₀) (toEuclidean (z k))
        rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hR0] at e
        have e' : R k * dist X Z₀ < R k * ρ := mul_lt_mul_of_pos_left (mem_ball.1 hX) hR0
        simp only [hρ_def] at e'
        linarith
      simp only [hs_def, hρ_def] at h₃ ⊢
      linarith
    have hYX : dist Y X < η := by rwa [dist_eq_norm]
    have hYK : Y ∈ closedBall Z₀ r := by
      rw [mem_closedBall]
      have h₁ := dist_triangle Y X Z₀
      have h₂ : dist X Z₀ < ρ := mem_ball.1 hX
      simp only [hρ_def] at h₂ hηρ
      linarith
    have hXK : X ∈ closedBall Z₀ r := by
      rw [mem_closedBall]
      have h₂ : dist X Z₀ < ρ := mem_ball.1 hX
      simp only [hρ_def] at h₂
      linarith
    have hs0 : 0 < s k := by simp only [hs_def]; positivity
    -- the Lipschitz estimate
    have e₁ : |G k X - G k Y| ≤ Lc * η := by
      have hRY : R k • Y = toEuclidean x := smul_inv_smul₀ hR0.ne' _
      have hlip := HarmonicOnNhd.abs_sub_le (by positivity : 0 < s k / 4) hHarm hHb
        (y := R k • X) (y' := toEuclidean x) (by rw [mem_ball]; linarith)
        (by rw [mem_ball]; linarith)
      have hnorm : ‖R k • X - toEuclidean x‖ = R k * ‖Y - X‖ := by
        rw [← dist_eq_norm, dist_comm, hxRX]
      simp only [hG_def]
      rw [hRY, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (R k)⁻¹ ^ 2)]
      calc (R k)⁻¹ ^ 2 * |Hc k (R k • X) - Hc k (toEuclidean x)|
          ≤ (R k)⁻¹ ^ 2 * (2 * c₁ * (C₀ * (B * R k ^ 2)) * ‖R k • X - toEuclidean x‖ /
              (s k / 4)) := mul_le_mul_of_nonneg_left hlip (by positivity)
        _ = Lc * ‖Y - X‖ := by
            rw [hnorm]
            simp only [hLc_def, hs_def]
            field_simp
            ring
        _ ≤ Lc * η := mul_le_mul_of_nonneg_left hxX.le hLc
    -- the harmonic approximation at the cluster site
    have e₂ : |G k Y - h k x / R k ^ 2| ≤ ε / 4 := by
      have hRY : R k • Y = toEuclidean x := smul_inv_smul₀ hR0.ne' _
      have hxc : x ∈ clusterBall ω (z k) (s k / 4) := mem_clusterBall.2 ⟨hxV, by linarith⟩
      have h₁ := hHclose x hxc
      have e : G k Y - h k x / R k ^ 2 = (R k)⁻¹ ^ 2 * (Hc k (toEuclidean x) - h k x) := by
        simp only [hG_def, hRY]
        field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < (R k)⁻¹ ^ 2), abs_sub_comm]
      calc (R k)⁻¹ ^ 2 * |h k x - Hc k (toEuclidean x)|
          ≤ (R k)⁻¹ ^ 2 * (C₀ * (B * R k ^ 2) * s k ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = C₀ * B * s k ^ (-(1 / 2 : ℝ)) := by
            field_simp
        _ ≤ ε / 4 := hks
    have e₃ := hkconv x hxV hYK
    have e₄ : |H Y - H X| < ε / 4 := by
      have := hHδ Y hYK X hXK (hYX.trans_le hηδ)
      rwa [Real.dist_eq] at this
    have t₁ := abs_sub_le (G k X) (G k Y) (H X)
    have t₂ := abs_sub_le (G k Y) (h k x / R k ^ 2) (H X)
    have t₃ := abs_sub_le (h k x / R k ^ 2) (H Y) (H X)
    linarith
  refine IsWeakHarmonicOn.of_tendsto hGharm (hH.mono (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by simp only [hρ_def]; linarith)))) fun K _ hK ε hε => ?_
  filter_upwards [hlim ε hε] with k hk X hX using hk X (hK hX)

/-- **Scaled limits of discrete harmonic functions are harmonic.** Let `d ≥ 2`, `a > 0`, `g` a
normalized Green function with `(dg)` beyond thresholds `T` that are below every positive power of
the scale on balls of radius `K R_k`, and suppose that the scaled cluster `R_k⁻¹ V` is dense. Let
`U` be open and `H` continuous on `U`. If, for every compact `K ⊆ U`, eventually `h_k` is harmonic
at the cluster sites `x` with `x / R_k ∈ K`, and `h_k(x) / R_k² → H(x / R_k)` uniformly on these
sites, then `H` is harmonic on `U`. -/
theorem harmonicOnNhd_of_tendsto_scaled (hd : 2 ≤ d) {a C : ℝ} (ha : 0 < a) {ω : Config d}
    {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) (hasym : HasGreenAsymptotics d a C ω g T)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hT : ∀ K μ : ℝ, 0 < μ → ∀ᶠ k in atTop, ∀ y : Site d, ‖toEuclidean y‖ ≤ K * R k →
      T y ≤ R k ^ μ)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖(R k)⁻¹ • toEuclidean x - Y‖ < δ)
    {U : Set (Space d)} (hU : IsOpen U) {H : Space d → ℝ} (hH : ContinuousOn H U)
    {h : ℕ → Site d → ℝ}
    (hharm : ∀ K, IsCompact K → K ⊆ U → ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean x ∈ K → laplacian ω (h k) x = 0)
    (hconv : ∀ K, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |h k x / R k ^ 2 - H ((R k)⁻¹ • toEuclidean x)| < ε) :
    HarmonicOnNhd H U := by
  intro Z₀ hZ₀
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hZ₀)
  have hw := isWeakHarmonicOn_ball_of_tendsto_scaled hd ha hg hasym hR hT hdense hr
    (hH.mono hrU) (hharm _ (isCompact_closedBall _ _) hrU)
    (hconv _ (isCompact_closedBall _ _) hrU)
  have hsub : ball Z₀ (r / 64) ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans hrU
  exact hw.harmonicOnNhd isOpen_ball (hH.mono hsub) Z₀ (mem_ball_self (by positivity))

end SandpileBall
