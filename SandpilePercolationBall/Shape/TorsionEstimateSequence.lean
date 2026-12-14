import SandpilePercolationBall.Shape.TorsionEstimateWeak
import SandpilePercolationBall.Green.PotentialLimit
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Continuum.BallPotential

/-!
# The torsion function of large balls along a sequence

Let `V` be the infinite cluster, `g` its normalized Green function for the conductivity
`a = θ κ`, with the bound `(dg)` beyond thresholds `T`, and let `D_k = clusterBall ω y_k r_k`
with `r_k → ∞`. Suppose that the thresholds at the sites of `D_k` are at most `τ_k` with
`τ_k^d / r_k → 0`, and that the cluster has density `θ` at the centers `y_k` and scales `r_k`.
Then the torsion function `τ_{D_k}` (zero exterior solution of `L τ = 1` on `D_k`) satisfies,
uniformly over `x ∈ V`,
`τ_{D_k}(x) = max(0, r_k² - |x - y_k|²) / (2 d κ) + o(r_k²)`.

This is display (torsion) of the linear estimates. The proof compares `τ_{D_k}` with the Green
potential `G f_k = ∑_{z ∈ D_k} g_{r_k}(·, z)` of the unit charges on `D_k`.

* The scaled charges converge weakly to `θ 1_{B_1}` (`Shape/TorsionEstimateWeak.lean`), so by the
  convergence of scaled Green potentials (`eventually_abs_sum_shiftedGreen_sub_newtonPotential_le`)
  `r_k^{-2} G f_k(x) → N((x - y_k) / r_k)` uniformly on `|x - y_k| ≤ 2 r_k`, where `N` is the
  Newtonian potential of `θ 1_{B_1}`.
* By Newton's theorem, `N(X) = c + (1 - |X|²) / (2 d κ)` on the closed unit ball, with
  `c = θ ω_d Γ(1)` (`newtonPotential_indicator_ball_of_norm_le`); `N` is continuous, and equals
  `c` on the unit sphere.
* `h = G f_k - r_k² c - τ_{D_k}` is harmonic on `D_k`, and `o(r_k²)` at the open neighbours of
  `D_k` outside `D_k`, which lie in `V` at scaled distance in `[1, 1 + 1 / r_k)` from the center
  and where `τ_{D_k}` vanishes. By the maximum principle, `h = o(r_k²)` on `D_k`.
* Off `D_k`, both sides vanish on `V`.

## Main statements

* `newtonPotential_indicator_ball_of_norm_le`: the Newtonian potential of `θ 1_{B_1}` inside the
  closed unit ball.
* `eventually_abs_torsion_clusterBall_sub_le`: the torsion estimate along a sequence.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-! ### The Newtonian potential of the uniform unit ball -/

/-- **Newton's theorem for the unit ball.** On the closed unit ball, the Newtonian potential of
the density `θ 1_{B_1}` is `θ ω_d Γ(1) + θ (1 - |X|²) / (2 d a)`. -/
theorem newtonPotential_indicator_ball_of_norm_le (hd : 2 ≤ d) {a : ℝ} (ha : 0 < a) (θ : ℝ)
    {X : Space d} (hX : ‖X‖ ≤ 1) :
    newtonPotential d a ((ball (0 : Space d) 1).indicator fun _ => θ) X =
      θ * (unitBallVolume d * fundamentalSolution d a 1) + θ * (1 - ‖X‖ ^ 2) / (2 * d * a) := by
  have h := integral_ball_fundamentalSolution_sub hd ha (0 : Space d) one_pos
    (mem_closedBall_zero_iff.2 hX)
  have hfun : (fun Y => fundamentalSolution d a ‖X - Y‖ *
      (ball (0 : Space d) 1).indicator (fun _ => θ) Y) =
      (ball (0 : Space d) 1).indicator fun Y => fundamentalSolution d a ‖X - Y‖ * θ :=
    funext fun Y => (Set.indicator_mul_right (ball (0 : Space d) 1)
      (fun Y => fundamentalSolution d a ‖X - Y‖) fun _ => θ).symm
  rw [newtonPotential, hfun, integral_indicator measurableSet_ball, integral_mul_const, h]
  simp only [sub_zero, one_pow, mul_one]
  ring

/-! ### Scalar estimates -/

/-- The projection of a point outside the open unit ball onto the unit sphere moves it by
`‖Y‖ - 1`. -/
private lemma dist_inv_norm_smul_self {Y : Space d} (hY : 1 ≤ ‖Y‖) :
    dist Y (‖Y‖⁻¹ • Y) = ‖Y‖ - 1 := by
  have hY₀ : 0 < ‖Y‖ := zero_lt_one.trans_le hY
  have h₁ : 0 ≤ 1 - ‖Y‖⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hY)
  rw [dist_eq_norm, show Y - ‖Y‖⁻¹ • Y = (1 - ‖Y‖⁻¹) • Y by rw [sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs, abs_of_nonneg h₁, sub_mul, one_mul, inv_mul_cancel₀ hY₀.ne']

private lemma norm_inv_norm_smul_self {Y : Space d} (hY : Y ≠ 0) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hY)]

/-- The norm of the rescaled position `s⁻¹ (x - y)`. -/
private lemma norm_inv_smul_sub {s : ℝ} (hs : 0 < s) (x y : Space d) :
    ‖s⁻¹ • (x - y)‖ = s⁻¹ * dist x y := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), dist_eq_norm]

/-- Scalar core of the boundary estimate. -/
private lemma abs_sub_sq_mul_le {s P n c e₁ e₂ : ℝ} (hs : 0 < s)
    (h₁ : |s⁻¹ ^ 2 * P - n| ≤ e₁) (h₂ : |n - c| ≤ e₂) : |P - s ^ 2 * c| ≤ s ^ 2 * (e₁ + e₂) := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hid : P - s ^ 2 * c = s ^ 2 * (s⁻¹ ^ 2 * P - n) + s ^ 2 * (n - c) := by
    field_simp
    ring
  rw [hid]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hs2, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hs2.le) (mul_le_mul_of_nonneg_left h₂ hs2.le)

/-- Scalar core of the interior estimate. -/
private lemma abs_sub_div_le {s t P c k τ H e₁ e₂ : ℝ} (hs : 0 < s) (hk : 0 < k)
    (h₁ : |s⁻¹ ^ 2 * P - (c + (1 - (s⁻¹ * t) ^ 2) / k)| ≤ e₁) (hτ : τ = P - s ^ 2 * c - H)
    (hH : |H| ≤ s ^ 2 * e₂) : |τ - (s ^ 2 - t ^ 2) / k| ≤ (e₁ + e₂) * s ^ 2 := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hid : τ - (s ^ 2 - t ^ 2) / k =
      s ^ 2 * (s⁻¹ ^ 2 * P - (c + (1 - (s⁻¹ * t) ^ 2) / k)) - H := by
    rw [hτ]
    field_simp
    ring
  rw [hid]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos hs2]
  have := mul_le_mul_of_nonneg_left h₁ hs2.le
  linarith

/-! ### The torsion estimate along a sequence -/

/-- **Torsion function of large balls, along a sequence.** Let `θ, κ > 0`, let `g` be the
normalized Green function of the infinite cluster for the conductivity `θ κ`, with the bound
`(dg)` beyond the thresholds `T`. Let `r_k → ∞` and `y_k` be sites such that, eventually,
`T ≤ τ_k` on `D_k = clusterBall ω (y k) (r k)` with `τ_k^d / r_k → 0`, and the cluster has
density `θ` at the center `y_k` and scale `r_k` (radius `2`). Then for every `ε > 0`,
eventually, for all `x` in the infinite cluster,
`|τ_{D_k}(x) - max(0, r_k² - |x - y_k|²) / (2 d κ)| ≤ ε r_k²`. -/
theorem eventually_abs_torsion_clusterBall_sub_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) {C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
    (hg : IsNormalizedGreenFunction d (θ * κ) ω g)
    (hasym : HasGreenAsymptotics d (θ * κ) C ω g T)
    {r τ : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hτ : Tendsto (fun k => τ k ^ d / r k) atTop (𝓝 0)) {y : ℕ → Site d}
    (hT : ∀ᶠ k in atTop, ∀ z ∈ clusterBall ω (y k) (r k), T z ≤ τ k)
    {Cd : ℝ} (hdens : ∀ᶠ k in atTop, HasDensityAt ω θ 2 Cd (y k) (r k))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      |torsion ω (clusterBall ω (y k) (r k)) x -
          max 0 (r k ^ 2 - dist (toEuclidean x) (toEuclidean (y k)) ^ 2) / (2 * d * κ)| ≤
        ε * r k ^ 2 := by
  set a := θ * κ with ha_def
  have ha : 0 < a := mul_pos hθ hκ
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdκ : 0 < 2 * d * κ := by positivity
  -- the limit density `θ 1_{B_1}` and its Newtonian potential `N`
  set σ : Space d → ℝ := (ball (0 : Space d) 1).indicator fun _ => θ with hσ_def
  have hσ : Measurable σ := measurable_const.indicator measurableSet_ball
  have hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ := ⟨|θ|, fun Y => by
    by_cases hY : Y ∈ ball (0 : Space d) 1 <;> simp [σ, hY]⟩
  have hσc : HasCompactSupport σ :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun Y hY =>
      Set.indicator_of_notMem (fun h => hY (ball_subset_closedBall h)) _
  set N := newtonPotential d a σ with hN_def
  have hNc : Continuous N := continuous_newtonPotential hd ha hσ hσb hσc
  set cs := θ * (unitBallVolume d * fundamentalSolution d a 1) with hcs
  have hNin : ∀ X : Space d, ‖X‖ ≤ 1 → N X = cs + (1 - ‖X‖ ^ 2) / (2 * d * κ) := by
    intro X hX
    rw [hN_def, hσ_def, newtonPotential_indicator_ball_of_norm_le hd ha θ hX, hcs, ha_def]
    field_simp
  obtain ⟨δ, hδ, hNδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Space d) 2).uniformContinuousOn_of_continuous hNc.continuousOn)
    (ε / 3) (by positivity)
  -- the unit charges on the balls
  set f : ℕ → Site d → ℝ := fun k z => if z ∈ clusterBall ω (y k) (r k) then 1 else 0
    with hf_def
  have hfM : ∀ k z, |f k z| ≤ 1 := fun k z => by
    by_cases hz : z ∈ clusterBall ω (y k) (r k) <;> simp [f, hz]
  have hfne : ∀ k z, f k z ≠ 0 → z ∈ clusterBall ω (y k) (r k) := fun k z hz => by
    by_contra h
    exact hz (by simp [f, h])
  have hfsupp : ∀ k z, f k z ≠ 0 → z ∈ infiniteCluster ω ∧
      dist (toEuclidean z) (toEuclidean (y k)) ≤ 1 * r k := fun k z hz => by
    obtain ⟨h₁, h₂⟩ := mem_clusterBall.1 (hfne k z hz)
    exact ⟨h₁, by rw [one_mul]; exact h₂.le⟩
  have hfT : ∀ᶠ k in atTop, ∀ z, f k z ≠ 0 → T z ≤ τ k := by
    filter_upwards [hT] with k hk z hz using hk z (hfne k z hz)
  have hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (r k)⁻¹ ^ d *
        ∑ᶠ z, f k z * φ ((r k)⁻¹ • (toEuclidean z - toEuclidean (y k))))
        atTop (𝓝 (∫ Y, φ Y * σ Y)) := fun φ hφ hφc =>
    tendsto_inv_pow_mul_finsum_ite_mem_clusterBall hr hdens φ hφ hφc
  have hlim := eventually_abs_sum_shiftedGreen_sub_newtonPotential_le hd ha hg hasym hr hτ hfM
    hfsupp hfT hσ hσb hσc hweak 2 (ε := ε / 3) (by positivity)
  rw [← hN_def] at hlim
  filter_upwards [hlim, hr.eventually_ge_atTop (max 1 δ⁻¹)] with k hk hrk x hx
  -- the scale `s = r k` and the ball `D`
  set s := r k with hs_def
  have hs₁ : 1 ≤ s := (le_max_left _ _).trans hrk
  have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
  have hsδ : s⁻¹ ≤ δ := by
    rw [inv_le_comm₀ hs₀ hδ]
    exact (le_max_right _ _).trans hrk
  set D := clusterBall ω (y k) s with hD_def
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset _ _
  -- the Green potential of the unit charges on `D`
  set sh : ℝ := if d = 2 then Real.log s / (2 * Real.pi * a) else 0 with hsh
  set P : Site d → ℝ := fun x => ∑ z ∈ D, g x z * 1 + D.card * sh with hP_def
  have hPf : ∀ x, ∑ᶠ z, shiftedGreen d a s g x z * f k z = P x := fun x => by
    have : (fun z => shiftedGreen d a s g x z * f k z) =
        fun z => (if z ∈ D then (1 : ℝ) else 0) * shiftedGreen d a s g x z :=
      funext fun z => mul_comm _ _
    rw [this, finsum_ite_mem_mul]
    simp only [P, shiftedGreen, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, ← hsh]
  have hLP : ∀ x ∈ infiniteCluster ω, laplacian ω P x = if x ∈ D then 1 else 0 := by
    intro x hx
    simp only [P]
    rw [laplacian_add_apply, laplacian_const, add_zero]
    exact hg.laplacian_sum_mul hDV (fun _ => 1) hx
  -- the harmonic difference `H = P - s² c - τ_D`
  set τD := torsion ω D with hτD
  set H : Site d → ℝ := fun x => P x - s ^ 2 * cs - τD x with hH_def
  have hLH : ∀ x ∈ D, laplacian ω H x = 0 := by
    intro x hxD
    simp only [H]
    rw [laplacian_sub_apply, laplacian_sub_apply, laplacian_const, hLP x (hDV hxD),
      laplacian_torsion hDV hxD]
    simp [hxD]
  -- `H` is small at the open neighbours of `D` outside `D`
  have hbd : ∀ x ∈ D, ∀ y', OpenAdj ω x y' → y' ∉ D → |H y'| ≤ s ^ 2 * (ε / 3 + ε / 3) := by
    intro x hxD y' hxy' hy'D
    have hy'V : y' ∈ infiniteCluster ω := mem_infiniteCluster_of_openAdj (hDV hxD) hxy'
    have hxs : dist (toEuclidean x) (toEuclidean (y k)) < s := (mem_clusterBall.1 hxD).2
    have hy's : s ≤ dist (toEuclidean y') (toEuclidean (y k)) := by
      by_contra h
      push Not at h
      exact hy'D (mem_clusterBall.2 ⟨hy'V, h⟩)
    have hxy'1 := hxy'.dist_toEuclidean
    have hy's1 : dist (toEuclidean y') (toEuclidean (y k)) < s + 1 := by
      have := dist_triangle (toEuclidean y') (toEuclidean x) (toEuclidean (y k))
      rw [dist_comm (toEuclidean y') (toEuclidean x)] at this
      linarith
    have hky' := hk y' hy'V (by linarith)
    rw [hPf] at hky'
    set Y' := s⁻¹ • (toEuclidean y' - toEuclidean (y k)) with hY'_def
    have hY'n : ‖Y'‖ = s⁻¹ * dist (toEuclidean y') (toEuclidean (y k)) :=
      norm_inv_smul_sub hs₀ _ _
    have hY'1 : 1 ≤ ‖Y'‖ := by
      rw [hY'n, le_inv_mul_iff₀ hs₀, mul_one]
      exact hy's
    have hY'2 : ‖Y'‖ < 1 + s⁻¹ := by
      rw [hY'n, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hs₀, add_mul, one_mul,
        inv_mul_cancel₀ hs₀.ne']
      exact hy's1
    have hY'0 : Y' ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    set Y'' := ‖Y'‖⁻¹ • Y' with hY''_def
    have hY''n : ‖Y''‖ = 1 := norm_inv_norm_smul_self hY'0
    have hdist : dist Y' Y'' < δ := by
      rw [hY''_def, dist_inv_norm_smul_self hY'1]
      linarith
    have hN'' : N Y'' = cs := by
      rw [hNin Y'' hY''n.le, hY''n]
      ring
    have hNY := hNδ Y' (mem_closedBall_zero_iff.2 (by linarith [inv_le_one_of_one_le₀ hs₁]))
      Y'' (mem_closedBall_zero_iff.2 (by linarith)) hdist
    rw [Real.dist_eq, hN''] at hNY
    have hτy' : τD y' = 0 := torsion_eq_zero_of_notMem hy'D
    simp only [H, hτy', sub_zero]
    exact abs_sub_sq_mul_le hs₀ hky' hNY.le
  -- the maximum principle on `D`, for `H` and `-H`
  have hup : ∀ x ∈ D, H x ≤ s ^ 2 * (ε / 3 + ε / 3) := fun x hxD =>
    le_of_laplacian_nonpos hDV (fun x hx => (hLH x hx).le)
      (fun x hx y' hxy' hy' => (abs_le.1 (hbd x hx y' hxy' hy')).2) hxD
  have hlow : ∀ x ∈ D, -H x ≤ s ^ 2 * (ε / 3 + ε / 3) := fun x hxD =>
    le_of_laplacian_nonpos hDV (f := fun x => -H x)
      (fun x hx => by rw [laplacian_neg_apply, hLH x hx, neg_zero])
      (fun x hx y' hxy' hy' => by linarith [(abs_le.1 (hbd x hx y' hxy' hy')).1]) hxD
  -- conclusion
  by_cases hxD : x ∈ D
  · have hxs : dist (toEuclidean x) (toEuclidean (y k)) < s := (mem_clusterBall.1 hxD).2
    have hmax : max 0 (s ^ 2 - dist (toEuclidean x) (toEuclidean (y k)) ^ 2) =
        s ^ 2 - dist (toEuclidean x) (toEuclidean (y k)) ^ 2 :=
      max_eq_right (sub_nonneg.2 (pow_le_pow_left₀ dist_nonneg hxs.le 2))
    have hkx := hk x hx (by linarith)
    rw [hPf] at hkx
    have hXn := norm_inv_smul_sub hs₀ (toEuclidean x) (toEuclidean (y k))
    have hX1 : ‖s⁻¹ • (toEuclidean x - toEuclidean (y k))‖ ≤ 1 := by
      rw [hXn, inv_mul_le_iff₀ hs₀, mul_one]
      exact hxs.le
    rw [hNin _ hX1, hXn] at hkx
    have hH : |H x| ≤ s ^ 2 * (ε / 3 + ε / 3) := abs_le.2 ⟨by linarith [hlow x hxD], hup x hxD⟩
    rw [hmax]
    have := abs_sub_div_le hs₀ hdκ hkx (τ := τD x) (H := H x) (by simp only [H]; ring) hH
    rw [show ε / 3 + (ε / 3 + ε / 3) = ε by ring] at this
    exact this
  · have hxs : s ≤ dist (toEuclidean x) (toEuclidean (y k)) := by
      by_contra h
      push Not at h
      exact hxD (mem_clusterBall.2 ⟨hx, h⟩)
    have hmax : max 0 (s ^ 2 - dist (toEuclidean x) (toEuclidean (y k)) ^ 2) = 0 :=
      max_eq_left (sub_nonpos.2 (pow_le_pow_left₀ hs₀.le hxs 2))
    rw [hmax, hτD, torsion_eq_zero_of_notMem hxD, zero_div, sub_zero, abs_zero]
    positivity

end SandpileBall
