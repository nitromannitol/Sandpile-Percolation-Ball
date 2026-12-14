import SandpilePercolationBall.Shape.Conclusions
import SandpilePercolationBall.Shape.GrowthEstimate

/-!
# The Hausdorff limits and the shape theorem from the subsequential limits

This file completes the deduction of the shape theorem (end of Section 1 of the source) from
three statements about the sequence of sandpiles started from `n` grains at sources `o n`:

* **confinement**: for some `K`, eventually every site with `w > 0`, `w = u + (2 d + 1)⁻¹ s`,
  has `|X_x| ≤ K`;
* **density of the cluster**: for all `K` and `δ > 0`, eventually every point of the closed ball
  of radius `K` lies within `δ` of a scaled cluster site;
* **subsequential limits**: every extraction has a further extraction along which the rescaled
  sandpile has the height limit `ρ 1_{B_b}` (`IsHeightLimit`).

## Main statements

* `eventually_norm_le_of_add_pos`: the growth estimate excludes even one site with `w > 0`
  beyond any fixed outer margin `b + ε`. Indeed, the growth estimate
  (`IsGoodEnvironment.growth`) gives a site `y` within `ε R / 2` with `w(y) ≥ c (ε R / 2)²`,
  while on the compact annulus `b + ε / 2 ≤ |X| ≤ K` the profile `U` vanishes and
  `R^{-2} u → U` uniformly.
* `eventually_exists_pos_dist_le`: by inner firing and the density of the cluster, every point
  of `B̄_b` is eventually within `ε` of a scaled fired site.
* `tendsto_hausdorffEDist_fired`, `tendsto_hausdorffEDist_occupied`: the scaled sets of fired
  and of occupied sites converge to `B̄_b` in Hausdorff distance. For the occupied sites we use
  that every fired site is within one lattice step of an occupied site
  (`IsOdometer.exists_heights_pos_of_pos`).
* `shape_of_heightLimits`: the conclusions of `shape_of_isGoodEnvironment` for one sequence of
  sources and odometers, from confinement, density and subsequential limits along it.
* `shape_of_isGoodEnvironment_of_heightLimits`: the conclusion of `shape_of_isGoodEnvironment`,
  from confinement, density and subsequential limits along every admissible sequence.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Auxiliary facts -/

/-- Distances between scaled positions are lattice distances divided by the scale. -/
theorem dist_scaledPosition (o : Site d) (n : ℕ) (x y : Site d) :
    dist (scaledPosition d o n x) (scaledPosition d o n y) =
      dist (toEuclidean x) (toEuclidean y) / scale d n := by
  rw [scaledPosition, scaledPosition, dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (scale_nonneg d n), inv_mul_eq_div]

section Odometer

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ} {x : Site d}

/-- When the source lies in the infinite cluster, every site with `w > 0`,
`w = u + (2 d + 1)⁻¹ s`, lies in the infinite cluster. -/
theorem IsOdometer.mem_infiniteCluster_of_add_pos (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω)
    (hw : 0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x) : x ∈ infiniteCluster ω := by
  by_contra hx
  rw [hu.eq_zero_of_notMem_infiniteCluster hx, hu.heights_eq_zero_of_notMem ho hx] at hw
  simp at hw

/-- On the infinite cluster, the final heights are at most `2 d`, so `(2 d + 1)⁻¹ s ≤ 1`. -/
theorem IsOdometer.inv_mul_heights_le_one (hu : IsOdometer ω o n u)
    (hx : x ∈ infiniteCluster ω) : (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x ≤ 1 := by
  have h₁ := hu.heights_lt_degree hx
  have h₂ : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le ω x
  have h₃ : (heights ω o n u x : ℝ) ≤ 2 * d + 1 := by
    have : heights ω o n u x ≤ 2 * d + 1 := by omega
    exact_mod_cast this
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

end Odometer

/-! ### The outer inclusion -/

section Outer

variable {p : unitInterval} {κ lam ρ : ℝ} {ω : Config d} {o : ℕ → Site d}
  {u : ℕ → Site d → ℕ}

/-- **No mass beyond the ball.** In a good environment, under confinement and with height limits
`ρ 1_{B_b}` along subsequences of every extraction, for every `ε > 0`, eventually every site with
`w > 0`, `w = u + (2 d + 1)⁻¹ s`, has `|X_x| ≤ b + ε`. -/
theorem eventually_norm_le_of_add_pos (hd : 2 ≤ d) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hθ : 0 < percolationProbability d p) (hω : IsGoodEnvironment d p κ lam ω) {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    (hconf : ∃ K, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ')
        ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, 0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
      ‖scaledPosition d (o n) n x‖ ≤ ballRadius d ρ + ε := by
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  obtain ⟨K, hK⟩ := hconf
  obtain ⟨c, hc, hgrowth⟩ := hω.growth hd hκ hθ
  -- the annulus where `U = 0` and `R^{-2} u → 0` uniformly
  set A : Set (Space d) := {X | ballRadius d ρ + ε / 2 ≤ ‖X‖ ∧ ‖X‖ ≤ K} with hAdef
  have hAc : IsCompact A :=
    (isCompact_closedBall (0 : Space d) K).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun X hX => mem_closedBall_zero_iff.2 hX.2
  have hA0 : (0 : Space d) ∉ A := fun h => by
    have := h.1
    rw [norm_zero] at this
    linarith
  have hη : 0 < c * ε ^ 2 / 8 := by positivity
  have hRtend := tendsto_scale_atTop (d := d) (by omega)
  filter_upwards [hseq, hK,
    (tendsto_nat_floor_atTop.comp hRtend).eventually (hgrowth (2 * (|K| + |C|)) ε hε),
    eventually_abs_sub_odometerProfile_lt_of_forall_subseq hd ha hρ hsub hAc hA0 hη,
    hRtend.eventually_ge_atTop (max 1 (8 / (c * ε ^ 2)))]
    with n ⟨hon, hoC, hu⟩ hKn hgr hU hRn x hwx
  by_contra hxb
  push Not at hxb
  simp only [Function.comp_apply] at hgr
  set R := scale d n with hRdef
  have hR1 : 1 ≤ R := le_of_max_le_left hRn
  have hR8 : 8 / (c * ε ^ 2) ≤ R := le_of_max_le_right hRn
  have hR : 0 < R := by linarith
  set l := ⌊R⌋₊ with hldef
  have hl₁ : (l : ℝ) ≤ R := Nat.floor_le hR.le
  have hl₂ : R < l + 1 := Nat.lt_floor_add_one R
  have hl₃ : (1 : ℝ) ≤ l := by exact_mod_cast (Nat.one_le_floor_iff R).2 hR1
  have hl₄ : R / 2 ≤ l := by linarith
  have hxK := hKn x hwx
  have hdist : dist (toEuclidean x) (toEuclidean (o n)) = ‖scaledPosition d (o n) n x‖ * R := by
    rw [norm_scaledPosition, div_mul_cancel₀ _ hR.ne']
  -- the hypotheses of the growth estimate at `x`
  have hKC : 0 ≤ |K| + |C| := by positivity
  have hcoord : ∀ i, (|x i| : ℝ) ≤ 2 * (|K| + |C|) * l := by
    intro i
    have h₁ : ‖scaledPosition d (o n) n x‖ * R ≤ K * R := mul_le_mul_of_nonneg_right hxK hR.le
    have h₂ : K * R + C * R ≤ (|K| + |C|) * R := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add (le_abs_self K) (le_abs_self C)) hR.le
    have h₃ : (|K| + |C|) * R ≤ (|K| + |C|) * (2 * l) :=
      mul_le_mul_of_nonneg_left (show R ≤ 2 * l by linarith) hKC
    calc (|x i| : ℝ) = ‖toEuclidean x i‖ := by rw [toEuclidean_apply, Real.norm_eq_abs]
      _ ≤ ‖toEuclidean x‖ := PiLp.norm_apply_le _ i
      _ = dist (toEuclidean x) 0 := (dist_zero_right _).symm
      _ ≤ dist (toEuclidean x) (toEuclidean (o n)) + dist (toEuclidean (o n)) 0 :=
          dist_triangle _ _ _
      _ = ‖scaledPosition d (o n) n x‖ * R + ‖toEuclidean (o n)‖ := by
          rw [hdist, dist_zero_right]
      _ ≤ 2 * (|K| + |C|) * l := by linarith
  have hel : ε * l ≤ dist (toEuclidean x) (toEuclidean (o n)) := by
    rw [hdist]
    calc ε * l ≤ ε * R := mul_le_mul_of_nonneg_left hl₁ hε.le
      _ ≤ ‖scaledPosition d (o n) n x‖ * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
  -- growth gives a site `y` near `x` with a large value of `w`
  obtain ⟨y, hyx, hwy⟩ := hgr (o n) n (u n) hu x hcoord hel hwx
  have hwy0 : 0 < (u n y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) y := by
    have : 0 < c * (ε * l) ^ 2 := by positivity
    linarith
  have hyV := hu.mem_infiniteCluster_of_add_pos hon hwy0
  have hyK := hKn y hwy0
  have hXy : ballRadius d ρ + ε / 2 ≤ ‖scaledPosition d (o n) n y‖ := by
    have h₁ : dist (scaledPosition d (o n) n y) (scaledPosition d (o n) n x) ≤ ε / 2 := by
      rw [dist_scaledPosition, div_le_iff₀ hR]
      have := mul_le_mul_of_nonneg_left hl₁ hε.le
      linarith
    have h₂ := norm_sub_norm_le (scaledPosition d (o n) n x) (scaledPosition d (o n) n y)
    rw [← dist_eq_norm, dist_comm] at h₂
    linarith
  -- but `R^{-2} u(y)` is small, since `U = 0` on the annulus
  have hUy : odometerProfile d (homogenizedConductivity d p κ) ρ
      (scaledPosition d (o n) n y) = 0 :=
    odometerProfile_of_ballRadius_le (by linarith)
  have hUb := hU y hyV ⟨hXy, hyK⟩
  rw [hUy, sub_zero, abs_lt] at hUb
  have huy : (u n y : ℝ) < c * ε ^ 2 / 8 * R ^ 2 := (div_lt_iff₀ (by positivity)).1 hUb.2
  have hsy := hu.inv_mul_heights_le_one hyV
  have hlR : c * (ε * R / 2) ^ 2 ≤ c * (ε * l) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by nlinarith) 2) hc.le
  have hcR : 8 ≤ c * ε ^ 2 * R ^ 2 := by
    have hcε : 0 < c * ε ^ 2 := by positivity
    have h₁ : 8 ≤ c * ε ^ 2 * R := by
      rw [div_le_iff₀ hcε] at hR8
      linarith
    have h₂ : R ≤ R ^ 2 := le_self_pow₀ hR1 two_ne_zero
    nlinarith
  have e : c * (ε * R / 2) ^ 2 = c * ε ^ 2 * R ^ 2 / 4 := by ring
  linarith

end Outer

/-! ### Inner density of the fired sites -/

section Inner

variable {a ρ : ℝ} {ω : Config d} {o : ℕ → Site d} {u : ℕ → Site d → ℕ}

/-- **Inner density of the fired sites.** Under the hypotheses of
`eventually_pos_of_norm_lt_of_forall_subseq`, if the scaled cluster is eventually `δ`-dense in
every ball, then for every `ε > 0`, eventually every point of `B̄_b` lies within `ε` of the
scaled position of a fired site. -/
theorem eventually_exists_pos_dist_le (hd : 2 ≤ d) (ha : 0 < a) (hρ : 0 < ρ)
    (hgreen : HasGreenInput d a ω) {C : ℝ}
    (ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d a ω o u (ψ ∘ ψ') ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Y ∈ closedBall (0 : Space d) (ballRadius d ρ),
      ∃ x ∈ infiniteCluster ω, 0 < u n x ∧ dist (scaledPosition d (o n) n x) Y ≤ ε := by
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  set e := min ε (ballRadius d ρ) with hedef
  have he : 0 < e := lt_min hε hb
  have heε : e ≤ ε := min_le_left _ _
  have heb : e ≤ ballRadius d ρ := min_le_right _ _
  filter_upwards [hdense (ballRadius d ρ) (e / 4) (by positivity),
    eventually_pos_of_norm_lt_of_forall_subseq hd ha hρ hgreen ho hsub (ε := e / 4)
      (by positivity)] with n h₁ h₂ Y hY
  rw [mem_closedBall] at hY
  -- move `Y` slightly inside the ball
  obtain ⟨Y', hY', hYY'⟩ := exists_mem_closedBall_dist_le (c := (0 : Space d)) (x := Y)
    (b := ballRadius d ρ - e / 2) (ε := e / 2) (by linarith) (by linarith) (by linarith)
  rw [mem_closedBall_zero_iff] at hY'
  obtain ⟨x, hx, hxY'⟩ := h₁ Y' (by linarith)
  refine ⟨x, hx, h₂ x hx ?_, ?_⟩
  · have := norm_sub_norm_le (scaledPosition d (o n) n x) Y'
    linarith
  · have := dist_triangle (scaledPosition d (o n) n x) Y' Y
    rw [dist_eq_norm (scaledPosition d (o n) n x) Y', dist_comm Y' Y] at this
    linarith

end Inner

/-! ### The Hausdorff limits -/

section Hausdorff

variable {p : unitInterval} {κ lam ρ : ℝ} {ω : Config d} {o : ℕ → Site d}
  {u : ℕ → Site d → ℕ}

/-- **The fired sites fill the ball.** The scaled positions of the fired sites converge to `B̄_b`
in Hausdorff distance. -/
theorem tendsto_hausdorffEDist_fired (hd : 2 ≤ d) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hθ : 0 < percolationProbability d p) (hω : IsGoodEnvironment d p κ lam ω) {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    (hconf : ∃ K, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ')
        ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ)) :
    Tendsto (fun n : ℕ => hausdorffEDist
        (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
        (closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) := by
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  refine tendsto_hausdorffEDist_closedBall (ballRadius_pos hρ).le (fun ε hε => ?_)
    fun ε hε => ?_
  · filter_upwards [eventually_norm_le_of_add_pos hd hκ hρ hθ hω hseq hconf hsub hε, hseq]
      with n hn hsn
    rintro _ ⟨x, ⟨-, hux⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    refine hn x (add_pos_of_pos_of_nonneg (Nat.cast_pos.2 hux) (mul_nonneg (by positivity) ?_))
    exact_mod_cast hsn.2.2.heights_nonneg x
  · filter_upwards [eventually_exists_pos_dist_le hd ha hρ hω.green
      (hseq.mono fun _ h => ⟨h.1, h.2.1⟩) hdense hsub hε] with n hn Y hY
    obtain ⟨x, hx, hux, hxY⟩ := hn Y hY
    exact ⟨_, ⟨x, ⟨hx, hux⟩, rfl⟩, hxY⟩

/-- **The occupied sites fill the ball.** The scaled positions of the sites carrying a grain at
the end converge to `B̄_b` in Hausdorff distance. -/
theorem tendsto_hausdorffEDist_occupied (hd : 2 ≤ d) (hκ : 0 < κ) (hρ : 0 < ρ)
    (hθ : 0 < percolationProbability d p) (hω : IsGoodEnvironment d p κ lam ω) {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    (hconf : ∃ K, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ')
        ((ball 0 (ballRadius d ρ)).indicator fun _ => ρ)) :
    Tendsto (fun n : ℕ => hausdorffEDist
        (scaledPosition d (o n) n ''
          {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
        (closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) := by
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  refine tendsto_hausdorffEDist_closedBall (ballRadius_pos hρ).le (fun ε hε => ?_)
    fun ε hε => ?_
  · filter_upwards [eventually_norm_le_of_add_pos hd hκ hρ hθ hω hseq hconf hsub hε]
      with n hn
    rintro _ ⟨x, ⟨-, hsx⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    have hsx' : (0 : ℝ) < heights ω (o n) n (u n) x := by exact_mod_cast hsx
    exact hn x (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (mul_pos (by positivity) hsx'))
  · have hε2 : 0 < ε / 2 := half_pos hε
    filter_upwards [eventually_exists_pos_dist_le hd ha hρ hω.green
        (hseq.mono fun _ h => ⟨h.1, h.2.1⟩) hdense hsub hε2, hseq,
      (tendsto_scale_atTop (d := d) (by omega)).eventually_ge_atTop (2 / ε),
      eventually_gt_atTop 0] with n hn hsn hRn hn0 Y hY
    obtain ⟨x, hx, hux, hxY⟩ := hn Y hY
    rcases hsn.2.2.exists_heights_pos_of_pos hux with hsx | ⟨y, hxy, hsy⟩
    · exact ⟨_, ⟨x, ⟨hx, hsx⟩, rfl⟩, by linarith⟩
    · refine ⟨_, ⟨y, ⟨mem_infiniteCluster_of_openAdj hx hxy, hsy⟩, rfl⟩, ?_⟩
      have hR := scale_pos d hn0
      have h₁ : dist (scaledPosition d (o n) n y) (scaledPosition d (o n) n x) ≤ ε / 2 := by
        rw [dist_scaledPosition, hxy.symm.dist_toEuclidean, div_le_iff₀ hR]
        rw [div_le_iff₀ hε] at hRn
        linarith
      linarith [dist_triangle (scaledPosition d (o n) n y) (scaledPosition d (o n) n x) Y]

end Hausdorff

/-! ### The shape theorem -/

/-- **The shape theorem from confinement, density and subsequential limits.** In a good
environment, let `o n` be sources in the infinite cluster with `|o n| ≤ C R` and odometers `u n`.
Suppose that the sites with `w > 0` stay in a fixed scaled ball (confinement), that the scaled
cluster is eventually `δ`-dense in every ball, and that every extraction has a further extraction
along which the rescaled sandpile has the height limit `ρ 1_{B_b}`. Then all the conclusions of
`shape_of_isGoodEnvironment` hold for this sequence. -/
theorem shape_of_heightLimits (hd : 2 ≤ d) {p : unitInterval} {κ lam ρ : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hθ : 0 < percolationProbability d p)
    (hρ : ρ = percolationProbability d p * lam) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ)
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    (hconf : ∃ K, ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    (hdense : ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
      ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
      IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ')
        ((Metric.ball 0 (ballRadius d ρ)).indicator fun _ => ρ)) :
    (∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
          (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
        atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
    Tendsto (fun n : ℕ => Metric.hausdorffEDist
        (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
        (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => Metric.hausdorffEDist
        (scaledPosition d (o n) n ''
          {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
        (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
    (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
      ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
    (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
        |(u n x : ℝ) / scale d n ^ 2 -
          odometerProfile d (homogenizedConductivity d p κ) ρ
            (scaledPosition d (o n) n x)| < ε) ∧
    (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
      Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
      Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
    (∀ g : Site d → Site d → ℝ,
      IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
        |(u n x : ℝ) / scale d n ^ 2 -
            scale d n ^ ((d : ℝ) - 2) *
              shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
          poleProfile d (homogenizedConductivity d p κ) ρ
            (scaledPosition d (o n) n x)| < ε) := by
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  have hρ' : 0 < ρ := hρ ▸ mul_pos hθ hlam
  have ho : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n :=
    hseq.mono fun _ h => ⟨h.1, h.2.1⟩
  exact ⟨tendsto_heights_of_forall_subseq hsub,
    tendsto_hausdorffEDist_fired hd hκ hρ' hθ hω hseq hconf hdense hsub,
    tendsto_hausdorffEDist_occupied hd hκ hρ' hθ hω hseq hconf hdense hsub,
    fun ε hε _ => eventually_pos_of_norm_lt_of_forall_subseq hd ha hρ' hω.green ho hsub hε,
    fun K hK hK0 ε hε =>
      eventually_abs_sub_odometerProfile_lt_of_forall_subseq hd ha hρ' hsub hK hK0 hε,
    fun x hx hX => tendsto_div_scale_sq_atTop_of_forall_subseq hd ha hρ' hω.green ho hsub x hx hX,
    fun g hg ε hε => eventually_abs_sub_poleProfile_lt_of_forall_subseq hd ha hρ' hsub hg hε⟩

/-- **The shape theorem in a good environment, from confinement, density and subsequential
limits.** If confinement, the density of the scaled cluster and the subsequential height limits
`ρ 1_{B_b}` hold along every admissible sequence of sources and odometers, then the conclusion of
`shape_of_isGoodEnvironment` holds. -/
theorem shape_of_isGoodEnvironment_of_heightLimits (hd : 2 ≤ d) {p : unitInterval}
    {κ lam ρ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hθ : 0 < percolationProbability d p)
    (hρ : ρ = percolationProbability d p * lam) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω)
    (hconf : ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      ∃ K, ∀ᶠ n in atTop, ∀ x,
        0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
          ‖scaledPosition d (o n) n x‖ ≤ K)
    (hdense : ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      ∀ K δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ Y : Space d, ‖Y‖ ≤ K →
        ∃ x ∈ infiniteCluster ω, ‖scaledPosition d (o n) n x - Y‖ < δ)
    (hsub : ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧
        IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ')
          ((Metric.ball 0 (ballRadius d ρ)).indicator fun _ => ρ)) :
    ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      (∀ φ : Space d →ᵇ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
            (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
          atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
      Tendsto (fun n : ℕ => Metric.hausdorffEDist
          (scaledPosition d (o n) n '' {x | x ∈ infiniteCluster ω ∧ 0 < u n x})
          (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => Metric.hausdorffEDist
          (scaledPosition d (o n) n ''
            {x | x ∈ infiniteCluster ω ∧ 0 < heights ω (o n) n (u n) x})
          (Metric.closedBall 0 (ballRadius d ρ))) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
        ‖scaledPosition d (o n) n x‖ < ballRadius d ρ - ε → 0 < u n x) ∧
      (∀ K : Set (Space d), IsCompact K → (0 : Space d) ∉ K → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω, scaledPosition d (o n) n x ∈ K →
          |(u n x : ℝ) / scale d n ^ 2 -
            odometerProfile d (homogenizedConductivity d p κ) ρ
              (scaledPosition d (o n) n x)| < ε) ∧
      (∀ x : ℕ → Site d, (∀ᶠ n in atTop, x n ∈ infiniteCluster ω) →
        Tendsto (fun n => scaledPosition d (o n) n (x n)) atTop (𝓝 0) →
        Tendsto (fun n => (u n (x n) : ℝ) / scale d n ^ 2) atTop atTop) ∧
      (∀ g : Site d → Site d → ℝ,
        IsNormalizedGreenFunction d (homogenizedConductivity d p κ) ω g →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
          |(u n x : ℝ) / scale d n ^ 2 -
              scale d n ^ ((d : ℝ) - 2) *
                shiftedGreen d (homogenizedConductivity d p κ) (scale d n) g x (o n) -
            poleProfile d (homogenizedConductivity d p κ) ρ
              (scaledPosition d (o n) n x)| < ε) :=
  fun C o u hseq => shape_of_heightLimits hd hκ hlam hθ hρ hω C o u hseq
    (hconf C o u hseq) (hdense C o u hseq) (hsub C o u hseq)

end SandpileBall
