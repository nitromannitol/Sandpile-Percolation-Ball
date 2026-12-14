import SandpilePercolationBall.Shape.Limit
import SandpilePercolationBall.Shape.LimitLemmas
import SandpilePercolationBall.Shape.GrowthEstimate
import SandpilePercolationBall.Shape.Representation

/-!
# Nondegeneracy of the limiting profile

The identification theorem `candidateProfile_eq_odometerProfile` needs quadratic growth of the
candidate profile `U = Γ - Γ ⋆ σ` near almost every point where the height limit `σ` is
positive: there is `c > 0` such that for almost every `X` with `σ(X) > 0` and all small `ε > 0`,
`U(Y) ≥ c ε²` for some `Y ∈ B(X, ε)`.

This is the growth estimate `(growth)` of Section 1 passed to the limit. Near a point `X` where
every ball carries positive mass of `σ`, the weak convergence of the rescaled heights provides
occupied sites `x` with `X_x` close to `X`. The growth estimate at scale `l = ⌈R⌉` gives a site
`y` with `|X_y - X_x| ≤ ε / 2` and `w(y) ≥ c (ε l / 2)²`, where `w = u + (2 d + 1)⁻¹ s`. Since
the heights are at most `2 d`, `R^{-2} u(y) ≥ c ε² / 4 - R^{-2}`, and the locally uniform
convergence of `R^{-2} u` to `U` away from the origin transfers this to `U(X_y)`.

* `IsHeightLimit.eventually_exists_heights_ne_zero`: occupied sites near points of positive
  mass.
* `IsOdometer.exists_rescaled_growth`: the growth estimate in rescaled form.
* `IsGoodEnvironment.exists_nondegenerate`: nondegeneracy, with a constant independent of the
  sources, odometers and subsequence.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {σ : Space d → ℝ} {ω : Config d} {o : ℕ → Site d}
  {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}

/-- **Occupied sites near points of positive mass.** If `σ ≥ 0` is integrable and gives positive
mass to the ball `B(X, r)`, then eventually along the subsequence some cluster site `x` with
`|X_x - X| < r` carries a nonzero final height. The test function is the tent
`Y ↦ max 0 (r - |Y - X|)`. -/
theorem IsHeightLimit.eventually_exists_heights_ne_zero (hlim : IsHeightLimit d a ω o u N σ)
    (hσ0 : ∀ X, 0 ≤ σ X) (hσi : Integrable σ) {X : Space d} {r : ℝ} (hr : 0 < r)
    (hpos : 0 < ∫ Y in ball X r, σ Y) :
    ∀ᶠ j in atTop, ∃ x ∈ infiniteCluster ω, heights ω (o (N j)) (N j) (u (N j)) x ≠ 0 ∧
      ‖scaledPosition d (o (N j)) (N j) x - X‖ < r := by
  have hf : Continuous fun Y : Space d => max 0 (r - dist Y X) :=
    continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  have hf0 : ∀ Y : Space d, 0 ≤ max 0 (r - dist Y X) := fun _ => le_max_left _ _
  have hfr : ∀ Y : Space d, ‖max 0 (r - dist Y X)‖ ≤ r := fun Y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 Y)]
    exact max_le hr.le (by linarith [dist_nonneg (x := Y) (y := X)])
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup _ hf r hfr
  have hφ : ∀ Y, φ Y = max 0 (r - dist Y X) := fun _ => rfl
  have hsupp : Function.support φ = ball X r := by
    ext Y
    rw [Function.mem_support, mem_ball, hφ]
    constructor
    · intro h
      by_contra h'
      exact h (max_eq_left (by linarith))
    · intro h
      rw [max_eq_right (by linarith)]
      linarith
  have hint : 0 < ∫ Y, φ Y * σ Y := by
    have hφσ : Integrable fun Y => φ Y * σ Y :=
      hσi.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ fun Y => hfr Y)
    have hφσ0 : 0 ≤ fun Y => φ Y * σ Y := fun Y => mul_nonneg ((hφ Y).symm ▸ hf0 Y) (hσ0 Y)
    rw [integral_pos_iff_support_of_nonneg hφσ0 hφσ, Function.support_mul, hsupp,
      Set.inter_comm]
    exact (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hσ0) hσi.integrableOn).1 hpos
  filter_upwards [(hlim.1 φ).eventually (lt_mem_nhds hint)] with j hj
  by_contra h
  push Not at h
  have hzero : ∑ᶠ x ∈ infiniteCluster ω, (heights ω (o (N j)) (N j) (u (N j)) x : ℝ) *
      φ (scaledPosition d (o (N j)) (N j) x) = 0 := by
    refine finsum_mem_eq_zero_of_forall_eq_zero fun x hx => ?_
    by_cases hs : heights ω (o (N j)) (N j) (u (N j)) x = 0
    · rw [hs, Int.cast_zero, zero_mul]
    · rw [hφ, max_eq_left (by rw [dist_eq_norm]; linarith [h x hx hs]), mul_zero]
  rw [hzero, mul_zero] at hj
  exact lt_irrefl _ hj

/-- **The growth estimate in rescaled form.** Let `R = n^{1/d} ≥ 1` and `l = ⌈R⌉`, and suppose
that the growth estimate holds at scale `l` with constants `c`, `C'` and `e > 0` for the
odometer `u` started at `o ∈ V`. If `x` is a site with a nonzero final height, `|x| ≤ C' R` and
`|x - o| ≥ 2 e R`, then there is a cluster site `y` with `|X_y - X_x| ≤ e` and
`R^{-2} u(y) ≥ c e² - R^{-2}`. -/
theorem IsOdometer.exists_rescaled_growth {c C' e : ℝ} {o : Site d} {n : ℕ}
    {u : Site d → ℕ} (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω) (hc : 0 < c)
    (he : 0 < e) (hR : 1 ≤ scale d n)
    (hg : ∀ x : Site d, (∀ i, (|x i| : ℝ) ≤ C' * ⌈scale d n⌉₊) →
      e * ⌈scale d n⌉₊ ≤ dist (toEuclidean x) (toEuclidean o) →
      0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x →
      ∃ y, dist (toEuclidean y) (toEuclidean x) ≤ e * ⌈scale d n⌉₊ / 2 ∧
        c * (e * ⌈scale d n⌉₊) ^ 2 ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y)
    {x : Site d} (hx : heights ω o n u x ≠ 0) (hxC : ‖toEuclidean x‖ ≤ C' * scale d n)
    (hxo : 2 * e * scale d n ≤ dist (toEuclidean x) (toEuclidean o)) :
    ∃ y ∈ infiniteCluster ω, ‖scaledPosition d o n y - scaledPosition d o n x‖ ≤ e ∧
      c * e ^ 2 - (scale d n ^ 2)⁻¹ ≤ (u y : ℝ) / scale d n ^ 2 := by
  set R := scale d n with hRdef
  have hR0 : 0 < R := by linarith
  have hlR : R ≤ ⌈R⌉₊ := Nat.le_ceil R
  have hl2 : (⌈R⌉₊ : ℝ) ≤ 2 * R := by linarith [Nat.ceil_lt_add_one hR0.le]
  have hC' : 0 ≤ C' := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hxC) hR0
  have hbox : ∀ i, (|x i| : ℝ) ≤ C' * ⌈R⌉₊ := fun i => by
    have h₁ : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      simpa [toEuclidean, Real.norm_eq_abs] using PiLp.norm_apply_le (toEuclidean x) i
    exact h₁.trans (hxC.trans (mul_le_mul_of_nonneg_left hlR hC'))
  have hdist : e * ⌈R⌉₊ ≤ dist (toEuclidean x) (toEuclidean o) := by
    have := mul_le_mul_of_nonneg_left hl2 he.le
    linarith
  have hw : 0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x := by
    have hs : 0 < heights ω o n u x := lt_of_le_of_ne (hu.heights_nonneg x) (Ne.symm hx)
    have : (0 : ℝ) < (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x :=
      mul_pos (by positivity) (Int.cast_pos.2 hs)
    linarith [(Nat.cast_nonneg (u x) : (0 : ℝ) ≤ u x)]
  obtain ⟨y, hyx, hwy⟩ := hg x hbox hdist hw
  have hwy0 : 0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y :=
    lt_of_lt_of_le (mul_pos hc (pow_pos (mul_pos he (by linarith)) 2)) hwy
  have hy : y ∈ infiniteCluster ω := by
    by_contra hy
    rw [hu.eq_zero_of_notMem_infiniteCluster hy, hu.heights_eq_zero_of_notMem ho hy] at hwy0
    simp at hwy0
  have hsy : (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y ≤ 1 := by
    have h₁ : heights ω o n u y < degree ω y := hu.heights_lt_degree hy
    have h₂ := degree_le ω y
    have h₃ : heights ω o n u y ≤ 2 * d := by omega
    have h₄ : (heights ω o n u y : ℝ) ≤ 2 * d := by exact_mod_cast h₃
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨y, hy, ?_, ?_⟩
  · have hdiff : scaledPosition d o n y - scaledPosition d o n x =
        R⁻¹ • (toEuclidean y - toEuclidean x) := by
      rw [scaledPosition, scaledPosition, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR0, ← dist_eq_norm,
      inv_mul_le_iff₀ hR0]
    have := mul_le_mul_of_nonneg_left hl2 he.le
    linarith
  · have hel : c * (e * R) ^ 2 ≤ c * (e * ⌈R⌉₊) ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_pos he hR0).le (mul_le_mul_of_nonneg_left hlR he.le) 2) hc.le
    have hR2 : 0 < R ^ 2 := by positivity
    rw [le_div_iff₀ hR2, sub_mul, inv_mul_cancel₀ hR2.ne']
    linarith

/-- **Nondegeneracy of the limiting profile.** In a good environment there is `c > 0` such that
for all sources `o` in the cluster with `|o| ≤ C R`, odometers `u`, and subsequences along which
the rescaled heights have an integrable limit `σ ≥ 0` (`IsHeightLimit`), for almost every `X`
with `σ(X) > 0` and all small `ε > 0`, the candidate profile satisfies `U(Y) ≥ c ε²` at some
`Y ∈ B(X, ε)`. -/
theorem IsGoodEnvironment.exists_nondegenerate (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) (hω : IsGoodEnvironment d p κ lam ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a C : ℝ} {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {N : ℕ → ℕ}
      {σ : Space d → ℝ},
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
        IsOdometer ω (o n) n (u n)) →
      Tendsto N atTop atTop → (∀ X, 0 ≤ σ X) → Integrable σ → IsHeightLimit d a ω o u N σ →
      ∀ᵐ X, 0 < σ X → ∀ᶠ ε in 𝓝[>] 0, ∃ Y ∈ ball X ε, c * ε ^ 2 ≤ candidateProfile d a σ Y := by
  obtain ⟨c, hc, hgrowth⟩ := hω.growth hd hκ hθ
  refine ⟨c / 8, by positivity, fun {a C o u N σ} hseq hN hσ0 hσi hlim => ?_⟩
  have hR : Tendsto (fun j => scale d (N j)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN
  have : NeZero d := ⟨by omega⟩
  have hne : ∀ᵐ X : Space d, X ≠ 0 := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [ae_setIntegral_ball_pos hσi.locallyIntegrable (ae_of_all _ hσ0), hne]
    with X hXσ hX0 hσX
  have hX : 0 < ‖X‖ := norm_pos_iff.2 hX0
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < ‖X‖ / 4 by positivity)] with ε hε
  obtain ⟨hε, hεX⟩ := hε
  have hK0 : (0 : Space d) ∉ closedBall X (‖X‖ / 2) := by
    rw [mem_closedBall, dist_zero_left]
    linarith
  obtain ⟨j, ⟨x, -, hsx, hxX⟩, ⟨ho, hoC, hodo⟩, hg, hRj, hconv⟩ :=
    ((hlim.eventually_exists_heights_ne_zero hσ0 hσi (half_pos hε)
      (hXσ hσX _ (half_pos hε))).and ((hN.eventually hseq).and
      (((tendsto_nat_ceil_atTop.comp hR).eventually
        (hgrowth (|C| + 2 * ‖X‖) (ε / 2) (half_pos hε))).and
      ((hR.eventually_ge_atTop (max 1 (16 / (c * ε ^ 2)))).and
      (hlim.2.2 _ (isCompact_closedBall X (‖X‖ / 2)) hK0 (c * ε ^ 2 / 16)
        (by positivity)))))).exists
  set R := scale d (N j) with hRdef
  have hR1 : 1 ≤ R := le_of_max_le_left hRj
  have hR0 : 0 < R := by linarith
  have hXx := norm_scaledPosition (o (N j)) (N j) x
  rw [← hRdef, eq_div_iff hR0.ne'] at hXx
  have hXx₁ := norm_sub_norm_le (scaledPosition d (o (N j)) (N j) x) X
  have hXx₂ := norm_sub_norm_le X (scaledPosition d (o (N j)) (N j) x)
  rw [norm_sub_rev] at hXx₂
  have hxo := norm_sub_norm_le (toEuclidean x) (toEuclidean (o (N j)))
  rw [← dist_eq_norm] at hxo
  have hCR : C * R ≤ |C| * R := mul_le_mul_of_nonneg_right (le_abs_self C) hR0.le
  have hXR : ‖scaledPosition d (o (N j)) (N j) x‖ * R ≤ 2 * ‖X‖ * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR0.le
  have hXR' : ε * R ≤ ‖scaledPosition d (o (N j)) (N j) x‖ * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR0.le
  obtain ⟨y, hy, hyx, hyu⟩ := hodo.exists_rescaled_growth ho hc (half_pos hε) hR1
    (hg _ _ _ hodo) hsx (C' := |C| + 2 * ‖X‖) (by linarith) (by linarith)
  have hyX : ‖scaledPosition d (o (N j)) (N j) y - X‖ < ε := by
    have := norm_sub_le_norm_sub_add_norm_sub (scaledPosition d (o (N j)) (N j) y)
      (scaledPosition d (o (N j)) (N j) x) X
    linarith
  have hUy := hconv y hy (by rw [mem_closedBall, dist_eq_norm]; linarith)
  have hRinv : (R ^ 2)⁻¹ ≤ c * ε ^ 2 / 16 := by
    have h₁ : 16 / (c * ε ^ 2) ≤ R := le_of_max_le_right hRj
    rw [div_le_iff₀ (by positivity)] at h₁
    have h₂ : R * (c * ε ^ 2) ≤ R ^ 2 * (c * ε ^ 2) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hR1 two_ne_zero) (by positivity)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  refine ⟨scaledPosition d (o (N j)) (N j) y, mem_ball.2 (by rwa [dist_eq_norm]), ?_⟩
  linarith [(abs_lt.1 hUy).2]

end SandpileBall
