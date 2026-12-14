import SandpilePercolationBall.Shape.Confinement
import SandpilePercolationBall.Shape.Limit
import SandpilePercolationBall.Continuum.LatticeCompactness

/-!
# Subsequential limits of the rescaled sandpile

This file carries out the compactness step of Section 1 of the source at the scale `l = R`,
`R = n^{1/d}`. Let `u n` be the odometer of the sandpile started from `n` grains at `o n`, with
`|o n| ≤ C R`, final heights `s` and scaled positions `X_x = (x - o n) / R`.

* By confinement the heights are carried by the sites with `|X_x| ≤ K`, and they are bounded by
  `2 d`. Compactness of rescaled lattice charges gives, along a subsequence of any sequence of
  masses, a weak limit `σ dX` with `0 ≤ σ ≤ 2 d`, supported in the closed ball of radius `K`, and
  of mass one by conservation of grains (`IsGoodEnvironment.exists_isHeightLimit`).
* Along such a subsequence the rescaled odometer converges
  (`IsGoodEnvironment.isHeightLimit_of_tendsto`). By the scaled Green representation,
  `R^{-2} u(x) - R^{d-2} g_R(x, o) + (Γ ⋆ σ)(X_x) = (Γ ⋆ σ)(X_x) - R^{-2} ∑_y g_R(x, y) s(y)`.
  On bounded scaled sets this tends to zero by the convergence of scaled Green potentials. Far
  away, `u = 0` by confinement, the pole term is within `o(1)` of `Γ(|X_x|)` by the far-field
  bound (`HasGreenAsymptotics.eventually_abs_scale_rpow_mul_shiftedGreen_sub_le`), and
  `Γ ⋆ σ - Γ → 0` at infinity since `∫ σ = 1`. The convergence to the candidate profile
  `U = Γ - Γ ⋆ σ` on compact sets avoiding the origin follows with the far-field bound once more.

## Main statements

* `HasGreenAsymptotics.eventually_abs_scale_rpow_mul_shiftedGreen_sub_le`: the pole term
  converges to `Γ(|X_x|)` uniformly on `|X_x| ≥ δ`.
* `IsGoodEnvironment.isHeightLimit_of_tendsto`: weak convergence of the heights gives the
  convergence of the odometer.
* `IsGoodEnvironment.exists_isHeightLimit`: existence of subsequential limits.
-/

open MeasureTheory Filter Topology Metric
open scoped BoundedContinuousFunction

namespace SandpileBall

variable {d : ℕ}

/-! ### The pole term away from the source -/

/-- **The pole term converges to the fundamental solution away from the source.** For `d ≥ 2`
and `C ≥ 0`, let `z j` be sources in the infinite cluster (eventually) and `N j → ∞` masses
such that the thresholds satisfy `T(z j) ≤ η R_j` eventually for every `η > 0`,
`R_j = (N j)^{1/d}`. Then for all `δ, ε > 0`, eventually in `j`, every site `x` of the infinite
cluster with `|X_x| ≥ δ` has `|R_j^{d-2} g_{R_j}(x, z j) - Γ(|X_x|)| ≤ ε`. -/
theorem HasGreenAsymptotics.eventually_abs_scale_rpow_mul_shiftedGreen_sub_le (hd : 2 ≤ d)
    {a C : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ} (hC : 0 ≤ C)
    (h : HasGreenAsymptotics d a C ω g T) {z : ℕ → Site d} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hz : ∀ᶠ j in atTop, z j ∈ infiniteCluster ω)
    (hT : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, T (z j) ≤ η * scale d (N j)) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω, δ ≤ ‖scaledPosition d (z j) (N j) x‖ →
      |scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g x (z j) -
        fundamentalSolution d a ‖scaledPosition d (z j) (N j) x‖| ≤ ε := by
  have hR : Tendsto (fun j => scale d (N j)) atTop atTop :=
    (tendsto_scale_atTop (by omega)).comp hN
  have hlim : Tendsto (fun j => C * (δ ^ (2 - (d : ℝ)) *
      (δ * scale d (N j)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (hR.const_mul_atTop hδ)).const_mul (C * δ ^ (2 - (d : ℝ)))
    rw [mul_zero] at this
    exact this.congr fun j => by rw [Function.comp_apply, mul_assoc]
  filter_upwards [hz, hT δ hδ, hlim.eventually (ge_mem_nhds hε),
    hN.eventually (eventually_gt_atTop 0)] with j hzj hTj hj hNj x hx hδx
  have hdist : δ * scale d (N j) ≤ dist (toEuclidean x) (toEuclidean (z j)) := by
    have h' := hδx
    rwa [norm_scaledPosition, le_div_iff₀ (scale_pos d hNj)] at h'
  exact (h.abs_scale_rpow_mul_shiftedGreen_sub_le_of_le_norm hd hC hzj hx (hTj.trans hdist) hδ
    hNj hδx).trans hj

/-! ### The Green representation at the scale `R` -/

section Representation

variable {ω : Config d} {o : Site d} {n : ℕ} {u : Site d → ℕ} {a : ℝ}
  {g : Site d → Site d → ℝ}

/-- **The odometer minus the pole term.** For `d ≥ 2`, `n ≥ 1` grains at a source in the infinite
cluster and `R = n^{1/d}`, at every site `x` of the infinite cluster,
`R^{-2} u(x) - R^{d-2} g_R(x, o) = -R^{-2} ∑_y g_R(x, y) s(y)`. -/
theorem IsOdometer.natCast_div_scale_sq_sub_eq (hd : 2 ≤ d)
    (hg : IsNormalizedGreenFunction d a ω g) (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) (hn : 0 < n) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    (u x : ℝ) / scale d n ^ 2 - scale d n ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d n) g x o =
      -((scale d n)⁻¹ ^ 2 *
        ∑ᶠ y, shiftedGreen d a (scale d n) g x y * heights ω o n u y) := by
  have hR := scale_pos d hn
  have e : (n : ℝ) = scale d n ^ (d - 2) * scale d n ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hd, scale_pow (by omega)]
  rw [hu.natCast_eq hd hg ho (scale d n) hx, e, rpow_natCast_sub_two hd, inv_pow]
  field_simp
  ring

/-- Conservation of grains, as a real sum: the final heights add up to `n`. -/
theorem IsOdometer.finsum_heights_real (hu : IsOdometer ω o n u) :
    ∑ᶠ y, (heights ω o n u y : ℝ) = n := by
  set S := hu.finite_support_heights.toFinset
  have hsS : ∀ y ∉ S, heights ω o n u y = 0 := fun y hy => by
    by_contra h
    exact hy ((Set.Finite.mem_toFinset _).2 h)
  rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => by
    by_contra h
    exact hy (by simp [hsS y h]), ← Int.cast_sum, hu.sum_heights hsS, Int.cast_natCast]

/-- The scaled pairing of the final heights at the center `o` and the scale `R = n^{1/d}` is
`n⁻¹ ∑_{x ∈ V} s(x) φ(X_x)`, for a source in the infinite cluster and `d ≥ 1`. -/
theorem IsOdometer.scaledPairing_eq (hd : d ≠ 0) (hu : IsOdometer ω o n u)
    (ho : o ∈ infiniteCluster ω) (φ : Space d → ℝ) :
    scaledPairing (scale d n) o (fun y => (heights ω o n u y : ℝ)) φ =
      (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n u x : ℝ) * φ (scaledPosition d o n x) := by
  rw [scaledPairing, zpow_neg, zpow_natCast, scale_pow hd,
    hu.finsum_mem_infiniteCluster_heights_mul ho]
  rfl

end Representation

/-! ### Convergence of the odometer along a weak limit of the heights -/

/-- **Convergence of the odometer along a weak limit of the heights.** Let `d ≥ 2`, `κ > 0`,
`θ(p) > 0`, `a = θ(p) κ`, and let `ω` be a good environment. Let `u n` be the odometer of the
sandpile started from `n` grains at `o n`, where eventually `o n` lies in the infinite cluster
and `|o n| ≤ C R`, and suppose that the set `{w > 0}` is confined to `|X_x| ≤ K` for large `n`.
Let `N j → ∞` be masses along which the rescaled heights converge weakly to a bounded measurable
density `σ` with compact support and `∫ σ = 1`. Then `IsHeightLimit d a ω o u N σ`. -/
theorem IsGoodEnvironment.isHeightLimit_of_tendsto (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    {K : ℝ} (hK : ∀ᶠ n in atTop, ∀ x,
      0 < (u n x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o n) n (u n) x →
        ‖scaledPosition d (o n) n x‖ ≤ K)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {σ : Space d → ℝ} (hσ : Measurable σ)
    (hσb : ∃ M, ∀ X, |σ X| ≤ M) (hσc : HasCompactSupport σ) (hσ₁ : ∫ X, σ X = 1)
    (hweak : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun j => (N j : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
          (heights ω (o (N j)) (N j) (u (N j)) x : ℝ) *
            φ (scaledPosition d (o (N j)) (N j) x))
        atTop (𝓝 (∫ X, φ X * σ X))) :
    IsHeightLimit d (homogenizedConductivity d p κ) ω o u N σ := by
  classical
  set a := homogenizedConductivity d p κ
  have ha : 0 < a := mul_pos hθ hκ
  have hd₀ : d ≠ 0 := by omega
  obtain ⟨CG, C₁, hCG, -, TG, -, hTG, ⟨g₀, hg₀⟩, hasym⟩ := hω.green
  have ho : ∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n := hseq.mono fun n h => h.2.1
  -- the good masses, where all the hypotheses hold
  set G : ℕ → Prop := fun j => o (N j) ∈ infiniteCluster ω ∧
    IsOdometer ω (o (N j)) (N j) (u (N j)) ∧ 0 < N j ∧ ∀ x,
      0 < (u (N j) x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o (N j)) (N j) (u (N j)) x →
        ‖scaledPosition d (o (N j)) (N j) x‖ ≤ K
  have hG : ∀ᶠ j in atTop, G j := by
    filter_upwards [hN.eventually (hseq.and (hK.and (eventually_gt_atTop 0)))] with j h
    exact ⟨h.1.1, h.1.2.2, h.2.2, h.2.1⟩
  -- the thresholds at the sources
  have hTo : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, TG (o (N j)) ≤ η * scale d (N j) := fun η hη =>
    hN.eventually ((eventually_threshold_source_le_scale_rpow hd hTG ho
      (by norm_num : (0 : ℝ) < 1 / 2)).and (eventually_scale_rpow_le_mul hd₀
        (by norm_num : (1 / 2 : ℝ) < 1) hη) |>.mono fun n h => h.1.trans h.2)
  have hoV : ∀ᶠ j in atTop, o (N j) ∈ infiniteCluster ω := hG.mono fun j h => h.1
  -- the charges, cut off at the bad masses
  set f : ℕ → Site d → ℝ := fun j y =>
    if G j then (heights ω (o (N j)) (N j) (u (N j)) y : ℝ) else 0 with hf_def
  set l : ℕ → ℝ := fun j => scale d (N j) with hl_def
  have hl : Tendsto l atTop atTop := (tendsto_scale_atTop hd₀).comp hN
  have hfM : ∀ j y, |f j y| ≤ 2 * d := fun j y => by
    by_cases hj : G j
    · simp only [hf_def, hj, ↓reduceIte]
      exact hj.2.1.abs_heights_le hj.1 y
    · simp only [hf_def, hj, ↓reduceIte, abs_zero]
      positivity
  have hfsupp : ∀ j y, f j y ≠ 0 → y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean (o (N j))) ≤ K * l j := fun j y hy => by
    by_cases hj : G j
    · have hs : heights ω (o (N j)) (N j) (u (N j)) y ≠ 0 := fun h => hy (by simp [hf_def, h])
      refine ⟨hj.2.1.mem_infiniteCluster_of_heights_ne_zero hj.1 hs, ?_⟩
      have h := hj.2.2.2 y (hj.2.1.pos_of_heights_ne_zero hs)
      rwa [norm_scaledPosition, div_le_iff₀ (scale_pos d hj.2.2.1)] at h
    · exact absurd (by simp [hf_def, hj]) hy
  have hfT : ∀ᶠ j in atTop, ∀ y, f j y ≠ 0 → TG y ≤ l j ^ (1 / (2 * d) : ℝ) := by
    filter_upwards [hN.eventually (eventually_threshold_le_scale_rpow hd hTG ho K
      (μ := 1 / (2 * d)) (by positivity))] with j hj y hy
    exact hj y (hfsupp j y hy).2
  have hμ : (1 / (2 * d) : ℝ) < 1 / d := by
    have : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd₀
    rw [div_lt_div_iff₀ (by positivity) this]
    linarith
  have hfweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun j => (l j)⁻¹ ^ d *
        ∑ᶠ y, f j y * φ ((l j)⁻¹ • (toEuclidean y - toEuclidean (o (N j)))))
        atTop (𝓝 (∫ Y, φ Y * σ Y)) := by
    intro φ hφ hφc
    obtain ⟨B, hB⟩ := hφ.bounded_above_of_compact_support hφc
    refine (hweak (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ B hB)).congr' ?_
    filter_upwards [hG] with j hj
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, hf_def, hj, ↓reduceIte, hl_def]
    rw [inv_pow, scale_pow hd₀, hj.2.1.finsum_mem_infiniteCluster_heights_mul hj.1]
    rfl
  -- the second conjunct
  have h₂ : ∀ g : Site d → Site d → ℝ, IsNormalizedGreenFunction d a ω g →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x ∈ infiniteCluster ω,
        |(u (N j) x : ℝ) / scale d (N j) ^ 2 -
            scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g x (o (N j)) +
          newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x)| < ε := by
    intro g hg ε hε
    have hasym' : HasGreenAsymptotics d a CG ω g TG := hasym g hg
    -- the Newtonian potential is close to `Γ` far away
    have hfarσ := tendsto_newtonPotential_sub hd ha hσ hσb hσc
    rw [hσ₁] at hfarσ
    have hev := hfarσ.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < ε / 4))
    rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap,
      eventually_atTop] at hev
    obtain ⟨r, hr⟩ := hev
    set K' := max (max K 1) r
    have hK'₁ : 1 ≤ K' := (le_max_right _ _).trans (le_max_left _ _)
    have hKK' : K ≤ K' := (le_max_left _ _).trans (le_max_left _ _)
    have hPL := eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow hd ha hg hasym' hl
      hμ hfM hfsupp hfT hσ hσb hσc hfweak K' (ε := ε / 2) (by positivity)
    have hpole := hasym'.eventually_abs_scale_rpow_mul_shiftedGreen_sub_le hd hCG.le hN hoV hTo
      (δ := K') (by linarith) (by positivity : 0 < ε / 4)
    filter_upwards [hG, hPL, hpole] with j hj hjPL hjpole x hx
    have hR := scale_pos d hj.2.2.1
    rw [hj.2.1.natCast_div_scale_sq_sub_eq hd hg hj.1 hj.2.2.1 hx]
    by_cases hxK : ‖scaledPosition d (o (N j)) (N j) x‖ ≤ K'
    · have hdist : dist (toEuclidean x) (toEuclidean (o (N j))) ≤ K' * l j := by
        rwa [norm_scaledPosition, div_le_iff₀ hR] at hxK
      have h := hjPL x hx hdist
      simp only [hf_def, hj, ↓reduceIte, hl_def] at h
      rw [abs_sub_comm] at h
      calc |-((scale d (N j))⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (scale d (N j)) g x y *
              (heights ω (o (N j)) (N j) (u (N j)) y : ℝ)) +
            newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x)|
          = |newtonPotential d a σ ((scale d (N j))⁻¹ • (toEuclidean x - toEuclidean (o (N j))))
              - (scale d (N j))⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (scale d (N j)) g x y *
                (heights ω (o (N j)) (N j) (u (N j)) y : ℝ)| := by
            rw [neg_add_eq_sub]
            rfl
        _ ≤ ε / 2 := h
        _ < ε := by linarith
    · push Not at hxK
      -- far away, `u = 0` by confinement
      have hu0 : (u (N j) x : ℝ) = 0 := by
        by_contra hne
        have hpos : 0 < u (N j) x := Nat.pos_of_ne_zero (by exact_mod_cast hne)
        have := hj.2.2.2 x (hj.2.1.pos_of_pos hpos)
        linarith
      rw [← hj.2.1.natCast_div_scale_sq_sub_eq hd hg hj.1 hj.2.2.1 hx, hu0, zero_div, zero_sub]
      have h₁ := hjpole x hx hxK.le
      have h₂ := hr _ ((le_max_right _ _).trans hxK.le) (scaledPosition d (o (N j)) (N j) x) rfl
      rw [Real.dist_eq, sub_zero, one_mul] at h₂
      have e : -(scale d (N j) ^ ((d : ℝ) - 2) *
            shiftedGreen d a (scale d (N j)) g x (o (N j))) +
          newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x) =
          (newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x) -
            fundamentalSolution d a ‖scaledPosition d (o (N j)) (N j) x‖) -
          (scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g x (o (N j)) -
            fundamentalSolution d a ‖scaledPosition d (o (N j)) (N j) x‖) := by ring
      rw [e]
      exact (abs_sub _ _).trans_lt (by linarith)
  refine ⟨hweak, h₂, fun S hS hS0 ε hε => ?_⟩
  -- the third conjunct
  obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 (hS.isClosed.isOpen_compl.mem_nhds hS0)
  have hpole := (hasym g₀ hg₀).eventually_abs_scale_rpow_mul_shiftedGreen_sub_le hd hCG.le hN hoV
    hTo hδ (by positivity : 0 < ε / 2)
  filter_upwards [h₂ g₀ hg₀ (ε / 2) (by positivity), hpole] with j hj₂ hjpole x hx hxS
  have hδx : δ ≤ ‖scaledPosition d (o (N j)) (N j) x‖ := by
    by_contra h
    push Not at h
    exact hδS (mem_ball_zero_iff.2 h) hxS
  have h₁ := hj₂ x hx
  have h₃ := hjpole x hx hδx
  have e : (u (N j) x : ℝ) / scale d (N j) ^ 2 -
      candidateProfile d a σ (scaledPosition d (o (N j)) (N j) x) =
      ((u (N j) x : ℝ) / scale d (N j) ^ 2 -
          scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g₀ x (o (N j)) +
        newtonPotential d a σ (scaledPosition d (o (N j)) (N j) x)) +
      (scale d (N j) ^ ((d : ℝ) - 2) * shiftedGreen d a (scale d (N j)) g₀ x (o (N j)) -
        fundamentalSolution d a ‖scaledPosition d (o (N j)) (N j) x‖) := by
    rw [candidateProfile]
    ring
  rw [e]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-! ### Existence of subsequential limits -/

/-- **Subsequential limits of the rescaled sandpile.** Let `d ≥ 2`, `κ > 0`, `θ(p) > 0`, and let
`ω` be a good environment. Let `u n` be the odometer of the sandpile started from `n` grains at
`o n`, where eventually `o n` lies in the infinite cluster and `|o n| ≤ C R`, `R = n^{1/d}`.
Then every strictly increasing sequence of masses `ψ` has a further subsequence `ψ ∘ ψ'` along
which the rescaled heights converge weakly to a measurable density `σ` with `0 ≤ σ ≤ 2 d`,
compact support and `∫ σ = 1`, and `IsHeightLimit d a ω o u (ψ ∘ ψ') σ` holds, `a = θ(p) κ`. -/
theorem IsGoodEnvironment.exists_isHeightLimit (hd : 2 ≤ d) {p : unitInterval} {κ lam : ℝ}
    (hκ : 0 < κ) (hθ : 0 < percolationProbability d p) {ω : Config d}
    (hω : IsGoodEnvironment d p κ lam ω) {o : ℕ → Site d} {u : ℕ → Site d → ℕ} {C : ℝ}
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ X, 0 ≤ σ X) ∧
      (∀ X, σ X ≤ 2 * d) ∧ HasCompactSupport σ ∧ ∫ X, σ X = 1 ∧
      IsHeightLimit d (homogenizedConductivity d p κ) ω o u (ψ ∘ ψ') σ := by
  have hd₀ : d ≠ 0 := by omega
  obtain ⟨K, hK⟩ := hω.confinement hd hκ hθ hseq
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hseq.and (hK.and (eventually_gt_atTop 0)))
  -- the shifted sequence `χ`, along which all the hypotheses hold
  set χ : ℕ → ℕ := fun k => ψ (k + n₀)
  have hχ : StrictMono χ := hψ.comp (strictMono_id.add_const n₀)
  have hP : ∀ k, (o (χ k) ∈ infiniteCluster ω ∧
      ‖toEuclidean (o (χ k))‖ ≤ C * scale d (χ k) ∧ IsOdometer ω (o (χ k)) (χ k) (u (χ k))) ∧
      (∀ x, 0 < (u (χ k) x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω (o (χ k)) (χ k) (u (χ k)) x →
        ‖scaledPosition d (o (χ k)) (χ k) x‖ ≤ K) ∧ 0 < χ k := fun k =>
    hn₀ (χ k) ((Nat.le_add_left n₀ k).trans (hψ.id_le (k + n₀)))
  set l : ℕ → ℝ := fun k => scale d (χ k)
  set f : ℕ → Site d → ℝ := fun k y => (heights ω (o (χ k)) (χ k) (u (χ k)) y : ℝ) with hf_def
  have hl : Tendsto l atTop atTop := (tendsto_scale_atTop hd₀).comp hχ.tendsto_atTop
  have hf₀ : ∀ k y, 0 ≤ f k y := fun k y => Int.cast_nonneg ((hP k).1.2.2.heights_nonneg y)
  have hfM : ∀ k y, f k y ≤ 2 * d := fun k y => (hP k).1.2.2.heights_le_two_mul (hP k).1.1 y
  have hf : ∀ k, Function.support (f k) ⊆
      {y | dist (toEuclidean y) (toEuclidean (o (χ k))) ≤ K * l k} := fun k y hy => by
    have hs : heights ω (o (χ k)) (χ k) (u (χ k)) y ≠ 0 := fun h => hy (by simp [hf_def, h])
    have h := (hP k).2.1 y ((hP k).1.2.2.pos_of_heights_ne_zero hs)
    rwa [norm_scaledPosition, div_le_iff₀ (scale_pos d (hP k).2.2)] at h
  obtain ⟨ψ'', hψ'', σ, hσm, hσ₀, hσM, hσK, hσlim⟩ := exists_subseq_tendsto_scaledPairing l hl
    (fun k => o (χ k)) K (2 * d) f hf₀ hfM hf
  have hσc : HasCompactSupport σ := HasCompactSupport.intro (isCompact_closedBall 0 K) hσK
  have hpair : ∀ k (φ : Space d → ℝ), scaledPairing (l k) (o (χ k)) (f k) φ =
      (χ k : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω (o (χ k)) (χ k) (u (χ k)) x : ℝ) * φ (scaledPosition d (o (χ k)) (χ k) x) :=
    fun k φ => (hP k).1.2.2.scaledPairing_eq hd₀ (hP k).1.1 φ
  have hm : Tendsto (fun k => scaledPairing (l k) (o (χ k)) (f k) fun _ => 1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun k => ?_
    have h₁ := (hP k).1.2.2.finsum_mem_infiniteCluster_heights_mul (hP k).1.1 fun _ => 1
    simp only [mul_one] at h₁
    rw [hpair]
    simp only [mul_one]
    rw [h₁, (hP k).1.2.2.finsum_heights_real, inv_mul_cancel₀ (by exact_mod_cast (hP k).2.2.ne')]
  have hσ₁ : ∫ X, σ X = 1 :=
    integral_eq_of_tendsto_scaledPairing_one (l := l) (z := fun k => o (χ k)) (f := f) hψ''
      hσlim hm
  refine ⟨fun j => ψ'' j + n₀, hψ''.add_const n₀, σ, hσm, hσ₀, hσM, hσc, hσ₁, ?_⟩
  refine hω.isHeightLimit_of_tendsto hd hκ hθ hseq hK (hψ.comp (hψ''.add_const n₀)).tendsto_atTop
    hσm ⟨2 * d, fun X => abs_le.2 ⟨by linarith [hσ₀ X, (by positivity : (0 : ℝ) ≤ 2 * d)],
      hσM X⟩⟩ hσc hσ₁ fun φ => ?_
  exact (hσlim φ).congr fun j => hpair (ψ'' j) φ

end SandpileBall
