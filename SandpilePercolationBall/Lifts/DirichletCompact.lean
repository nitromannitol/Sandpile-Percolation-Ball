import SandpilePercolationBall.Lifts.DirichletCompactAscoli
import SandpilePercolationBall.Lifts.DirichletCompactEquicont
import SandpilePercolationBall.Continuum.LatticeCompactness

/-!
# Subsequential compactness of scaled Dirichlet solutions on balls

Let `V` be the infinite cluster of a configuration `ω` satisfying the Green function input with
conductivity `a > 0` and the density input with density `θ > 0` (no other property of `ω` is
used). Let `R_k → ∞` and `D_k = clusterBall ω 0 R_k`, and let `u_k` be functions with bounded
forcing `|L u_k| ≤ M` on `D_k` and exterior values `o(R_k²)` on the exit sets of `D_k`. Then a
subsequence of the scaled functions `u_k(x) / R_k²` converges, uniformly over
`x ∈ D_k ∪ exitSet D_k`, to `W(x / R_k)`, where `W` is continuous on `ℝ^d` and vanishes outside
the open unit ball (`exists_subseq_abs_sub_le_of_dirichlet`,
`exists_subseq_tendsto_dirichlet`).

The compactness is uniform over the charges. In contrapositive form: for every `ε > 0` there are
`δ > 0` and `m₀` such that for every radius `m ≥ m₀` and every `u` with `|L u| ≤ M` on
`D = clusterBall ω 0 m` and `|u| ≤ B` on its exit set, `|u(x) - u(y)| ≤ ε m²` for all
`x, y ∈ D ∪ exitSet D` with `|x - y| ≤ δ m` (`exists_modulus_dirichlet`).

## Proof

* The truncated forcings `L u_k 1_{D_k}` are bounded charges carried by the scaled unit ball;
  along a subsequence they converge weakly to a bounded density `σ`
  (`exists_subseq_tendsto_scaledPairing_of_abs_le`).
* Along this subsequence the `u_k` are `O(R_k²)` (torsion barrier) and asymptotically
  equicontinuous at scale `R_k` (`exists_eventually_abs_sub_le_of_tendsto_ballForcing`: the Green
  part of `u_k` converges to the Newtonian potential of `σ`, the harmonic remainder is
  equicontinuous in the interior, and `u_k` is small near the sphere).
* The asymptotic Arzelà–Ascoli theorem (`exists_subseq_tendsto_of_eventually_equicontinuous`),
  applied on the closed unit ball to the scaled values at the scaled positions `x / R_k`, which
  become dense in the closed unit ball, gives a further subsequence and a limit `W₀`, uniformly
  continuous on the closed unit ball.
* `W₀` vanishes on the unit sphere because `u_k / R_k²` is uniformly small near the sphere; so
  `W(X) = W₀(X / max(1, |X|))` is continuous, agrees with `W₀` on the closed unit ball and
  vanishes outside the open unit ball. At the exit sites `|x| ≥ R_k`, so `W(x / R_k) = 0`, and
  `u_k(x) = o(R_k²)` there.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### Auxiliary facts -/

/-- The radial retraction `X ↦ X / max(1, |X|)` onto the closed unit ball. -/
private lemma continuous_inv_max_smul :
    Continuous fun X : Space d => (max 1 ‖X‖)⁻¹ • X :=
  ((continuous_const.max continuous_norm).inv₀ fun X =>
    (zero_lt_one.trans_le (le_max_left 1 ‖X‖)).ne').smul continuous_id

private lemma norm_inv_max_smul (X : Space d) : ‖(max 1 ‖X‖)⁻¹ • X‖ = ‖X‖ / max 1 ‖X‖ := by
  have h : 0 < max 1 ‖X‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_eq_div]

private lemma inv_max_smul_mem_closedBall (X : Space d) :
    (max 1 ‖X‖)⁻¹ • X ∈ closedBall (0 : Space d) 1 := by
  have h : 0 < max 1 ‖X‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, norm_inv_max_smul, div_le_one h]
  exact le_max_right _ _

private lemma inv_max_smul_of_norm_le {X : Space d} (hX : ‖X‖ ≤ 1) :
    (max 1 ‖X‖)⁻¹ • X = X := by
  rw [max_eq_left hX, inv_one, one_smul]

private lemma norm_inv_max_smul_of_one_le {X : Space d} (hX : 1 ≤ ‖X‖) :
    ‖(max 1 ‖X‖)⁻¹ • X‖ = 1 := by
  rw [norm_inv_max_smul, max_eq_right hX, div_self (zero_lt_one.trans_le hX).ne']

/-- Norm of a rescaled site. -/
private lemma norm_inv_smul_toEuclidean {R : ℝ} (hR : 0 < R) (x : Site d) :
    ‖R⁻¹ • toEuclidean x‖ = ‖toEuclidean x‖ / R := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]

/-- Distance of two rescaled sites. -/
private lemma dist_inv_smul_toEuclidean {R : ℝ} (hR : 0 < R) (x y : Site d) :
    dist (R⁻¹ • toEuclidean x) (R⁻¹ • toEuclidean y) = dist (toEuclidean x) (toEuclidean y) / R :=
  by rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_eq_div]

/-- Under the density input, the rescaled sites `x / R_k` of the balls `clusterBall ω 0 R_k`
become dense in the closed unit ball. -/
theorem HasDensityInput.eventually_exists_mem_clusterBall {θ : ℝ} (hθ : 0 < θ)
    (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ X ∈ closedBall (0 : Space d) 1,
      ∃ x ∈ clusterBall ω 0 (R k), dist ((R k)⁻¹ • toEuclidean x) X < δ := by
  set t : ℝ := min δ 1 / 2 with ht_def
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ 1 / 2 := by rw [ht_def]; linarith [min_le_right δ 1]
  have htδ : 2 * t ≤ δ := by rw [ht_def]; linarith [min_le_left δ 1]
  filter_upwards [hdens.eventually_exists_mem_ball hθ hR 1 ht, hR.eventually_gt_atTop 0] with
    k hk hR₀ X hX
  rw [mem_closedBall_zero_iff] at hX
  have hY : ‖(1 - t) • X‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg X]
  obtain ⟨x, hxV, hxY⟩ := hk _ hY
  have hYn : ‖(1 - t) • X‖ ≤ 1 - t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg X]
  refine ⟨x, mem_clusterBall.2 ⟨hxV, ?_⟩, ?_⟩
  · rw [toEuclidean_zero, dist_zero_right]
    have h₁ := norm_le_norm_add_norm_sub' ((R k)⁻¹ • toEuclidean x) ((1 - t) • X)
    rw [norm_inv_smul_toEuclidean hR₀, div_le_iff₀ hR₀] at h₁
    have h₂ : (‖(1 - t) • X‖ + ‖(R k)⁻¹ • toEuclidean x - (1 - t) • X‖) * R k < 1 * R k :=
      mul_lt_mul_of_pos_right (by linarith) hR₀
    linarith
  · have h₁ := dist_triangle ((R k)⁻¹ • toEuclidean x) ((1 - t) • X) X
    have h₂ : dist ((1 - t) • X) X = t * ‖X‖ := by
      rw [dist_eq_norm, sub_smul, one_smul, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos ht]
    rw [← dist_eq_norm] at hxY
    have h₃ : t * ‖X‖ ≤ t := mul_le_of_le_one_right ht.le hX
    linarith

/-! ### Subsequential uniform limits -/

/-- **Subsequential uniform limits of scaled Dirichlet solutions on balls.** Let `d ≥ 2`, let the
Green function input hold with conductivity `a > 0` and the density input with density `θ > 0`.
Let `R_k → ∞`, `D_k = clusterBall ω 0 R_k`, and let `u_k` satisfy eventually `|L u_k| ≤ M` on
`D_k`, with exterior values `o(R_k²)` on the exit sets of `D_k`. Then there are a subsequence `φ`
and a continuous function `W` on `ℝ^d`, vanishing for `|X| ≥ 1`, such that
`u_{φ k}(x) / R_{φ k}² - W(x / R_{φ k}) → 0` uniformly over `x ∈ D_{φ k} ∪ exitSet D_{φ k}`. -/
theorem exists_subseq_abs_sub_le_of_dirichlet (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {M : ℝ} {u : ℕ → Site d → ℝ}
    (hL : ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R k)),
      |u k x| ≤ ε * R k ^ 2) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Space d → ℝ, Continuous W ∧ (∀ X, 1 ≤ ‖X‖ → W X = 0) ∧
      ∀ ε > 0, ∀ᶠ k in atTop,
        ∀ x ∈ clusterBall ω 0 (R (φ k)) ∪ exitSet ω (clusterBall ω 0 (R (φ k))),
          |u (φ k) x / R (φ k) ^ 2 - W ((R (φ k))⁻¹ • toEuclidean x)| ≤ ε := by
  -- weak compactness of the forcings
  obtain ⟨ψ, hψ, σ, hσm, hσM, hσK, hσconv⟩ := exists_subseq_tendsto_scaledPairing_of_abs_le R hR
    (fun _ => 0) 1 (max M 0) (fun k => ballForcing ω M (R k) (u k))
    (fun _ _ => abs_ballForcing_le) (fun k y hy => by
      have h₁ := (mem_clusterBall.1 (mem_clusterBall_of_ballForcing_ne_zero hy)).2
      rw [Set.mem_ofPred_eq, one_mul]
      exact h₁.le)
  have hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ := ⟨max M 0, hσM⟩
  have hσc : HasCompactSupport σ :=
    HasCompactSupport.intro (isCompact_closedBall 0 1) fun Y hY => hσK Y hY
  -- the subsequence
  set R' : ℕ → ℝ := fun j => R (ψ j) with hR'_def
  set u' : ℕ → Site d → ℝ := fun j => u (ψ j) with hu'_def
  have hR' : Tendsto R' atTop atTop := hR.comp hψ.tendsto_atTop
  have hL' : ∀ᶠ j in atTop, ∀ x ∈ clusterBall ω 0 (R' j), |laplacian ω (u' j) x| ≤ M :=
    hψ.tendsto_atTop.eventually hL
  have hext' : ∀ ε > 0, ∀ᶠ j in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R' j)),
      |u' j x| ≤ ε * R' j ^ 2 := fun ε hε => hψ.tendsto_atTop.eventually (hext ε hε)
  have hweak' : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun j => (R' j)⁻¹ ^ d *
          ∑ᶠ y, ballForcing ω M (R' j) (u' j) y * φ ((R' j)⁻¹ • toEuclidean y))
        atTop (𝓝 (∫ Y, φ Y * σ Y)) := fun φ hφ hφc => by
    refine (tendsto_scaledPairing_of_hasCompactSupport (l := R) (z := fun _ => 0)
      (f := fun k => ballForcing ω M (R k) (u k)) (ψ := ψ) hσconv hφ hφc).congr fun j => ?_
    simp only [scaledPairing, toEuclidean_zero, sub_zero, zpow_neg, zpow_natCast, inv_pow,
      hR'_def, hu'_def]
  -- bounds and asymptotic equicontinuity along the subsequence
  obtain ⟨Cu, hCu⟩ := exists_eventually_abs_le_mul_sq hd ha hθ hgreen hdens hR' hL' hext'
  have hequi := fun ε (hε : 0 < ε) => exists_eventually_abs_sub_le_of_tendsto_ballForcing hd ha
    hθ hgreen hdens hR' hL' hext' hσm hσb hσc hweak' hε
  have hdenseK := fun δ (hδ : 0 < δ) =>
    HasDensityInput.eventually_exists_mem_clusterBall hθ hdens hR' hδ
  -- the asymptotic Arzelà–Ascoli theorem on the closed unit ball
  obtain ⟨φ₂, hφ₂, W₀, hW₀, hW₀conv⟩ := exists_subseq_tendsto_of_eventually_equicontinuous
    (isCompact_closedBall (0 : Space d) 1) (S := fun j => (clusterBall ω 0 (R' j) : Set (Site d)))
    (pos := fun j x => (R' j)⁻¹ • toEuclidean x) (f := fun j x => u' j x / R' j ^ 2) (B := Cu)
    (by
      filter_upwards [hR'.eventually_gt_atTop 0] with j hj x hx
      have h₁ := (mem_clusterBall.1 hx).2
      rw [toEuclidean_zero, dist_zero_right] at h₁
      rw [mem_closedBall_zero_iff, norm_inv_smul_toEuclidean hj, div_le_one hj]
      exact h₁.le)
    hdenseK
    (by
      filter_upwards [hCu, hR'.eventually_gt_atTop 0] with j hj hj₀ x hx
      rw [abs_div, abs_of_pos (by positivity : 0 < R' j ^ 2), div_le_iff₀ (by positivity)]
      exact hj x hx)
    (fun ε hε => by
      obtain ⟨δ, hδ, hδev⟩ := hequi ε hε
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [hδev, hR'.eventually_gt_atTop 0] with j hj hj₀ x hx y hy hxy
      rw [dist_inv_smul_toEuclidean hj₀, div_lt_iff₀ hj₀] at hxy
      rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < R' j ^ 2),
        div_le_iff₀ (by positivity)]
      exact hj x hx y hy hxy)
  have hφ₂t := hφ₂.tendsto_atTop
  -- the limit vanishes on the unit sphere
  have hW₀0 : ∀ X : Space d, ‖X‖ = 1 → W₀ X = 0 := by
    intro X hX
    have hXK : X ∈ closedBall (0 : Space d) 1 := mem_closedBall_zero_iff.2 hX.le
    have key : ∀ ε > 0, |W₀ X| ≤ 3 * ε := by
      intro ε hε
      obtain ⟨η, hη, -, hηev⟩ := exists_eventually_abs_le_of_le_norm hd ha hθ hgreen hdens hR'
        hL' hext' hε
      obtain ⟨δ₁, hδ₁, hW₀δ⟩ := Metric.uniformContinuousOn_iff.1 hW₀ ε hε
      obtain ⟨j, ⟨hj₁, hj₂⟩, hj₃, hj₄⟩ := (((hφ₂t.eventually hηev).and
        (hφ₂t.eventually (hdenseK (min δ₁ η) (lt_min hδ₁ hη)))).and
        ((hW₀conv ε hε).and (hφ₂t.eventually (hR'.eventually_gt_atTop 0)))).exists
      obtain ⟨x, hx, hxX⟩ := hj₂ X hXK
      set Y := (R' (φ₂ j))⁻¹ • toEuclidean x with hY_def
      have hYK : Y ∈ closedBall (0 : Space d) 1 := by
        have h₁ := (mem_clusterBall.1 hx).2
        rw [toEuclidean_zero, dist_zero_right] at h₁
        rw [mem_closedBall_zero_iff, hY_def, norm_inv_smul_toEuclidean hj₄, div_le_one hj₄]
        exact h₁.le
      have hYn : 1 - η ≤ ‖Y‖ := by
        have h₁ := norm_le_norm_add_norm_sub' X Y
        rw [← dist_eq_norm, dist_comm, hX] at h₁
        linarith [min_le_right δ₁ η]
      have hxn : (1 - η) * R' (φ₂ j) ≤ ‖toEuclidean x‖ := by
        rw [hY_def, norm_inv_smul_toEuclidean hj₄, le_div_iff₀ hj₄] at hYn
        exact hYn
      have h₁ := hj₁ x hx hxn
      have h₂ := hj₃ x hx
      have h₃ := hW₀δ Y hYK X hXK (hxX.trans_le (min_le_left _ _))
      rw [Real.dist_eq] at h₃
      have h₄ : |u' (φ₂ j) x / R' (φ₂ j) ^ 2| ≤ ε := by
        rw [abs_div, abs_of_pos (by positivity : 0 < R' (φ₂ j) ^ 2), div_le_iff₀ (by positivity)]
        exact h₁
      have t₁ := abs_sub_abs_le_abs_sub (W₀ X) (W₀ Y)
      have t₂ := abs_sub_abs_le_abs_sub (W₀ Y) (u' (φ₂ j) x / R' (φ₂ j) ^ 2)
      rw [abs_sub_comm] at t₂ h₃
      simp only [hY_def] at t₂ h₂
      linarith
    by_contra hne
    have hpos : 0 < |W₀ X| := abs_pos.2 hne
    have := key (|W₀ X| / 6) (by positivity)
    linarith
  -- the extended limit
  set W : Space d → ℝ := fun X => W₀ ((max 1 ‖X‖)⁻¹ • X) with hW_def
  have hWc : Continuous W :=
    hW₀.continuousOn.comp_continuous continuous_inv_max_smul inv_max_smul_mem_closedBall
  have hW1 : ∀ X : Space d, 1 ≤ ‖X‖ → W X = 0 := fun X hX =>
    hW₀0 _ (norm_inv_max_smul_of_one_le hX)
  refine ⟨fun k => ψ (φ₂ k), hψ.comp hφ₂, W, hWc, hW1, fun ε hε => ?_⟩
  filter_upwards [hW₀conv ε hε, hφ₂t.eventually (hext' ε hε),
    hφ₂t.eventually (hR'.eventually_gt_atTop 0)] with j hj hjext hj₀ x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · have h₁ := (mem_clusterBall.1 hx).2
    rw [toEuclidean_zero, dist_zero_right] at h₁
    have hxK : ‖(R' (φ₂ j))⁻¹ • toEuclidean x‖ ≤ 1 := by
      rw [norm_inv_smul_toEuclidean hj₀, div_le_one hj₀]
      exact h₁.le
    have e : W ((R (ψ (φ₂ j)))⁻¹ • toEuclidean x) = W₀ ((R' (φ₂ j))⁻¹ • toEuclidean x) := by
      simp only [hW_def, R']
      rw [inv_max_smul_of_norm_le hxK]
    rw [e]
    exact hj x hx
  · have h₁ := le_dist_of_mem_exitSet_clusterBall hx
    rw [toEuclidean_zero, dist_zero_right] at h₁
    have hxK : 1 ≤ ‖(R' (φ₂ j))⁻¹ • toEuclidean x‖ := by
      rw [norm_inv_smul_toEuclidean hj₀, le_div_iff₀ hj₀, one_mul]
      exact h₁
    have e : W ((R (ψ (φ₂ j)))⁻¹ • toEuclidean x) = 0 := hW1 _ hxK
    rw [e, sub_zero, abs_div, abs_of_pos (by positivity : 0 < R (ψ (φ₂ j)) ^ 2),
      div_le_iff₀ (by positivity)]
    exact hjext x hx

/-- **Subsequential uniform limits of scaled Dirichlet solutions on balls, integer radii and
bounded exterior values.** Let `d ≥ 2`, let the Green function input hold with conductivity
`a > 0` and the density input with density `θ > 0`. Let `m_k → ∞` be integer radii,
`D_k = clusterBall ω 0 m_k`, and let `u_k` satisfy `|L u_k| ≤ M` on `D_k` and `|u_k| ≤ B` on the
exit set of `D_k`. Then there are a subsequence `φ` and a continuous function `W` on `ℝ^d`,
vanishing for `|X| ≥ 1`, such that `u_{φ k}(x) / m_{φ k}² - W(x / m_{φ k}) → 0` uniformly over
`x ∈ D_{φ k} ∪ exitSet D_{φ k}`. -/
theorem exists_subseq_tendsto_dirichlet (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) {M B : ℝ} (u : ℕ → Site d → ℝ)
    (hL : ∀ k, ∀ x ∈ clusterBall ω 0 (m k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ k, ∀ x ∈ exitSet ω (clusterBall ω 0 (m k)), |u k x| ≤ B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : Space d → ℝ, Continuous W ∧ (∀ X, 1 ≤ ‖X‖ → W X = 0) ∧
      ∀ ε > 0, ∀ᶠ k in atTop,
        ∀ x ∈ clusterBall ω 0 (m (φ k)) ∪ exitSet ω (clusterBall ω 0 (m (φ k))),
          |u (φ k) x / (m (φ k) : ℝ) ^ 2 - W ((m (φ k) : ℝ)⁻¹ • toEuclidean x)| ≤ ε := by
  have hR : Tendsto (fun k => (m k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  refine exists_subseq_abs_sub_le_of_dirichlet hd ha hθ hgreen hdens hR
    (Eventually.of_forall hL) fun ε hε => ?_
  have hR2 : Tendsto (fun k => ε * (m k : ℝ) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hR).const_mul_atTop hε
  filter_upwards [hR2.eventually_ge_atTop B] with k hk x hx
  exact (hext k x hx).trans hk

/-- **Uniform modulus of continuity of scaled Dirichlet solutions on balls.** Let `d ≥ 2`, let the
Green function input hold with conductivity `a > 0` and the density input with density `θ > 0`,
and let `M, B` be fixed. For every `ε > 0` there are `δ > 0` and `m₀` such that, for every
radius `m ≥ m₀` and every `u` with `|L u| ≤ M` on `D = clusterBall ω 0 m` and `|u| ≤ B` on the
exit set of `D`, `|u(x) - u(y)| ≤ ε m²` for all `x, y ∈ D ∪ exitSet D` with `|x - y| ≤ δ m`. -/
theorem exists_modulus_dirichlet (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) (M B : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ u : Site d → ℝ,
      (∀ x ∈ clusterBall ω 0 m, |laplacian ω u x| ≤ M) →
      (∀ x ∈ exitSet ω (clusterBall ω 0 m), |u x| ≤ B) →
      ∀ x ∈ clusterBall ω 0 m ∪ exitSet ω (clusterBall ω 0 m),
      ∀ y ∈ clusterBall ω 0 m ∪ exitSet ω (clusterBall ω 0 m),
        dist (toEuclidean x) (toEuclidean y) ≤ δ * m → |u x - u y| ≤ ε * (m : ℝ) ^ 2 := by
  by_contra hcon
  push Not at hcon
  choose m hm u hL hext x hx y hy hxy hne using
    fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) (by positivity) k
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨φ, hφ, W, hWc, hW1, hconv⟩ :=
    exists_subseq_tendsto_dirichlet hd ha hθ hgreen hdens hmt u hL hext
  have hWu : UniformContinuous W := by
    refine HasCompactSupport.uniformContinuous_of_continuous ?_ hWc
    exact HasCompactSupport.intro (isCompact_closedBall 0 1) fun X hX =>
      hW1 X (le_of_lt (not_le.1 fun h => hX (mem_closedBall_zero_iff.2 h)))
  obtain ⟨δ', hδ', hWδ⟩ := Metric.uniformContinuous_iff.1 hWu (ε / 3) (by positivity)
  have hsmall : Tendsto (fun k => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  obtain ⟨k, hk₁, hk₂, hk₃⟩ := ((hconv (ε / 3) (by positivity)).and
    ((hsmall.eventually (gt_mem_nhds hδ')).and
      ((tendsto_natCast_atTop_atTop.comp (hmt.comp hφ.tendsto_atTop)).eventually_gt_atTop
        (0 : ℝ)))).exists
  set R : ℝ := (m (φ k) : ℝ) with hR_def
  have hR₀ : 0 < R := hk₃
  have h₁ := hk₁ (x (φ k)) (hx (φ k))
  have h₂ := hk₁ (y (φ k)) (hy (φ k))
  have hXY : dist (R⁻¹ • toEuclidean (x (φ k))) (R⁻¹ • toEuclidean (y (φ k))) < δ' := by
    rw [dist_inv_smul_toEuclidean hR₀, div_lt_iff₀ hR₀]
    have h₃ := hxy (φ k)
    have h₄ : 1 / ((φ k : ℝ) + 1) * R < δ' * R := mul_lt_mul_of_pos_right hk₂ hR₀
    linarith
  have h₃ := hWδ hXY
  rw [Real.dist_eq] at h₃
  have h₄ : |u (φ k) (x (φ k)) / R ^ 2 - u (φ k) (y (φ k)) / R ^ 2| < ε := by
    have t₁ := abs_sub_le (u (φ k) (x (φ k)) / R ^ 2) (W (R⁻¹ • toEuclidean (x (φ k))))
      (u (φ k) (y (φ k)) / R ^ 2)
    have t₂ := abs_sub_le (W (R⁻¹ • toEuclidean (x (φ k)))) (W (R⁻¹ • toEuclidean (y (φ k))))
      (u (φ k) (y (φ k)) / R ^ 2)
    rw [abs_sub_comm (W (R⁻¹ • toEuclidean (y (φ k))))] at t₂
    linarith
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < R ^ 2), div_lt_iff₀ (by positivity)]
    at h₄
  have h₅ := hne (φ k)
  linarith

end SandpileBall
