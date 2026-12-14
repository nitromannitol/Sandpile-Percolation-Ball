import SandpilePercolationBall.Lifts.DirichletCompactBarrier
import SandpilePercolationBall.Lifts.DirichletCompactHarmonic
import SandpilePercolationBall.Lifts.ForcingLimitHarmonic
import SandpilePercolationBall.Lifts.ForcingLimitGreen

/-!
# Asymptotic equicontinuity of Dirichlet solutions on large balls

Let `V` be the infinite cluster of a configuration `ω` satisfying the Green function input with
conductivity `a > 0` and the density input with density `θ > 0`, let `R_k → ∞` and
`D_k = clusterBall ω 0 R_k`. Let `u_k` satisfy `|L u_k| ≤ M` on `D_k`, with exterior values
`o(R_k²)` on the exit sets of `D_k`. Suppose that the scaled forcings
`R_k^{-d} ∑_{y ∈ D_k} L u_k(y) δ_{y / R_k}` converge weakly to a bounded density `σ` with compact
support. Then the `u_k` are asymptotically equicontinuous at scale `R_k`: for every `ε > 0` there
is `δ > 0` such that, for all large `k`, `|u_k(x) - u_k(y)| ≤ ε R_k²` whenever `x, y ∈ D_k` and
`|x - y| < δ R_k` (`exists_eventually_abs_sub_le_of_tendsto_ballForcing`).

## Proof

Split `u_k = P_k + h_k`, where `P_k = ∑_{y ∈ D_k} g_{R_k}(·, y) L u_k(y)` is the Green potential of
the forcing on `D_k` (`ballPotential`; the forcing is truncated at level `M`, `ballForcing`), so
that `h_k` is harmonic on `D_k`.

* By the convergence of scaled Green potentials of weakly convergent bounded charges,
  `P_k(x) / R_k² → N[σ](x / R_k)` uniformly on `|x| ≤ 2 R_k`, where the Newtonian potential
  `N[σ]` is continuous, hence uniformly continuous on the ball of radius `2`. So the `P_k` are
  asymptotically equicontinuous on `D_k` and `O(R_k²)` there.
* The torsion barrier gives `u_k = O(R_k²)` on `D_k`, and `|u_k| ≤ ε R_k² / 2` at the sites with
  `|x| ≥ (1 - η₀) R_k`, for some `η₀ > 0`. Hence `h_k = O(R_k²)` on `D_k`.
* At sites `x` with `|x| < (1 - η) R_k`, `η = η₀ / 2`, the function `h_k` is harmonic on the
  cluster ball of radius `s = η R_k` about `x`, so the interior oscillation estimate
  `exists_abs_sub_le_of_harmonic` gives
  `|h_k(x) - h_k(y)| ≤ C R_k² (|x - y| / s + s^{-1/2})` for `|x - y| < s / 8`.
* If `x` or `y` lies within `η R_k` of the sphere and `|x - y| < η R_k`, both lie within `η₀ R_k`
  of the sphere, where both values of `u_k` are at most `ε R_k² / 2`.
-/

open MeasureTheory Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-! ### The forcing on a ball and its Green potential -/

open Classical in
/-- The forcing `L u` on the ball `clusterBall ω 0 R`, truncated to zero where `|L u| > M`. -/
noncomputable def ballForcing (ω : Config d) (M R : ℝ) (u : Site d → ℝ) (y : Site d) : ℝ :=
  if y ∈ clusterBall ω 0 R ∧ |laplacian ω u y| ≤ M then laplacian ω u y else 0

/-- The Green potential `∑_y g_R(·, y) q(y)` of the forcing `q = ballForcing ω M R u` on the ball
`clusterBall ω 0 R`, with the Green function `g_R = shiftedGreen d a R g` at scale `R`. -/
noncomputable def ballPotential (d : ℕ) (a : ℝ) (g : Site d → Site d → ℝ) (ω : Config d)
    (M R : ℝ) (u : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ᶠ y, shiftedGreen d a R g x y * ballForcing ω M R u y

variable {M R : ℝ} {u : Site d → ℝ} {y : Site d}

theorem ballForcing_of_mem (hy : y ∈ clusterBall ω 0 R) (hM : |laplacian ω u y| ≤ M) :
    ballForcing ω M R u y = laplacian ω u y := by
  classical
  simp only [ballForcing, hy, hM, and_self, ↓reduceIte]

/-- The ball forcing is carried by the ball. -/
theorem mem_clusterBall_of_ballForcing_ne_zero (h : ballForcing ω M R u y ≠ 0) :
    y ∈ clusterBall ω 0 R := by
  classical
  unfold ballForcing at h
  split_ifs at h with hc
  · exact hc.1
  · exact absurd rfl h

/-- The ball forcing is bounded by `max M 0`. -/
theorem abs_ballForcing_le : |ballForcing ω M R u y| ≤ max M 0 := by
  classical
  unfold ballForcing
  split_ifs with hc
  · exact hc.2.trans (le_max_left _ _)
  · rw [abs_zero]
    exact le_max_right _ _

/-- The Green potential of the ball forcing has Laplacian `L u` at the sites of the ball where
`|L u| ≤ M`. -/
theorem laplacian_ballPotential {a : ℝ} {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d a ω g) {x : Site d} (hx : x ∈ clusterBall ω 0 R)
    (hM : |laplacian ω u x| ≤ M) :
    laplacian ω (ballPotential d a g ω M R u) x = laplacian ω u x := by
  have h := laplacian_finsum_shiftedGreen_mul hg (coe_clusterBall_subset 0 R)
    (fun y hy => mem_clusterBall_of_ballForcing_ne_zero (ω := ω) (M := M) (u := u) hy) R
    (mem_clusterBall.1 hx).1
  exact h.trans (ballForcing_of_mem hx hM)

/-! ### Scalar inequalities -/

/-- Recovering `|p| ≤ c R²` from `|R⁻² p| ≤ c`. -/
lemma abs_le_mul_sq_of_abs_inv_sq_mul_le {R p c : ℝ} (hR : 0 < R) (h : |R⁻¹ ^ 2 * p| ≤ c) :
    |p| ≤ c * R ^ 2 := by
  have e : |p| = |R⁻¹ ^ 2 * p| * R ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < R⁻¹ ^ 2)]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

/-- If `0 ≤ δ ≤ ε η / (4 (A + 1))` with `A ≥ 0` and `η > 0`, then `A δ / η ≤ ε / 4`. -/
lemma mul_div_le_of_le_div {A δ η ε : ℝ} (hA : 0 ≤ A) (hδ₀ : 0 ≤ δ) (hη : 0 < η)
    (hδ : δ ≤ ε * η / (4 * (A + 1))) : A * (δ / η) ≤ ε / 4 := by
  rw [le_div_iff₀ (by positivity)] at hδ
  rw [← mul_div_assoc, div_le_iff₀ hη]
  have h₁ : A * δ ≤ (A + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ₀
  have h₂ : δ * (4 * (A + 1)) = 4 * ((A + 1) * δ) := by ring
  linarith

/-! ### Asymptotic equicontinuity -/

/-- **Asymptotic equicontinuity of Dirichlet solutions on large balls.** Let `d ≥ 2`, let the
Green function input hold with conductivity `a > 0` and the density input with density `θ > 0`,
let `R_k → ∞` and `D_k = clusterBall ω 0 R_k`. Let `u_k` satisfy eventually `|L u_k| ≤ M` on
`D_k`, with exterior values `o(R_k²)`, and suppose that the scaled ball forcings converge weakly to
a bounded measurable density `σ` with compact support. Then for every `ε > 0` there is `δ > 0`
such that, eventually, `|u_k(x) - u_k(y)| ≤ ε R_k²` for all `x, y ∈ D_k` with
`|x - y| < δ R_k`. -/
theorem exists_eventually_abs_sub_le_of_tendsto_ballForcing (hd : 2 ≤ d) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {M : ℝ} {u : ℕ → Site d → ℝ}
    (hL : ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R k)),
      |u k x| ≤ ε * R k ^ 2)
    {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ)
    (hσc : HasCompactSupport σ)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (R k)⁻¹ ^ d *
          ∑ᶠ y, ballForcing ω M (R k) (u k) y * φ ((R k)⁻¹ • toEuclidean y))
        atTop (𝓝 (∫ Y, φ Y * σ Y)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), ∀ y ∈ clusterBall ω 0 (R k),
      dist (toEuclidean x) (toEuclidean y) < δ * R k → |u k x - u k y| ≤ ε * R k ^ 2 := by
  obtain ⟨CG, C₁, -, -, TG, -, hTG, ⟨g, hg⟩, hasym⟩ := id hgreen
  have hasym' := hasym g hg
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hμ : (1 / (2 * d) : ℝ) < 1 / d := by
    rw [div_lt_div_iff₀ (by positivity) hd₀]
    linarith
  set N : Space d → ℝ := newtonPotential d a σ with hN_def
  have hNc : Continuous N := continuous_newtonPotential hd ha hσ hσb hσc
  -- convergence of the scaled Green potentials
  have hconv : ∀ η : ℝ, 0 < η → ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      ‖toEuclidean x‖ ≤ 2 * R k →
        |(R k)⁻¹ ^ 2 * ballPotential d a g ω M (R k) (u k) x -
          N ((R k)⁻¹ • toEuclidean x)| ≤ η := by
    intro η hη
    have hfT : ∀ᶠ k in atTop, ∀ y, ballForcing ω M (R k) (u k) y ≠ 0 →
        TG y ≤ R k ^ (1 / (2 * d) : ℝ) := by
      filter_upwards [eventually_threshold_le_rpow_of_tendsto hTG hR 1
        (by positivity : (0 : ℝ) < 1 / (2 * d))] with k hk y hy
      refine hk y ?_
      have h₁ := (mem_clusterBall.1 (mem_clusterBall_of_ballForcing_ne_zero hy)).2
      rw [toEuclidean_zero, dist_zero_right] at h₁
      linarith
    have h := eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow hd ha hg hasym' hR
      hμ (z := fun _ => 0) (f := fun k => ballForcing ω M (R k) (u k)) (M := max M 0) (K := 1)
      (fun _ _ => abs_ballForcing_le)
      (fun k y hy => by
        have h₁ := mem_clusterBall.1 (mem_clusterBall_of_ballForcing_ne_zero hy)
        refine ⟨h₁.1, ?_⟩
        rw [one_mul]
        exact h₁.2.le)
      hfT hσ hσb hσc (fun φ hφ hφc => by
        simpa only [toEuclidean_zero, sub_zero] using hweak φ hφ hφc) 2 hη
    filter_upwards [h] with k hk x hx hxn
    have h₁ := hk x hx (by rwa [toEuclidean_zero, dist_zero_right])
    simp only [toEuclidean_zero, sub_zero] at h₁
    exact h₁
  -- bound and modulus of continuity of the Newtonian potential on the ball of radius `2`
  obtain ⟨CN, hCN⟩ := (isCompact_closedBall (0 : Space d) 2).exists_bound_of_continuousOn
    hNc.continuousOn
  obtain ⟨δN, hδN, hNδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Space d) 2).uniformContinuousOn_of_continuous hNc.continuousOn)
    (ε / 8) (by positivity)
  -- the barrier bounds
  obtain ⟨Cu, hCu⟩ := exists_eventually_abs_le_mul_sq hd ha hθ hgreen hdens hR hL hext
  obtain ⟨η₀, hη₀, hη₀4, hη₀b⟩ := exists_eventually_abs_le_of_le_norm hd ha hθ hgreen hdens hR
    hL hext (by positivity : 0 < ε / 2)
  set η : ℝ := η₀ / 2 with hη_def
  have hη : 0 < η := by positivity
  have hη8 : η ≤ 1 / 8 := by rw [hη_def]; linarith
  -- the interior oscillation constant
  obtain ⟨CH, hCH, hosc⟩ := exists_abs_sub_le_of_harmonic hd ha CG
  set Ch : ℝ := max Cu 0 + max CN 0 + 1 with hCh_def
  have hCh : 0 < Ch := by positivity
  set δ : ℝ := min (min (η / 8) δN) (ε * η / (4 * (CH * Ch + 1))) with hδ_def
  have hδ : 0 < δ := lt_min (lt_min (by positivity) hδN) (by positivity)
  have hδη : δ ≤ η / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδN' : δ ≤ δN := (min_le_left _ _).trans (min_le_right _ _)
  have hδε : δ ≤ ε * η / (4 * (CH * Ch + 1)) := min_le_right _ _
  have hsmall : ∀ᶠ k in atTop, CH * Ch * (η * R k) ^ (-(1 / 2 : ℝ)) ≤ ε / 4 := by
    have h₁ := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (hR.const_mul_atTop hη)).const_mul (CH * Ch)
    rw [mul_zero] at h₁
    filter_upwards [h₁.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4))] with k hk
    exact hk
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hL, hCu, hη₀b, hconv 1 one_pos, hconv (ε / 8) (by positivity), hsmall,
    hR.eventually_ge_atTop (40 / η),
    eventually_threshold_le_rpow_of_tendsto hTG hR 4 (by norm_num : (0 : ℝ) < 1 / 2),
    eventually_rpow_half_le_mul hR (by positivity : 0 < η / 10)] with
    k hkL hkCu hkb hk1 hkε hks hk40 hkT hkhalf x hx y hy hxy
  have hR40 : 40 ≤ η * R k := by
    rw [div_le_iff₀ hη] at hk40
    linarith
  have hR₀ : 0 < R k := pos_of_mul_pos_right (by linarith : 0 < η * R k) hη.le
  have hnorm : ∀ z ∈ clusterBall ω 0 (R k), ‖toEuclidean z‖ < R k := fun z hz => by
    have h₁ := (mem_clusterBall.1 hz).2
    rwa [toEuclidean_zero, dist_zero_right] at h₁
  have hδR : δ * R k ≤ η / 8 * R k := mul_le_mul_of_nonneg_right hδη hR₀.le
  by_cases hb : (1 - η) * R k ≤ ‖toEuclidean x‖ ∨ (1 - η) * R k ≤ ‖toEuclidean y‖
  · -- both sites are close to the sphere
    have hdxy := abs_le.1 ((abs_norm_sub_norm_le (toEuclidean x) (toEuclidean y)).trans_eq
      (dist_eq_norm _ _).symm)
    have e : (1 - η₀) * R k = (1 - η) * R k - η * R k := by rw [hη_def]; ring
    have hηR : 0 ≤ η * R k := by positivity
    have hx' : (1 - η₀) * R k ≤ ‖toEuclidean x‖ := by rcases hb with hb | hb <;> linarith
    have hy' : (1 - η₀) * R k ≤ ‖toEuclidean y‖ := by rcases hb with hb | hb <;> linarith
    calc |u k x - u k y| ≤ |u k x| + |u k y| := abs_sub _ _
      _ ≤ ε / 2 * R k ^ 2 + ε / 2 * R k ^ 2 := add_le_add (hkb x hx hx') (hkb y hy hy')
      _ = ε * R k ^ 2 := by ring
  · -- both sites are interior: split into the Green potential and the harmonic remainder
    push Not at hb
    obtain ⟨hbx, -⟩ := hb
    set s : ℝ := η * R k with hs_def
    set P : Site d → ℝ := ballPotential d a g ω M (R k) (u k) with hP_def
    set h : Site d → ℝ := fun z => u k z - P z with hh_def
    have hsub : ∀ z ∈ clusterBall ω x s, z ∈ clusterBall ω 0 (R k) := fun z hz => by
      obtain ⟨hzV, hzx⟩ := mem_clusterBall.1 hz
      refine mem_clusterBall.2 ⟨hzV, ?_⟩
      rw [toEuclidean_zero, dist_zero_right]
      have h₁ := norm_le_norm_add_norm_sub' (toEuclidean z) (toEuclidean x)
      rw [← dist_eq_norm] at h₁
      have h₂ : (1 - η) * R k + s = R k := by rw [hs_def]; ring
      linarith
    have hLh : ∀ z ∈ clusterBall ω x s, laplacian ω h z = 0 := fun z hz => by
      have hz0 := hsub z hz
      rw [hh_def, laplacian_sub_apply, hP_def, laplacian_ballPotential hg hz0 (hkL z hz0),
        sub_self]
    have hPb : ∀ z ∈ clusterBall ω 0 (R k), |P z| ≤ (max CN 0 + 1) * R k ^ 2 := fun z hz => by
      have hzn := hnorm z hz
      have h₁ := hk1 z (mem_clusterBall.1 hz).1 (by linarith)
      have hzK : (R k)⁻¹ • toEuclidean z ∈ closedBall (0 : Space d) 2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR₀,
          inv_mul_le_iff₀ hR₀]
        linarith
      have h₂ := hCN _ hzK
      rw [Real.norm_eq_abs] at h₂
      refine abs_le_mul_sq_of_abs_inv_sq_mul_le hR₀ ?_
      have h₃ := abs_sub_abs_le_abs_sub ((R k)⁻¹ ^ 2 * P z) (N ((R k)⁻¹ • toEuclidean z))
      have h₄ := le_max_left CN 0
      linarith
    have hhb : ∀ z ∈ clusterBall ω x s, |h z| ≤ Ch * R k ^ 2 := fun z hz => by
      have hz0 := hsub z hz
      have h₁ := hkCu z hz0
      have h₂ := hPb z hz0
      have h₃ : Cu * R k ^ 2 ≤ max Cu 0 * R k ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      calc |h z| ≤ |u k z| + |P z| := abs_sub _ _
        _ ≤ Ch * R k ^ 2 := by rw [hCh_def]; linarith
    have hscale : GreenScaleAt ω TG x s := fun z _ hzx => by
      have h₁ : ‖toEuclidean z‖ ≤ 4 * R k := by
        have h₂ := norm_le_norm_add_norm_sub' (toEuclidean z) (toEuclidean x)
        rw [← dist_eq_norm] at h₂
        have h₃ : η * R k ≤ 1 / 8 * R k := mul_le_mul_of_nonneg_right hη8 hR₀.le
        have h₄ : ‖toEuclidean x‖ < R k := hnorm x hx
        rw [hs_def] at hzx
        linarith
      calc TG z ≤ R k ^ (1 / 2 : ℝ) := hkT z h₁
        _ ≤ η / 10 * R k := hkhalf
        _ = s / 10 := by rw [hs_def]; ring
    have hs8 : 0 < s / 8 := by positivity
    have hx8 : x ∈ clusterBall ω x (s / 8) :=
      mem_clusterBall.2 ⟨(mem_clusterBall.1 hx).1, by rw [dist_self]; exact hs8⟩
    have hy8 : y ∈ clusterBall ω x (s / 8) := by
      refine mem_clusterBall.2 ⟨(mem_clusterBall.1 hy).1, ?_⟩
      rw [dist_comm, hs_def]
      linarith
    have hoscxy := hosc ω g TG hg hasym' x s (Ch * R k ^ 2) h hR40 (by positivity) hscale hLh
      hhb x hx8 y hy8
    -- the harmonic part
    have hdist : dist (toEuclidean x) (toEuclidean y) / s ≤ δ / η := by
      rw [div_le_div_iff₀ (by positivity) hη, hs_def]
      have : dist (toEuclidean x) (toEuclidean y) * η ≤ δ * R k * η :=
        mul_le_mul_of_nonneg_right hxy.le hη.le
      linarith
    have hA := mul_div_le_of_le_div (by positivity : 0 ≤ CH * Ch) hδ.le hη hδε
    have hhxy : |h x - h y| ≤ ε / 2 * R k ^ 2 := by
      have h₁ : CH * Ch * (dist (toEuclidean x) (toEuclidean y) / s) ≤ ε / 4 :=
        (mul_le_mul_of_nonneg_left hdist (by positivity)).trans hA
      have h₂ : CH * (Ch * R k ^ 2) *
          (dist (toEuclidean x) (toEuclidean y) / s + s ^ (-(1 / 2 : ℝ))) =
          (CH * Ch * (dist (toEuclidean x) (toEuclidean y) / s) +
            CH * Ch * s ^ (-(1 / 2 : ℝ))) * R k ^ 2 := by ring
      rw [h₂] at hoscxy
      have h₃ : (CH * Ch * (dist (toEuclidean x) (toEuclidean y) / s) +
          CH * Ch * s ^ (-(1 / 2 : ℝ))) * R k ^ 2 ≤ (ε / 4 + ε / 4) * R k ^ 2 :=
        mul_le_mul_of_nonneg_right (add_le_add h₁ hks) (sq_nonneg _)
      linarith
    -- the Green potential part
    have hPxy : |P x - P y| ≤ 3 * ε / 8 * R k ^ 2 := by
      refine abs_le_mul_sq_of_abs_inv_sq_mul_le hR₀ ?_
      have hxn := hnorm x hx
      have hyn := hnorm y hy
      have hK : ∀ z ∈ clusterBall ω 0 (R k), (R k)⁻¹ • toEuclidean z ∈ closedBall (0 : Space d) 2 :=
        fun z hz => by
          have hzn := hnorm z hz
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR₀,
            inv_mul_le_iff₀ hR₀]
          linarith
      have hXY : dist ((R k)⁻¹ • toEuclidean x) ((R k)⁻¹ • toEuclidean y) < δN := by
        rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hR₀, inv_mul_lt_iff₀ hR₀]
        have : δ * R k ≤ δN * R k := mul_le_mul_of_nonneg_right hδN' hR₀.le
        linarith
      have h₁ := hkε x (mem_clusterBall.1 hx).1 (by linarith)
      have h₂ := hkε y (mem_clusterBall.1 hy).1 (by linarith)
      have h₃ := hNδ _ (hK x hx) _ (hK y hy) hXY
      rw [Real.dist_eq] at h₃
      have e : (R k)⁻¹ ^ 2 * (P x - P y) = ((R k)⁻¹ ^ 2 * P x - N ((R k)⁻¹ • toEuclidean x)) +
          (N ((R k)⁻¹ • toEuclidean x) - N ((R k)⁻¹ • toEuclidean y)) -
          ((R k)⁻¹ ^ 2 * P y - N ((R k)⁻¹ • toEuclidean y)) := by ring
      rw [e]
      have t₁ := abs_sub (((R k)⁻¹ ^ 2 * P x - N ((R k)⁻¹ • toEuclidean x)) +
          (N ((R k)⁻¹ • toEuclidean x) - N ((R k)⁻¹ • toEuclidean y)))
        ((R k)⁻¹ ^ 2 * P y - N ((R k)⁻¹ • toEuclidean y))
      have t₂ := abs_add_le ((R k)⁻¹ ^ 2 * P x - N ((R k)⁻¹ • toEuclidean x))
        (N ((R k)⁻¹ • toEuclidean x) - N ((R k)⁻¹ • toEuclidean y))
      linarith
    have e : u k x - u k y = (h x - h y) + (P x - P y) := by
      simp only [hh_def]
      ring
    rw [e]
    calc |h x - h y + (P x - P y)| ≤ |h x - h y| + |P x - P y| := abs_add_le _ _
      _ ≤ ε / 2 * R k ^ 2 + 3 * ε / 8 * R k ^ 2 := add_le_add hhxy hPxy
      _ ≤ ε * R k ^ 2 := by linarith [mul_nonneg hε.le (sq_nonneg (R k))]

end SandpileBall
