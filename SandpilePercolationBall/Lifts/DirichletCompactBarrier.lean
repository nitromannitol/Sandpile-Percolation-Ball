import SandpilePercolationBall.Shape.TorsionEstimateSequence
import SandpilePercolationBall.Shape.Environment
import SandpilePercolationBall.Sandpile.HarmonicMeasureBall
import SandpilePercolationBall.Lifts.ForcingLimitScale

/-!
# The torsion barrier for Dirichlet solutions on large balls

Let `V` be the infinite cluster of a configuration `ω` and `D` a finite set of sites of `V`. If
`|L u| ≤ M` on `D` and `|u| ≤ B` on the exit set of `D`, then the comparison principle on `D`
(`le_of_laplacian_le_of_le_on_exitSet`) against `±(B + M τ_D)`, where `τ_D` is the torsion
function of `D` (`L τ_D = 1` on `D`, zero off `D`), gives the barrier bound
`|u| ≤ B + M τ_D` on `D` (`abs_le_add_mul_torsion`).

Under the Green function input with conductivity `a > 0` and the density input with density
`θ > 0`, the torsion function of the balls `D_k = clusterBall ω 0 R_k` with `R_k → ∞` satisfies
`τ_{D_k}(x) = θ max(0, R_k² - |x|²) / (2 d a) + o(R_k²)` uniformly over `x ∈ V`
(`eventually_abs_torsion_clusterBall_zero_sub_le`). This is the torsion estimate
`eventually_abs_torsion_clusterBall_sub_le` with `κ = a / θ`, whose hypotheses on thresholds and
density follow from the two inputs.

Combining both, functions `u_k` with `|L u_k| ≤ M` on `D_k` and exterior values `o(R_k²)` satisfy
`|u_k(x)| ≤ M θ (R_k² - |x|²) / (2 d a) + o(R_k²)` uniformly on `D_k`
(`eventually_abs_le_of_laplacian_le`). In particular `u_k = O(R_k²)` on `D_k`, and `u_k / R_k²`
is uniformly small near the sphere of radius `R_k`.

## Main statements

* `abs_le_add_mul_torsion`
* `eventually_abs_torsion_clusterBall_zero_sub_le`
* `eventually_abs_le_of_laplacian_le`, `exists_eventually_abs_le_mul_sq`,
  `exists_eventually_abs_le_of_le_norm`
-/

open Filter Topology Metric

namespace SandpileBall

variable {d : ℕ} {ω : Config d}

/-- **The torsion barrier.** Let `D` be a finite set of sites of the infinite cluster. If
`|L u| ≤ M` on `D` and `|u| ≤ B` on the exit set of `D`, then `|u| ≤ B + M τ_D` on `D`. -/
theorem abs_le_add_mul_torsion {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {u : Site d → ℝ} {M B : ℝ}
    (hL : ∀ x ∈ D, |laplacian ω u x| ≤ M) (hext : ∀ x ∈ exitSet ω D, |u x| ≤ B)
    {x : Site d} (hx : x ∈ D) : |u x| ≤ B + M * torsion ω D x := by
  have hLv : ∀ z ∈ D, laplacian ω (fun y => B + M * torsion ω D y) z = M := fun z hz => by
    rw [laplacian_add_apply, laplacian_const, laplacian_const_mul_apply, laplacian_torsion hD hz,
      zero_add, mul_one]
  have hbv : ∀ z ∈ exitSet ω D, B + M * torsion ω D z = B := fun z hz => by
    rw [torsion_eq_zero_of_notMem (notMem_of_mem_exitSet hz), mul_zero, add_zero]
  rw [abs_le]
  constructor
  · have h := le_of_laplacian_le_of_le_on_exitSet hD (u := fun y => -(B + M * torsion ω D y))
      (v := u) (fun z hz => by
        rw [laplacian_neg_apply, hLv z hz]
        exact neg_le_of_abs_le (hL z hz))
      (fun z hz => by
        rw [hbv z hz]
        exact neg_le_of_abs_le (hext z hz)) hx
    linarith
  · exact le_of_laplacian_le_of_le_on_exitSet hD (u := u)
      (v := fun y => B + M * torsion ω D y)
      (fun z hz => by rw [hLv z hz]; exact le_of_abs_le (hL z hz))
      (fun z hz => by rw [hbv z hz]; exact le_of_abs_le (hext z hz)) hx

/-- **Torsion of large balls about the origin.** Under the Green function input with
conductivity `a > 0` and the density input with density `θ > 0`, for `R_k → ∞` and every
`ε > 0`, eventually, for every site `x` of the infinite cluster,
`|τ_{D_k}(x) - θ max(0, R_k² - |x|²) / (2 d a)| ≤ ε R_k²`, where `D_k = clusterBall ω 0 R_k`. -/
theorem eventually_abs_torsion_clusterBall_zero_sub_le (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a)
    (hθ : 0 < θ) (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω,
      |torsion ω (clusterBall ω 0 (R k)) x -
          θ * max 0 (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a)| ≤ ε * R k ^ 2 := by
  obtain ⟨CG, C₁, -, -, TG, -, hTG, ⟨g, hg⟩, hasym⟩ := hgreen
  obtain ⟨C₁', -, hdens'⟩ := hdens
  obtain ⟨TD, -, -, hTDdens⟩ := hdens' 2
  set κ : ℝ := a / θ with hκ_def
  have hκ : 0 < κ := div_pos ha hθ
  have he : θ * κ = a := by rw [hκ_def]; field_simp
  have hg' : IsNormalizedGreenFunction d (θ * κ) ω g := by rw [he]; exact hg
  have hasym' : HasGreenAsymptotics d (θ * κ) CG ω g TG := by rw [he]; exact hasym g hg
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hμ : (1 / (2 * d) : ℝ) < 1 / d := by
    rw [div_lt_div_iff₀ (by positivity) hd₀]
    linarith
  have hτ := tendsto_rpow_pow_div hR (by omega : 0 < d) hμ
  have hT : ∀ᶠ k in atTop, ∀ z ∈ clusterBall ω ((fun _ => (0 : Site d)) k) (R k),
      TG z ≤ R k ^ (1 / (2 * d) : ℝ) := by
    filter_upwards [eventually_threshold_le_rpow_of_tendsto hTG hR 1 (by positivity :
      (0 : ℝ) < 1 / (2 * d))] with k hk z hz
    refine hk z ?_
    have h₁ := (mem_clusterBall.1 hz).2
    rw [toEuclidean_zero, dist_zero_right] at h₁
    linarith
  have hdensk : ∀ᶠ k in atTop,
      HasDensityAt ω θ 2 (densityConstant d 2) ((fun _ => (0 : Site d)) k) (R k) := by
    filter_upwards [hR.eventually_ge_atTop (TD 0)] with k hk
    have h := hTDdens 0 (R k) hk
    rwa [Nat.cast_ofNat] at h
  filter_upwards [eventually_abs_torsion_clusterBall_sub_le hd hθ hκ hg' hasym' hR hτ hT
    hdensk hε] with k hk x hx
  have e : max 0 (R k ^ 2 - dist (toEuclidean x) (toEuclidean ((fun _ => (0 : Site d)) k)) ^ 2)
      / (2 * d * κ) = θ * max 0 (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a) := by
    rw [toEuclidean_zero, dist_zero_right, hκ_def]
    field_simp
  rw [← e]
  exact hk x hx

/-- **Barrier bounds for Dirichlet solutions on large balls.** Under the Green function input
with conductivity `a > 0` and the density input with density `θ > 0`, let `R_k → ∞`,
`D_k = clusterBall ω 0 R_k`, and let `u_k` satisfy eventually `|L u_k| ≤ M` on `D_k`, with
exterior values `o(R_k²)` on the exit sets of `D_k`. Then for every `ε > 0`, eventually, for
every `x ∈ D_k`, `|u_k(x)| ≤ M θ (R_k² - |x|²) / (2 d a) + ε R_k²`. -/
theorem eventually_abs_le_of_laplacian_le (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {M : ℝ} {u : ℕ → Site d → ℝ}
    (hL : ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R k)),
      |u k x| ≤ ε * R k ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k),
      |u k x| ≤ M * θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a) + ε * R k ^ 2 := by
  set ε' : ℝ := ε / (2 * (|M| + 1)) with hε'_def
  have hε' : 0 < ε' := by positivity
  have hMε : |M| * ε' ≤ ε / 2 := by
    rw [hε'_def, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg M]
  filter_upwards [hL, hext (ε / 2) (by positivity),
    eventually_abs_torsion_clusterBall_zero_sub_le hd ha hθ hgreen hdens hR hε'] with
    k hkL hkext hkτ x hx
  have hxV := (mem_clusterBall.1 hx).1
  have hxR : ‖toEuclidean x‖ < R k := by
    have h₁ := (mem_clusterBall.1 hx).2
    rwa [toEuclidean_zero, dist_zero_right] at h₁
  have hM : 0 ≤ M := (abs_nonneg _).trans (hkL x hx)
  have hb := abs_le_add_mul_torsion (coe_clusterBall_subset 0 (R k)) hkL hkext hx
  have hτx := hkτ x hxV
  have hpos : 0 ≤ R k ^ 2 - ‖toEuclidean x‖ ^ 2 := by
    have h₀ : 0 ≤ ‖toEuclidean x‖ := norm_nonneg _
    nlinarith
  rw [max_eq_right hpos] at hτx
  have hτle : torsion ω (clusterBall ω 0 (R k)) x ≤
      θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a) + ε' * R k ^ 2 := by
    linarith [le_abs_self (torsion ω (clusterBall ω 0 (R k)) x -
      θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a))]
  have h₁ : M * torsion ω (clusterBall ω 0 (R k)) x ≤
      M * (θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a)) + M * ε' * R k ^ 2 := by
    have := mul_le_mul_of_nonneg_left hτle hM
    linarith
  have h₂ : M * ε' * R k ^ 2 ≤ ε / 2 * R k ^ 2 := by
    rw [abs_of_nonneg hM] at hMε
    exact mul_le_mul_of_nonneg_right hMε (sq_nonneg _)
  have h₃ : M * (θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a)) =
      M * θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a) := by ring
  linarith

/-- **Uniform bound for Dirichlet solutions on large balls.** Under the hypotheses of
`eventually_abs_le_of_laplacian_le`, there is `C` with `|u_k| ≤ C R_k²` on `D_k` for all large
`k`. -/
theorem exists_eventually_abs_le_mul_sq (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {M : ℝ} {u : ℕ → Site d → ℝ}
    (hL : ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R k)),
      |u k x| ≤ ε * R k ^ 2) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |u k x| ≤ C * R k ^ 2 := by
  refine ⟨|M| * θ / (2 * d * a) + 1, ?_⟩
  filter_upwards [eventually_abs_le_of_laplacian_le hd ha hθ hgreen hdens hR hL hext one_pos]
    with k hk x hx
  have hxR : ‖toEuclidean x‖ < R k := by
    have h₁ := (mem_clusterBall.1 hx).2
    rwa [toEuclidean_zero, dist_zero_right] at h₁
  have h₀ : 0 ≤ R k ^ 2 - ‖toEuclidean x‖ ^ 2 := by
    have := norm_nonneg (toEuclidean x)
    nlinarith
  have h₁ : M * θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) ≤ |M| * θ * R k ^ 2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) hθ.le) h₀).trans
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖toEuclidean x‖]) (by positivity))
  have h₂ := div_le_div_of_nonneg_right h₁ (by positivity : (0 : ℝ) ≤ 2 * d * a)
  have h₃ : |M| * θ * R k ^ 2 / (2 * d * a) + 1 * R k ^ 2 =
      (|M| * θ / (2 * d * a) + 1) * R k ^ 2 := by ring
  linarith [hk x hx]

/-- **Dirichlet solutions are small near the sphere.** Under the hypotheses of
`eventually_abs_le_of_laplacian_le`, for every `ε > 0` there is `η ∈ (0, 1/4]` such that, for all
large `k`, `|u_k(x)| ≤ ε R_k²` at the sites `x ∈ D_k` with `|x| ≥ (1 - η) R_k`. -/
theorem exists_eventually_abs_le_of_le_norm (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ)
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {M : ℝ} {u : ℕ → Site d → ℝ}
    (hL : ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k), |laplacian ω (u k) x| ≤ M)
    (hext : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ exitSet ω (clusterBall ω 0 (R k)),
      |u k x| ≤ ε * R k ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ᶠ k in atTop, ∀ x ∈ clusterBall ω 0 (R k),
      (1 - η) * R k ≤ ‖toEuclidean x‖ → |u k x| ≤ ε * R k ^ 2 := by
  set P : ℝ := |M| * θ / (2 * d * a) with hP_def
  have hP : 0 ≤ P := by positivity
  set η : ℝ := min (1 / 4) (ε / (4 * (P + 1))) with hη_def
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη4 : η ≤ 1 / 4 := min_le_left _ _
  have hPη : P * (2 * η) ≤ ε / 2 := by
    have h₁ : η ≤ ε / (4 * (P + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ : η * (4 * (P + 1)) = 2 * (P * (2 * η)) + 4 * η := by ring
    linarith
  refine ⟨η, hη, hη4, ?_⟩
  filter_upwards [eventually_abs_le_of_laplacian_le hd ha hθ hgreen hdens hR hL hext
    (by positivity : 0 < ε / 2)] with k hk x hx hxη
  have hxR : ‖toEuclidean x‖ < R k := by
    have h₁ := (mem_clusterBall.1 hx).2
    rwa [toEuclidean_zero, dist_zero_right] at h₁
  have hR₀ : 0 < R k := (norm_nonneg _).trans_lt hxR
  have h₀ : 0 ≤ R k ^ 2 - ‖toEuclidean x‖ ^ 2 := by
    have := norm_nonneg (toEuclidean x)
    nlinarith
  have hsq : (1 - η) ^ 2 * R k ^ 2 ≤ ‖toEuclidean x‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) hR₀.le) hxη 2
  have hgap : R k ^ 2 - ‖toEuclidean x‖ ^ 2 ≤ 2 * η * R k ^ 2 := by
    nlinarith [sq_nonneg (η * R k)]
  have h₁ : M * θ * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) / (2 * d * a) ≤
      P * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) := by
    rw [hP_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self M) hθ.le) h₀)
      (by positivity)
  have h₂ : P * (R k ^ 2 - ‖toEuclidean x‖ ^ 2) ≤ P * (2 * η) * R k ^ 2 := by
    rw [mul_assoc P, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hP
  have h₃ : P * (2 * η) * R k ^ 2 ≤ ε / 2 * R k ^ 2 :=
    mul_le_mul_of_nonneg_right hPη (sq_nonneg _)
  linarith [hk x hx]

end SandpileBall
