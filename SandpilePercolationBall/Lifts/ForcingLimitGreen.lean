import SandpilePercolationBall.Green.PotentialLimit
import SandpilePercolationBall.Sandpile.Growth

/-!
# Green potentials of cut-off forcings

Let `v_k` be functions on the sites with Laplacians `L v_k` (the forcings), `R_k → ∞` scales and
`ψ` a continuous cut-off with compact support in an open set `O ⊆ ℝ^d`, with values in `[0, 1]`.
The cut-off forcing `q_k(y) = L v_k(y) ψ(y / R_k)` on the infinite cluster `V`
(`cutForcing`, truncated where `|L v_k| > M` so that it is bounded by `M` for every `k`) is a
bounded charge carried by a fixed scaled ball, and its Green potential
`P_k(x) = ∑_y g_{R_k}(x, y) q_k(y)` (`g_R = shiftedGreen d a R g`) has Laplacian `q_k` on `V`
(`laplacian_finsum_shiftedGreen_mul`). Hence `v_k - P_k` is harmonic on the cluster sites `x`
with `ψ(x / R_k) = 1`, as soon as `|L v_k| ≤ M` on the support of `ψ(· / R_k)`.

If the scaled forcings converge weakly to `f dX` on `O`, the scaled cut-off forcings converge
weakly to `ψ f dX` on `ℝ^d` (`tendsto_cutForcing`), and the scaled Green potentials converge to
the Newtonian potential `N[ψ f] = Γ ⋆ (ψ f)` uniformly on bounded scaled sets
(`eventually_abs_finsum_shiftedGreen_cutForcing_sub_le`), by the convergence of scaled Green
potentials of weakly convergent bounded charges
(`eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow`).

Scaled positions are taken with respect to the origin: `X_x = x / R_k`.
-/

open MeasureTheory Filter Topology Metric Function

namespace SandpileBall

variable {d : ℕ} {a : ℝ} {ω : Config d} {g : Site d → Site d → ℝ}

/-! ### The Laplacian of a Green potential -/

/-- The Green potential `∑_y g_R(·, y) q(y)` of a charge `q` carried by a finite subset `S` of
the infinite cluster has Laplacian `q` on the infinite cluster. In dimension two the shift of
`g_R` adds a constant, which does not change the Laplacian. -/
theorem laplacian_finsum_shiftedGreen_mul (hg : IsNormalizedGreenFunction d a ω g)
    {S : Finset (Site d)} (hS : (S : Set (Site d)) ⊆ infiniteCluster ω) {q : Site d → ℝ}
    (hqS : ∀ y, q y ≠ 0 → y ∈ S) (R : ℝ) {x : Site d} (hx : x ∈ infiniteCluster ω) :
    laplacian ω (fun z => ∑ᶠ y, shiftedGreen d a R g z y * q y) x = q x := by
  set c : ℝ := if d = 2 then Real.log R / (2 * Real.pi * a) else 0 with hc
  have hsum : (fun z => ∑ᶠ y, shiftedGreen d a R g z y * q y) =
      fun z => (∑ y ∈ S, g z y * q y) + c * ∑ y ∈ S, q y := by
    funext z
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun y hy => hqS y fun h0 => hy (by
      simp only [h0, mul_zero])]
    simp only [shiftedGreen, ← hc, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum, laplacian_add_apply, laplacian_const, add_zero, hg.laplacian_sum_mul hS q hx]
  split_ifs with hxS
  · rfl
  · by_contra hne
    exact hxS (hqS x (Ne.symm hne))

/-! ### The cut-off forcing -/

open Classical in
/-- The forcing `L v` on the infinite cluster, cut off by `ψ(· / R)`, and truncated to zero where
`|L v| > M` or when the scale `R` is not positive. -/
noncomputable def cutForcing (ω : Config d) (M R : ℝ) (ψ : Space d → ℝ) (v : Site d → ℝ)
    (y : Site d) : ℝ :=
  if 0 < R ∧ y ∈ infiniteCluster ω ∧ |laplacian ω v y| ≤ M then
    laplacian ω v y * ψ (R⁻¹ • toEuclidean y)
  else 0

variable {M R : ℝ} {ψ : Space d → ℝ} {v : Site d → ℝ} {y : Site d}

theorem cutForcing_of_le (hR : 0 < R) (hy : y ∈ infiniteCluster ω)
    (hM : |laplacian ω v y| ≤ M) :
    cutForcing ω M R ψ v y = laplacian ω v y * ψ (R⁻¹ • toEuclidean y) := by
  classical
  simp only [cutForcing, hR, hy, hM, and_self, ↓reduceIte]

theorem cutForcing_of_notMem (hy : y ∉ infiniteCluster ω) : cutForcing ω M R ψ v y = 0 := by
  classical
  simp only [cutForcing, hy, false_and, and_false, ↓reduceIte]

/-- The cut-off forcing is bounded by the truncation level. -/
theorem abs_cutForcing_le (hM : 0 ≤ M) (hψ : ∀ X, 0 ≤ ψ X ∧ ψ X ≤ 1) :
    |cutForcing ω M R ψ v y| ≤ M := by
  classical
  unfold cutForcing
  split_ifs with h
  · rw [abs_mul, abs_of_nonneg (hψ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hψ _).2).trans h.2.2
  · rwa [abs_zero]

/-- The cut-off forcing is carried by the sites `y` of the infinite cluster whose scaled position
`y / R` lies in the support of `ψ`, and vanishes unless `R > 0`. -/
theorem cutForcing_ne_zero (h : cutForcing ω M R ψ v y ≠ 0) :
    0 < R ∧ y ∈ infiniteCluster ω ∧ R⁻¹ • toEuclidean y ∈ tsupport ψ := by
  classical
  unfold cutForcing at h
  split_ifs at h with hc
  · refine ⟨hc.1, hc.2.1, subset_tsupport ψ ?_⟩
    intro h0
    exact h (by rw [h0, mul_zero])
  · exact absurd rfl h

/-- If the support of `ψ` lies in the closed ball of radius `K`, the cut-off forcing is carried by
the sites of the infinite cluster in the ball of radius `K R`. -/
theorem norm_le_of_cutForcing_ne_zero {K : ℝ} (hK : tsupport ψ ⊆ closedBall 0 K)
    (h : cutForcing ω M R ψ v y ≠ 0) :
    y ∈ infiniteCluster ω ∧ ‖toEuclidean y‖ ≤ K * R := by
  obtain ⟨hR, hy, hψ⟩ := cutForcing_ne_zero h
  refine ⟨hy, ?_⟩
  have h₁ := mem_closedBall_zero_iff.1 (hK hψ)
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR] at h₁
  linarith

/-- **Weak convergence of the cut-off forcings.** Let `ψ` be continuous with compact support in
`O`, and suppose that eventually `|L v_k| ≤ M` at the cluster sites `x` with `x / R_k` in the
support of `ψ`. If the scaled forcings converge weakly to `f dX` on `O`, i.e.
`R_k^{-d} ∑_{x ∈ V} L v_k(x) φ(x / R_k) → ∫ φ f` for every continuous `φ` with compact support in
`O`, then the scaled cut-off forcings converge weakly to `ψ f dX` on `ℝ^d`: their pairings with
every continuous `φ` converge to `∫ φ ψ f`. -/
theorem tendsto_cutForcing {O : Set (Space d)} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψO : tsupport ψ ⊆ O) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {v : ℕ → Site d → ℝ}
    (hM : ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ tsupport ψ →
      |laplacian ω (v k) x| ≤ M)
    {f : Space d → ℝ}
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ O →
      Tendsto (fun k => (R k)⁻¹ ^ d * ∑ᶠ x ∈ infiniteCluster ω,
          laplacian ω (v k) x * φ ((R k)⁻¹ • toEuclidean x))
        atTop (𝓝 (∫ X, φ X * f X)))
    {φ : Space d → ℝ} (hφ : Continuous φ) :
    Tendsto (fun k => (R k)⁻¹ ^ d *
        ∑ᶠ y, cutForcing ω M (R k) ψ (v k) y * φ ((R k)⁻¹ • toEuclidean y))
      atTop (𝓝 (∫ Y, φ Y * (ψ Y * f Y))) := by
  have h := hweak (fun X => ψ X * φ X) (hψ.mul hφ) hψc.mul_right
    (tsupport_mul_subset_left.trans hψO)
  have hint : ∫ X, ψ X * φ X * f X = ∫ Y, φ Y * (ψ Y * f Y) := by
    congr 1
    funext X
    ring
  rw [hint] at h
  refine h.congr' ?_
  filter_upwards [hM, hR.eventually_gt_atTop 0] with k hk hRk
  congr 1
  rw [finsum_mem_def]
  refine finsum_congr fun y => ?_
  by_cases hy : y ∈ infiniteCluster ω
  · rw [Set.indicator_of_mem hy]
    by_cases hψy : ψ ((R k)⁻¹ • toEuclidean y) = 0
    · simp only [hψy, zero_mul, mul_zero]
      classical
      unfold cutForcing
      split_ifs <;> simp [hψy]
    · rw [cutForcing_of_le hRk hy (hk y hy (subset_tsupport ψ hψy))]
      ring
  · rw [Set.indicator_of_notMem hy, cutForcing_of_notMem hy, zero_mul]

/-! ### Convergence of the scaled Green potentials -/

/-- **Convergence of the scaled Green potentials of the cut-off forcings.** Let `d ≥ 2`, `a > 0`,
`g` a normalized Green function with `(dg)` beyond the thresholds `T`, which are below every
positive power of the scale on balls of radius `K R_k`. Let `ψ` take values in `[0, 1]` with
support in the closed ball of radius `K`, and suppose that the scaled cut-off forcings converge
weakly to a bounded measurable density `σ` with compact support. Then for every `K'` and `ε > 0`,
eventually, for all cluster sites `x` with `|x| ≤ K' R_k`,
`|R_k^{-2} ∑_y g_{R_k}(x, y) q_k(y) - N[σ](x / R_k)| ≤ ε`. -/
theorem eventually_abs_finsum_shiftedGreen_cutForcing_sub_le (hd : 2 ≤ d) (ha : 0 < a)
    {C : ℝ} {T : Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g)
    (hasym : HasGreenAsymptotics d a C ω g T) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hT : ∀ K μ : ℝ, 0 < μ → ∀ᶠ k in atTop, ∀ y : Site d, ‖toEuclidean y‖ ≤ K * R k →
      T y ≤ R k ^ μ)
    (hM : 0 ≤ M) (hψ : ∀ X, 0 ≤ ψ X ∧ ψ X ≤ 1) {K : ℝ} (hK : tsupport ψ ⊆ closedBall 0 K)
    {v : ℕ → Site d → ℝ} {σ : Space d → ℝ} (hσ : Measurable σ) (hσb : ∃ Cσ, ∀ Y, |σ Y| ≤ Cσ)
    (hσc : HasCompactSupport σ)
    (hweak : ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun k => (R k)⁻¹ ^ d *
          ∑ᶠ y, cutForcing ω M (R k) ψ (v k) y * φ ((R k)⁻¹ • toEuclidean y))
        atTop (𝓝 (∫ Y, φ Y * σ Y)))
    (K' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, ‖toEuclidean x‖ ≤ K' * R k →
      |(R k)⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a (R k) g x y * cutForcing ω M (R k) ψ (v k) y -
        newtonPotential d a σ ((R k)⁻¹ • toEuclidean x)| ≤ ε := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hμ : (1 / (2 * d) : ℝ) < 1 / d := by
    rw [div_lt_div_iff₀ (by positivity) hd₀]
    linarith
  have h₀ : ∀ y : Site d, toEuclidean y - toEuclidean (0 : Site d) = toEuclidean y := fun y => by
    rw [toEuclidean_zero, sub_zero]
  have hsupp : ∀ k y, cutForcing ω M (R k) ψ (v k) y ≠ 0 → y ∈ infiniteCluster ω ∧
      dist (toEuclidean y) (toEuclidean ((fun _ => (0 : Site d)) k)) ≤ K * R k := fun k y hy => by
    rw [toEuclidean_zero, dist_zero_right]
    exact norm_le_of_cutForcing_ne_zero hK hy
  have hfT : ∀ᶠ k in atTop, ∀ y, cutForcing ω M (R k) ψ (v k) y ≠ 0 →
      T y ≤ R k ^ (1 / (2 * d) : ℝ) := by
    filter_upwards [hT K (1 / (2 * d)) (by positivity)] with k hk y hy
    exact hk y (norm_le_of_cutForcing_ne_zero hK hy).2
  have h := eventually_abs_sum_shiftedGreen_sub_newtonPotential_le_of_rpow hd ha hg hasym hR hμ
    (z := fun _ => 0) (fun k y => abs_cutForcing_le hM hψ) hsupp hfT hσ hσb hσc
    (by simpa only [h₀] using hweak) K' hε
  filter_upwards [h] with k hk x hx hxK
  have := hk x hx (by rwa [toEuclidean_zero, dist_zero_right])
  rwa [h₀] at this

end SandpileBall
