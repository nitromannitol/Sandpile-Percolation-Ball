import SandpilePercolationBall.LocalDensity.Maximizers
import SandpilePercolationBall.LocalDensity.Rounding
import SandpilePercolationBall.LocalDensity.SupportLipschitz
import SandpilePercolationBall.LocalDensity.SlopeVolume
import SandpilePercolationBall.LocalDensity.StationaryThresholdProps

/-!
# Many supporting slopes with bounded thresholds

Let `V` be the infinite cluster, `R_k → ∞`, and `A_k = V ∩ B_{R_k ρ}(R_k X₀)`. Let `g_k` be
functions on the lattice with `g_k(y) / R_k² → Ψ(y / R_k)` uniformly on `A_k`, where `Ψ` is `C¹`
near `B̄_ρ(X₀)` with a strict gap `Ψ(Y) + γ ≤ Ψ(X₀)` on the sphere `|Y - X₀| = ρ`, and with
`|L g_k| ≤ M` on `A_k`. Let `Φ` be a coordinate lift centred at the origin and let `T` be a
stationary threshold: at every site `x` of `V` and every radius `s ≥ T(θ_x ω)` the local lift
properties hold with relative error `1 / (48 d)`.

**Theorem** (`exists_supports`). There are `c₀, C₀ > 0` and an integer `T₀ ≥ 1` such that for
every `L` and `δ' > 0`, for all large `k`, there are at least `c₀ R_k^d` sites `z ∈ A_k` with
slopes `b_z` such that
* `T(θ_z ω) ≤ T₀` and `|z - R_k X₀| + L ≤ R_k ρ`;
* `z` maximizes `g_k - ⟪b_z, Φ⟫` over `A_k`, and `|b_z| ≤ C₀ R_k`;
* `|∇Ψ(z / R_k) - b_z / R_k| ≤ δ'`;
* `|b_z - b_y| ≤ C₀ (|z - y| + T₀)` for any two such sites.

The maximizers lie at an interior margin (`exists_eventually_dist_le_of_isMaxOn`). The Lipschitz
bound for supporting slopes (`norm_sub_le_of_isMaxOn_clusterBallAt`) comes from the support
comparison on `V ∩ B_s(x)` when that ball fits in `A_k`, and from the slope bound otherwise. The
slope-volume count gives the sites. A maximizer `z` supports `Ψ` approximately at `z / R_k` with
slope `b_z / R_k` (`le_add_of_isMaxOn_of_forall`), so the slope is close to the gradient
(`norm_gradient_sub_le_of_forall_le`).
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### The Lipschitz bound at the margin -/

/-- **Lipschitz bound for supporting slopes.** Let `A = V ∩ B_{R ρ}(R X₀)`, and let `x, x' ∈ A`
maximize `g - ⟪b, Φ⟫` and `g - ⟪b', Φ⟫` over `A`, with `|b|, |b'| ≤ c R`, where `Φ` is a
coordinate lift and `|L g| ≤ M` on `A`. If `x` lies at the margin `|x - R X₀| ≤ R (ρ - μ₀)`, and
the local lift properties hold at `x` at a radius `s ≥ max(1, 48 d |x - x'|)` with relative error
`1 / (48 d)` and torsion constant `C₁`, then `|b - b'| ≤ (8 d M C₁ + 4 c / μ₀) s`. -/
theorem norm_sub_le_of_isMaxOn_clusterBallAt (hd : 0 < d) {ω : Config d} {X₀ : Space d}
    {R ρ μ₀ c M C₁ s : ℝ} {g : Site d → ℝ} {Φ : Site d → Space d} {x x' : Site d}
    {b b' : Space d} (hΦ : IsCoordinateLift ω 0 Φ) (hμ₀ : 0 < μ₀) (hc : 0 ≤ c)
    (hM : 0 ≤ M) (hC₁ : 0 ≤ C₁)
    (hx : x ∈ clusterBallAt ω (R • X₀) (R * ρ)) (hx' : x' ∈ clusterBallAt ω (R • X₀) (R * ρ))
    (hmargin : dist (toEuclidean x) (R • X₀) ≤ R * (ρ - μ₀)) (hb : ‖b‖ ≤ c * R)
    (hb' : ‖b'‖ ≤ c * R)
    (hmax : IsMaxOn (fun y => g y - ⟪b, Φ y⟫)
      (clusterBallAt ω (R • X₀) (R * ρ) : Set (Site d)) x)
    (hmax' : IsMaxOn (fun y => g y - ⟪b', Φ y⟫)
      (clusterBallAt ω (R • X₀) (R * ρ) : Set (Site d)) x')
    (hg : ∀ y ∈ clusterBallAt ω (R • X₀) (R * ρ), |laplacian ω g y| ≤ M)
    (hs : 1 ≤ s) (hxx' : 48 * d * dist (toEuclidean x) (toEuclidean x') ≤ s)
    (hL : LocalLiftProps ω x s (1 / (48 * d)) C₁) :
    ‖b - b'‖ ≤ (8 * d * M * C₁ + 4 * c / μ₀) * s := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs0 : 0 ≤ s := by linarith
  have hxV : x ∈ infiniteCluster ω := (mem_clusterBallAt.1 hx).2
  have hx'V : x' ∈ infiniteCluster ω := (mem_clusterBallAt.1 hx').2
  have hcμ : 0 ≤ 4 * c / μ₀ * s := by positivity
  have hMC : 0 ≤ 8 * d * M * C₁ * s := by positivity
  rcases le_or_gt (s + 1) (μ₀ * R) with hfit | hbig
  · -- the ball `B_s(x)` and its exit set lie in `A`
    have hin : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) < s + 1 →
        y ∈ clusterBallAt ω (R • X₀) (R * ρ) := fun y hy hyx => by
      refine mem_clusterBallAt.2 ⟨?_, hy⟩
      calc dist (toEuclidean y) (R • X₀)
          ≤ dist (toEuclidean y) (toEuclidean x) + dist (toEuclidean x) (R • X₀) :=
            dist_triangle _ _ _
        _ < s + 1 + R * (ρ - μ₀) := add_lt_add_of_lt_of_le hyx hmargin
        _ ≤ R * ρ := by nlinarith
    have hEA : (exitSet ω (clusterBall ω x s) : Set (Site d)) ⊆
        (clusterBallAt ω (R • X₀) (R * ρ) : Set (Site d)) := fun y hy =>
      hin y (coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset x s) hy)
        (dist_lt_of_mem_exitSet_clusterBall hy)
    have hBA : ∀ y ∈ clusterBall ω x s, y ∈ clusterBallAt ω (R • X₀) (R * ρ) := fun y hy =>
      hin y (mem_clusterBall.1 hy).1 (by linarith [(mem_clusterBall.1 hy).2])
    have hxx'' : dist (toEuclidean x) (toEuclidean x') ≤ s / (48 * d) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hx'x : dist (toEuclidean x') (toEuclidean x) ≤ s + 1 := by
      rw [dist_comm]
      refine hxx''.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ 48 * d := by
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      nlinarith
    have h := norm_sub_le_of_isMaxOn_of_dist_le (C := C₁) (M := M) hxV hs hmax hmax' hEA hx'
      (fun y hy => hΦ.laplacian_eq_zero y (mem_clusterBall.1 hy).1)
      (fun y hy => hg y (hBA y hy)) hL.torsion_le
      (fun y hy => hL.norm_sub_le_of_isCoordinateLift hΦ
        (coe_exitSet_subset_infiniteCluster (coe_clusterBall_subset x s) hy)
        (dist_lt_of_mem_exitSet_clusterBall hy).le)
      (hL.norm_sub_le_of_isCoordinateLift hΦ hx'V hx'x) hL.exists_quadratic_exitSet le_rfl hxx''
    calc ‖b - b'‖ ≤ 8 * d * M * C₁ * s := h
      _ ≤ (8 * d * M * C₁ + 4 * c / μ₀) * s := by nlinarith
  · -- the slope bound suffices
    have h₁ : ‖b - b'‖ ≤ 2 * c * R := by
      calc ‖b - b'‖ ≤ ‖b‖ + ‖b'‖ := norm_sub_le _ _
        _ ≤ 2 * c * R := by linarith
    have h₂ : 2 * c * R ≤ 4 * c / μ₀ * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ₀]
      nlinarith
    linarith

/-! ### Approximate supports -/

/-- **Approximate support.** Let `z ∈ A` maximize `g - ⟪b, Φ⟫` over `A`, with `|b| ≤ c R`,
`R > 0`. Suppose that `|g(y) / R² - Ψ(y / R)| ≤ δ` and `|Φ(y) - y| ≤ δ₂ R` on `A`, and that every
`Y ∈ B̄_h(z / R)` lies within `δ₁` of a point `y / R`, `y ∈ A`, with `Ψ(Y) ≤ Ψ(y / R) + e₁`. Then
`z / R` maximizes `Ψ - ⟪b / R, ·⟫` on `B̄_h(z / R)` up to `2 δ + e₁ + c (δ₁ + 2 δ₂)`. -/
theorem le_add_of_isMaxOn_of_forall {R c δ δ₁ δ₂ e₁ h : ℝ} (hR : 0 < R) {A : Set (Site d)}
    {g : Site d → ℝ} {Φ : Site d → Space d} {Ψ : Space d → ℝ} {b : Space d} {z : Site d}
    (hzA : z ∈ A) (hmax : IsMaxOn (fun y => g y - ⟪b, Φ y⟫) A z) (hb : ‖b‖ ≤ c * R)
    (hg : ∀ y ∈ A, |g y / R ^ 2 - Ψ (R⁻¹ • toEuclidean y)| ≤ δ)
    (hΦ : ∀ y ∈ A, ‖Φ y - toEuclidean y‖ ≤ δ₂ * R)
    (hnet : ∀ Y ∈ closedBall (R⁻¹ • toEuclidean z) h, ∃ y ∈ A,
      dist (R⁻¹ • toEuclidean y) Y < δ₁ ∧ Ψ Y ≤ Ψ (R⁻¹ • toEuclidean y) + e₁) :
    ∀ Y ∈ closedBall (R⁻¹ • toEuclidean z) h,
      Ψ Y - ⟪R⁻¹ • b, Y⟫ ≤ Ψ (R⁻¹ • toEuclidean z) - ⟪R⁻¹ • b, R⁻¹ • toEuclidean z⟫ +
        (2 * δ + e₁ + c * (δ₁ + 2 * δ₂)) := by
  intro Y hY
  obtain ⟨y, hyA, hyY, hΨY⟩ := hnet Y hY
  have hu : ‖R⁻¹ • b‖ ≤ c := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
    linarith
  have hc : 0 ≤ c := (norm_nonneg _).trans hu
  -- the maximality, divided by `R²`
  have hR2 : 0 < R ^ 2 := by positivity
  have hscale : ∀ w : Site d, (g w - ⟪b, Φ w⟫) / R ^ 2 =
      g w / R ^ 2 - ⟪R⁻¹ • b, R⁻¹ • Φ w⟫ := fun w => by
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp
  have hmax₀ : g y - ⟪b, Φ y⟫ ≤ g z - ⟪b, Φ z⟫ := isMaxOn_iff.1 hmax y hyA
  have hmax' := div_le_div_of_nonneg_right hmax₀ hR2.le
  rw [hscale, hscale] at hmax'
  -- the tilts
  have hΦR : ∀ w ∈ A, ‖R⁻¹ • Φ w - R⁻¹ • toEuclidean w‖ ≤ δ₂ := fun w hw => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_le_iff₀ hR]
    linarith [hΦ w hw]
  have htilt_y : |⟪R⁻¹ • b, R⁻¹ • Φ y⟫ - ⟪R⁻¹ • b, Y⟫| ≤ c * (δ₁ + δ₂) := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have h₁ : ‖R⁻¹ • Φ y - Y‖ ≤ δ₂ + δ₁ := by
      calc ‖R⁻¹ • Φ y - Y‖ = ‖(R⁻¹ • Φ y - R⁻¹ • toEuclidean y) + (R⁻¹ • toEuclidean y - Y)‖ := by
            congr 1
            abel
        _ ≤ ‖R⁻¹ • Φ y - R⁻¹ • toEuclidean y‖ + ‖R⁻¹ • toEuclidean y - Y‖ := norm_add_le _ _
        _ ≤ δ₂ + δ₁ := add_le_add (hΦR y hyA) (by rw [← dist_eq_norm]; exact hyY.le)
    calc ‖R⁻¹ • b‖ * ‖R⁻¹ • Φ y - Y‖ ≤ c * (δ₂ + δ₁) :=
          mul_le_mul hu h₁ (norm_nonneg _) hc
      _ = c * (δ₁ + δ₂) := by ring
  have htilt_z : |⟪R⁻¹ • b, R⁻¹ • Φ z⟫ - ⟪R⁻¹ • b, R⁻¹ • toEuclidean z⟫| ≤ c * δ₂ := by
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hu (hΦR z hzA) (norm_nonneg _) hc)
  have hgy := (abs_le.1 (hg y hyA)).1
  have hgz := (abs_le.1 (hg z hzA)).2
  linarith [(abs_le.1 htilt_y).1, (abs_le.1 htilt_y).2, (abs_le.1 htilt_z).1,
    (abs_le.1 htilt_z).2]

/-! ### Many supports -/

/-- **Many supporting slopes with bounded thresholds.** See the module docstring. The hypothesis
`hcount` is the slope-volume count for the threshold `T` with tail moments `I T₀`, and `hI`
says that these tail moments tend to zero. -/
theorem exists_supports (hd : 0 < d) {ω : Config d} {θ : ℝ} (hθ : 0 < θ)
    (hdens : HasDensityInput d θ ω) {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω 0 Φ)
    {T : Config d → ℝ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (hT1 : ∀ ω', 1 ≤ T ω')
    (hT : ∀ x ∈ infiniteCluster ω, ∀ s : ℝ, T (shiftConfig x ω) ≤ s →
      LocalLiftProps ω x s (1 / (48 * d)) C₁)
    {I : ℕ → ℝ} (hI : Tendsto I atTop (𝓝 0))
    (hcount : ∀ (T₀ : ℕ) (c ρ K : ℝ), 0 < c → 0 < ρ → 0 ≤ K →
      (2 * ρ + 1) ^ d * K ^ d * I T₀ < c ^ d / 2 →
      ∀ᶠ R in atTop, ∀ (A : Finset (Site d)) (𝒮 : Site d → Set (Space d)),
        (∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ * R) →
        closedBall (0 : Space d) (c * R) ⊆ ⋃ x ∈ A, 𝒮 x →
        (∀ x ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x, dist b b' ≤ K * T (shiftConfig x ω)) →
        ∃ B ⊆ A, c ^ d / (2 * (K * T₀) ^ d) * R ^ d ≤ B.card ∧
          ∀ x ∈ B, (𝒮 x).Nonempty ∧ T (shiftConfig x ω) ≤ T₀)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {X₀ : Space d} {ρ γ : ℝ} (hρ : 0 < ρ)
    (hγ : 0 < γ) {U : Set (Space d)} (hU : IsOpen U) (hBU : closedBall X₀ ρ ⊆ U)
    {Ψ : Space d → ℝ} (hΨ : ContDiffOn ℝ 1 Ψ U) (hgap : ∀ Y ∈ sphere X₀ ρ, Ψ Y + γ ≤ Ψ X₀)
    {g : ℕ → Site d → ℝ}
    (hg : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |g k y / R k ^ 2 - Ψ ((R k)⁻¹ • toEuclidean y)| ≤ δ)
    {M : ℝ} (hLg : ∀ᶠ k in atTop, ∀ y ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |laplacian ω (g k) y| ≤ M) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ L δ' : ℝ, 0 < δ' → ∀ᶠ k in atTop,
      ∃ (B : Finset (Site d)) (b : Site d → Space d), c₀ * R k ^ d ≤ B.card ∧ ∀ z ∈ B,
        z ∈ clusterBallAt ω (R k • X₀) (R k * ρ) ∧ T (shiftConfig z ω) ≤ T₀ ∧
        dist (toEuclidean z) (R k • X₀) + L ≤ R k * ρ ∧ ‖b z‖ ≤ C₀ * R k ∧
        IsMaxOn (fun y => g k y - ⟪b z, Φ y⟫)
          (clusterBallAt ω (R k • X₀) (R k * ρ) : Set (Site d)) z ∧
        ‖gradient Ψ ((R k)⁻¹ • toEuclidean z) - (R k)⁻¹ • b z‖ ≤ δ' ∧
        ∀ y ∈ B, ‖b z - b y‖ ≤ C₀ * (dist (toEuclidean z) (toEuclidean y) + T₀) := by
  classical
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- the interior margin
  have hnear : ∀ δ > 0, ∀ᶠ k in atTop, ∃ y ∈ infiniteCluster ω,
      dist ((R k)⁻¹ • toEuclidean y) X₀ < δ := fun δ hδ => by
    filter_upwards [hdens.eventually_forall_exists_dist_lt hθ hR isCompact_singleton hδ]
      with k hk
    exact hk X₀ rfl
  have hΨc : ContinuousOn Ψ (closedBall X₀ ρ) := hΨ.continuousOn.mono hBU
  obtain ⟨μ₀, c, hμ₀, hμ₀ρ, hc, hmargin⟩ :=
    exists_eventually_dist_le_of_isMaxOn hΦ hR hρ hγ hΨc hgap hg hnear
  -- the constants
  set M' := max M 0 with hM'
  have hM'0 : 0 ≤ M' := le_max_right _ _
  set K₁ : ℝ := 8 * d * M' * C₁ + 4 * c / μ₀ with hK₁
  have hK₁0 : 0 < K₁ := by
    have : 0 ≤ 8 * d * M' * C₁ := by positivity
    have : 0 < 4 * c / μ₀ := by positivity
    linarith
  set ρ' : ℝ := ‖X₀‖ + ρ with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  obtain ⟨T₀, hT₀1, hT₀⟩ : ∃ T₀ : ℕ, 1 ≤ T₀ ∧
      (2 * ρ' + 1) ^ d * K₁ ^ d * I T₀ < c ^ d / 2 := by
    have hlim : Tendsto (fun T₀ => (2 * ρ' + 1) ^ d * K₁ ^ d * I T₀) atTop (𝓝 0) := by
      simpa using hI.const_mul ((2 * ρ' + 1) ^ d * K₁ ^ d)
    obtain ⟨T₀, hT₀⟩ := ((hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < c ^ d / 2))).and
      (eventually_ge_atTop 1)).exists
    exact ⟨T₀, hT₀.2, hT₀.1⟩
  have hT₀R : (1 : ℝ) ≤ T₀ := by exact_mod_cast hT₀1
  set c₀ : ℝ := c ^ d / (2 * (K₁ * T₀) ^ d) with hc₀
  set C₀ : ℝ := 48 * d * K₁ + c with hC₀
  have hC₀0 : 0 < C₀ := by positivity
  refine ⟨c₀, C₀, by positivity, hC₀0, T₀, hT₀1, fun L δ' hδ' => ?_⟩
  -- the gradient closeness
  have hsub : closedBall X₀ (ρ - μ₀ + μ₀ / 2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hBU
  obtain ⟨h, e, hh, hhμ, he, hgrad⟩ :=
    norm_gradient_sub_le_of_forall_le hU hΨ (half_pos hμ₀) hsub hδ'
  obtain ⟨η, hη, hηuc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall X₀ ρ).uniformContinuousOn_of_continuous hΨc) (e / 4) (by positivity)
  set δ₁ : ℝ := min η (min (μ₀ / 2) (e / (8 * (c + 1)))) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hη (lt_min (half_pos hμ₀) (by positivity))
  have hδ₁η : δ₁ ≤ η := min_le_left _ _
  have hδ₁μ : δ₁ ≤ μ₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁e : δ₁ ≤ e / (8 * (c + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  set δ₂ : ℝ := e / (16 * (c + 1)) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  have hce : c * (e / (8 * (c + 1))) ≤ e / 8 := by
    have h₀ : c * (e / (8 * (c + 1))) = e / 8 * (c / (c + 1)) := by
      field_simp
    rw [h₀]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith
  have herr : 2 * (e / 8) + e / 4 + c * (δ₁ + 2 * δ₂) ≤ e := by
    have h₁ : c * δ₁ ≤ e / 8 :=
      (mul_le_mul_of_nonneg_left hδ₁e hc.le).trans hce
    have h₂ : c * (2 * δ₂) ≤ e / 8 := by
      rw [hδ₂, show 2 * (e / (16 * (c + 1))) = e / (8 * (c + 1)) by field_simp; ring]
      exact hce
    linarith
  have hS : 0 < ‖X₀‖ + ρ + 1 := by positivity
  have hLμ : ∀ᶠ k in atTop, L ≤ μ₀ * R k :=
    (hR.const_mul_atTop hμ₀).eventually (eventually_ge_atTop L)
  filter_upwards [hmargin, hR.eventually (hcount T₀ c ρ' K₁ hc hρ'0 hK₁0.le hT₀), hg (e / 8)
      (by positivity), hLg, hdens.eventually_forall_exists_dist_lt hθ hR
      (isCompact_closedBall X₀ (ρ - μ₀ / 2)) hδ₁0,
    hR.eventually (hΦ.eventually_norm_sub_toEuclidean_le hS hδ₂0), hR.eventually_gt_atTop 0,
    hLμ, hnear μ₀ hμ₀]
    with k hmk hck hgk hLgk hnetk hΦk hRk hLk ⟨y₀, hy₀V, hy₀⟩
  set Rk := R k with hRk_def
  set A := clusterBallAt ω (Rk • X₀) (Rk * ρ) with hA_def
  have hy₀A : y₀ ∈ A :=
    (mem_clusterBallAt_smul_iff hRk).2 ⟨hy₀V, mem_ball.2 (hy₀.trans hμ₀ρ)⟩
  have hAne : A.Nonempty := ⟨y₀, hy₀A⟩
  have hLgk' : ∀ y ∈ A, |laplacian ω (g k) y| ≤ M' := fun y hy =>
    (hLgk y hy).trans (le_max_left _ _)
  -- the counting
  set 𝒮 : Site d → Set (Space d) := fun x =>
    {b | b ∈ closedBall (0 : Space d) (c * Rk) ∧
      IsMaxOn (fun y => g k y - ⟪b, Φ y⟫) (A : Set (Site d)) x} with h𝒮
  have hbox : ∀ x ∈ A, ∀ i, |(x i : ℝ)| ≤ ρ' * Rk := fun x hx i => by
    have h₁ : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
      simpa using PiLp.norm_apply_le (toEuclidean x) i
    have h₂ : ‖toEuclidean x‖ ≤ ‖Rk • X₀‖ + Rk * ρ := by
      have := norm_le_norm_add_norm_sub' (toEuclidean x) (Rk • X₀)
      rw [← dist_eq_norm] at this
      linarith [(mem_clusterBallAt.1 hx).1]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRk] at h₂
    rw [hρ']
    linarith
  have hlip : ∀ x ∈ A, ∀ x' ∈ A, ∀ b ∈ 𝒮 x, ∀ b' ∈ 𝒮 x', ∀ s : ℝ, T (shiftConfig x ω) ≤ s →
      48 * d * dist (toEuclidean x) (toEuclidean x') ≤ s → ‖b - b'‖ ≤ K₁ * s := by
    intro x hx x' hx' b hb b' hb' s hTs hxs
    have hbn : ‖b‖ ≤ c * Rk := by simpa using hb.1
    have hb'n : ‖b'‖ ≤ c * Rk := by simpa using hb'.1
    exact norm_sub_le_of_isMaxOn_clusterBallAt hd hΦ hμ₀ hc.le hM'0 hC₁ hx hx'
      (hmk b hbn x hx hb.2) hbn hb'n hb.2 hb'.2 hLgk' ((hT1 _).trans hTs) hxs
      (hT x (mem_clusterBallAt.1 hx).2 s hTs)
  obtain ⟨B, hBA, hBcard, hB⟩ := hck A 𝒮 hbox
    (subset_biUnion_setOf_isMaxOn hAne (g k) Φ _)
    (fun x hx b hb b' hb' => by
      rw [dist_eq_norm]
      exact hlip x hx x hx b hb b' hb' _ le_rfl
        (by rw [dist_self, mul_zero]; linarith [hT1 (shiftConfig x ω)]))
  set b : Site d → Space d := fun x => if h : (𝒮 x).Nonempty then h.some else 0 with hb_def
  have hb𝒮 : ∀ x ∈ B, b x ∈ 𝒮 x := fun x hx => by
    simp only [hb_def, (hB x hx).1, ↓reduceDIte]
    exact (hB x hx).1.some_mem
  refine ⟨B, b, hBcard, fun z hz => ?_⟩
  have hzA := hBA hz
  have hbz := hb𝒮 z hz
  have hbzn : ‖b z‖ ≤ c * Rk := by simpa using hbz.1
  have hzm := hmk (b z) hbzn z hzA hbz.2
  have hcC : c * Rk ≤ C₀ * Rk := by
    have : 0 ≤ 48 * d * K₁ * Rk := by positivity
    rw [hC₀]
    linarith
  refine ⟨hzA, (hB z hz).2, by linarith, hbzn.trans hcC, hbz.2, ?_, ?_⟩
  · -- the slope is close to the gradient
    have hX : (Rk)⁻¹ • toEuclidean z ∈ closedBall X₀ (ρ - μ₀) := by
      rw [mem_closedBall, dist_inv_smul_eq hRk, inv_mul_le_iff₀ hRk]
      exact hzm
    refine hgrad _ hX _ fun Y hY => ?_
    have hYK : Y ∈ closedBall X₀ (ρ - μ₀ / 2) := by
      rw [mem_closedBall] at hY hX ⊢
      linarith [dist_triangle Y ((Rk)⁻¹ • toEuclidean z) X₀]
    have hsupp := le_add_of_isMaxOn_of_forall (A := (A : Set (Site d))) (δ := e / 8)
      (δ₁ := δ₁) (δ₂ := δ₂) (e₁ := e / 4) (h := h) hRk hzA hbz.2 hbzn hgk
      (fun y hy => hΦk y (mem_clusterBallAt.1 hy).2 (by
        have := norm_le_norm_add_norm_sub' (toEuclidean y) (Rk • X₀)
        rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hRk] at this
        linarith [(mem_clusterBallAt.1 hy).1]))
      (fun Y' hY' => by
        have hY'K : Y' ∈ closedBall X₀ (ρ - μ₀ / 2) := by
          rw [mem_closedBall] at hY' hX ⊢
          linarith [dist_triangle Y' ((Rk)⁻¹ • toEuclidean z) X₀]
        obtain ⟨y, hyV, hyY⟩ := hnetk Y' hY'K
        have hyB : (Rk)⁻¹ • toEuclidean y ∈ ball X₀ ρ := by
          rw [mem_ball]
          rw [mem_closedBall] at hY'K
          linarith [dist_triangle ((Rk)⁻¹ • toEuclidean y) Y' X₀]
        refine ⟨y, (mem_clusterBallAt_smul_iff hRk).2 ⟨hyV, hyB⟩, hyY, ?_⟩
        have hρμ : ρ - μ₀ / 2 ≤ ρ := by linarith
        have h₁ := hηuc Y' (closedBall_subset_closedBall hρμ hY'K) _
          (ball_subset_closedBall hyB) (by rw [dist_comm]; exact hyY.trans_le hδ₁η)
        rw [Real.dist_eq] at h₁
        linarith [(abs_lt.1 h₁).1, (abs_lt.1 h₁).2]) Y hY
    linarith
  · -- the Lipschitz bound
    intro y hy
    have hbys := hb𝒮 y hy
    set s : ℝ := T (shiftConfig z ω) + 48 * d * dist (toEuclidean z) (toEuclidean y) with hs
    have hdist : 0 ≤ 48 * d * dist (toEuclidean z) (toEuclidean y) := by positivity
    have h₁ := hlip z hzA y (hBA hy) (b z) hbz (b y) hbys s (by linarith)
      (by linarith [hT1 (shiftConfig z ω)])
    have hTz := (hB z hz).2
    calc ‖b z - b y‖ ≤ K₁ * s := h₁
      _ ≤ K₁ * (T₀ + 48 * d * dist (toEuclidean z) (toEuclidean y)) :=
          mul_le_mul_of_nonneg_left (by linarith) hK₁0.le
      _ ≤ C₀ * (dist (toEuclidean z) (toEuclidean y) + T₀) := by
          have hdz : 0 ≤ dist (toEuclidean z) (toEuclidean y) := dist_nonneg
          have h₁ : 0 ≤ (48 * d - 1) * K₁ * T₀ := by
            have : (0 : ℝ) ≤ 48 * d - 1 := by linarith
            positivity
          have h₂ : 0 ≤ c * (dist (toEuclidean z) (toEuclidean y) + T₀) := by positivity
          rw [hC₀]
          linarith

end SandpileBall
