import SandpilePercolationBall.LocalDensity.Props
import SandpilePercolationBall.LocalDensity.TaylorPointCount
import SandpilePercolationBall.LocalDensity.StationaryThresholdLocal

/-!
# Maximizers of tilted functions lie at an interior margin

Let `V` be the infinite cluster, `R_k → ∞`, `X₀ ∈ ℝ^d`, `ρ > 0`, and let
`A_k = V ∩ B_{R_k ρ}(R_k X₀)` (`clusterBallAt`). Let `Φ` be a coordinate lift centred at the
origin and let `g_k` be functions on the lattice with `g_k(y) / R_k² → Ψ(y / R_k)` uniformly on
`A_k`, where `Ψ` is continuous on `B̄_ρ(X₀)` and has a strict gap
`Ψ(Y) + γ ≤ Ψ(X₀)` on the sphere `|Y - X₀| = ρ`.

**Theorem** (`exists_eventually_dist_le_of_isMaxOn`). There are `0 < μ₀ < ρ` and `c > 0` such
that, for all large `k`, for every slope `|b| ≤ c R_k` every maximizer `x ∈ A_k` of
`g_k - ⟪b, Φ⟫` over `A_k` satisfies `|x - R_k X₀| ≤ R_k (ρ - μ₀)`.

By uniform continuity, `Ψ ≤ Ψ(X₀) - 3γ/4` at scaled distance at least `ρ - μ₀` from `X₀`, and
`Ψ ≥ Ψ(X₀) - γ/4` near `X₀`. Comparing a site `x` near the boundary with a cluster site `y₀`
near `R_k X₀`, the difference `g_k(x) - g_k(y₀)` is at most `-3γ R_k² / 8`, while the tilt
`⟪b, Φ(x) - Φ(y₀)⟫` is at most `c R_k (2 ρ + 2) R_k = γ R_k² / 8`, because the coordinate lift is
sublinear (`IsCoordinateLift.eventually_norm_sub_toEuclidean_le`).

The density input provides, for all large `k`, cluster sites at scaled distance less than `δ`
from every point of a compact set (`HasDensityInput.eventually_forall_exists_dist_lt`).
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Scaled positions -/

/-- A site lies in `V ∩ B_{R ρ}(R X₀)` exactly when it lies in `V` and its scaled position lies in
`B_ρ(X₀)`. -/
theorem mem_clusterBallAt_smul_iff {ω : Config d} {R : ℝ} (hR : 0 < R) {X₀ : Space d}
    {ρ : ℝ} {x : Site d} :
    x ∈ clusterBallAt ω (R • X₀) (R * ρ) ↔
      x ∈ infiniteCluster ω ∧ R⁻¹ • toEuclidean x ∈ ball X₀ ρ := by
  rw [mem_clusterBallAt, mem_ball, dist_inv_smul_eq hR, and_comm,
    inv_mul_lt_iff₀ hR]

/-! ### Sublinearity of the coordinate lift -/

/-- **Sublinearity of a coordinate lift.** If `Φ` is a coordinate lift centred at the origin, then
for all `S, δ > 0` and all large `s`, `|Φ(y) - y| ≤ δ s` at every site `y` of the infinite cluster
with `|y| < S s`. -/
theorem IsCoordinateLift.eventually_norm_sub_toEuclidean_le {ω : Config d}
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω 0 Φ) {S δ : ℝ} (hS : 0 < S) (hδ : 0 < δ) :
    ∀ᶠ s : ℝ in atTop, ∀ y ∈ infiniteCluster ω, ‖toEuclidean y‖ < S * s →
      ‖Φ y - toEuclidean y‖ ≤ δ * s := by
  set ε' : ℝ := δ / ((d + 1) * S) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hi : ∀ i : Fin d, ∀ᶠ s' : ℝ in atTop,
      ballSup ω 0 s' (fun x => Φ x i - (toEuclidean x - toEuclidean 0 : Space d) i) ≤ ε' * s' := by
    intro i
    filter_upwards [Asymptotics.isLittleO_iff.1 (hΦ.isLittleO i) hε'0, eventually_ge_atTop 0]
      with s' hs' hs'0
    rwa [Real.norm_of_nonneg ballSup_nonneg, Real.norm_of_nonneg hs'0] at hs'
  have hall := (tendsto_id.const_mul_atTop hS).eventually (eventually_all.2 hi)
  filter_upwards [hall, eventually_ge_atTop 0] with s hs hs0 y hy hyS
  have hyB : y ∈ clusterBall ω 0 (S * s) := by
    refine mem_clusterBall.2 ⟨hy, ?_⟩
    rwa [toEuclidean_zero, dist_zero_right]
  have hcoord : ∀ i, |(Φ y - toEuclidean y) i| ≤ ε' * (S * s) := fun i => by
    have h₁ := (abs_le_ballSup
      (h := fun x => Φ x i - (toEuclidean x - toEuclidean 0 : Space d) i) hyB).trans (hs i)
    simpa only [toEuclidean_zero, sub_zero, PiLp.sub_apply, id] using h₁
  calc ‖Φ y - toEuclidean y‖ ≤ ∑ i, |(Φ y - toEuclidean y) i| := norm_le_sum_abs _
    _ ≤ ∑ _i : Fin d, ε' * (S * s) := Finset.sum_le_sum fun i _ => hcoord i
    _ = d * (ε' * (S * s)) := by simp
    _ = d / (d + 1) * (δ * s) := by
        rw [hε']
        field_simp
    _ ≤ 1 * (δ * s) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
    _ = δ * s := one_mul _

/-! ### Cluster sites are dense at large scales -/

/-- **Cluster sites are dense at large scales.** Under the density input with density `θ > 0`,
for every compact `K ⊆ ℝ^d` and `δ > 0`, for all large `k` every point of `K` lies within `δ` of
the scaled position `y / R_k` of some site `y` of the infinite cluster. -/
theorem HasDensityInput.eventually_forall_exists_dist_lt {θ : ℝ} (hθ : 0 < θ) {ω : Config d}
    (hdens : HasDensityInput d θ ω) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {K : Set (Space d)} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ Y ∈ K, ∃ y ∈ infiniteCluster ω,
      dist ((R k)⁻¹ • toEuclidean y) Y < δ := by
  obtain ⟨t, -, htfin, hcover⟩ := finite_cover_balls_of_compact hK (half_pos hδ)
  have hball : ∀ c ∈ t, ∀ᶠ k in atTop, ∃ y ∈ infiniteCluster ω,
      (R k)⁻¹ • toEuclidean y ∈ ball c (δ / 2) := by
    intro c _
    have hlim := hdens.tendsto_card_ball hR c (δ / 2)
    have hpos : 0 < θ * volume.real (ball c (δ / 2)) :=
      mul_pos hθ (measureReal_ball_pos c (half_pos hδ))
    filter_upwards [hlim.eventually (lt_mem_nhds hpos)] with k hk
    have hne : ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c (δ / 2)},
        (1 : ℝ) ≠ 0 := right_ne_zero_of_mul hk.ne'
    obtain ⟨y, hyV, hy⟩ := nonempty_of_finsum_mem_ne_zero hne
    exact ⟨y, hyV, hy⟩
  filter_upwards [(htfin.eventually_all).2 hball] with k hk Y hY
  obtain ⟨c, hc, hYc⟩ := Set.mem_iUnion₂.1 (hcover hY)
  obtain ⟨y, hyV, hy⟩ := hk c hc
  refine ⟨y, hyV, ?_⟩
  calc dist ((R k)⁻¹ • toEuclidean y) Y ≤ dist ((R k)⁻¹ • toEuclidean y) c + dist c Y :=
        dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add (mem_ball.1 hy) (by rw [dist_comm]; exact mem_ball.1 hYc)
    _ = δ := add_halves δ

/-! ### The interior margin -/

/-- From `|a / R² - p| ≤ δ` with `R > 0`: `R² (p - δ) ≤ a ≤ R² (p + δ)`. -/
theorem mul_sub_le_and_le_mul_add_of_abs_div_sub_le {a p δ R : ℝ} (hR : 0 < R)
    (h : |a / R ^ 2 - p| ≤ δ) : R ^ 2 * (p - δ) ≤ a ∧ a ≤ R ^ 2 * (p + δ) := by
  have hR2 : 0 < R ^ 2 := by positivity
  have e : a = R ^ 2 * (a / R ^ 2) := by field_simp
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  constructor
  · rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hR2.le
  · rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hR2.le

/-- A continuous function with a strict gap `Ψ(Y) + γ ≤ Ψ(X₀)` on the sphere `|Y - X₀| = ρ` is
at most `Ψ(X₀) - 3γ/4` on a shell `ρ - μ₀ ≤ |Y - X₀| ≤ ρ`, and at least `Ψ(X₀) - γ/4` on the ball
`|Y - X₀| < μ₀`, for some `0 < μ₀ < ρ`. -/
theorem exists_shell_le_of_gap {X₀ : Space d} {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    {Ψ : Space d → ℝ} (hΨ : ContinuousOn Ψ (closedBall X₀ ρ))
    (hgap : ∀ Y ∈ sphere X₀ ρ, Ψ Y + γ ≤ Ψ X₀) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ < ρ ∧
      (∀ Y ∈ closedBall X₀ ρ, ρ - μ₀ ≤ dist Y X₀ → Ψ Y ≤ Ψ X₀ - 3 * γ / 4) ∧
      ∀ Y ∈ closedBall X₀ ρ, dist Y X₀ < μ₀ → Ψ X₀ - γ / 4 ≤ Ψ Y := by
  obtain ⟨η, hη, hηuc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall X₀ ρ).uniformContinuousOn_of_continuous hΨ) (γ / 4) (by positivity)
  set μ₀ := min η ρ / 2 with hμ₀
  have hμ₀0 : 0 < μ₀ := half_pos (lt_min hη hρ)
  have hμ₀η : μ₀ < η := (half_lt_self (lt_min hη hρ)).trans_le (min_le_left _ _)
  have hμ₀ρ : μ₀ < ρ := (half_lt_self (lt_min hη hρ)).trans_le (min_le_right _ _)
  refine ⟨μ₀, hμ₀0, hμ₀ρ, fun Y hY hYd => ?_, fun Y hY hYd => ?_⟩
  · set r := dist Y X₀ with hr
    have hr0 : 0 < r := by linarith
    set Y' := X₀ + (ρ / r) • (Y - X₀) with hY'
    have hnorm : ‖Y - X₀‖ = r := (dist_eq_norm Y X₀).symm
    have hY'S : Y' ∈ sphere X₀ ρ := by
      rw [mem_sphere, dist_eq_norm, hY', add_sub_cancel_left, norm_smul, hnorm, Real.norm_eq_abs,
        abs_of_pos (div_pos hρ hr0), div_mul_cancel₀ _ hr0.ne']
    have hYY' : dist Y Y' < η := by
      have hrρ : r ≤ ρ := mem_closedBall.1 hY
      have e : Y - Y' = (1 - ρ / r) • (Y - X₀) := by
        rw [hY', sub_smul, one_smul]
        abel
      rw [dist_eq_norm, e, norm_smul, hnorm, Real.norm_eq_abs]
      have h₁ : |1 - ρ / r| * r = ρ - r := by
        rw [abs_of_nonpos (by rw [sub_nonpos, le_div_iff₀ hr0]; linarith)]
        field_simp
        ring
      rw [h₁]
      linarith
    have h₁ := hηuc Y hY Y' (sphere_subset_closedBall hY'S) hYY'
    rw [Real.dist_eq] at h₁
    have h₂ := hgap Y' hY'S
    linarith [(abs_lt.1 h₁).2]
  · have h₁ := hηuc Y hY X₀ (mem_closedBall_self hρ.le) (hYd.trans hμ₀η)
    rw [Real.dist_eq] at h₁
    linarith [(abs_lt.1 h₁).1]

/-- **Maximizers at an interior margin.** Let `Φ` be a coordinate lift centred at the origin,
`R_k → ∞`, and `A_k = V ∩ B_{R_k ρ}(R_k X₀)`. Let `Ψ` be continuous on `B̄_ρ(X₀)` with the gap
`Ψ(Y) + γ ≤ Ψ(X₀)` on the sphere `|Y - X₀| = ρ`, `γ > 0`, and let `g_k(y) / R_k² → Ψ(y / R_k)`
uniformly on `A_k`. Suppose that cluster sites `y` with `y / R_k` arbitrarily close to `X₀` exist
for all large `k`. Then there are `0 < μ₀ < ρ` and `c > 0` such that for all large `k`, every
maximizer `x ∈ A_k` of `g_k - ⟪b, Φ⟫` over `A_k` with `|b| ≤ c R_k` satisfies
`|x - R_k X₀| ≤ R_k (ρ - μ₀)`. -/
theorem exists_eventually_dist_le_of_isMaxOn {ω : Config d} {Φ : Site d → Space d}
    (hΦ : IsCoordinateLift ω 0 Φ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {X₀ : Space d}
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) {Ψ : Space d → ℝ}
    (hΨ : ContinuousOn Ψ (closedBall X₀ ρ)) (hgap : ∀ Y ∈ sphere X₀ ρ, Ψ Y + γ ≤ Ψ X₀)
    {g : ℕ → Site d → ℝ}
    (hg : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |g k y / R k ^ 2 - Ψ ((R k)⁻¹ • toEuclidean y)| ≤ δ)
    (hnear : ∀ δ > 0, ∀ᶠ k in atTop, ∃ y ∈ infiniteCluster ω,
      dist ((R k)⁻¹ • toEuclidean y) X₀ < δ) :
    ∃ μ₀ c : ℝ, 0 < μ₀ ∧ μ₀ < ρ ∧ 0 < c ∧ ∀ᶠ k in atTop, ∀ b : Space d, ‖b‖ ≤ c * R k →
      ∀ x ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
        IsMaxOn (fun y => g k y - ⟪b, Φ y⟫) (clusterBallAt ω (R k • X₀) (R k * ρ) : Set _) x →
        dist (toEuclidean x) (R k • X₀) ≤ R k * (ρ - μ₀) := by
  obtain ⟨μ₀, hμ₀, hμ₀ρ, hfar, hclose⟩ := exists_shell_le_of_gap hρ hγ hΨ hgap
  set c : ℝ := γ / (8 * (2 * ρ + 2)) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨μ₀, c, hμ₀, hμ₀ρ, hc0, ?_⟩
  have hS : 0 < ‖X₀‖ + ρ + 1 := by positivity
  filter_upwards [hg (γ / 16) (by positivity), hnear μ₀ hμ₀,
    hR.eventually (hΦ.eventually_norm_sub_toEuclidean_le hS one_pos), hR.eventually_gt_atTop 0]
    with k hgk ⟨y₀, hy₀V, hy₀⟩ hΦk hRk b hb x hx hmax
  by_contra hxfar
  push Not at hxfar
  set Rk := R k
  have hy₀A : y₀ ∈ clusterBallAt ω (Rk • X₀) (Rk * ρ) :=
    (mem_clusterBallAt_smul_iff hRk).2 ⟨hy₀V, mem_ball.2 (hy₀.trans hμ₀ρ)⟩
  have hFle : g k y₀ - ⟪b, Φ y₀⟫ ≤ g k x - ⟪b, Φ x⟫ := isMaxOn_iff.1 hmax y₀ hy₀A
  -- values of `g` at `x` and `y₀`
  obtain ⟨hxR, hxV⟩ := mem_clusterBallAt.1 hx
  have hxB : Rk⁻¹ • toEuclidean x ∈ closedBall X₀ ρ :=
    ball_subset_closedBall ((mem_clusterBallAt_smul_iff hRk).1 hx).2
  have hxd : ρ - μ₀ ≤ dist (Rk⁻¹ • toEuclidean x) X₀ := by
    rw [dist_inv_smul_eq hRk, le_inv_mul_iff₀ hRk]
    linarith
  have hΨx := hfar _ hxB hxd
  have hy₀B : Rk⁻¹ • toEuclidean y₀ ∈ closedBall X₀ ρ :=
    mem_closedBall.2 (hy₀.le.trans hμ₀ρ.le)
  have hΨy₀ := hclose _ hy₀B hy₀
  have hgx := (mul_sub_le_and_le_mul_add_of_abs_div_sub_le hRk (hgk x hx)).2
  have hgy₀ := (mul_sub_le_and_le_mul_add_of_abs_div_sub_le hRk (hgk y₀ hy₀A)).1
  -- the tilt
  have hy₀R : dist (toEuclidean y₀) (Rk • X₀) < Rk * ρ := (mem_clusterBallAt.1 hy₀A).1
  have hnormX : ∀ y : Site d, dist (toEuclidean y) (Rk • X₀) < Rk * ρ →
      ‖toEuclidean y‖ < (‖X₀‖ + ρ + 1) * Rk := fun y hy => by
    have h₁ := norm_le_norm_add_norm_sub' (toEuclidean y) (Rk • X₀)
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hRk] at h₁
    nlinarith
  have hΦx := hΦk x hxV (hnormX x hxR)
  have hΦy₀ := hΦk y₀ hy₀V (hnormX y₀ hy₀R)
  have hxy₀ : ‖toEuclidean x - toEuclidean y₀‖ ≤ 2 * ρ * Rk := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (toEuclidean x) (toEuclidean y₀) (Rk • X₀)]
  have hΦdiff : ‖Φ x - Φ y₀‖ ≤ (2 * ρ + 2) * Rk := by
    have e : Φ x - Φ y₀ = (Φ x - toEuclidean x) - (Φ y₀ - toEuclidean y₀) +
        (toEuclidean x - toEuclidean y₀) := by abel
    rw [e]
    linarith [norm_add_le (Φ x - toEuclidean x - (Φ y₀ - toEuclidean y₀))
      (toEuclidean x - toEuclidean y₀), norm_sub_le (Φ x - toEuclidean x)
      (Φ y₀ - toEuclidean y₀)]
  have htilt : |⟪b, Φ x⟫ - ⟪b, Φ y₀⟫| ≤ c * Rk * ((2 * ρ + 2) * Rk) := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul hb hΦdiff (norm_nonneg _) (by positivity)
  have hctilt : c * Rk * ((2 * ρ + 2) * Rk) = Rk ^ 2 * (γ / 8) := by
    rw [hc]
    field_simp
  rw [hctilt] at htilt
  have hR2 : 0 < Rk ^ 2 := by positivity
  have key : Rk ^ 2 * (Ψ (Rk⁻¹ • toEuclidean x) + γ / 16) + Rk ^ 2 * (γ / 8) <
      Rk ^ 2 * (Ψ (Rk⁻¹ • toEuclidean y₀) - γ / 16) := by
    rw [← mul_add]
    exact mul_lt_mul_of_pos_left (by linarith) hR2
  linarith [(abs_le.1 htilt).1, (abs_le.1 htilt).2]

end SandpileBall
