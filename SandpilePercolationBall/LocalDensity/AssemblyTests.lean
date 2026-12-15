import SandpilePercolationBall.LocalDensity.AssemblySupports
import SandpilePercolationBall.LocalDensity.AssemblyCentre
import SandpilePercolationBall.LocalDensity.AssemblyTangent
import SandpilePercolationBall.LocalDensity.TaylorPoint
import SandpilePercolationBall.Sandpile.OneStep
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Many centers where the equation fails

Fix a configuration `ω` with the Green function and density inputs, harmonic coordinates `Φ` and a
stationary minimal scale `T`. Let `-Δ v_k` be stable sandpiles with no forbidden subconfiguration
on the scaled balls with `v_k / R_k² → W` locally uniformly, where `W` is `C¹` on `O`. Let `D` be
a `GapData` for `W`: a sign `ε`, a number `β > 0`, a ball `B̄_ρ(X₀) ⊆ O`, a harmonic quadratic
`P`, the number `t = λ + ε β` and the paraboloid `P_t`, such that `ε (W - P_t)` exceeds its values
on the sphere `|Y - X₀| = ρ` at `X₀` by `β ρ² / (8 d κ)`, and `|∇W| ≥ 2 c_*` on the ball.

**Theorem** (`exists_test_centres`). There are `c₀, C₀ > 0` and an integer `T₀` such that for
every integer `m ≥ T₀` large in terms of `β, t, λ`, for all large `k`, there are at least
`c₀ R_k^d` sites `z` of `V` with `B_{C_A m}(z) ⊆ B_{R_k ρ}(R_k X₀)` and slopes `b_z ∈ ζ m ℤ^d`
with `|b_z| ≤ C₀ R_k`, `|b_z - b_y| ≤ C₀ (|z - y| + m)`, `|R_k ∇P_t(z / R_k) + b_z| ≥ c_* R_k`,
and such that `r_z(b_z)` lies in `B_z(β / (8 d κ))` whenever `IsTorsionGoodAt` holds at `z`.

These are the centers used in Section 5.3 to prove Theorem 3.3. The sites are the maximizers of
`ε (v_k - H_k) - ⟪b, Φ⟫` given by `exists_supports`, where `H_k = tangentSolution`, and the slopes
are `ε b` rounded to `ζ m ℤ^d`. The lower bound on `|R_k ∇P_t(z / R_k) + b_z|` holds because
`b / R_k` is close to `∇(ε (W - P_t))(z / R_k)`.
-/

open MeasureTheory Filter Topology Metric
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Calculus -/

/-- The norm of the gradient is the norm of the derivative. -/
theorem norm_gradient_eq_norm_fderiv (f : Space d → ℝ) (X : Space d) :
    ‖gradient f X‖ = ‖fderiv ℝ f X‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

/-- The gradient of `ε (f - h)`. -/
theorem gradient_const_mul_sub {f h : Space d → ℝ} {X : Space d} (hf : DifferentiableAt ℝ f X)
    (hh : DifferentiableAt ℝ h X) (ε : ℝ) :
    gradient (fun Y => ε * (f Y - h Y)) X = ε • (gradient f X - gradient h X) := by
  refine HasGradientAt.gradient ?_
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sub]
  have hf' := hf.hasGradientAt.hasFDerivAt
  have hh' := hh.hasGradientAt.hasFDerivAt
  exact (hf'.sub hh').const_mul ε

/-- The paraboloid `P_t` of `GapData` is `C¹`. -/
theorem GapData.contDiff_Pt (D : GapData d) (lam κ : ℝ) : ContDiff ℝ 1 (D.Pt lam κ) := by
  obtain ⟨-, c, ℓ, b, -, hQ⟩ := D.poly.isHarmonicQuadratic
  have hP : D.poly.toFun = fun Y => c + ℓ Y + b Y Y / 2 := funext hQ
  have h : D.Pt lam κ = fun X => (c + ℓ X + b X X / 2) +
      D.t lam * (D.ρ ^ 2 - ‖X - D.X₀‖ ^ 2) / (2 * d * κ) := by
    funext X
    rw [GapData.Pt, hP]
  rw [h]
  have hn : ContDiff ℝ 1 (fun X : Space d => ‖X - D.X₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiff ℝ 1 (fun X => c + ℓ X + b X X / 2) := by fun_prop
  exact hq.add ((contDiff_const.mul (contDiff_const.sub hn)).div_const _)

/-- The paraboloid `P_t` of `GapData` is `paraboloid` for its data. -/
theorem GapData.paraboloid_eq_Pt (D : GapData d) (lam κ : ℝ) :
    paraboloid κ D.X₀ D.ρ D.poly.toFun (D.t lam) = D.Pt lam κ := rfl

/-- **Lower bound on `|R g_P + b_z|`.** Let `R > 0`, `ε = ±1`, `g_Ψ = ε (g_W - g_P)` with
`|g_W| ≥ 2 c_*`, `|g_Ψ - b / R| ≤ c_* / 2` and `|ε b - b_z| ≤ c_* R / 2`. Then
`|R g_P + b_z| ≥ c_* R`. -/
theorem le_norm_smul_add_of_norm_sub_le {R ε cstar : ℝ} (hR : 0 < R) (hε : ε = 1 ∨ ε = -1)
    {gW gP gΨ b bz : Space d} (hgΨ : gΨ = ε • (gW - gP)) (hW : 2 * cstar ≤ ‖gW‖)
    (hclose : ‖gΨ - R⁻¹ • b‖ ≤ cstar / 2) (hround : ‖ε • b - bz‖ ≤ cstar * R / 2) :
    cstar * R ≤ ‖R • gP + bz‖ := by
  have hεn : ‖ε‖ = 1 := by rcases hε with h | h <;> simp [h]
  have hRR : R • R⁻¹ • b = b := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hsplit : R • gP + bz = R • gW - ε • (R • (gΨ - R⁻¹ • b)) - (ε • b - bz) := by
    subst hgΨ
    rcases hε with rfl | rfl
    · simp only [one_smul, smul_sub, hRR]
      abel
    · simp only [neg_smul, one_smul, smul_sub, smul_neg, hRR]
      abel
  have h₁ : ‖R • gW‖ = R * ‖gW‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have h₂ : ‖ε • (R • (gΨ - R⁻¹ • b))‖ ≤ R * (cstar / 2) := by
    rw [norm_smul, hεn, one_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left hclose hR.le
  have h₃ := norm_sub_norm_le (R • gW) (ε • (R • (gΨ - R⁻¹ • b)))
  have h₄ := norm_sub_norm_le (R • gW - ε • (R • (gΨ - R⁻¹ • b))) (ε • b - bz)
  rw [← hsplit] at h₄
  have h₅ : R * (2 * cstar) ≤ R * ‖gW‖ := mul_le_mul_of_nonneg_left hW hR.le
  nlinarith

/-! ### Convergence and Laplacian bounds -/

/-- The set `V ∩ B_r(c)` consists of cluster sites. -/
theorem coe_clusterBallAt_subset (ω : Config d) (c : Space d) (r : ℝ) :
    (clusterBallAt ω c r : Set (Site d)) ⊆ infiniteCluster ω :=
  fun _ hx => (mem_clusterBallAt.1 hx).2

/-- The scaled ball `V ∩ B_{R ρ}(R X₀)`, as a set. -/
theorem coe_clusterBallAt_smul_eq {ω : Config d} {R : ℝ} (hR : 0 < R) (X₀ : Space d) (ρ : ℝ) :
    (clusterBallAt ω (R • X₀) (R * ρ) : Set (Site d)) =
      {x | x ∈ infiniteCluster ω ∧ R⁻¹ • toEuclidean x ∈ ball X₀ ρ} := by
  ext x
  exact mem_clusterBallAt_smul_iff hR

/-- The Laplacian of `ε (v - H)` on the scaled ball is bounded by `2 d + |t|` when `v` is stable
there and `-Δ H = t`. -/
theorem abs_laplacian_const_mul_sub_le {ω : Config d} {Dom : Set (Site d)} {v : Site d → ℤ}
    {H : Site d → ℝ} {ε t : ℝ} (hε : ε = 1 ∨ ε = -1) (hst : IsStableOn ω (laplacian ω v) Dom)
    (hH : ∀ x ∈ Dom, laplacian ω H x = t) {y : Site d} (hy : y ∈ Dom) :
    |laplacian ω (fun x => ε * ((v x : ℝ) - H x)) y| ≤ 2 * d + |t| := by
  have hL : laplacian ω (fun x => ε * ((v x : ℝ) - H x)) y =
      ε * (((laplacian ω v y : ℤ) : ℝ) - t) := by
    rw [laplacian_const_mul_apply]
    congr 1
    have h := congrFun (laplacian_sub (ω := ω) (fun x => (v x : ℝ)) H) y
    simp only [Pi.sub_apply] at h
    rw [show (fun x => (v x : ℝ) - H x) = (fun x => (v x : ℝ)) - H from rfl, h,
      laplacian_intCast, hH y hy]
  have hεa : |ε| = 1 := by rcases hε with h | h <;> simp [h]
  rw [hL, abs_mul, hεa, one_mul]
  obtain ⟨h₀, h₁⟩ := hst y hy
  have h₂ : (degree ω y : ℤ) ≤ 2 * d := by exact_mod_cast degree_le ω y
  have h₃ : (0 : ℝ) ≤ ((laplacian ω v y : ℤ) : ℝ) := by exact_mod_cast h₀
  have h₄ : ((laplacian ω v y : ℤ) : ℝ) ≤ 2 * d := by
    have : laplacian ω v y ≤ 2 * d := by omega
    exact_mod_cast this
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h₃]
  linarith

/-- Sites of `V ∩ B_{R ρ}(R X₀)` lie in the cube `[-(|X₀| + ρ) R, (|X₀| + ρ) R]^d`. -/
theorem abs_apply_le_of_mem_clusterBallAt {ω : Config d} {R ρ : ℝ} (hR : 0 < R) {X₀ : Space d}
    {x : Site d} (hx : x ∈ clusterBallAt ω (R • X₀) (R * ρ)) (i : Fin d) :
    |(x i : ℝ)| ≤ (‖X₀‖ + ρ) * R := by
  have h₁ : |(x i : ℝ)| ≤ ‖toEuclidean x‖ := by
    simpa using PiLp.norm_apply_le (toEuclidean x) i
  have h₂ := norm_le_norm_add_norm_sub' (toEuclidean x) (R • X₀)
  rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at h₂
  linarith [(mem_clusterBallAt.1 hx).1]

/-- For `ε = ±1`: `|b - ε b_z| = |ε b - b_z|`. -/
theorem norm_sub_smul_eq {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (b bz : Space d) :
    ‖b - ε • bz‖ = ‖ε • b - bz‖ := by
  rcases hε with rfl | rfl
  · simp
  · rw [neg_one_smul, neg_one_smul, sub_neg_eq_add, ← norm_neg, neg_add']

/-! ### Many centers -/

/-- **Many centers where the equation fails.** See the module docstring. The hypotheses `hT`,
`hI` and `hcount` are the properties of the minimal scale used in `exists_supports`. -/
theorem exists_test_centres (hd : 2 ≤ d) {θ κ lam : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω 0 Φ)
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
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {O : Set (Space d)} (hO : IsOpen O)
    {v : ℕ → Site d → ℤ} {W : Space d → ℝ} (hW : ContDiffOn ℝ 1 W O)
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r} ∧
        IsBurnable ω (laplacian ω (v k))
          {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r})
    (hconv : ∀ K : Set (Space d), IsCompact K → K ⊆ O → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
        |(v k x : ℝ) / R k ^ 2 - W ((R k)⁻¹ • toEuclidean x)| < ε)
    (D : GapData d) (hDε : D.ε = 1 ∨ D.ε = -1) (hDβ : 0 < D.β) (hDρ : 0 < D.radius)
    (hDc : 0 < D.cstar) (hDO : closedBall D.X₀ D.ρ ⊆ O)
    (hDgap : ∀ Y ∈ sphere D.X₀ D.ρ, D.ε * (W Y - D.Pt lam κ Y) + D.β / (8 * d * κ) * D.ρ ^ 2 ≤
      D.ε * (W D.X₀ - D.Pt lam κ D.X₀))
    (hDgrad : ∀ Y ∈ closedBall D.X₀ D.ρ, 2 * D.cstar ≤ ‖fderiv ℝ W Y‖)
    {ζ χ : ℝ} (hζ : 0 < ζ)
    (hsmall : (√d * 3 + 2 * |D.t lam| + 3 * |D.t lam| / (2 * d * κ) + |lam| + 1) * (χ + ζ) ≤
      D.β / (8 * d * κ)) (A : ℕ) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ ∃ T₀ : ℕ, ∀ m : ℕ, T₀ ≤ m →
      8 * d * κ * (√d * 3 + 2 * |D.t lam| + 3 * |D.t lam| / (2 * d * κ) + |lam| + 1) <
        D.β * m →
      ∀ᶠ k in atTop, ∃ (B : Finset (Site d)) (bz : Site d → Space d),
        c₀ * R k ^ d ≤ B.card ∧
        (∀ x ∈ B, ∀ i, |(x i : ℝ)| ≤ (‖D.X₀‖ + D.ρ) * R k) ∧ ∀ z ∈ B,
          z ∈ infiniteCluster ω ∧
          dist (toEuclidean z) (R k • D.X₀) + torsionRadius d A * m ≤ R k * D.ρ ∧
          (∃ k' : Site d, bz z = (ζ * m) • toEuclidean k') ∧
          ‖bz z‖ ≤ C₀ * R k ∧
          (∀ y ∈ B, ‖bz z - bz y‖ ≤ C₀ * (dist (toEuclidean z) (toEuclidean y) + m)) ∧
          D.cstar * R k ≤ ‖testSlope κ D.X₀ D.ρ D.poly.toFun (D.t lam) (R k) z (bz z)‖ ∧
          (IsTorsionGoodAt ω κ χ A m z →
            testPhase ω (tangentSolution ω D.X₀ D.ρ D.poly.toFun (D.t lam) (R k)) Φ
              (D.t lam) A m z (bz z) ∈ testEvent ω z m lam (D.β / (8 * d * κ))) := by
  classical
  have hd0 : 0 < d := by omega
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd0
  have hρ : 0 < D.ρ := Rat.cast_pos.2 hDρ
  have hβ : (0 : ℝ) < D.β := Rat.cast_pos.2 hDβ
  have hcs : (0 : ℝ) < D.cstar := Rat.cast_pos.2 hDc
  have hε : (D.ε : ℝ) = 1 ∨ (D.ε : ℝ) = -1 := by
    rcases hDε with h | h <;> simp [h]
  have hεa : |(D.ε : ℝ)| = 1 := by rcases hε with h | h <;> simp [h]
  -- the tilted function and its limit
  set Ψ : Space d → ℝ := fun Y => (D.ε : ℝ) * (W Y - D.Pt lam κ Y) with hΨ_def
  have hΨ : ContDiffOn ℝ 1 Ψ O :=
    contDiffOn_const.mul (hW.sub (D.contDiff_Pt lam κ).contDiffOn)
  have hγ : 0 < (D.β : ℝ) / (8 * d * κ) * D.ρ ^ 2 := by positivity
  set H : ℕ → Site d → ℝ := fun k => tangentSolution ω D.X₀ D.ρ D.poly.toFun (D.t lam) (R k)
    with hH_def
  set g : ℕ → Site d → ℝ := fun k y => (D.ε : ℝ) * ((v k y : ℝ) - H k y) with hg_def
  have hg : ∀ δ > 0, ∀ᶠ k in atTop, ∀ y ∈ clusterBallAt ω (R k • D.X₀) (R k * D.ρ),
      |g k y / R k ^ 2 - Ψ ((R k)⁻¹ • toEuclidean y)| ≤ δ := by
    intro δ hδ
    filter_upwards [hconv (closedBall D.X₀ D.ρ) (isCompact_closedBall _ _) hDO (δ / 2)
        (half_pos hδ),
      eventually_abs_tangentSolution_sub_le (κ := κ) hd hθ hκ hgreen hdens D.X₀ hρ
        D.poly.isHarmonicQuadratic (D.t lam) hR (half_pos hδ),
      hR.eventually_gt_atTop 0] with k h₁ h₂ hRk y hy
    obtain ⟨hyV, hyB⟩ := (mem_clusterBallAt_smul_iff hRk).1 hy
    have e₁ := h₁ y hyV (ball_subset_closedBall hyB)
    have e₂ := h₂ y hy
    rw [D.paraboloid_eq_Pt] at e₂
    have hR2 : 0 < R k ^ 2 := by positivity
    have e₃ : |H k y / R k ^ 2 - D.Pt lam κ ((R k)⁻¹ • toEuclidean y)| ≤ δ / 2 := by
      have h₀ : H k y / R k ^ 2 - D.Pt lam κ ((R k)⁻¹ • toEuclidean y) =
          (H k y - R k ^ 2 * D.Pt lam κ ((R k)⁻¹ • toEuclidean y)) / R k ^ 2 := by
        field_simp
      rw [h₀, abs_div, abs_of_pos hR2, div_le_iff₀ hR2]
      exact e₂
    have h₀ : g k y / R k ^ 2 - Ψ ((R k)⁻¹ • toEuclidean y) = (D.ε : ℝ) *
        (((v k y : ℝ) / R k ^ 2 - W ((R k)⁻¹ • toEuclidean y)) -
          (H k y / R k ^ 2 - D.Pt lam κ ((R k)⁻¹ • toEuclidean y))) := by
      simp only [hg_def, hΨ_def]
      ring
    rw [h₀, abs_mul, hεa, one_mul]
    refine (abs_sub _ _).trans ?_
    linarith
  have hLg : ∀ᶠ k in atTop, ∀ y ∈ clusterBallAt ω (R k • D.X₀) (R k * D.ρ),
      |laplacian ω (g k) y| ≤ 2 * d + |D.t lam| := by
    filter_upwards [hstab D.X₀ D.ρ hρ hDO, hR.eventually_gt_atTop 0] with k hk hRk y hy
    rw [← coe_clusterBallAt_smul_eq hRk] at hk
    exact abs_laplacian_const_mul_sub_le hε hk.1
      (fun x hx => laplacian_dirichletSolution (coe_clusterBallAt_subset ω _ _) _ _ hx) hy
  -- the maximizers
  obtain ⟨c₀, C₀', hc₀, hC₀', T₀, -, hsup⟩ := exists_supports hd0 hθ hdens hΦ hC₁ hT1 hT hI
    hcount hR hρ hγ hO hDO hΨ hDgap hg hLg
  refine ⟨c₀, C₀' + √d * ζ, hc₀, by positivity, T₀, fun m hT₀m hlarge => ?_⟩
  have hCmem : 0 < 8 * d * κ * (√d * 3 + 2 * |D.t lam| + 3 * |D.t lam| / (2 * d * κ) +
      |lam| + 1) := by positivity
  have hm0 : (0 : ℝ) < m := by
    by_contra h
    push Not at h
    nlinarith
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have hζm : 0 < ζ * m := by positivity
  have hCA : (m : ℝ) + 1 ≤ torsionRadius d A * m := by
    have : (2 : ℝ) ≤ torsionRadius d A := by
      have : 2 ≤ torsionRadius d A := by
        rw [torsionRadius]
        nlinarith
      exact_mod_cast this
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    nlinarith
  filter_upwards [hsup (torsionRadius d A * m) (D.cstar / 2) (by positivity),
    hstab D.X₀ D.ρ hρ hDO, hR.eventually_ge_atTop (m : ℝ),
    hR.eventually_ge_atTop (√d * (ζ * m) / D.cstar), hR.eventually_gt_atTop 0]
    with k ⟨B, b, hBcard, hB⟩ hk hRm hRc hRk
  rw [← coe_clusterBallAt_smul_eq hRk] at hk
  choose kz hkz using fun z => exists_norm_sub_smul_toEuclidean_le hζm ((D.ε : ℝ) • b z)
  refine ⟨B, fun z => (ζ * m) • toEuclidean (kz z), hBcard,
    fun x hx i => abs_apply_le_of_mem_clusterBallAt hRk (hB x hx).1 i, fun z hz => ?_⟩
  obtain ⟨hzA, hTz, hzm, hbz, hmax, hgradz, -⟩ := hB z hz
  have hzV : z ∈ infiniteCluster ω := (mem_clusterBallAt.1 hzA).2
  have hround := hkz z
  have hsdζ : 0 ≤ √d * (ζ * m) := by positivity
  have hεb : ∀ y, ‖(D.ε : ℝ) • b y‖ = ‖b y‖ := fun y => by rw [norm_smul, Real.norm_eq_abs, hεa,
    one_mul]
  refine ⟨hzV, hzm, ⟨kz z, rfl⟩, ?_, ?_, ?_, ?_⟩
  · -- the bound on the slope
    have h₁ := norm_sub_le ((D.ε : ℝ) • b z) ((D.ε : ℝ) • b z - (ζ * m) • toEuclidean (kz z))
    rw [sub_sub_cancel, hεb] at h₁
    have h₂ : √d * (ζ * m) ≤ √d * ζ * R k := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRm hζ.le) (by positivity)
    have h₃ : ‖(ζ * m) • toEuclidean (kz z)‖ ≤ C₀' * R k + √d * (ζ * m) / 2 := by
      linarith [hbz, hround]
    calc ‖(ζ * m) • toEuclidean (kz z)‖ ≤ C₀' * R k + √d * (ζ * m) / 2 := h₃
      _ ≤ (C₀' + √d * ζ) * R k := by linarith
  · -- the Lipschitz bound
    intro y hy
    have hlip := (hB z hz).2.2.2.2.2.2 y hy
    have hy' := hkz y
    have hT₀m' : (T₀ : ℝ) ≤ m := by exact_mod_cast hT₀m
    have hdist : 0 ≤ dist (toEuclidean z) (toEuclidean y) := dist_nonneg
    have hsplit : (ζ * m) • toEuclidean (kz z) - (ζ * m) • toEuclidean (kz y) =
        ((ζ * m) • toEuclidean (kz z) - (D.ε : ℝ) • b z) +
          (D.ε : ℝ) • (b z - b y) + ((D.ε : ℝ) • b y - (ζ * m) • toEuclidean (kz y)) := by
      rw [smul_sub]
      abel
    have hεbb : ‖(D.ε : ℝ) • (b z - b y)‖ = ‖b z - b y‖ := by
      rw [norm_smul, Real.norm_eq_abs, hεa, one_mul]
    rw [hsplit]
    have e₁ := norm_add_le (((ζ * m) • toEuclidean (kz z) - (D.ε : ℝ) • b z) +
      (D.ε : ℝ) • (b z - b y)) ((D.ε : ℝ) • b y - (ζ * m) • toEuclidean (kz y))
    have e₂ := norm_add_le ((ζ * m) • toEuclidean (kz z) - (D.ε : ℝ) • b z)
      ((D.ε : ℝ) • (b z - b y))
    rw [hεbb] at e₂
    rw [norm_sub_rev] at hround
    have h₁ : C₀' * (dist (toEuclidean z) (toEuclidean y) + T₀) ≤
        C₀' * (dist (toEuclidean z) (toEuclidean y) + m) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₀'.le
    have h₂ : 0 ≤ √d * ζ * dist (toEuclidean z) (toEuclidean y) := by positivity
    have h₃ : (C₀' + √d * ζ) * (dist (toEuclidean z) (toEuclidean y) + m) =
        C₀' * (dist (toEuclidean z) (toEuclidean y) + m) +
          √d * ζ * dist (toEuclidean z) (toEuclidean y) + √d * (ζ * m) := by ring
    rw [h₃]
    linarith
  · -- the lower bound on `|R ∇P_t(z / R) + b_z|`
    have hX : (R k)⁻¹ • toEuclidean z ∈ ball D.X₀ D.ρ :=
      ((mem_clusterBallAt_smul_iff hRk).1 hzA).2
    have hXO : (R k)⁻¹ • toEuclidean z ∈ O := hDO (ball_subset_closedBall hX)
    have hWd : DifferentiableAt ℝ W ((R k)⁻¹ • toEuclidean z) :=
      ((hW.differentiableOn one_ne_zero) _ hXO).differentiableAt (hO.mem_nhds hXO)
    have hPd : DifferentiableAt ℝ (D.Pt lam κ) ((R k)⁻¹ • toEuclidean z) :=
      ((D.contDiff_Pt lam κ).differentiable one_ne_zero) _
    have hgΨ := gradient_const_mul_sub hWd hPd (D.ε : ℝ)
    have hWn : 2 * (D.cstar : ℝ) ≤ ‖gradient W ((R k)⁻¹ • toEuclidean z)‖ := by
      rw [norm_gradient_eq_norm_fderiv]
      exact hDgrad _ (ball_subset_closedBall hX)
    have hr : ‖(D.ε : ℝ) • b z - (ζ * m) • toEuclidean (kz z)‖ ≤ D.cstar * R k / 2 := by
      refine hround.trans ?_
      rw [div_le_iff₀ hcs] at hRc
      linarith
    have := le_norm_smul_add_of_norm_sub_le hRk hε hgΨ hWn hgradz hr
    rw [testSlope, D.paraboloid_eq_Pt]
    exact this
  · -- `r_z(b_z)` lies in `B_z`
    intro htors
    have hβt : (D.ε : ℝ) * (D.t lam - lam) = D.β := by
      rw [GapData.t, add_sub_cancel_left, ← mul_assoc]
      rcases hε with h | h <;> rw [h] <;> ring
    have hDom : ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) < m + 1 →
        y ∈ (clusterBallAt ω (R k • D.X₀) (R k * D.ρ) : Set (Site d)) := fun y hyV hyz => by
      refine mem_clusterBallAt.2 ⟨?_, hyV⟩
      calc dist (toEuclidean y) (R k • D.X₀)
          ≤ dist (toEuclidean y) (toEuclidean z) + dist (toEuclidean z) (R k • D.X₀) :=
            dist_triangle _ _ _
        _ < R k * D.ρ := by linarith
    have hb : ‖b z - (D.ε : ℝ) • ((ζ * m) • toEuclidean (kz z))‖ ≤ √d * ζ * m := by
      rw [norm_sub_smul_eq hε]
      have : √d * (ζ * m) / 2 ≤ √d * ζ * m := by
        rw [mul_assoc]
        linarith
      linarith
    exact testPhase_mem_testEvent hd0 hκ hε hβt hm1 hΦ hzV hDom hk.1 hk.2
      (fun x hx => laplacian_dirichletSolution (coe_clusterBallAt_subset ω _ _) _ _ hx) hmax hb
      (hT z hzV m (hTz.trans (by exact_mod_cast hT₀m))) htors hsmall hlarge

end SandpileBall
