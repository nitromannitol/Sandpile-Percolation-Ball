import SandpilePercolationBall.LocalDensity.TangentCentre
import SandpilePercolationBall.LocalDensity.ListCatchParts
import SandpilePercolationBall.LocalDensity.Rounding
import SandpilePercolationBall.Lifts.TangentRateWindow
import SandpilePercolationBall.Percolation.BondSupplyEnvironment
import SandpilePercolationBall.Green.MixedKernelGradient

/-!
# The tangent estimate, almost surely for all large scales

The differences in display `(tangent)` of the linear estimates (LE7) for the tangent solution
`H_R` on `D_R = V ∩ B_{R ρ}(R X₀)`, and its almost sure form `TangentEventually`.

* **Deterministic form** (`exists_abs_tangentSolution_sub_sub_fderiv_le`). If all scales
  `s ≥ T₀` are good at every site within `R (ρ + 1)` of `R X₀`, with `T₀ ≤ R^μ`,
  `μ = 1/(256 d²)`, then at every site `x ∈ V` with `|x - R X₀| < R (ρ - η)`, for a coordinate
  lift `Φ` and `y ∈ V` with `|y - x| ≤ 1`,
  `|H_R(x) - H_R(y) - R DP_t(x / R) (Φ(x) - Φ(y))| ≤ C R^{1 - 1/(64 d)}`. The window
  `V ∩ B_{R η}(x)` lies in `D_R`, where the values estimate
  (`exists_abs_tangentSolution_sub_le_rpow`) holds; the differences follow from the values on the
  window (`exists_abs_sub_sub_fderiv_le_of_window`). The Green thresholds on the window are at
  most `T₀ / 10` since the scale `T₀` is good at each of its sites.
* **Almost sure form** (`tangentEventually`). Almost every configuration is a lift environment
  (`ae_isLiftEnvironment`): for all large `l`, all scales `s ≥ (log (l + 2))^{C₁ + 1}` are good at
  every site of the box of radius `l`. With `R = n^{1/d}` and `l = ⌈R (|X₀| + ρ + 1)⌉`, the box
  contains the sites within `R (ρ + 1)` of `R X₀`, and the polylogarithmic threshold is at most
  `R^μ` for all large `n`. The exponent `γ = 1/(64 d)` does not depend on the margin `δ`; the
  constant does, through `η = δ / 2`.

## Main results

* `exists_abs_tangentSolution_sub_sub_fderiv_le`: the differences, deterministically.
* `tangentEventually`: `TangentEventually d p κ` from the good-cube and Green function estimates
  and the density tail.
-/

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **`(tangent)`, differences, for balls with any centre.** Let `d ≥ 2`, `θ, κ > 0`, let `P` be
a harmonic quadratic, `X₀ ∈ ℝ^d`, `ρ, η > 0` and `t` real. There are `C ≥ 0`, `R₁ ≥ 1` and `T₁`,
depending only on these data and on `C₀`, `C_g`, with the following property. Let `g` be the
normalized Green function for the conductivity `θ κ` with `(dg)` beyond the thresholds `T`. Let
`R ≥ R₁` and `T₁ ≤ T₀ ≤ R^μ`, `μ = 1/(256 d²)`, and suppose that at every site within `R (ρ + 1)`
of `R X₀` all scales `s ≥ T₀` are good. Let `x ∈ V` with `|x - R X₀| < R (ρ - η)`, let `Φ` be a
coordinate lift at `x` and `y ∈ V` with `|y - x| ≤ 1`. Then the tangent solution `H` satisfies
`|H(x) - H(y) - R DP_t(x / R) (Φ(x) - Φ(y))| ≤ C R^{1 - 1/(64 d)}`, where
`P_t = tangentProfile d κ t ρ X₀ P`. -/
theorem exists_abs_tangentSolution_sub_sub_fderiv_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (C₀ Cg : ℝ) {P : Space d → ℝ} (hP : IsHarmonicQuadratic P) (X₀ : Space d)
    {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (t : ℝ) :
    ∃ C R₁ T₁ : ℝ, 0 ≤ C ∧ 1 ≤ R₁ ∧
      ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d (θ * κ) ω g → HasGreenAsymptotics d (θ * κ) Cg ω g T →
      ∀ R T₀ : ℝ, R₁ ≤ R → T₁ ≤ T₀ → T₀ ≤ R ^ (1 / (256 * d ^ 2 : ℝ)) →
      (∀ z : Site d, dist (toEuclidean z) (R • X₀) ≤ R * (ρ + 1) →
        ∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      ∀ x ∈ infiniteCluster ω, dist (toEuclidean x) (R • X₀) < R * (ρ - η) →
      ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ →
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        |tangentSolution ω X₀ ρ P t R x - tangentSolution ω X₀ ρ P t R y -
            R * fderiv ℝ (tangentProfile d κ t ρ X₀ P) (R⁻¹ • toEuclidean x) (Φ x - Φ y)| ≤
          C * R ^ (1 - 1 / (64 * d : ℝ)) := by
  obtain ⟨Cv, R₁v, T₁v, hCv, hR₁v, hval⟩ :=
    exists_abs_tangentSolution_sub_le_rpow hd hθ hκ C₀ Cg hP X₀ hρ t
  have hPt : ContDiff ℝ 2 (tangentProfile d κ t ρ X₀ P) :=
    contDiff_tangentProfile (contDiff_of_mem_harmonicPolys hP.mem_harmonicPolys_two) κ t ρ X₀
  obtain ⟨C, R₁w, T₁w, hC, -, hwin⟩ :=
    exists_abs_sub_sub_fderiv_le_of_window hd hθ hκ C₀ Cg hPt (‖X₀‖ + ρ) hη hCv t
  refine ⟨C, max R₁v R₁w, max (max T₁v T₁w) 0, hC, hR₁v.trans (le_max_left _ _), ?_⟩
  intro ω g T hg hasym R T₀ hR hT₀ hT₀μ hgood x hxV hx Φ hΦ y hyV hxy
  have hR0 : 0 < R := by linarith [hR₁v.trans ((le_max_left _ _).trans hR)]
  have hT₀0 : 0 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hval' := hval ω g T hg hasym R T₀ ((le_max_left _ _).trans hR)
    ((le_max_left _ _).trans ((le_max_left _ _).trans hT₀)) hT₀μ hgood
  -- the window `V ∩ B_{R η}(x)` lies in `D_R`
  have hsub : ∀ w ∈ clusterBall ω x (R * η), w ∈ clusterBallAt ω (R • X₀) (R * ρ) := by
    intro w hw
    obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
    refine mem_clusterBallAt.2 ⟨?_, hwV⟩
    calc dist (toEuclidean w) (R • X₀)
        ≤ dist (toEuclidean w) (toEuclidean x) + dist (toEuclidean x) (R • X₀) :=
          dist_triangle _ _ _
      _ < R * η + R * (ρ - η) := add_lt_add hwx hx
      _ = R * ρ := by ring
  have hρ1 : R * (ρ - η) ≤ R * (ρ + 1) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
  have hxn : ‖toEuclidean x‖ ≤ (‖X₀‖ + ρ) * R := by
    have h₁ := norm_le_norm_add_norm_sub' (toEuclidean x) (R • X₀)
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR0] at h₁
    have h₂ : R * (ρ - η) ≤ R * ρ := mul_le_mul_of_nonneg_left (by linarith) hR0.le
    have h₃ : (‖X₀‖ + ρ) * R = R * ‖X₀‖ + R * ρ := by ring
    linarith
  have hthr : ∀ w ∈ clusterBall ω x (R * η), T w ≤ R ^ (1 / (256 * d ^ 2 : ℝ)) := by
    intro w hw
    have hwD := mem_clusterBallAt.1 (hsub w hw)
    have hρρ : R * ρ ≤ R * (ρ + 1) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
    have h₁ := (hgood w (hwD.1.le.trans hρρ) T₀ le_rfl).2 w hwD.2
      (by rw [dist_self]; positivity)
    linarith
  exact hwin ω g T hg hasym R T₀ x ((le_max_right _ _).trans hR)
    ((le_max_right _ _).trans ((le_max_left _ _).trans hT₀)) hT₀μ hxV hxn
    (hgood x (hx.le.trans hρ1)) hthr _
    (fun w hw => laplacian_dirichletSolution (clusterBallAt_subset ω _ _) _ _ (hsub w hw))
    (fun w hw => hval' w (hsub w hw)) Φ hΦ y hyV hxy

/-- The threshold `(log (l + 2))^{C₁ + 1}` of the box of radius `l = ⌈R A⌉` is at most `R^μ` once
it is at most `l^{μ / 2}` and `R ≥ 2 A ≥ 2`. -/
private lemma goodScaleThreshold_ceil_le_rpow {C₁ R A μ : ℝ} (hA : 1 ≤ A) (hRA : 2 * A ≤ R)
    (hμ : 0 < μ)
    (h : goodScaleThreshold C₁ (⌈R * A⌉₊ : ℝ) ^ 1 * (⌈R * A⌉₊ : ℝ) ^ (-(μ / 2)) < 1) :
    goodScaleThreshold C₁ (⌈R * A⌉₊ : ℝ) ≤ R ^ μ := by
  set l : ℝ := (⌈R * A⌉₊ : ℝ) with hl
  have hR0 : 0 < R := by linarith
  have hRA1 : 1 ≤ R * A :=
    calc (1 : ℝ) ≤ R * 1 := by linarith
      _ ≤ R * A := mul_le_mul_of_nonneg_left hA hR0.le
  have hl0 : 0 < l := by
    rw [hl]
    exact_mod_cast Nat.ceil_pos.2 (by linarith)
  have hlR : l ≤ R ^ 2 := by
    have h₁ : l < R * A + 1 := Nat.ceil_lt_add_one (by linarith)
    have h₂ : R * (2 * A) ≤ R * R := mul_le_mul_of_nonneg_left hRA hR0.le
    have h₃ : R * (2 * A) = 2 * (R * A) := by ring
    rw [sq]
    linarith
  have hlμ : 0 < l ^ (μ / 2) := Real.rpow_pos_of_pos hl0 _
  rw [pow_one, Real.rpow_neg hl0.le, ← div_eq_mul_inv, div_lt_one hlμ] at h
  refine h.le.trans ?_
  calc l ^ (μ / 2) ≤ (R ^ 2) ^ (μ / 2) := Real.rpow_le_rpow hl0.le hlR (by positivity)
    _ = R ^ μ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le]
        congr 1
        push_cast
        ring

/-- **The tangent estimate, almost surely for all large scales** (LE7). Let `d ≥ 2`, `κ > 0`, and
assume the good-cube estimate, the density tail, and the Green function estimate for the
diffusivity `κ`. Then `TangentEventually d p κ` holds, with the exponent
`γ = 1/(64 d)`. -/
theorem tangentEventually (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ} (hκ : 0 < κ)
    (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) : TangentEventually d p κ := by
  have hd0 : d ≠ 0 := by omega
  have hθ := percolationProbability_pos (by omega) hgood
  obtain ⟨Cg, C₁, -, -, hae⟩ := ae_isLiftEnvironment hd hgood hdens hgreen
  intro X₀ ρ P t hρ hP
  refine ⟨1 / (64 * d : ℝ), by positivity, fun δ hδ => ?_⟩
  obtain ⟨C, R₁, T₁, hC, hR₁, hdet⟩ := exists_abs_tangentSolution_sub_sub_fderiv_le hd hθ hκ
    (densityConstant d 10) Cg hP X₀ hρ (half_pos hδ) t
  refine ⟨C, hC, ?_⟩
  filter_upwards [hae] with ω hω Φ hΦ
  obtain ⟨g, T, hg, hasym, -, l₀, hl₀⟩ := hω.exists_green
  set μ : ℝ := 1 / (256 * d ^ 2 : ℝ) with hμ
  have hμ0 : 0 < μ := by positivity
  set A : ℝ := ‖X₀‖ + ρ + 1 with hA
  have hA1 : 1 ≤ A := by linarith [norm_nonneg X₀]
  have hscale := tendsto_scale_atTop hd0
  have hl : Tendsto (fun n => ⌈scale d n * A⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (hscale.atTop_mul_const (by linarith))
  have hthr := (tendsto_goodScaleThreshold_pow_mul_rpow C₁ 1 (half_pos hμ0)).comp
    (tendsto_natCast_atTop_atTop.comp hl)
  filter_upwards [hscale.eventually_ge_atTop (max R₁ (2 * A)), hl.eventually_ge_atTop l₀,
    (tendsto_order.1 hthr).2 1 one_pos,
    ((tendsto_rpow_atTop hμ0).comp hscale).eventually_ge_atTop T₁] with n hn hln hgst hT₁n
  intro e he₁ he₂ he
  set R := scale d n with hR
  have hR₁R : R₁ ≤ R := (le_max_left _ _).trans hn
  have hRA : 2 * A ≤ R := (le_max_right _ _).trans hn
  have hR0 : 0 < R := by linarith
  set l : ℕ := ⌈R * A⌉₊ with hl_def
  have hgst' : goodScaleThreshold C₁ (l : ℝ) ≤ R ^ μ :=
    goodScaleThreshold_ceil_le_rpow hA1 hRA hμ0 hgst
  set T₀ : ℝ := max T₁ (goodScaleThreshold C₁ (l : ℝ)) with hT₀
  have hT₀μ : T₀ ≤ R ^ μ := max_le hT₁n hgst'
  have hgoodR : ∀ z : Site d, dist (toEuclidean z) (R • X₀) ≤ R * (ρ + 1) →
      ∀ s ≥ T₀, IsGoodScale ω (percolationProbability d p) (densityConstant d 10) T z s := by
    intro z hz s hs
    refine hl₀ l hln z (fun i => ?_) s ((le_max_right _ _).trans hs)
    have h₁ := norm_le_norm_add_norm_sub' (toEuclidean z) (R • X₀)
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hR0] at h₁
    have h₂ : R * A = R * ‖X₀‖ + R * (ρ + 1) := by rw [hA]; ring
    have h₃ : R * A ≤ (l : ℝ) := Nat.le_ceil _
    linarith [abs_apply_le_norm_toEuclidean z i]
  have hlt : R * (ρ - δ) < R * (ρ - δ / 2) := mul_lt_mul_of_pos_left (by linarith) hR0
  have h := hdet ω g T hg hasym R T₀ hR₁R (le_max_left _ _) hT₀μ hgoodR e.1 he₁
    (he.trans_lt hlt) Φ hΦ.of_center _ he₂ (dist_toEuclidean_add_unitVec e.1 e.2).le
  have hpt : paraboloid κ X₀ ρ P t = tangentProfile d κ t ρ X₀ P := rfl
  rw [bondDiff, real_inner_smul_left, ← fderiv_apply_eq_inner_gradient, hpt]
  exact h

end SandpileBall
