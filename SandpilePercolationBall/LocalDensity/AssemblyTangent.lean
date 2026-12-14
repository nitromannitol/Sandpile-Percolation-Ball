import SandpilePercolationBall.LocalDensity.Props
import SandpilePercolationBall.Shape.TorsionEstimate
import SandpilePercolationBall.Lifts.DifferencesTangent
import SandpilePercolationBall.Lifts.LiftLiouville
import SandpilePercolationBall.Lifts.ForcingLimitHarmonic

/-!
# The tangent solution on scaled balls

Let `V` be the infinite cluster, `X₀ ∈ ℝ^d`, `ρ > 0`, `P` a harmonic quadratic and `t ∈ ℝ`. For
`R > 0` the tangent solution `H_R` (`tangentSolution`) solves `L H_R = t` on
`D_R = V ∩ B_{R ρ}(R X₀)` (`clusterBallAt`), with `H_R(x) = R² P(x / R)` off `D_R`. Under the
Green function input with conductivity `θ κ` and the density input with density `θ`, along every
sequence `R_k → ∞`, `H_{R_k}(x) = R_k² P_t(x / R_k) + o(R_k²)` uniformly on `D_{R_k}`, where
`P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)` (`paraboloid`).

## Proof

* **Lifts at the origin.** The inputs make every large scale good at the origin, so the harmonic
  polynomials of degree at most two have lifts there (`exists_isLift_zero`).
* **Values.** `Q_R(Y) = R² P(Y / R)` is a harmonic polynomial of degree at most two
  (`IsHarmonicQuadratic.mem_harmonicPolys_two`, `mul_comp_smul_mem_harmonicPolys`) with
  `|Q_R| ≤ C R²` on the ball of radius `s = (|X₀| + ρ + 2) R` about the origin, which contains
  `D_R` and its exit set. So the lift of `Q_R` is within
  `C ∑_k ‖(Q_R)_k‖ s^{k - 1/8} ≤ C R² s^{-1/8}` of `Q_R` there. The function
  `H_R - lift - t τ_{D_R}` is harmonic on `D_R` and small on its exit set, where `H_R = Q_R` and
  `τ_{D_R} = 0`; by the comparison principle,
  `H_R = Q_R + t τ_{D_R} + O(R^{2 - 1/8})` on `D_R`
  (`eventually_abs_tangentSolution_sub_sub_mul_torsion_le`).
* **Torsion.** For a site `y` within distance `d` of `R X₀`,
  `V ∩ B_{R ρ - d}(y) ⊆ D_R ⊆ V ∩ B_{R ρ + d}(y)`. By the monotonicity of the torsion function and
  the torsion estimate on both balls, `τ_{D_R}(x) = ((R ρ)² - |x - R X₀|²) / (2 d κ) + o(R²)` on
  `D_R` (`eventually_abs_torsion_clusterBallAt_sub_le`).
* Since `R² P_t(x / R) = R² P(x / R) + t ((R ρ)² - |x - R X₀|²) / (2 d κ)`
  (`sq_mul_paraboloid_inv_smul`), the two estimates combine.

## Main results

* `eventually_abs_tangentSolution_sub_le`: `H_R = R² P_t(· / R) + o(R²)` on `D_R`.
* `eventually_abs_tangentSolution_sub_sub_mul_torsion_le`: `H_R = R² P(· / R) + t τ_{D_R} + o(R²)`.
* `eventually_abs_torsion_clusterBallAt_sub_le`: the torsion of `D_R`.
-/

open Filter Topology Metric Laplacian InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Harmonic quadratics and paraboloids -/

/-- A harmonic quadratic `c + ℓ(X) + b(X, X) / 2` is a harmonic polynomial of degree at most two:
`|P(X)| ≤ (|c| + ‖ℓ‖ + ‖b‖) (1 + |X|)²`. -/
theorem IsHarmonicQuadratic.mem_harmonicPolys_two {P : Space d → ℝ}
    (hP : IsHarmonicQuadratic P) : P ∈ harmonicPolys d 2 := by
  obtain ⟨hPh, c, ℓ, b, -, hPeq⟩ := hP
  refine ⟨hPh, |c| + ‖ℓ‖ + ‖b‖, fun X => ?_⟩
  have h₁ : |ℓ X| ≤ ‖ℓ‖ * ‖X‖ := by
    rw [← Real.norm_eq_abs]
    exact ℓ.le_opNorm X
  have h₂ : |b X X| ≤ ‖b‖ * ‖X‖ * ‖X‖ := by
    rw [← Real.norm_eq_abs]
    exact b.le_opNorm₂ X X
  have hn := norm_nonneg X
  have hl := norm_nonneg ℓ
  have hb := norm_nonneg b
  have hc := abs_nonneg c
  have h₃ : |c + ℓ X + b X X / 2| ≤ |c| + |ℓ X| + |b X X| / 2 := by
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
    rw [abs_div, abs_two]
  rw [hPeq X]
  refine h₃.trans ?_
  nlinarith [mul_nonneg hc hn, mul_nonneg hl hn, mul_nonneg hb hn, mul_nonneg hc (mul_nonneg hn hn),
    mul_nonneg hl (mul_nonneg hn hn), mul_nonneg hb (mul_nonneg hn hn)]

/-- **Dilations.** If `P` is a harmonic polynomial of degree at most `j`, so is
`Y ↦ b P(c Y)`. -/
theorem mul_comp_smul_mem_harmonicPolys {j : ℕ} {P : Space d → ℝ}
    (hP : P ∈ harmonicPolys d j) (b c : ℝ) :
    (fun Y => b * P (c • Y)) ∈ harmonicPolys d j := by
  have hPc : ContDiff ℝ 2 P := contDiff_of_mem_harmonicPolys hP
  have hΔ : ∀ X, Δ P X = 0 := fun X => (hP.1 X (Set.mem_univ _)).2.self_of_nhds
  have hcomp : ContDiff ℝ 2 fun Y : Space d => P (0 + c • Y) :=
    hPc.comp (contDiff_const.add (contDiff_const_smul c))
  have hharm : HarmonicOnNhd (fun Y : Space d => P (0 + c • Y)) Set.univ := fun Y _ =>
    ⟨hcomp.contDiffAt, Filter.Eventually.of_forall fun Y' => by
      rw [laplacian_comp_add_smul hPc 0 c Y', hΔ, mul_zero]
      rfl⟩
  simp only [zero_add] at hharm
  obtain ⟨B, hB⟩ := hP.2
  have hB0 : 0 ≤ B := by
    have h := hB 0
    rw [norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  refine ⟨hharm.const_smul (c := b), |b| * B * (1 + |c|) ^ j, fun Y => ?_⟩
  have h₁ : 1 + ‖c • Y‖ ≤ (1 + |c|) * (1 + ‖Y‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    have : 0 ≤ |c| * ‖Y‖ := by positivity
    nlinarith [norm_nonneg Y, abs_nonneg c]
  rw [abs_mul]
  calc |b| * |P (c • Y)| ≤ |b| * (B * (1 + ‖c • Y‖) ^ j) :=
        mul_le_mul_of_nonneg_left (hB _) (abs_nonneg b)
    _ ≤ |b| * (B * ((1 + |c|) * (1 + ‖Y‖)) ^ j) := by
        gcongr
    _ = |b| * B * (1 + |c|) ^ j * (1 + ‖Y‖) ^ j := by rw [mul_pow]; ring

/-- **Scaling of the paraboloid.** For `R > 0`,
`R² P_t(w / R) = R² P(w / R) + t ((R ρ)² - |w - R X₀|²) / (2 d κ)`. -/
theorem sq_mul_paraboloid_inv_smul {R : ℝ} (hR : 0 < R) (κ : ℝ) (X₀ : Space d) (ρ : ℝ)
    (P : Space d → ℝ) (t : ℝ) (w : Space d) :
    R ^ 2 * paraboloid κ X₀ ρ P t (R⁻¹ • w) =
      R ^ 2 * P (R⁻¹ • w) + t * ((R * ρ) ^ 2 - ‖w - R • X₀‖ ^ 2) / (2 * d * κ) := by
  have h : R⁻¹ • w - X₀ = R⁻¹ • (w - R • X₀) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  have hn : ‖R⁻¹ • w - X₀‖ = R⁻¹ * ‖w - R • X₀‖ := by
    rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  rw [paraboloid, hn]
  field_simp

/-- The exit set of `V ∩ B_r(c)` lies at Euclidean distance less than `r + 1` from `c`. -/
theorem dist_lt_of_mem_exitSet_clusterBallAt {ω : Config d} {c : Space d} {r : ℝ} {z : Site d}
    (hz : z ∈ exitSet ω (clusterBallAt ω c r)) : dist (toEuclidean z) c < r + 1 := by
  obtain ⟨-, w, hw, hwz⟩ := mem_exitSet.1 hz
  calc dist (toEuclidean z) c ≤ dist (toEuclidean z) (toEuclidean w) + dist (toEuclidean w) c :=
        dist_triangle _ _ _
    _ < 1 + r := by
        rw [hwz.symm.dist_toEuclidean]
        exact add_lt_add_right (mem_clusterBallAt.1 hw).1 1
    _ = r + 1 := add_comm 1 r

/-! ### Lifts at the origin -/

/-- **Lifts at the origin.** Under the Green function input with conductivity `a > 0` and the
density input with density `θ > 0`, every scale `s` beyond some threshold is good at the origin,
so for every degree `j` the harmonic polynomials of degree at most `j` have lifts at the origin:
`IsLift ω 0 T₀ C j L` for some `T₀ > 0`, `C` and `L`. -/
theorem exists_isLift_zero (hd : 2 ≤ d) {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) {ω : Config d}
    (hgreen : HasGreenInput d a ω) (hdens : HasDensityInput d θ ω) (j : ℕ) :
    ∃ T₀ C : ℝ, 0 < T₀ ∧
      ∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsLift ω 0 T₀ C j L := by
  obtain ⟨Cg, C₁, -, -, T, -, hT, ⟨g, hg⟩, hasym⟩ := hgreen
  obtain ⟨C₁', -, hD⟩ := hdens
  obtain ⟨TD, -, -, hTD⟩ := hD 10
  obtain ⟨C, T₁, -, hT₁, hL⟩ := exists_isLift hd ha hθ (densityConstant d 10) Cg j
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_threshold_le_rpow_of_tendsto hT tendsto_natCast_atTop_atTop 10
      (by norm_num : (0 : ℝ) < 1 / 2)).and
    (eventually_rpow_half_le_mul tendsto_natCast_atTop_atTop (by norm_num : (0 : ℝ) < 1 / 20)))
  set T₀ : ℝ := max (max T₁ (TD 0)) (N : ℝ) with hT₀
  have hT₁T₀ : T₁ ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hgood : ∀ s ≥ T₀, IsGoodScale ω θ (densityConstant d 10) T 0 s := by
    intro s hs
    have hs1 : 1 ≤ s := hT₁.trans (hT₁T₀.trans hs)
    refine ⟨?_, fun y _ hy => ?_⟩
    · have h := hTD 0 s ((le_max_right _ _).trans ((le_max_left _ _).trans hs))
      simpa only [Nat.cast_ofNat] using h
    · set n := ⌈s⌉₊
      have hsn : s ≤ n := Nat.le_ceil s
      have hns : (n : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
      have hNn : N ≤ n := by
        have h : (N : ℝ) ≤ n := ((le_max_right _ _).trans hs).trans hsn
        exact_mod_cast h
      obtain ⟨h₁, h₂⟩ := hN n hNn
      rw [toEuclidean_zero, dist_zero_right] at hy
      calc T y ≤ (n : ℝ) ^ (1 / 2 : ℝ) := h₁ y (by linarith)
        _ ≤ 1 / 20 * n := h₂
        _ ≤ s / 10 := by linarith
  obtain ⟨L, hL⟩ := hL ω g T hg (hasym g hg) 0 T₀ hT₁T₀ hgood
  exact ⟨T₀, C, by linarith, L, hL⟩

/-! ### Torsion of `V ∩ B_{R ρ}(R X₀)` -/

/-- `|a² - b²| ≤ c (2 a + c)` when `|a - b| ≤ c` and `a, b ≥ 0`. -/
private lemma abs_sq_sub_sq_le_of_abs_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : |a - b| ≤ c) : |a ^ 2 - b ^ 2| ≤ c * (2 * a + c) := by
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a + b), mul_comm]
  have hb' : b ≤ a + c := by linarith [(abs_le.1 h).1]
  exact mul_le_mul h (by linarith) (by positivity) ((abs_nonneg _).trans h)

/-- **Torsion of `V ∩ B_{R ρ}(R X₀)`.** Under the Green function input with conductivity `θ κ`
and the density input with density `θ`, let `R_k → ∞`. For every `ε > 0`, eventually, on
`D_k = V ∩ B_{R_k ρ}(R_k X₀)`,
`|τ_{D_k}(w) - ((R_k ρ)² - |w - R_k X₀|²) / (2 d κ)| ≤ ε R_k²`. -/
theorem eventually_abs_torsion_clusterBallAt_sub_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω)
    (hdens : HasDensityInput d θ ω) (X₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ w ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |torsion ω (clusterBallAt ω (R k • X₀) (R k * ρ)) w -
          ((R k * ρ) ^ 2 - ‖toEuclidean w - R k • X₀‖ ^ 2) / (2 * d * κ)| ≤ ε * R k ^ 2 := by
  obtain ⟨C₂, -, htors⟩ := torsion_estimate_of_hasGreenInput hd hκ hθ hgreen hdens
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hK : 0 < 2 * (d : ℝ) * κ := by positivity
  set ε' : ℝ := ε / (8 * ρ ^ 2) with hε'
  have hε'0 : 0 < ε' := by positivity
  have hl : Tendsto (fun k => ⌈R k⌉₊) atTop atTop := tendsto_nat_ceil_atTop.comp hR
  have hlog := (isLittleO_log_rpow_rpow_atTop C₂ one_pos).bound
    (by positivity : (0 : ℝ) < ρ / 4)
  choose y hy using fun k => exists_dist_toEuclidean_le (R k • X₀)
  filter_upwards [hl.eventually (htors 2 ε' hε'0),
    hl.eventually (tendsto_natCast_atTop_atTop.eventually hlog),
    hR.eventually_ge_atTop (max (max 1 (ρ + d)) (max (‖X₀‖ + d)
      (max (2 * d / ρ) (6 * ρ / (κ * ε)))))] with k hk hlogk hRk w hw
  set r := R k with hr
  set l := ⌈r⌉₊ with hl_def
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hRk)
  have hrρd : ρ + d ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hRk)
  have hrX : ‖X₀‖ + d ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hRk)
  have hr0 : 0 < r := by linarith
  have hr2d : 2 * d ≤ r * ρ := by
    have h : 2 * d / ρ ≤ r :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRk))
    rwa [div_le_iff₀ hρ] at h
  have hr6 : 6 * ρ ≤ r * (κ * ε) := by
    have h : 6 * ρ / (κ * ε) ≤ r :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRk))
    rwa [div_le_iff₀ (by positivity)] at h
  have hrl : r ≤ l := Nat.le_ceil r
  have hlr : (l : ℝ) < r + 1 := Nat.ceil_lt_add_one hr0.le
  have hyk := hy k
  -- the sandwich between two lattice balls
  set D := clusterBallAt ω (r • X₀) (r * ρ) with hD
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := clusterBallAt_subset ω _ _
  have hDm : clusterBall ω (y k) (r * ρ - d) ⊆ D := fun z hz => by
    obtain ⟨hzV, hz⟩ := mem_clusterBall.1 hz
    refine mem_clusterBallAt.2 ⟨?_, hzV⟩
    calc dist (toEuclidean z) (r • X₀)
        ≤ dist (toEuclidean z) (toEuclidean (y k)) + dist (toEuclidean (y k)) (r • X₀) :=
          dist_triangle _ _ _
      _ < r * ρ := by linarith
  have hDp : D ⊆ clusterBall ω (y k) (r * ρ + d) := fun z hz => by
    obtain ⟨hz, hzV⟩ := mem_clusterBallAt.1 hz
    refine mem_clusterBall.2 ⟨hzV, ?_⟩
    calc dist (toEuclidean z) (toEuclidean (y k))
        ≤ dist (toEuclidean z) (r • X₀) + dist (r • X₀) (toEuclidean (y k)) :=
          dist_triangle _ _ _
      _ < r * ρ + d := by rw [dist_comm (r • X₀)]; linarith
  have hτm := torsion_mono hDV hDm w
  have hτp := torsion_mono (coe_clusterBall_subset _ _) hDp w
  -- the hypotheses of the torsion estimate
  have hbox : ∀ i, (|y k i| : ℝ) ≤ (l : ℝ) ^ (2 : ℝ) := fun i => by
    have h₁ := abs_apply_le_norm_toEuclidean (y k) i
    have h₂ : ‖toEuclidean (y k)‖ ≤ r * ‖X₀‖ + d := by
      have h₃ := norm_le_norm_add_norm_sub' (toEuclidean (y k)) (r • X₀)
      rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at h₃
      linarith
    have h₃ : r * ‖X₀‖ + d ≤ r * r := by nlinarith [norm_nonneg X₀]
    have h₄ : r * r ≤ (l : ℝ) ^ 2 := by nlinarith
    rw [Real.rpow_two]
    linarith
  have hlogr : Real.log l ^ C₂ ≤ r * ρ - d := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_one, Nat.abs_cast] at hlogk
    have h₁ := le_abs_self (Real.log l ^ C₂)
    have h₂ : ρ / 4 * (l : ℝ) ≤ ρ / 4 * (2 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hrl2 : r * ρ + d ≤ (l : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h₁ : r * ρ + d ≤ r * r := by nlinarith
    have h₂ : r * r ≤ (l : ℝ) ^ 2 := by nlinarith
    linarith
  have hwV : w ∈ infiniteCluster ω := (mem_clusterBallAt.1 hw).2
  have hm := hk (y k) hbox (r * ρ - d) hlogr (by linarith) w hwV
  have hp := hk (y k) hbox (r * ρ + d) (by linarith) hrl2 w hwV
  -- distances to the two centers
  set a := ‖toEuclidean w - r • X₀‖ with ha_def
  set b := dist (toEuclidean w) (toEuclidean (y k)) with hb_def
  have ha : a < r * ρ := by rw [ha_def, ← dist_eq_norm]; exact (mem_clusterBallAt.1 hw).1
  have ha0 : 0 ≤ a := norm_nonneg _
  have hab : |a - b| ≤ d := by
    have h₁ : a = dist (toEuclidean w) (r • X₀) := by rw [ha_def, dist_eq_norm]
    have h₂ := dist_triangle (toEuclidean w) (toEuclidean (y k)) (r • X₀)
    have h₃ := dist_triangle (toEuclidean w) (r • X₀) (toEuclidean (y k))
    rw [dist_comm (r • X₀)] at h₃
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have he := abs_sq_sub_sq_le_of_abs_sub_le ha0 dist_nonneg hab
  have he' : (d : ℝ) * (2 * a + d) ≤ d * (2 * (r * ρ) + d) :=
    mul_le_mul_of_nonneg_left (by linarith) hd₀.le
  have hA : 0 ≤ (r * ρ) ^ 2 - a ^ 2 := by
    have h₁ : a ^ 2 ≤ (r * ρ) ^ 2 := pow_le_pow_left₀ ha0 ha.le 2
    linarith
  have hdd : (d : ℝ) * d ≤ r * ρ * d := mul_le_mul_of_nonneg_right (by linarith) hd₀.le
  have hrd : 0 ≤ r * ρ * d := by positivity
  have he₁ : (d : ℝ) * (2 * (r * ρ) + d) = 2 * (r * ρ * d) + d * d := by ring
  have hsplit : ((r * ρ) ^ 2 - a ^ 2 + 6 * (r * ρ * d)) / (2 * d * κ) =
      ((r * ρ) ^ 2 - a ^ 2) / (2 * d * κ) + 3 * r * ρ / κ := by
    field_simp
    ring
  have hsplit' : ((r * ρ) ^ 2 - a ^ 2 - 6 * (r * ρ * d)) / (2 * d * κ) =
      ((r * ρ) ^ 2 - a ^ 2) / (2 * d * κ) - 3 * r * ρ / κ := by
    field_simp
    ring
  have hup : max 0 ((r * ρ + d) ^ 2 - b ^ 2) / (2 * d * κ) ≤
      ((r * ρ) ^ 2 - a ^ 2) / (2 * d * κ) + 3 * r * ρ / κ := by
    rw [← hsplit]
    refine div_le_div_of_nonneg_right (max_le (by linarith) ?_) hK.le
    have h₁ := (abs_le.1 he).2
    have h₂ : (r * ρ + d) ^ 2 - b ^ 2 =
        ((r * ρ) ^ 2 - a ^ 2) + 2 * (r * ρ * d) + d * d + (a ^ 2 - b ^ 2) := by ring
    rw [h₂]
    linarith
  have hlo : ((r * ρ) ^ 2 - a ^ 2) / (2 * d * κ) - 3 * r * ρ / κ ≤
      max 0 ((r * ρ - d) ^ 2 - b ^ 2) / (2 * d * κ) := by
    rw [← hsplit']
    refine div_le_div_of_nonneg_right ((le_trans ?_ (le_max_right _ _))) hK.le
    have h₁ := (abs_le.1 he).1
    have h₂ : (r * ρ - d) ^ 2 - b ^ 2 =
        ((r * ρ) ^ 2 - a ^ 2) - 2 * (r * ρ * d) + d * d + (a ^ 2 - b ^ 2) := by ring
    rw [h₂]
    have h₃ : 0 ≤ (d : ℝ) * d := by positivity
    linarith
  have hε₁ : ∀ u : ℝ, 0 ≤ u → u ≤ 2 * (r * ρ) → ε' * u ^ 2 ≤ ε / 2 * r ^ 2 := fun u hu hu' => by
    have h₁ : ε' * u ^ 2 ≤ ε' * (2 * (r * ρ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hu' 2) hε'0.le
    have h₂ : ε' * (2 * (r * ρ)) ^ 2 = ε / 2 * r ^ 2 := by
      rw [hε']
      field_simp
      ring
    linarith
  have hεm := hε₁ (r * ρ - d) (by linarith) (by linarith)
  have hεp := hε₁ (r * ρ + d) (by linarith) (by linarith)
  have h3 : 3 * r * ρ / κ ≤ ε / 2 * r ^ 2 := by
    rw [div_le_iff₀ hκ]
    have h₁ : r * (6 * ρ) ≤ r * (r * (κ * ε)) := mul_le_mul_of_nonneg_left hr6 hr0.le
    have h₂ : ε / 2 * r ^ 2 * κ = r * (r * (κ * ε)) / 2 := by ring
    rw [h₂]
    linarith
  have hm' := abs_le.1 hm
  have hp' := abs_le.1 hp
  rw [abs_le]
  constructor <;> linarith

/-! ### Comparison with the lift of the exterior values -/

/-- **Comparison with the lift of the exterior values.** Under the Green function input with
conductivity `a > 0` and the density input with density `θ > 0`, let `P` be a harmonic quadratic
and `R_k → ∞`. For every `ε > 0`, eventually, on `D_k = V ∩ B_{R_k ρ}(R_k X₀)`, the tangent
solution `H_k` satisfies `|H_k(w) - R_k² P(w / R_k) - t τ_{D_k}(w)| ≤ ε R_k²`. -/
theorem eventually_abs_tangentSolution_sub_sub_mul_torsion_le (hd : 2 ≤ d) {a θ : ℝ}
    (ha : 0 < a) (hθ : 0 < θ) {ω : Config d} (hgreen : HasGreenInput d a ω)
    (hdens : HasDensityInput d θ ω) (X₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ) {P : Space d → ℝ}
    (hP : IsHarmonicQuadratic P) (t : ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ w ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |tangentSolution ω X₀ ρ P t (R k) w - R k ^ 2 * P ((R k)⁻¹ • toEuclidean w) -
          t * torsion ω (clusterBallAt ω (R k • X₀) (R k * ρ)) w| ≤ ε * R k ^ 2 := by
  obtain ⟨T₀, C, hT₀, L, hL⟩ := exists_isLift_zero hd ha hθ hgreen hdens 2
  have hP2 := hP.mem_harmonicPolys_two
  obtain ⟨BP, hBP⟩ := hP2.2
  have hBP0 : 0 ≤ BP := by
    have h := hBP 0
    rw [norm_zero, add_zero, one_pow, mul_one] at h
    exact (abs_nonneg _).trans h
  set S : ℝ := ‖X₀‖ + ρ + 2 with hS
  have hS0 : 0 < S := by positivity
  set C₂ := ∑ k ∈ Finset.range (2 + 1), ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k
    with hC₂
  set K : ℝ := C * |C₂| * (BP * (1 + S) ^ 2) with hK
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hL.nonneg (abs_nonneg _)) (by positivity)
  have hs : Tendsto (fun k => (S * R k) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (hR.const_mul_atTop hS0)
  filter_upwards [hR.eventually_ge_atTop (max 1 T₀), hs.eventually_ge_atTop (2 * K / ε)] with
    k hk1 hk2 w hw
  set r := R k with hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hk1
  have hr0 : 0 < r := by linarith
  set s : ℝ := S * r with hs_def
  have hrs : r ≤ s := by
    rw [hs_def]
    nlinarith [norm_nonneg X₀]
  have hs0 : 0 < s := by linarith
  have hsT : T₀ ≤ s := ((le_max_right _ _).trans hk1).trans hrs
  -- the exterior values as a harmonic polynomial
  set Q : Space d → ℝ := fun Y => r ^ 2 * P (r⁻¹ • Y) with hQ
  have hQmem : Q ∈ harmonicPolys d 2 := mul_comp_smul_mem_harmonicPolys hP2 _ _
  set Qh : harmonicPolys d 2 := ⟨Q, hQmem⟩
  have hQz : ∀ z : Site d, (Qh : Space d → ℝ) (toEuclidean z - toEuclidean 0) =
      r ^ 2 * P (r⁻¹ • toEuclidean z) := fun z => by
    rw [toEuclidean_zero, sub_zero]
  -- the lift error
  set Λ : ℝ := C * ∑ j ∈ Finset.range (2 + 1),
    polyNorm (homComponent j Q) * s ^ ((j : ℝ) - 1 / 8) with hΛ
  have hQb : ∀ Y ∈ ball (0 : Space d) s, |Q Y| ≤ r ^ 2 * (BP * (1 + S) ^ 2) := by
    intro Y hY
    have hYn : ‖Y‖ < s := mem_ball_zero_iff.1 hY
    have h₁ : ‖r⁻¹ • Y‖ ≤ S := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0, inv_mul_le_iff₀ hr0]
      rw [hs_def] at hYn
      linarith
    calc |Q Y| = r ^ 2 * |P (r⁻¹ • Y)| := by
          rw [hQ, abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ r ^ 2 * (BP * (1 + S) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((hBP _).trans ?_) (by positivity)
          gcongr
  have hsum := sum_pow_mul_polyNorm_le hQmem hs0 hQb
  rw [← hC₂] at hsum
  have hΛle : 2 * Λ ≤ ε * r ^ 2 := by
    have hs8 : 0 < s ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hs0 _
    have h₁ : ∑ j ∈ Finset.range (2 + 1), polyNorm (homComponent j Q) * s ^ ((j : ℝ) - 1 / 8) =
        (∑ j ∈ Finset.range (2 + 1), s ^ j * polyNorm (homComponent j Q)) /
          s ^ (1 / 8 : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_sub hs0, Real.rpow_natCast]
      ring
    have h₂ : C * (∑ j ∈ Finset.range (2 + 1), s ^ j * polyNorm (homComponent j Q)) ≤
        K * r ^ 2 := by
      have hB : 0 ≤ r ^ 2 * (BP * (1 + S) ^ 2) := by positivity
      calc C * (∑ j ∈ Finset.range (2 + 1), s ^ j * polyNorm (homComponent j Q))
          ≤ C * (C₂ * (r ^ 2 * (BP * (1 + S) ^ 2))) := mul_le_mul_of_nonneg_left hsum hL.nonneg
        _ ≤ C * (|C₂| * (r ^ 2 * (BP * (1 + S) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hB) hL.nonneg
        _ = K * r ^ 2 := by rw [hK]; ring
    have h₃ : 2 * K ≤ ε * s ^ (1 / 8 : ℝ) := by
      have := hk2
      rw [div_le_iff₀ hε] at this
      linarith
    rw [hΛ, h₁, mul_div_assoc', mul_div_assoc', div_le_iff₀ hs8]
    calc 2 * (C * ∑ j ∈ Finset.range (2 + 1), s ^ j * polyNorm (homComponent j Q))
        ≤ 2 * (K * r ^ 2) := by linarith
      _ = 2 * K * r ^ 2 := by ring
      _ ≤ ε * s ^ (1 / 8 : ℝ) * r ^ 2 := mul_le_mul_of_nonneg_right h₃ (by positivity)
      _ = ε * r ^ 2 * s ^ (1 / 8 : ℝ) := by ring
  -- membership in the ball of radius `s` about the origin
  have hmem : ∀ z ∈ infiniteCluster ω, dist (toEuclidean z) (r • X₀) < r * ρ + 1 →
      z ∈ clusterBall ω 0 s := fun z hz hzd => by
    refine mem_clusterBall.2 ⟨hz, ?_⟩
    rw [toEuclidean_zero, dist_zero_right]
    have h₁ := norm_le_norm_add_norm_sub' (toEuclidean z) (r • X₀)
    rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at h₁
    rw [hs_def, hS]
    nlinarith
  -- the comparison principle
  set D := clusterBallAt ω (r • X₀) (r * ρ) with hD
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := clusterBallAt_subset ω _ _
  have hlift : ∀ z ∈ clusterBall ω 0 s,
      |liftOf L 2 Qh z - r ^ 2 * P (r⁻¹ • toEuclidean z)| ≤ Λ := fun z hz => by
    have h := abs_liftOf_sub_le hL.isHomLift Qh hsT hz
    rw [hQz] at h
    exact h
  have h₁ := abs_sub_sub_mul_torsion_le hDV (H := tangentSolution ω X₀ ρ P t r)
    (Q := liftOf L 2 Qh) (t := t) (E := Λ)
    (fun z hz => laplacian_dirichletSolution hDV _ _ hz)
    (fun z hz => hL.laplacian_liftOf_eq_zero Qh (hDV hz))
    (fun z hz => by
      have hzD := notMem_of_mem_exitSet hz
      have hzV := coe_exitSet_subset_infiniteCluster hDV hz
      have h₂ := hlift z (hmem z hzV (dist_lt_of_mem_exitSet_clusterBallAt hz))
      rw [tangentSolution, dirichletSolution_of_notMem _ _ hzD, abs_sub_comm]
      exact h₂) hw
  have hwV : w ∈ infiniteCluster ω := hDV hw
  have h₂ := hlift w (hmem w hwV ((mem_clusterBallAt.1 hw).1.trans (by linarith)))
  calc |tangentSolution ω X₀ ρ P t r w - r ^ 2 * P (r⁻¹ • toEuclidean w) - t * torsion ω D w|
      = |(tangentSolution ω X₀ ρ P t r w - liftOf L 2 Qh w - t * torsion ω D w) +
          (liftOf L 2 Qh w - r ^ 2 * P (r⁻¹ • toEuclidean w))| := by
        congr 1
        ring
    _ ≤ Λ + Λ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ ε * r ^ 2 := by linarith

/-! ### The tangent solution -/

/-- **The tangent solution is close to the scaled paraboloid.** Let `d ≥ 2`, `θ, κ > 0`, and let
the Green function input hold with conductivity `θ κ` and the density input with density `θ`.
Let `X₀ ∈ ℝ^d`, `ρ > 0`, `P` a harmonic quadratic, `t ∈ ℝ` and `R_k → ∞`. For every `δ > 0`,
eventually, the solution `H` of `L H = t` on `D_k = V ∩ B_{R_k ρ}(R_k X₀)` with exterior values
`R_k² P(· / R_k)` satisfies `|H(x) - R_k² P_t(x / R_k)| ≤ δ R_k²` on `D_k`, where
`P_t(X) = P(X) + t (ρ² - |X - X₀|²) / (2 d κ)`. -/
theorem eventually_abs_tangentSolution_sub_le (hd : 2 ≤ d) {θ κ : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    {ω : Config d} (hgreen : HasGreenInput d (θ * κ) ω) (hdens : HasDensityInput d θ ω)
    (X₀ : Space d) {ρ : ℝ} (hρ : 0 < ρ) {P : Space d → ℝ} (hP : IsHarmonicQuadratic P) (t : ℝ)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ x ∈ clusterBallAt ω (R k • X₀) (R k * ρ),
      |tangentSolution ω X₀ ρ P t (R k) x -
          R k ^ 2 * paraboloid κ X₀ ρ P t ((R k)⁻¹ • toEuclidean x)| ≤ δ * R k ^ 2 := by
  have hδ' : 0 < δ / (2 * (|t| + 1)) := by positivity
  filter_upwards [eventually_abs_tangentSolution_sub_sub_mul_torsion_le hd (mul_pos hθ hκ) hθ
      hgreen hdens X₀ hρ hP t hR (half_pos hδ),
    eventually_abs_torsion_clusterBallAt_sub_le hd hθ hκ hgreen hdens X₀ hρ hR hδ',
    hR.eventually_gt_atTop 0] with k h₁ h₂ hk x hx
  rw [sq_mul_paraboloid_inv_smul hk]
  have e₁ := h₁ x hx
  have e₂ := h₂ x hx
  set H := tangentSolution ω X₀ ρ P t (R k) x
  set τ := torsion ω (clusterBallAt ω (R k • X₀) (R k * ρ)) x
  set f := ((R k * ρ) ^ 2 - ‖toEuclidean x - R k • X₀‖ ^ 2) / (2 * d * κ) with hf_def
  have hf : t * ((R k * ρ) ^ 2 - ‖toEuclidean x - R k • X₀‖ ^ 2) / (2 * d * κ) = t * f :=
    mul_div_assoc _ _ _
  rw [hf]
  have e₃ : |t * (τ - f)| ≤ δ / 2 * R k ^ 2 := by
    rw [abs_mul]
    have ht : |t| / (|t| + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc |t| * |τ - f| ≤ |t| * (δ / (2 * (|t| + 1)) * R k ^ 2) :=
          mul_le_mul_of_nonneg_left e₂ (abs_nonneg t)
      _ = |t| / (|t| + 1) * (δ / 2 * R k ^ 2) := by
          field_simp
      _ ≤ 1 * (δ / 2 * R k ^ 2) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = δ / 2 * R k ^ 2 := one_mul _
  calc |H - (R k ^ 2 * P ((R k)⁻¹ • toEuclidean x) + t * f)|
      = |(H - R k ^ 2 * P ((R k)⁻¹ • toEuclidean x) - t * τ) + t * (τ - f)| := by
        congr 1
        ring
    _ ≤ δ / 2 * R k ^ 2 + δ / 2 * R k ^ 2 := (abs_add_le _ _).trans (add_le_add e₁ e₃)
    _ = δ * R k ^ 2 := by ring

end SandpileBall
