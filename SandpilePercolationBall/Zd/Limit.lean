import SandpilePercolationBall.Zd.Inputs
import SandpilePercolationBall.Zd.Comparison
import SandpilePercolationBall.Zd.Monotone
import SandpilePercolationBall.Shape.Confinement
import SandpilePercolationBall.Shape.HeightLimit
import SandpilePercolationBall.Continuum.NewtonC1

/-!
# The sandpile on `ℤ^d`: subsequential limits of the odometer functions and Lemma 9.3

Let `u n` be the odometer function of `n δ_0` on `ℤ^d`, `d ≥ 2`, and `h = n^{-1/d}`.

* `exists_isOdometerLimitZd`: every subsequence has a further subsequence along which the rescaled
  odometer functions converge locally uniformly off the origin (a clause of
  `SandpileZdStatement`). The limit is `U = Γ - Γ ⋆ σ` (`candidateProfile d 1 σ`), where `σ` is
  the weak limit of the rescaled heights, as in Section 4.3 with `a = θ κ = 1`.
* `IsOdometerLimitZd.exists_isHeightLimit_eq_candidateProfile`: every such limit `U` is
  `Γ - Γ ⋆ σ` off the origin, along a further subsequence.
* Lemma 9.3: for such a limit `U`, (a) `exists_norm_le_of_pos`, `IsOdometerLimitZd.nonneg`,
  `IsOdometerLimitZd.eq_zero_of_lt_norm`; (b) `IsOdometerLimitZd.contDiffOn_one`,
  `IsOdometerLimitZd.tendsto_atTop_nhdsNE_zero`; (c) `IsOdometerLimitZd.comp_signedPermSpace`,
  `IsOdometerLimitZd.apply_le_of_abs_le`; (d) `IsOdometerLimitZd.isOpen_insert_zero_pos`,
  `IsOdometerLimitZd.exists_ball_subset_insert_zero_pos`,
  `IsOdometerLimitZd.isCompact_closure_pos`.

`IsOdometerLimitZd d u N U` only constrains `U` at the points `x / n^{1/d}`, which form a countable
set. As in the paper, where `U` is the continuous limit function, the statements below assume that
`U` is continuous on `ℝ^d ∖ {0}`; the value `U 0` plays no role.
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ} {u : ℕ → Site d → ℕ}

/-! ### The inputs on `ℤ^d` -/

/-- The hypotheses of the confinement and the height limit for `n` grains at `0` on `ℤ^d`. -/
theorem eventually_hseq_allOpen (hd : 1 ≤ d) (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) :
    ∀ᶠ n in atTop, (fun _ : ℕ => (0 : Site d)) n ∈ infiniteCluster (allOpen d) ∧
      ‖toEuclidean ((fun _ : ℕ => (0 : Site d)) n)‖ ≤ 0 * scale d n ∧
      IsOdometer (allOpen d) ((fun _ : ℕ => (0 : Site d)) n) n (u n) :=
  Eventually.of_forall fun n =>
    ⟨by rw [infiniteCluster_allOpen hd]; trivial, by simp, hu n⟩

/-- Along every subsequence there is a further subsequence with a height limit `σ` (Section 4.3
with `θ = κ = a = 1`). -/
theorem exists_isHeightLimit_allOpen (hd : 2 ≤ d) (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ X, 0 ≤ σ X) ∧
      (∀ X, σ X ≤ 2 * d) ∧ HasCompactSupport σ ∧ ∫ X, σ X = 1 ∧
      IsHeightLimit d 1 (allOpen d) (fun _ => 0) u (ψ ∘ ψ') σ := by
  have := exists_isHeightLimit_of_hasGreenInput (θ := 1) (κ := 1) hd one_pos one_pos
    (by rw [one_mul]; exact hasGreenInput_allOpen hd) (hasDensityInput_allOpen (by omega))
    (eventually_hseq_allOpen (by omega) hu) hψ
  rwa [one_mul] at this

/-- Confinement (4.4) on `ℤ^d`: the rescaled sets `{u n > 0}` lie in a fixed ball. -/
theorem exists_norm_le_of_pos (hd : 2 ≤ d) (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, ∀ x, 0 < u n x → ‖scaledPosition d 0 n x‖ ≤ K := by
  obtain ⟨K, hK⟩ := confinement_of_hasGreenInput (θ := 1) (κ := 1) hd one_pos one_pos
    (by rw [one_mul]; exact hasGreenInput_allOpen hd) (hasDensityInput_allOpen (by omega))
    (eventually_hseq_allOpen (by omega) hu)
  refine ⟨max K 0, le_max_right _ _, hK.mono fun n hn x hx => (hn x ?_).trans (le_max_left _ _)⟩
  have h0 : (0 : ℝ) ≤ (heights (allOpen d) 0 n (u n) x : ℝ) :=
    Int.cast_nonneg ((hu n).heights_nonneg x)
  have h1 : (0 : ℝ) < u n x := by exact_mod_cast hx
  have h2 : (0 : ℝ) ≤ (2 * d + 1 : ℝ)⁻¹ * (heights (allOpen d) 0 n (u n) x : ℝ) :=
    mul_nonneg (by positivity) h0
  linarith

/-! ### Lattice points near a point of `ℝ^d` -/

/-- The site obtained from `R X` by rounding each coordinate towards `0`. -/
noncomputable def latticeApprox (R : ℝ) (X : Space d) : Site d := fun i =>
  if 0 ≤ X i then ⌊R * X i⌋ else -⌊-(R * X i)⌋

lemma abs_latticeApprox_sub_le (R : ℝ) (X : Space d) (i : Fin d) :
    |(latticeApprox R X i : ℝ) - R * X i| ≤ 1 := by
  simp only [latticeApprox]
  split_ifs with h
  · have h1 := Int.floor_le (R * X i)
    have h2 := Int.lt_floor_add_one (R * X i)
    rw [abs_le]
    constructor <;> linarith
  · push_cast
    have h1 := Int.floor_le (-(R * X i))
    have h2 := Int.lt_floor_add_one (-(R * X i))
    rw [abs_le]
    constructor <;> linarith

lemma abs_latticeApprox {R : ℝ} (hR : 0 ≤ R) (X : Space d) (i : Fin d) :
    |latticeApprox R X i| = ⌊R * |X i|⌋ := by
  simp only [latticeApprox]
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (Int.floor_nonneg.2 (mul_nonneg hR h))]
  · push Not at h
    have h' : 0 ≤ -(R * X i) := by nlinarith
    rw [abs_of_neg h, abs_neg, abs_of_nonneg (Int.floor_nonneg.2 h'), mul_neg]

lemma latticeApprox_apply_congr (R : ℝ) {X Y : Space d} {i : Fin d} (h : Y i = X i) :
    latticeApprox R Y i = latticeApprox R X i := by
  simp only [latticeApprox, h]

/-- If every coordinate of `v` is at most `c` in absolute value, then `‖v‖ ≤ d c`. -/
lemma norm_le_of_abs_le {v : Space d} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) :
    ‖v‖ ≤ d * c := by
  have h1 : ‖v‖ ^ 2 ≤ ((d : ℝ) * c) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hd : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
      exact_mod_cast this
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = d * c ^ 2 := by simp
      _ ≤ (d : ℝ) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hd (sq_nonneg c)
      _ = ((d : ℝ) * c) ^ 2 := by rw [mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1

/-- Sites within `1` of `R X`, coordinatewise, have scaled positions tending to `X`. -/
lemma tendsto_scaledPosition_of_abs_le {N : ℕ → ℕ} (hd : d ≠ 0) (hN : Tendsto N atTop atTop)
    (X : Space d) {x : ℕ → Site d}
    (hx : ∀ k i, |(x k i : ℝ) - scale d (N k) * X i| ≤ 1) :
    Tendsto (fun k => scaledPosition d 0 (N k) (x k)) atTop (𝓝 X) := by
  have hR : Tendsto (fun k => scale d (N k)) atTop atTop := (tendsto_scale_atTop hd).comp hN
  have hR' : ∀ᶠ k in atTop, 0 < scale d (N k) := hR.eventually_gt_atTop 0
  have h0 : Tendsto (fun k => (d : ℝ) * (scale d (N k))⁻¹) atTop (𝓝 0) := by
    simpa using hR.inv_tendsto_atTop.const_mul (d : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun k => norm_nonneg _) ?_ h0
  filter_upwards [hR'] with k hk
  refine norm_le_of_abs_le (inv_nonneg.2 hk.le) fun i => ?_
  have e : (scaledPosition d 0 (N k) (x k) - X) i =
      (scale d (N k))⁻¹ * ((x k i : ℝ) - scale d (N k) * X i) := by
    simp only [scaledPosition, PiLp.sub_apply, PiLp.smul_apply, toEuclidean_apply,
      toEuclidean_zero, sub_zero, smul_eq_mul]
    field_simp
  rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 hk.le)]
  calc (scale d (N k))⁻¹ * |(x k i : ℝ) - scale d (N k) * X i| ≤ (scale d (N k))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (hx k i) (inv_nonneg.2 hk.le)
    _ = (scale d (N k))⁻¹ := mul_one _

lemma tendsto_scaledPosition_latticeApprox {N : ℕ → ℕ} (hd : d ≠ 0) (hN : Tendsto N atTop atTop)
    (X : Space d) :
    Tendsto (fun k => scaledPosition d 0 (N k) (latticeApprox (scale d (N k)) X)) atTop (𝓝 X) :=
  tendsto_scaledPosition_of_abs_le hd hN X fun _ i => abs_latticeApprox_sub_le _ _ i

/-! ### Locally uniform limits off the origin -/

/-- A continuous limit off the origin is the limit along every sequence of sites whose scaled
positions converge to a point `X ≠ 0`. -/
theorem IsOdometerLimitZd.tendsto_of_tendsto {N : ℕ → ℕ} {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) {X : Space d} (hX : X ≠ 0)
    {x : ℕ → Site d} (hx : Tendsto (fun k => scaledPosition d 0 (N k) (x k)) atTop (𝓝 X)) :
    Tendsto (fun k => (u (N k) (x k) : ℝ) / scale d (N k) ^ 2) atTop (𝓝 (U X)) := by
  have hXn : 0 < ‖X‖ := norm_pos_iff.2 hX
  have hK : IsCompact (Metric.closedBall X (‖X‖ / 2)) := isCompact_closedBall _ _
  have h0 : (0 : Space d) ∉ Metric.closedBall X (‖X‖ / 2) := by
    intro h
    rw [Metric.mem_closedBall, dist_zero_left] at h
    linarith
  have hmem : ∀ᶠ k in atTop, scaledPosition d 0 (N k) (x k) ∈ Metric.closedBall X (‖X‖ / 2) :=
    hx.eventually (Metric.closedBall_mem_nhds X (half_pos hXn))
  have hUc : Tendsto (fun k => U (scaledPosition d 0 (N k) (x k))) atTop (𝓝 (U X)) :=
    (hc.continuousAt (isOpen_compl_singleton.mem_nhds hX)).tendsto.comp hx
  have hdiff : Tendsto (fun k => (u (N k) (x k) : ℝ) / scale d (N k) ^ 2 -
      U (scaledPosition d 0 (N k) (x k))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hU _ hK h0 ε hε, hmem] with k hk hm
    simpa [Real.dist_eq] using hk (x k) hm
  simpa using hdiff.add hUc

/-- A limit continuous off the origin is determined off the origin. -/
theorem IsOdometerLimitZd.eq_of_continuousOn {N : ℕ → ℕ} {U V : Space d → ℝ} (hd : d ≠ 0)
    (hN : Tendsto N atTop atTop) (hU : IsOdometerLimitZd d u N U)
    (hV : IsOdometerLimitZd d u N V) (hcU : ContinuousOn U {0}ᶜ) (hcV : ContinuousOn V {0}ᶜ)
    {X : Space d} (hX : X ≠ 0) : U X = V X :=
  tendsto_nhds_unique
    (hU.tendsto_of_tendsto hcU hX (tendsto_scaledPosition_latticeApprox hd hN X))
    (hV.tendsto_of_tendsto hcV hX (tendsto_scaledPosition_latticeApprox hd hN X))

/-- A limit along `N` is a limit along every subsequence of `N`. -/
theorem IsOdometerLimitZd.comp {N ψ : ℕ → ℕ} {U : Space d → ℝ}
    (hU : IsOdometerLimitZd d u N U) (hψ : StrictMono ψ) : IsOdometerLimitZd d u (N ∘ ψ) U :=
  fun K hK h0 ε hε => hψ.tendsto_atTop.eventually (hU K hK h0 ε hε)

/-- A height limit along `N` gives a locally uniform limit `Γ - Γ ⋆ σ` of the rescaled odometer
functions off the origin. -/
theorem IsHeightLimit.isOdometerLimitZd (hd : 1 ≤ d) {N : ℕ → ℕ} {σ : Space d → ℝ}
    (h : IsHeightLimit d 1 (allOpen d) (fun _ => 0) u N σ) :
    IsOdometerLimitZd d u N (candidateProfile d 1 σ) := fun K hK h0 ε hε => by
  filter_upwards [h.2.2 K hK h0 ε hε] with k hk x hx
  exact hk x (by rw [infiniteCluster_allOpen hd]; trivial) hx

/-! ### The profile `Γ - Γ ⋆ σ` -/

section Profile

variable {σ : Space d → ℝ}

lemma exists_abs_le_of_nonneg_of_le (h0 : ∀ X, 0 ≤ σ X) (hM : ∀ X, σ X ≤ 2 * d) :
    ∃ C, ∀ Y, |σ Y| ≤ C :=
  ⟨2 * d, fun Y => by rw [abs_of_nonneg (h0 Y)]; exact hM Y⟩

/-- `Γ - Γ ⋆ σ` is `C¹` away from the origin. -/
theorem contDiffOn_one_candidateProfile (hd : 2 ≤ d) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    ContDiffOn ℝ 1 (candidateProfile d 1 σ) {0}ᶜ := by
  intro X hX
  have hX' : X ≠ 0 := hX
  have h1 : ContDiffAt ℝ 1 (fun Y : Space d => fundamentalSolution d 1 ‖Y‖) X :=
    (contDiffAt_fundamentalSolution (norm_ne_zero_iff.2 hX')).comp X (contDiffAt_norm ℝ hX')
  have h2 : ContDiffAt ℝ 1 (newtonPotential d 1 σ) X :=
    (contDiff_one_newtonPotential hd one_pos hσ hσb hσc).contDiffAt
  exact (h1.sub h2).contDiffWithinAt

/-- `Γ - Γ ⋆ σ` tends to `+∞` at the origin. -/
theorem tendsto_candidateProfile_nhdsNE (hd : 2 ≤ d) (hσ : Measurable σ)
    (hσb : ∃ C, ∀ Y, |σ Y| ≤ C) (hσc : HasCompactSupport σ) :
    Tendsto (candidateProfile d 1 σ) (𝓝[≠] (0 : Space d)) atTop := by
  have h1 : Tendsto (fun X : Space d => fundamentalSolution d 1 ‖X‖) (𝓝[≠] 0) atTop :=
    (tendsto_fundamentalSolution_nhdsGT_zero hd one_pos).comp tendsto_norm_nhdsNE_zero
  have h2 : Tendsto (fun X : Space d => -newtonPotential d 1 σ X) (𝓝[≠] 0)
      (𝓝 (-newtonPotential d 1 σ 0)) :=
    ((continuous_newtonPotential hd one_pos hσ hσb hσc).neg.tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine (h1.atTop_add h2).congr fun X => ?_
  simp [candidateProfile, sub_eq_add_neg]

end Profile

/-! ### Existence of subsequential limits -/

/-- **Subsequential limits** (a clause of `SandpileZdStatement`). Every subsequence has a further
subsequence along which the rescaled odometer functions converge locally uniformly off the origin,
to a limit that is continuous off the origin. -/
theorem exists_isOdometerLimitZd (hd : 2 ≤ d) (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ U : Space d → ℝ,
      IsOdometerLimitZd d u (ψ ∘ ψ') U ∧ ContinuousOn U {0}ᶜ := by
  obtain ⟨ψ', hψ', σ, hσ, hσ0, hσM, hσc, -, hH⟩ := exists_isHeightLimit_allOpen hd hu hψ
  exact ⟨ψ', hψ', candidateProfile d 1 σ, hH.isOdometerLimitZd (by omega),
    (contDiffOn_one_candidateProfile hd hσ (exists_abs_le_of_nonneg_of_le hσ0 hσM)
      hσc).continuousOn⟩

/-- **Identification of the limit.** Let `U` be a limit of the rescaled odometer functions along
`N`, continuous off the origin. Then along a further subsequence there is a density `σ`, measurable,
with `0 ≤ σ ≤ 2d`, compact support and `∫ σ = 1`, such that `IsHeightLimit d 1 … σ` and
`U = Γ - Γ ⋆ σ` on `ℝ^d ∖ {0}`. -/
theorem IsOdometerLimitZd.exists_isHeightLimit_eq_candidateProfile (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) {N : ℕ → ℕ} (hN : StrictMono N)
    {U : Space d → ℝ} (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ∃ ψ' : ℕ → ℕ, StrictMono ψ' ∧ ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ X, 0 ≤ σ X) ∧
      (∀ X, σ X ≤ 2 * d) ∧ HasCompactSupport σ ∧ ∫ X, σ X = 1 ∧
      IsHeightLimit d 1 (allOpen d) (fun _ => 0) u (N ∘ ψ') σ ∧
      ∀ X : Space d, X ≠ 0 → U X = candidateProfile d 1 σ X := by
  obtain ⟨ψ', hψ', σ, hσ, hσ0, hσM, hσc, hσ1, hH⟩ := exists_isHeightLimit_allOpen hd hu hN
  refine ⟨ψ', hψ', σ, hσ, hσ0, hσM, hσc, hσ1, hH, fun X hX => ?_⟩
  exact (hU.comp hψ').eq_of_continuousOn (by omega) (hN.comp hψ').tendsto_atTop
    (hH.isOdometerLimitZd (by omega)) hc
    (contDiffOn_one_candidateProfile hd hσ (exists_abs_le_of_nonneg_of_le hσ0 hσM)
      hσc).continuousOn hX

/-! ### Lemma 9.3 -/

section Lemma93

variable {N : ℕ → ℕ} {U : Space d → ℝ}

/-- **Lemma 9.3(a).** `U ≥ 0` off the origin. -/
theorem IsOdometerLimitZd.nonneg (hd : d ≠ 0) (hN : Tendsto N atTop atTop)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) {X : Space d} (hX : X ≠ 0) :
    0 ≤ U X :=
  ge_of_tendsto
    (hU.tendsto_of_tendsto hc hX (tendsto_scaledPosition_latticeApprox hd hN X))
    (Eventually.of_forall fun _ => by positivity)

/-- **Lemma 9.3(a).** If the rescaled sets `{u n > 0}` lie in the ball of radius `K ≥ 0` for large
`n`, then `U = 0` outside that ball. -/
theorem IsOdometerLimitZd.eq_zero_of_lt_norm (hd : d ≠ 0) (hN : Tendsto N atTop atTop)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ᶠ n in atTop, ∀ x, 0 < u n x → ‖scaledPosition d 0 n x‖ ≤ K) {X : Space d}
    (hXK : K < ‖X‖) : U X = 0 := by
  have hX : X ≠ 0 := norm_pos_iff.1 (hK0.trans_lt hXK)
  have hx := tendsto_scaledPosition_latticeApprox hd hN X
  have hlim := hU.tendsto_of_tendsto hc hX hx
  have h0 : Tendsto (fun k => (u (N k) (latticeApprox (scale d (N k)) X) : ℝ) /
      scale d (N k) ^ 2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hN.eventually hK, hx.norm.eventually (lt_mem_nhds hXK)] with k h1 h2
    have : u (N k) (latticeApprox (scale d (N k)) X) = 0 := by
      by_contra hne
      exact absurd (h1 _ (Nat.pos_of_ne_zero hne)) (not_le.2 h2)
    simp [this]
  exact tendsto_nhds_unique hlim h0

/-- **Lemma 9.3(b).** `U` is `C¹` on `ℝ^d ∖ {0}`. -/
theorem IsOdometerLimitZd.contDiffOn_one (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ContDiffOn ℝ 1 U {0}ᶜ := by
  obtain ⟨ψ', -, σ, hσ, hσ0, hσM, hσc, -, -, heq⟩ :=
    hU.exists_isHeightLimit_eq_candidateProfile hd hu hN hc
  exact (contDiffOn_one_candidateProfile hd hσ (exists_abs_le_of_nonneg_of_le hσ0 hσM)
    hσc).congr fun X hX => heq X hX

/-- **Lemma 9.3(b).** `U X → +∞` as `X → 0`. -/
theorem IsOdometerLimitZd.tendsto_atTop_nhdsNE_zero (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    Tendsto U (𝓝[≠] (0 : Space d)) atTop := by
  obtain ⟨ψ', -, σ, hσ, hσ0, hσM, hσc, -, -, heq⟩ :=
    hU.exists_isHeightLimit_eq_candidateProfile hd hu hN hc
  refine (tendsto_candidateProfile_nhdsNE hd hσ (exists_abs_le_of_nonneg_of_le hσ0 hσM)
    hσc).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with X hX using (heq X hX).symm

/-- The signed permutation `X ↦ (i ↦ ε i * X (σ i))` of the coordinates of `ℝ^d`. -/
noncomputable def signedPermSpace (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (X : Space d) :
    Space d :=
  WithLp.toLp 2 fun i => (((ε i : ℤˣ) : ℤ) : ℝ) * X (σ i)

lemma signedPermSpace_apply (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) (X : Space d)
    (i : Fin d) : signedPermSpace σ ε X i = (((ε i : ℤˣ) : ℤ) : ℝ) * X (σ i) := rfl

lemma signedPermSpace_ne_zero (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤˣ) {X : Space d}
    (hX : X ≠ 0) : signedPermSpace σ ε X ≠ 0 := by
  intro h
  apply hX
  ext j
  have h1 : (((ε (σ.symm j) : ℤˣ) : ℤ) : ℝ) * X j = 0 := by
    have := congrArg (fun v : Space d => v (σ.symm j)) h
    simpa [signedPermSpace_apply] using this
  have h2 : (((ε (σ.symm j) : ℤˣ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 (Units.ne_zero _)
  simpa using (mul_eq_zero.1 h1).resolve_left h2

/-- **Lemma 9.3(c).** `U` is invariant under signed permutations of the coordinates. -/
theorem IsOdometerLimitZd.comp_signedPermSpace (hd : d ≠ 0)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : Tendsto N atTop atTop)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) (σ : Equiv.Perm (Fin d))
    (ε : Fin d → ℤˣ) {X : Space d} (hX : X ≠ 0) : U (signedPermSpace σ ε X) = U X := by
  have hx := tendsto_scaledPosition_latticeApprox hd hN X
  have hy : Tendsto (fun k => scaledPosition d 0 (N k)
      (signedPerm σ ε (latticeApprox (scale d (N k)) X))) atTop (𝓝 (signedPermSpace σ ε X)) := by
    refine tendsto_scaledPosition_of_abs_le hd hN _ fun k i => ?_
    have hε : |(((ε i : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    have e : ((signedPerm σ ε (latticeApprox (scale d (N k)) X) i : ℤ) : ℝ) -
        scale d (N k) * signedPermSpace σ ε X i =
        (((ε i : ℤˣ) : ℤ) : ℝ) * ((latticeApprox (scale d (N k)) X (σ i) : ℝ) -
          scale d (N k) * X (σ i)) := by
      rw [signedPermSpace_apply, signedPerm_apply]
      push_cast
      ring
    rw [e, abs_mul, hε, one_mul]
    exact abs_latticeApprox_sub_le _ _ _
  have h1 := hU.tendsto_of_tendsto hc hX hx
  have h2 := hU.tendsto_of_tendsto hc (signedPermSpace_ne_zero σ ε hX) hy
  have e : ∀ k, u (N k) (signedPerm σ ε (latticeApprox (scale d (N k)) X)) =
      u (N k) (latticeApprox (scale d (N k)) X) := fun k =>
    (hu (N k)).comp_signedPerm σ ε _
  simp only [e] at h2
  exact tendsto_nhds_unique h2 h1

/-- **Lemma 9.3(c).** `U` is nonincreasing in `|X_i|` when the other coordinates are fixed. -/
theorem IsOdometerLimitZd.apply_le_of_abs_le (hd : d ≠ 0)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : Tendsto N atTop atTop)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) (i : Fin d)
    {X Y : Space d} (hX : X ≠ 0) (hY : Y ≠ 0) (hXY : ∀ j, j ≠ i → Y j = X j)
    (h : |X i| ≤ |Y i|) : U Y ≤ U X := by
  have hx := hU.tendsto_of_tendsto hc hX (tendsto_scaledPosition_latticeApprox hd hN X)
  have hy := hU.tendsto_of_tendsto hc hY (tendsto_scaledPosition_latticeApprox hd hN Y)
  refine le_of_tendsto_of_tendsto' hy hx fun k => ?_
  have hR : 0 ≤ scale d (N k) := scale_nonneg d (N k)
  have hle := (hu (N k)).apply_le_of_abs_le i
    (x := latticeApprox (scale d (N k)) X) (y := latticeApprox (scale d (N k)) Y)
    (fun j hj => latticeApprox_apply_congr _ (hXY j hj))
    (by
      rw [abs_latticeApprox hR, abs_latticeApprox hR]
      exact Int.floor_mono (mul_le_mul_of_nonneg_left h hR))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _)

/-- **Lemma 9.3(d).** There is a ball about `0` on which `U > 0` off the origin. -/
theorem IsOdometerLimitZd.exists_ball_subset_insert_zero_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : Space d) r ⊆ insert 0 {X | X ≠ 0 ∧ 0 < U X} := by
  have h := (hU.tendsto_atTop_nhdsNE_zero hd hu hN hc).eventually (eventually_gt_atTop 0)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h
  refine ⟨r, hr, fun X hX => ?_⟩
  by_cases hX0 : X = 0
  · exact Or.inl hX0
  · exact Or.inr ⟨hX0, hsub ⟨hX, hX0⟩⟩

/-- **Lemma 9.3(d).** `({U > 0} ∖ {0}) ∪ {0}` is open. -/
theorem IsOdometerLimitZd.isOpen_insert_zero_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    IsOpen (insert (0 : Space d) {X | X ≠ 0 ∧ 0 < U X}) := by
  obtain ⟨r, hr, hsub⟩ := hU.exists_ball_subset_insert_zero_pos hd hu hN hc
  have h1 : IsOpen ({0}ᶜ ∩ U ⁻¹' Set.Ioi 0 : Set (Space d)) :=
    hc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have e : insert (0 : Space d) {X | X ≠ 0 ∧ 0 < U X} =
      Metric.ball 0 r ∪ ({0}ᶜ ∩ U ⁻¹' Set.Ioi 0) := by
    refine Set.Subset.antisymm (fun X hX => ?_) (Set.union_subset hsub fun X hX => Or.inr hX)
    rcases hX with rfl | hX
    · exact Or.inl (Metric.mem_ball_self hr)
    · exact Or.inr hX
  rw [e]
  exact Metric.isOpen_ball.union h1

/-- **Lemma 9.3(d).** `closure {U > 0}` is compact. -/
theorem IsOdometerLimitZd.isCompact_closure_pos (hd : 2 ≤ d)
    (hu : ∀ n, IsOdometer (allOpen d) 0 n (u n)) (hN : StrictMono N)
    (hU : IsOdometerLimitZd d u N U) (hc : ContinuousOn U {0}ᶜ) :
    IsCompact (closure {X : Space d | 0 < U X}) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_of_pos hd hu
  refine (isCompact_closedBall (0 : Space d) K).of_isClosed_subset isClosed_closure ?_
  refine closure_minimal (fun X hX => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hXK
  have := hU.eq_zero_of_lt_norm (by omega) hN.tendsto_atTop hc hK0
    hK (not_le.1 hXK)
  exact absurd hX (by simp [this])

end Lemma93

end SandpileBall
