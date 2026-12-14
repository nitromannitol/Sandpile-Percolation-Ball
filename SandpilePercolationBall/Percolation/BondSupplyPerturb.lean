import SandpilePercolationBall.Percolation.BondSupplyPerturbAux
import SandpilePercolationBall.Green.MixedKernel

/-!
# The deletion argument

Section 5 of the proof, "A supply of bonds", step F4(a). Let `a₁ ∈ 𝔖_i` and `a₂ ∈ 𝔖_j` be nonzero
points of the supports of the drops. We show that `𝔖_i` contains points `ξ₁` and `ξ₁ + t ξ₂` with
`ξ₁` close to `a₁`, `ξ₂` close to `a₂` and `t ≠ 0` small (`exists_perturb_mem_dropSupport`).

Choose a unit vector `n₀` with `a₁ᵀ (I - d n₀ n₀ᵀ) a₂ ≠ 0` and lattice points `x_k` near `-k n₀`.
By mixing, with probability bounded below, the bond `(0, i)` has drop `ξ₁` near `a₁`, and the
bond `(x_k, j)` has drop `ξ₂` near `a₂` and a bypass of length at most `B`. Closing `(x_k, j)`
keeps the infinite cluster and changes the drop across `(0, i)` into `ξ₁ + t ξ₂` with
`t = K₁₂ / (1 - K₂₂)`, by the deletion identity (`liftDrop_deletion`). The bypass bounds
`1 - K₂₂` below, and the mixed second difference of the Green function
(`exists_abs_bondDiff_bondDiff_green_sub_le`) gives
`K₁₂ ≈ ξ₁ᵀ (I - d n nᵀ) ξ₂ / (d ω_d a |x_k|^d)` with `n` near `n₀`, so `t ≠ 0` and `t → 0`.
Both drops lie in `𝔖_i` almost surely.

The thresholds of good scales depend on the configuration; we work on the increasing sets of
configurations whose good scales start at a given level, whose probabilities tend to one.
-/

open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The configurations of level `m`: the lift environment holds for the configuration and for
every configuration obtained by closing one bond, all drops across open bonds of the infinite
cluster lie in the supports in both cases, and there is a Green function whose good scales start
at the threshold `T(l)` in every cube of side `l ≥ m`. -/
private def levelSet (p : unitInterval) (a θ C₀ Cg C₁ : ℝ) (m : ℕ) : Set (Config d) :=
  {ω | (IsLiftEnvironment d a θ C₀ Cg C₁ ω ∧
      (∀ b : Bond d, IsLiftEnvironment d a θ C₀ Cg C₁ (Function.update ω b false)) ∧
      (∀ (x : Site d) (i : Fin d), ω (x, i) = true → x ∈ infiniteCluster ω →
        liftDrop ω (x, i) ∈ dropSupport p i) ∧
      ∀ (b : Bond d) (x : Site d) (i : Fin d), Function.update ω b false (x, i) = true →
        x ∈ infiniteCluster (Function.update ω b false) →
        liftDrop (Function.update ω b false) (x, i) ∈ dropSupport p i) ∧
    ∃ (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g ∧ HasGreenAsymptotics d a Cg ω g T ∧
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) ∧
      ∀ l : ℕ, m ≤ l → ∀ z : Site d, (∀ i, (|z i| : ℝ) ≤ l) →
        ∀ s ≥ goodScaleThreshold C₁ l, IsGoodScale ω θ C₀ T z s}

/-- The probability of the level sets tends to one. -/
private theorem exists_measure_levelSet_gt {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) {a θ C₀ Cg C₁ : ℝ}
    (hEnv : ∀ᵐ ω ∂percolation d p, IsLiftEnvironment d a θ C₀ Cg C₁ ω) {c : ℝ≥0∞}
    (hc : c ≠ 0) : ∃ m : ℕ, 1 - c < percolation d p (levelSet p a θ C₀ Cg C₁ m) := by
  set μ := percolation d p
  have hmono : Monotone (levelSet (d := d) p a θ C₀ Cg C₁) :=
    fun m m' hmm' ω ⟨hE, g, T, hg, hG, hs, hl⟩ =>
      ⟨hE, g, T, hg, hG, hs, fun l hl' => hl l (hmm'.trans hl')⟩
  have hae : ∀ᵐ ω ∂μ, ω ∈ ⋃ m, levelSet p a θ C₀ Cg C₁ m := by
    filter_upwards [hEnv, ae_forall_update hp₀ hp₁ hEnv, ae_liftDrop_mem_dropSupport p,
      ae_forall_update hp₀ hp₁ (ae_liftDrop_mem_dropSupport p)] with ω h₁ h₂ h₃ h₄
    obtain ⟨g, T, hg, hG, hs, l₀, hl₀⟩ := h₁.exists_green
    exact Set.mem_iUnion.2
      ⟨l₀, ⟨h₁, fun b => h₂ b false, h₃, fun b => h₄ b false⟩, g, T, hg, hG, hs, hl₀⟩
  have hnull : μ (⋃ m, levelSet p a θ C₀ Cg C₁ m)ᶜ = 0 := ae_iff.1 hae
  have h₁ : μ (⋃ m, levelSet p a θ C₀ Cg C₁ m) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc 1 = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ m, levelSet p a θ C₀ Cg C₁ m) + μ (⋃ m, levelSet p a θ C₀ Cg C₁ m)ᶜ := by
          rw [← Set.union_compl_self (⋃ m, levelSet p a θ C₀ Cg C₁ m)]
          exact measure_union_le _ _
      _ = μ (⋃ m, levelSet p a θ C₀ Cg C₁ m) := by rw [hnull, add_zero]
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [h₁] at h
  exact (h.eventually_const_lt (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hc)).exists

/-- **The deletion argument.** Let `a₁ ∈ 𝔖_i` and `a₂ ∈ 𝔖_j` be nonzero. For all `ε, δ > 0` there
are `ξ₁ ∈ 𝔖_i` within `ε` of `a₁`, `ξ₂` within `ε` of `a₂`, and `t ≠ 0` with `|t| ≤ δ`, such that
`ξ₁ + t ξ₂ ∈ 𝔖_i`. -/
theorem exists_perturb_mem_dropSupport (hd : 2 ≤ d) {p : unitInterval} {κ : ℝ}
    (hp₁ : (p : ℝ) < 1) (hκ : 0 < κ) (hgood : GoodCubeEstimate d p)
    (hdens : ClusterDensityEstimate d p) (hgreen : GreenFunctionEstimate d p κ) {i j : Fin d}
    {a₁ a₂ : Space d} (ha₁ : a₁ ∈ dropSupport p i) (ha₂ : a₂ ∈ dropSupport p j)
    (ha₁0 : a₁ ≠ 0) (ha₂0 : a₂ ≠ 0) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ ξ₁ ξ₂ : Space d, ∃ t : ℝ, ξ₁ ∈ dropSupport p i ∧ dist ξ₁ a₁ < ε ∧ dist ξ₂ a₂ < ε ∧
      t ≠ 0 ∧ |t| ≤ δ ∧ ξ₁ + t • ξ₂ ∈ dropSupport p i := by
  classical
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  have hp₀ := pos_of_percolationProbability_pos hθ
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  obtain ⟨Cg, C₁, -, -, hEnv⟩ := ae_isLiftEnvironment hd hgood hdens hgreen
  obtain ⟨C, T₁, -, -, hmix⟩ := exists_abs_bondDiff_bondDiff_green_sub_le hd ha hθ
    (densityConstant d 10) Cg
  -- the direction `n₀` and the radii
  obtain ⟨n₀, hn₀, hq₀⟩ := exists_pairForm_ne_zero hd ha₁0 ha₂0
  obtain ⟨ρ, hρ, hnear⟩ := exists_pairForm_near hq₀
  set q₀ := pairForm a₁ a₂ n₀
  set ε₁ := min ε ρ
  set ε₂ := min ε₁ ‖a₂‖
  have hε₁ : 0 < ε₁ := lt_min hε hρ
  have hε₂ : 0 < ε₂ := lt_min hε₁ (norm_pos_iff.2 ha₂0)
  obtain ⟨B, hB⟩ := exists_measure_dropEvent_hasBypass_pos hd hp₁ hκ hgood hdens hgreen ha₂ hε₂
    (min_le_right _ _)
  -- the events
  set μ := percolation d p
  set A₁ := dropEvent i (ball a₁ ε₁)
  set A₂ := dropEvent j (ball a₂ ε₂) ∩ {ω | HasBypass ω (0, j) B}
  have hA₁m : NullMeasurableSet A₁ μ :=
    nullMeasurableSet_dropEvent hd hκ hgood hdens hgreen i measurableSet_ball
  have hA₂m : NullMeasurableSet A₂ μ :=
    (nullMeasurableSet_dropEvent hd hκ hgood hdens hgreen j measurableSet_ball).inter
      (measurableSet_hasBypass (0, j) B).nullMeasurableSet
  set c : ℝ≥0∞ := μ A₁ * μ A₂ / 2
  have hprod : μ A₁ * μ A₂ ≠ 0 := mul_ne_zero (ha₁ ε₁ hε₁).ne' hB.ne'
  have hclt : c < μ A₁ * μ A₂ :=
    ENNReal.half_lt_self hprod (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
  have hc1 : c ≤ 1 := hclt.le.trans (mul_le_one' prob_le_one prob_le_one)
  obtain ⟨m, hm⟩ := exists_measure_levelSet_gt hp₀ hp₁ hEnv (ENNReal.half_pos hprod).ne'
  -- the constants of the kernel
  set Dc := (d : ℝ) * unitBallVolume d * homogenizedConductivity d p κ
  have hDc : 0 < Dc := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hq₀' : 0 < |q₀| / (4 * Dc) := by positivity
  set X := (1 + (B : ℝ)) * (3 * |q₀|) / (Dc * δ)
  -- choice of `k`
  have hF := ((tendsto_measure_inter_shift₀ p hA₁m hA₂m).comp
    (tendsto_rayPoint_cofinite hn₀)).eventually_const_lt hclt
  have hT₁ := ((tendsto_threshold_sq_mul_rpow_rayPoint hn₀ C₁ T₁ m (μ := 1 / 128)
    (by norm_num)).const_mul C).eventually_lt_const (by rwa [mul_zero])
  have hT₂ := (tendsto_threshold_sq_mul_rpow_rayPoint hn₀ C₁ T₁ m (μ := 1)
    one_pos).eventually_lt_const one_pos
  obtain ⟨k, hFk, hk₁, hk₂, hr1, hrX, hnk⟩ := (hF.and (hT₁.and (hT₂.and
    (((tendsto_norm_rayPoint hn₀).eventually_ge_atTop 1).and
    (((tendsto_norm_rayPoint hn₀).eventually_ge_atTop X).and
    (Metric.tendsto_nhds.1 (tendsto_normalize_rayPoint hn₀) ρ hρ)))))).exists
  set x := rayPoint n₀ k
  set r := ‖toEuclidean x‖
  set T₀ := max T₁ (goodScaleThreshold C₁ ((m + k + 1 : ℕ) : ℝ))
  simp only [Function.comp_apply] at hFk hk₁ hk₂
  -- the configuration
  obtain ⟨ω, ⟨hω₁, hω₂⟩, ⟨hE, hE', hS, hS'⟩, g, T, hg, hGa, hsym, hl⟩ :=
    nonempty_inter_of_lt_measure (hA₁m.inter (hA₂m.preimage
      (measurePreserving_shiftConfig p x).quasiMeasurePreserving)) hc1 hFk hm
  obtain ⟨hω0, hx₀, hξ₁ε⟩ := hω₁
  obtain ⟨⟨hωx, hxV, hξ₂ε⟩, hBx⟩ := hω₂
  simp only [shiftConfig, zero_add] at hωx
  rw [mem_infiniteCluster_shiftConfig, zero_add] at hxV
  rw [liftDrop_shiftConfig, zero_add] at hξ₂ε
  rw [Set.mem_ofPred_eq, hasBypass_shiftConfig, zero_add] at hBx
  have hy₀ : (0 : Site d) + unitVec i ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_openAdj hx₀ ⟨i, Or.inl ⟨rfl, hω0⟩⟩
  have hyV : x + unitVec j ∈ infiniteCluster ω :=
    mem_infiniteCluster_of_openAdj hxV ⟨j, Or.inl ⟨rfl, hωx⟩⟩
  have hU := hE.coordinateLiftsUnique hd ha hθ
  obtain ⟨Φ, hΦ⟩ := hE.exists_isCoordinateLift_zero hd ha hθ
  set ω' := Function.update ω (x, j) false
  have hU' := (hE' (x, j)).coordinateLiftsUnique hd ha hθ
  obtain ⟨Φ', hΦ'⟩ := (hE' (x, j)).exists_isCoordinateLift_zero hd ha hθ
  have hV : infiniteCluster ω' = infiniteCluster ω := infiniteCluster_update_false hBx
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hx0 : x ≠ 0 := fun h => by
    have : r = 0 := by simp only [r, h, toEuclidean_zero, norm_zero]
    exact hr0.ne' this
  -- the drops
  have hξ₁ : liftDrop ω (0, i) = Φ 0 - Φ (0 + unitVec i) := liftDrop_eq hU hΦ hx₀ hy₀
  have hξ₂ : liftDrop ω (x, j) = Φ x - Φ (x + unitVec j) := liftDrop_eq hU hΦ hxV hyV
  have hξ₁' : liftDrop ω' (0, i) = Φ' 0 - Φ' (0 + unitVec i) :=
    liftDrop_eq hU' hΦ' (hV ▸ hx₀) (hV ▸ hy₀)
  have hcube : ∀ z : Site d, (∀ i', |(z i' : ℝ)| ≤ k + 1) →
      ∀ s ≥ T₀, IsGoodScale ω (percolationProbability d p) (densityConstant d 10) T z s :=
    fun z hz s hs => hl (m + k + 1) (by omega) z (fun i' => by push_cast; linarith [hz i'])
      s ((le_max_right _ _).trans hs)
  have h0cube : ∀ i', |((0 : Site d) i' : ℝ)| ≤ k + 1 := fun i' => by
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  -- the deletion identity
  obtain ⟨hK₂, hdel⟩ := liftDrop_deletion (e₁ := ((0 : Site d), i)) hd ha hθ hg hGa
    (z := 0) (T₀ := goodScaleThreshold C₁ m)
    (fun s hs => hl m le_rfl 0 (fun i' => by simp) s hs) hωx hxV hBx hx₀ hy₀ hΦ hΦ'
  -- the mixed kernel
  have hdist : dist (toEuclidean (0 : Site d)) (toEuclidean x) = r := by
    rw [dist_eq_norm, toEuclidean_zero, zero_sub, norm_neg]
  have hT₀r : T₀ ^ 2 ≤ dist (toEuclidean (0 : Site d)) (toEuclidean x) := by
    rw [hdist]
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hr0] at hk₂
    exact hk₂.le
  have hK := hmix ω g T hg hGa hsym ((0 : Site d), i) (x, j) T₀ (le_max_left _ _)
    (hcube 0 h0cube) (hcube x (abs_rayPoint_le hn₀ k)) hx₀ hy₀ hxV hyV 0 Φ hΦ hT₀r
  rw [hdist, ← bondKernel_eq_bondDiff_bondDiff] at hK
  set n := r⁻¹ • (toEuclidean (0 : Site d) - toEuclidean x)
  set K₁₂ := bondKernel g ((0 : Site d), i) (x, j)
  set K₂₂ := bondKernel g (x, j) (x, j)
  have hW : 0 < r ^ d := pow_pos hr0 d
  have hK' : |K₁₂ - pairForm (liftDrop ω (0, i)) (liftDrop ω (x, j)) n / (Dc * r ^ d)| ≤
      C * (T₀ ^ 2 * r ^ (-(1 / 128 : ℝ))) / r ^ d := by
    rw [hξ₁, hξ₂]
    refine hK.trans_eq ?_
    rw [show -(d : ℝ) - 1 / 128 = -(1 / 128) + -(d : ℝ) by ring, Real.rpow_add hr0,
      Real.rpow_neg hr0.le (d : ℝ), Real.rpow_natCast, div_eq_mul_inv]
    ring
  have hnear' := hnear _ _ _ (lt_of_lt_of_le (mem_ball.1 hξ₁ε) (min_le_right _ _))
    (lt_of_lt_of_le (mem_ball.1 hξ₂ε) ((min_le_left _ _).trans (min_le_right _ _))) hnk
  obtain ⟨hK0, hKle⟩ := kernel_ne_zero_and_abs_le hq₀ hDc hW hnear'.1 hnear'.2 hk₁.le hK'
  obtain ⟨hpos, ht⟩ := abs_div_one_sub_le (K := K₁₂) (Nat.cast_nonneg B) hK₂
  -- the conclusion
  refine ⟨liftDrop ω (0, i), liftDrop ω (x, j), K₁₂ / (1 - K₂₂), hS 0 i hω0 hx₀,
    lt_of_lt_of_le (mem_ball.1 hξ₁ε) (min_le_left _ _),
    lt_of_lt_of_le (mem_ball.1 hξ₂ε) ((min_le_left _ _).trans (min_le_left _ _)),
    div_ne_zero hK0 hpos.ne', ?_, ?_⟩
  · have hrd : X ≤ r ^ d := hrX.trans (le_self_pow₀ hr1 (by omega))
    rw [div_le_iff₀ (mul_pos hDc hδ)] at hrd
    refine ht.trans ((mul_le_mul_of_nonneg_left hKle (by positivity)).trans ?_)
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hDc hW)]
    nlinarith
  · have hω'0 : ω' (0, i) = true :=
      (Function.update_of_ne (fun h => hx0 (congrArg Prod.fst h).symm) _ _).trans hω0
    have := hS' (x, j) 0 i hω'0 (hV ▸ hx₀)
    rwa [hξ₁', hdel, ← hξ₁, ← hξ₂] at this

end SandpileBall
