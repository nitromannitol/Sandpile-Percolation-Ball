/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/OdometerLimit.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Confinement
import SandpilePercolationBall.Continuum.NewtonRadial


open SandpileBall

/-!
# Convergence of the rescaled odometers (Proposition 5.2, Steps 2 and 3)

For a connected, balanced `ℤ^d`-periodic directed multigraph `G` with zero drift, `d ≥ 2`, finite
nonempty set of types `F`, and harmonic offsets `c`, let `B = G.bMatrix c`,
`Φ = ellipticFundamentalSolution (G.bMatrix_posDef hc c)`, and `a_R = scaleShift hB R`.

This file proves Steps 2 and 3 of Proposition 5.2 of the note on periodic digraphs:

1. **Cell estimate (Proposition 5.2, Step 2):** for `k = ⌊R X⌉`,
   `|R^{d-2} G_{ij}(k - l) + a_R - R^d ∫_{C_l} Φ(X - Y) dY| ≤ C R^{d-2} (1 + |k - l|)^{1-d}`.
2. **Uniform `O(R⁻¹)` approximation and (5.1) (Proposition 5.2, Step 2):**
   `U_n(X, i) - R^{d-2} G((⌊R X⌉, i), o) - a_R + (Φ * f_n)(X) = O(R⁻¹)` uniformly on compact sets,
   yielding locally uniform convergence to `0`, and hence (5.1) along any subsequence where
   `Φ * f_n → Φ * f` locally uniformly.
3. **Subsequential convergence and `IsLimitPotential` (Proposition 5.2, Step 3):**
   along the subsequence of `HeightLimit`, `R^{d-2} G((⌊R X⌉, i), o) + a_R → Φ(X)` uniformly on
   `{|X| ≥ ε}`, `U_n(·, i) → Φ - Φ * f` uniformly on `{|X| ≥ ε}`, `Φ * f` is `C¹` and solves
   `-B : D² (Φ * f) = f` weakly, and `(Φ - Φ * f, f)` satisfies `IsLimitPotential`.
-/

namespace RandomSandpile

open MeasureTheory Real Set Filter Topology Metric Module
open scoped Matrix ENNReal

variable {d : ℕ}

/-! ### Lipschitz and scaling helpers for `Φ` and cells -/

/-- Distance between a point `Z` and its nearest lattice site `⌊Z⌉`:
`‖Z - toEuclidean (nearestSite Z)‖ ≤ √d / 2` (Proposition 5.2, Step 2). -/
theorem norm_sub_toEuclidean_nearestSite_le (Z : Space d) :
    ‖Z - toEuclidean (nearestSite Z)‖ ≤ √(d : ℝ) / 2 := by
  have hmem := heightCell_subset_closedBall (d := d) one_pos (nearestSite Z)
    (show Z ∈ heightCell 1 (nearestSite Z) by simp [heightCell])
  rw [mem_closedBall, dist_eq_norm] at hmem
  simpa using hmem

/-- Difference between a point `Z - W` (with `k = ⌊Z⌉`, `W ∈ C_l(1)`) and the lattice vector
`k - l` has Euclidean norm at most `√d` (Proposition 5.2, Step 2). -/
theorem norm_sub_sub_toEuclidean_sub_le {Z W : Space d} {l : Site d} (hW : W ∈ heightCell 1 l) :
    ‖(Z - W) - toEuclidean (nearestSite Z - l)‖ ≤ √(d : ℝ) := by
  have hZ : ‖Z - toEuclidean (nearestSite Z)‖ ≤ √(d : ℝ) / 2 :=
    norm_sub_toEuclidean_nearestSite_le Z
  have hWl : ‖W - toEuclidean l‖ ≤ √(d : ℝ) / 2 := by
    have h := heightCell_subset_closedBall (d := d) one_pos l hW
    rw [mem_closedBall, dist_eq_norm] at h
    simpa using h
  have hsplit : (Z - W) - toEuclidean (nearestSite Z - l) =
      (Z - toEuclidean (nearestSite Z)) - (W - toEuclidean l) := by
    ext j
    simp only [PiLp.sub_apply, toEuclidean_apply, Pi.sub_apply, Int.cast_sub]
    ring
  rw [hsplit]
  calc ‖(Z - toEuclidean (nearestSite Z)) - (W - toEuclidean l)‖
      ≤ ‖Z - toEuclidean (nearestSite Z)‖ + ‖W - toEuclidean l‖ := norm_sub_le _ _
    _ ≤ √(d : ℝ) / 2 + √(d : ℝ) / 2 := add_le_add hZ hWl
    _ = √(d : ℝ) := by ring

/-- Lipschitz bound for the elliptic fundamental solution `Φ = ellipticFundamentalSolution hB`
away from the origin (corresponding to `|∇Φ(Z)| ≤ C |Z|^{1-d}`, Proposition 5.2, Step 2):
for `d ≥ 2`, there exists `C ≥ 0` such that whenever `0 < m ≤ ‖U‖, ‖V‖`,
`|Φ U - Φ V| ≤ C * ‖U - V‖ / m ^ (d - 1)`. -/
theorem exists_abs_ellipticFundamentalSolution_sub_le (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ∃ C ≥ 0, ∀ {m : ℝ}, 0 < m → ∀ {U V : Space d}, m ≤ ‖U‖ → m ≤ ‖V‖ →
      |ellipticFundamentalSolution hB U - ellipticFundamentalSolution hB V| ≤
        C * ‖U - V‖ / m ^ (d - 1) := by
  let b : ℝ := (√(B.det))⁻¹
  have hb_pos : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
  let T : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).toContinuousLinearMap
  let Tinv : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).symm.toContinuousLinearMap
  let M₁ : ℝ := ‖T‖ + 1
  have hM₁_pos : 0 < M₁ := by
    have := norm_nonneg T
    linarith
  have hM₂_nn : 0 ≤ ‖Tinv‖ := norm_nonneg Tinv
  have hdenom_pos : 0 < (d : ℝ) * unitBallVolume d * 1 := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
    have hω : 0 < unitBallVolume d := unitBallVolume_pos d
    positivity
  let C : ℝ := b * ‖Tinv‖ * M₁ ^ (d - 1) / ((d : ℝ) * unitBallVolume d * 1)
  refine ⟨C, by positivity, fun {m} hm {U V} hU hV => ?_⟩
  have hlower : ∀ Z : Space d, m ≤ ‖Z‖ → m / M₁ ≤ ‖(ellipticSqrtEquiv hB).symm Z‖ := by
    intro Z hZ
    have hZ_le : ‖Z‖ ≤ M₁ * ‖(ellipticSqrtEquiv hB).symm Z‖ := by
      have h1 : ‖Z‖ = ‖T ((ellipticSqrtEquiv hB).symm Z)‖ := by
        change ‖Z‖ = ‖ellipticSqrtEquiv hB ((ellipticSqrtEquiv hB).symm Z)‖
        rw [LinearEquiv.apply_symm_apply]
      calc ‖Z‖ = ‖T ((ellipticSqrtEquiv hB).symm Z)‖ := h1
        _ ≤ ‖T‖ * ‖(ellipticSqrtEquiv hB).symm Z‖ := T.le_opNorm _
        _ ≤ M₁ * ‖(ellipticSqrtEquiv hB).symm Z‖ :=
            mul_le_mul_of_nonneg_right (by dsimp only [M₁]; linarith) (norm_nonneg _)
    rw [div_le_iff₀ hM₁_pos]
    linarith
  have hlip := abs_fundamentalSolution_sub_le hd one_pos (div_pos hm hM₁_pos)
    (hlower U hU) (hlower V hV)
  have hnorm_diff : |‖(ellipticSqrtEquiv hB).symm U‖ - ‖(ellipticSqrtEquiv hB).symm V‖| ≤
      ‖Tinv‖ * ‖U - V‖ := by
    calc |‖(ellipticSqrtEquiv hB).symm U‖ - ‖(ellipticSqrtEquiv hB).symm V‖|
        ≤ ‖(ellipticSqrtEquiv hB).symm U - (ellipticSqrtEquiv hB).symm V‖ :=
          abs_norm_sub_norm_le _ _
      _ = ‖Tinv (U - V)‖ := by rw [← map_sub]; rfl
      _ ≤ ‖Tinv‖ * ‖U - V‖ := Tinv.le_opNorm _
  change |b * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm U‖ -
      b * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm V‖| ≤ C * ‖U - V‖ / m ^ (d - 1)
  rw [← mul_sub, abs_mul, abs_of_pos hb_pos]
  calc b * |fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm U‖ -
          fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm V‖|
      ≤ b * (|‖(ellipticSqrtEquiv hB).symm U‖ - ‖(ellipticSqrtEquiv hB).symm V‖| /
          ((d : ℝ) * unitBallVolume d * 1 * (m / M₁) ^ (d - 1))) :=
        mul_le_mul_of_nonneg_left hlip hb_pos.le
    _ ≤ b * ((‖Tinv‖ * ‖U - V‖) /
          ((d : ℝ) * unitBallVolume d * 1 * (m / M₁) ^ (d - 1))) := by
        gcongr
    _ = C * ‖U - V‖ / m ^ (d - 1) := by
        dsimp only [C]
        rw [div_pow]
        have hm_ne : m ≠ 0 := hm.ne'
        have hM₁_ne : M₁ ≠ 0 := hM₁_pos.ne'
        have hden_ne : (d : ℝ) * unitBallVolume d * 1 ≠ 0 := hdenom_pos.ne'
        field_simp [hm_ne, hM₁_ne, hden_ne]

/-- Integrability of `W ↦ Φ(Z - W)` on any cell `heightCell R l` (Proposition 5.2, Step 2). -/
theorem integrableOn_ellipticFundamentalSolution_sub_heightCell (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {R : ℝ} (hR : 0 < R) (Z : Space d)
    (l : Site d) :
    IntegrableOn (fun W => ellipticFundamentalSolution hB (Z - W)) (heightCell R l) volume := by
  let ρ : ℝ := ‖R⁻¹ • toEuclidean l‖ + √(d : ℝ) / (2 * R)
  have hsub : heightCell R l ⊆ closedBall (0 : Space d) ρ := by
    intro W hW
    have h1 := heightCell_subset_closedBall hR l hW
    rw [mem_closedBall, dist_eq_norm] at h1
    rw [mem_closedBall_zero_iff]
    have htri : ‖W‖ ≤ ‖W - R⁻¹ • toEuclidean l‖ + ‖R⁻¹ • toEuclidean l‖ := by
      simpa [sub_add_cancel] using norm_add_le (W - R⁻¹ • toEuclidean l) (R⁻¹ • toEuclidean l)
    dsimp only [ρ]
    linarith
  have hball : IntegrableOn (fun W => ellipticFundamentalSolution hB (Z - W))
      (closedBall (0 : Space d) ρ) volume :=
    (integrable_indicator_iff measurableSet_closedBall).1
      (integrable_indicator_ellipticFundamentalSolution_sub hd hB ρ Z)
  exact hball.mono_set hsub

/-- Rescaling the cell integral of `Φ` to a unit cell (Proposition 5.2, Step 2):
for `d ≥ 2`, `R > 0`, `X : Space d`, and `l : Site d`,
`R ^ d * ∫ Y in heightCell R l, Φ (X - Y) = R ^ (d - 2) * (∫ W in heightCell 1 l, Φ (R • X - W)) + a_R`. -/
theorem pow_mul_setIntegral_heightCell_ellipticFundamentalSolution (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {R : ℝ} (hR : 0 < R) (X : Space d)
    (l : Site d) :
    R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y)) =
      R ^ (d - 2) * (∫ W in heightCell 1 l, ellipticFundamentalSolution hB (R • X - W)) +
        scaleShift hB R := by
  have hchg : R ^ d * ∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y) =
      ∫ W in heightCell 1 l, ellipticFundamentalSolution hB (R⁻¹ • (R • X - W)) := by
    rw [← integral_indicator (measurableSet_heightCell hR l),
      ← integral_indicator (measurableSet_heightCell one_pos l)]
    let g : Space d → ℝ :=
      (heightCell 1 l).indicator fun W => ellipticFundamentalSolution hB (R⁻¹ • (R • X - W))
    have hfun : (heightCell R l).indicator (fun Y => ellipticFundamentalSolution hB (X - Y)) =
        fun Y => g (R • Y) := by
      funext Y
      dsimp only [g]
      have hmem : Y ∈ heightCell R l ↔ R • Y ∈ heightCell 1 l := by
        simp [heightCell]
      by_cases hY : Y ∈ heightCell R l
      · rw [Set.indicator_of_mem hY, Set.indicator_of_mem (hmem.1 hY), ← smul_sub,
          inv_smul_smul₀ hR.ne']
      · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem (mt hmem.2 hY)]
    rw [hfun, Measure.integral_comp_smul volume g R, finrank_euclideanSpace_fin, smul_eq_mul,
      abs_of_pos (inv_pos.2 (pow_pos hR d)), ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hR.ne'), one_mul]
  rw [hchg]
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hae : ∀ᵐ W ∂volume.restrict (heightCell 1 l),
      ellipticFundamentalSolution hB (R⁻¹ • (R • X - W)) =
        R ^ (d - 2) * ellipticFundamentalSolution hB (R • X - W) + scaleShift hB R := by
    have hne : ∀ᵐ W ∂(volume : Measure (Space d)), R • X - W ≠ 0 := by
      rw [ae_iff]
      have hset : {W : Space d | ¬ R • X - W ≠ 0} = {R • X} := by
        ext W
        simp [sub_eq_zero, eq_comm]
      rw [hset, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne] with W hW
    exact (ellipticFundamentalSolution_inv_smul hd hB hR hW).symm
  rw [integral_congr_ae hae]
  have hint1 : IntegrableOn
      (fun W => R ^ (d - 2) * ellipticFundamentalSolution hB (R • X - W))
      (heightCell 1 l) volume :=
    (integrableOn_ellipticFundamentalSolution_sub_heightCell hd hB one_pos (R • X) l).const_mul _
  have hfin : volume (heightCell (d := d) 1 l) ≠ ∞ := by
    rw [volume_heightCell one_pos l]
    exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hint2 : IntegrableOn (fun _ : Space d => scaleShift hB R) (heightCell 1 l) volume :=
    integrableOn_const hfin
  rw [integral_add hint1 hint2, integral_const_mul, setIntegral_const, smul_eq_mul,
    volume_real_heightCell one_pos l]
  simp

/-- Local integrability of `Y ↦ Φ(X - Y)` on `ℝ^d` for `d ≥ 2` (Proposition 5.2, Step 2). -/
theorem locallyIntegrable_ellipticFundamentalSolution_sub (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (X : Space d) :
    LocallyIntegrable (fun Y => ellipticFundamentalSolution hB (X - Y)) volume := by
  refine locallyIntegrable_iff.2 fun s hs => ?_
  obtain ⟨ρ, hρ⟩ := hs.isBounded.subset_closedBall (0 : Space d)
  have hball : IntegrableOn (fun Y => ellipticFundamentalSolution hB (X - Y))
      (closedBall (0 : Space d) ρ) volume :=
    (integrable_indicator_iff measurableSet_closedBall).1
      (integrable_indicator_ellipticFundamentalSolution_sub hd hB ρ X)
  exact hball.mono_set hρ

/-! ### Lattice shell counting and summation (Proposition 5.2, Step 2) -/

/-- **Lattice shell count (Proposition 5.2, Step 2):** for `d ≥ 1`, `k : Site d`, and `t : ℕ`,
the number of sites `l ∈ ℤ^d` with `t ≤ ‖l - k‖ ≤ t + 1` is at most
`2 d ω_d (1 + √d)^d (1 + t)^{d-1}`. -/
theorem card_siteShell_le (hd : 1 ≤ d) (k : Site d) (t : ℕ) :
    (((siteBall k ((t : ℝ) + 1)).filter fun l =>
        (t : ℝ) ≤ dist (toEuclidean l) (toEuclidean k)).card : ℝ) ≤
      2 * (d : ℝ) * unitBallVolume d * (1 + √(d : ℝ)) ^ d * (1 + (t : ℝ)) ^ (d - 1) := by
  set S : Finset (Site d) := (siteBall k ((t : ℝ) + 1)).filter fun l =>
    (t : ℝ) ≤ dist (toEuclidean l) (toEuclidean k)
  let r₁ : ℝ := max 0 ((t : ℝ) - √(d : ℝ) / 2)
  let r₂ : ℝ := (t : ℝ) + 1 + √(d : ℝ)
  have hsqrt_pos : 0 < √(d : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
  have hr₁_nn : 0 ≤ r₁ := le_max_left _ _
  have hr₂_pos : 0 < r₂ := by dsimp only [r₂]; positivity
  have hr₁_le_r₂ : r₁ ≤ r₂ := by
    dsimp only [r₁, r₂]
    exact max_le (by positivity) (by linarith)
  have hsub : (⋃ l ∈ S, heightCell (d := d) 1 l) ⊆
      ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁ := by
    refine iUnion₂_subset fun l hl W hW => ?_
    have hl_mem := Finset.mem_filter.1 hl
    have hle_t1 : dist (toEuclidean l) (toEuclidean k) ≤ (t : ℝ) + 1 := mem_siteBall.1 hl_mem.1
    have hge_t : (t : ℝ) ≤ dist (toEuclidean l) (toEuclidean k) := hl_mem.2
    have hWl : dist W (toEuclidean l) ≤ √(d : ℝ) / 2 := by
      have h := heightCell_subset_closedBall (d := d) one_pos l hW
      rw [mem_closedBall] at h
      simpa using h
    refine ⟨?_, ?_⟩
    · rw [mem_ball]
      have htri := dist_triangle W (toEuclidean l) (toEuclidean k)
      dsimp only [r₂]
      linarith
    · rw [mem_ball, not_lt]
      have htri : dist (toEuclidean l) (toEuclidean k) ≤
          dist W (toEuclidean l) + dist W (toEuclidean k) := by
        simpa [dist_comm W (toEuclidean l)] using
          dist_triangle (toEuclidean l) W (toEuclidean k)
      exact max_le dist_nonneg (by linarith)
  have hcard_enn : (S.card : ℝ≥0∞) ≤
      volume (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) := by
    calc (S.card : ℝ≥0∞)
        = ∑ l ∈ S, volume (heightCell (d := d) 1 l) := by
          simp [volume_heightCell one_pos]
      _ = volume (⋃ l ∈ S, heightCell (d := d) 1 l) :=
          (measure_biUnion_finset
            (fun l _ l' _ hne => pairwiseDisjoint_heightCell (d := d) 1 hne)
            (fun l _ => measurableSet_heightCell one_pos l)).symm
      _ ≤ volume (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) := measure_mono hsub
  have hfin_r₂ : volume (ball (toEuclidean k) r₂) ≠ ∞ :=
    (isBounded_ball.measure_lt_top).ne
  have hfin_diff : volume (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) ≠ ∞ :=
    ne_top_of_le_ne_top hfin_r₂ (measure_mono Set.sdiff_subset)
  have hcard_real : (S.card : ℝ) ≤
      volume.real (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) := by
    have h := ENNReal.toReal_mono hfin_diff hcard_enn
    simpa [measureReal_def] using h
  have : Nontrivial (Space d) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have hvol_ball : ∀ {r : ℝ}, 0 ≤ r →
      volume.real (ball (toEuclidean k) r) = unitBallVolume d * r ^ d := by
    intro r hr
    rw [measureReal_def, Measure.addHaar_ball volume (toEuclidean k) hr,
      finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      unitBallVolume, mul_comm]
  have hdiff_real : volume.real (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) =
      unitBallVolume d * (r₂ ^ d - r₁ ^ d) := by
    have hsub_ball : ball (toEuclidean k) r₁ ⊆ ball (toEuclidean k) r₂ :=
      ball_subset_ball hr₁_le_r₂
    have hfin_r₁ : volume (ball (toEuclidean k) r₁) ≠ ∞ :=
      (isBounded_ball.measure_lt_top).ne
    rw [measureReal_def, measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet hfin_r₁,
      ENNReal.toReal_sub_of_le (measure_mono hsub_ball) hfin_r₂,
      ← measureReal_def, ← measureReal_def,
      hvol_ball hr₂_pos.le, hvol_ball hr₁_nn, mul_sub]
  have hr_diff : r₂ - r₁ ≤ 2 * (1 + √(d : ℝ)) := by
    have h1 : (t : ℝ) - √(d : ℝ) / 2 ≤ r₁ := le_max_right _ _
    dsimp only [r₂]
    linarith
  have hr₂_le : r₂ ≤ (1 + √(d : ℝ)) * (1 + (t : ℝ)) := by
    dsimp only [r₂]
    nlinarith [Nat.cast_nonneg (α := ℝ) t, hsqrt_pos]
  have hpow_diff : r₂ ^ d - r₁ ^ d ≤
      2 * (d : ℝ) * (1 + √(d : ℝ)) ^ d * (1 + (t : ℝ)) ^ (d - 1) := by
    have hgeom : r₂ ^ d - r₁ ^ d = (r₂ - r₁) * ∑ j ∈ Finset.range d, r₂ ^ j * r₁ ^ (d - 1 - j) := by
      rw [mul_comm]
      exact (geom_sum₂_mul r₂ r₁ d).symm
    have hsum_le : ∑ j ∈ Finset.range d, r₂ ^ j * r₁ ^ (d - 1 - j) ≤ (d : ℝ) * r₂ ^ (d - 1) := by
      calc ∑ j ∈ Finset.range d, r₂ ^ j * r₁ ^ (d - 1 - j)
          ≤ ∑ _j ∈ Finset.range d, r₂ ^ (d - 1) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_lt : j < d := Finset.mem_range.1 hj
            have hpow1 : r₁ ^ (d - 1 - j) ≤ r₂ ^ (d - 1 - j) :=
              pow_le_pow_left₀ hr₁_nn hr₁_le_r₂ _
            calc r₂ ^ j * r₁ ^ (d - 1 - j)
                ≤ r₂ ^ j * r₂ ^ (d - 1 - j) :=
                  mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hr₂_pos.le _)
              _ = r₂ ^ (j + (d - 1 - j)) := (pow_add _ _ _).symm
              _ = r₂ ^ (d - 1) := by congr 1; omega
        _ = (d : ℝ) * r₂ ^ (d - 1) := by simp
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range d, r₂ ^ j * r₁ ^ (d - 1 - j) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hr₂_pos.le _) (pow_nonneg hr₁_nn _)
    have hr₂_pow : r₂ ^ (d - 1) ≤ (1 + √(d : ℝ)) ^ (d - 1) * (1 + (t : ℝ)) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr₂_pos.le hr₂_le (d - 1)
    rw [hgeom]
    calc (r₂ - r₁) * ∑ j ∈ Finset.range d, r₂ ^ j * r₁ ^ (d - 1 - j)
        ≤ (2 * (1 + √(d : ℝ))) * ((d : ℝ) * r₂ ^ (d - 1)) :=
          mul_le_mul hr_diff hsum_le hsum_nn (by positivity)
      _ ≤ (2 * (1 + √(d : ℝ))) *
            ((d : ℝ) * ((1 + √(d : ℝ)) ^ (d - 1) * (1 + (t : ℝ)) ^ (d - 1))) := by
          gcongr
      _ = 2 * (d : ℝ) * ((1 + √(d : ℝ)) * (1 + √(d : ℝ)) ^ (d - 1)) * (1 + (t : ℝ)) ^ (d - 1) := by
          ring
      _ = 2 * (d : ℝ) * (1 + √(d : ℝ)) ^ d * (1 + (t : ℝ)) ^ (d - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hd]
  calc (S.card : ℝ)
      ≤ volume.real (ball (toEuclidean k) r₂ \ ball (toEuclidean k) r₁) := hcard_real
    _ = unitBallVolume d * (r₂ ^ d - r₁ ^ d) := hdiff_real
    _ ≤ unitBallVolume d * (2 * (d : ℝ) * (1 + √(d : ℝ)) ^ d * (1 + (t : ℝ)) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hpow_diff (unitBallVolume_pos d).le
    _ = 2 * (d : ℝ) * unitBallVolume d * (1 + √(d : ℝ)) ^ d * (1 + (t : ℝ)) ^ (d - 1) := by ring

/-- **Lattice shell sum bound (Proposition 5.2, Step 2):** for `d ≥ 1`, `k : Site d`, and `L ≥ 0`,
`∑ l ∈ siteBall k L, 1 / (1 + ‖k - l‖)^{d-1} ≤ C_d * (L + 2)`. -/
theorem sum_siteBall_inv_one_add_norm_pow_le (hd : 1 ≤ d) (k : Site d) {L : ℝ} (hL : 0 ≤ L) :
    ∑ l ∈ siteBall k L, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) ≤
      2 * (d : ℝ) * unitBallVolume d * (1 + √(d : ℝ)) ^ d * (L + 2) := by
  let C_shell : ℝ := 2 * (d : ℝ) * unitBallVolume d * (1 + √(d : ℝ)) ^ d
  have hC_nn : 0 ≤ C_shell := by
    have hω := (unitBallVolume_pos d).le
    positivity
  let N : ℕ := Nat.ceil L
  let shell : ℕ → Finset (Site d) := fun t =>
    (siteBall k ((t : ℝ) + 1)).filter fun l => (t : ℝ) ≤ dist (toEuclidean l) (toEuclidean k)
  have hmaps : ∀ l ∈ siteBall k L,
      Nat.floor (dist (toEuclidean l) (toEuclidean k)) ∈ Finset.range (N + 1) := by
    intro l hl
    have hlL : dist (toEuclidean l) (toEuclidean k) ≤ L := mem_siteBall.1 hl
    have htL : (Nat.floor (dist (toEuclidean l) (toEuclidean k)) : ℝ) ≤ L :=
      (Nat.floor_le dist_nonneg).trans hlL
    have htN : Nat.floor (dist (toEuclidean l) (toEuclidean k)) ≤ N :=
      Nat.cast_le.1 (htL.trans (Nat.le_ceil L))
    exact Finset.mem_range.2 (Nat.lt_succ_of_le htN)
  have hfiber_sub : ∀ t,
      (siteBall k L).filter (fun l => Nat.floor (dist (toEuclidean l) (toEuclidean k)) = t) ⊆
        shell t := by
    intro t l hl
    have ht : Nat.floor (dist (toEuclidean l) (toEuclidean k)) = t := (Finset.mem_filter.1 hl).2
    refine Finset.mem_filter.2 ⟨mem_siteBall.2 ?_, ?_⟩
    · rw [← ht]
      exact (Nat.lt_floor_add_one _).le
    · rw [← ht]
      exact Nat.floor_le dist_nonneg
  have hdist_eq : ∀ l : Site d, ‖toEuclidean (k - l)‖ = dist (toEuclidean l) (toEuclidean k) := by
    intro l
    rw [dist_eq_norm, norm_sub_rev]
    congr 1
    ext j
    simp [toEuclidean_apply]
  calc ∑ l ∈ siteBall k L, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)
      = ∑ t ∈ Finset.range (N + 1),
          ∑ l ∈ (siteBall k L).filter
              (fun l => Nat.floor (dist (toEuclidean l) (toEuclidean k)) = t),
            1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) :=
        (Finset.sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ t ∈ Finset.range (N + 1), ∑ l ∈ shell t,
          1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) :=
        Finset.sum_le_sum fun t _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (hfiber_sub t) fun _ _ _ => by positivity
    _ ≤ ∑ t ∈ Finset.range (N + 1), C_shell := by
        refine Finset.sum_le_sum fun t _ => ?_
        calc ∑ l ∈ shell t, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)
            ≤ ∑ _l ∈ shell t, 1 / (1 + (t : ℝ)) ^ (d - 1) := by
              refine Finset.sum_le_sum fun l hl => ?_
              have hge : (t : ℝ) ≤ ‖toEuclidean (k - l)‖ := by
                rw [hdist_eq]
                exact (Finset.mem_filter.1 hl).2
              gcongr
          _ = ((shell t).card : ℝ) / (1 + (t : ℝ)) ^ (d - 1) := by
              simp [div_eq_mul_inv]
          _ ≤ (C_shell * (1 + (t : ℝ)) ^ (d - 1)) / (1 + (t : ℝ)) ^ (d - 1) := by
              gcongr
              exact card_siteShell_le hd k t
          _ = C_shell := by
              have hpos : (0 : ℝ) < (1 + (t : ℝ)) ^ (d - 1) := by positivity
              exact mul_div_cancel_right₀ C_shell hpos.ne'
    _ = ((N : ℝ) + 1) * C_shell := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L + 2) * C_shell := by
        have hN : (N : ℝ) < L + 1 := Nat.ceil_lt_add_one hL
        exact mul_le_mul_of_nonneg_right (by linarith) hC_nn
    _ = C_shell * (L + 2) := mul_comm _ _

/-- Confinement of the rescaled odometer for `R ≥ 1`: if `u` vanishes outside `{|l| ≤ C R}`,
then `rescaledOdometer u R i` vanishes outside `{|X| ≤ C + √d}` (Proposition 5.2, Step 3). -/
theorem rescaledOdometer_eq_zero_of_norm_gt {F : Type*} {u : Site d × F → ℕ} {R C : ℝ}
    (hR : 1 ≤ R) (huC : ∀ x, C * R < ‖SandpileBall.toEuclidean x.1‖ → u x = 0)
    (i : F) {X : Space d} (hX : C + √(d : ℝ) < ‖X‖) :
    rescaledOdometer u R i X = 0 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  set l := nearestSite (R • X)
  have hl : C * R < ‖toEuclidean l‖ := by
    have hdist : ‖X - R⁻¹ • toEuclidean l‖ ≤ √(d : ℝ) / (2 * R) := by
      have hmem := heightCell_subset_closedBall hR0 l (show X ∈ heightCell R l from rfl)
      rwa [mem_closedBall, dist_eq_norm] at hmem
    have hrad : √(d : ℝ) / (2 * R) ≤ √(d : ℝ) :=
      div_le_self (Real.sqrt_nonneg _) (by linarith)
    have htri : ‖X‖ ≤ ‖R⁻¹ • toEuclidean l‖ + ‖X - R⁻¹ • toEuclidean l‖ := by
      simpa [add_sub_cancel] using norm_add_le (R⁻¹ • toEuclidean l) (X - R⁻¹ • toEuclidean l)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)] at htri
    have hlt : C < R⁻¹ * ‖toEuclidean l‖ := by linarith
    have := mul_lt_mul_of_pos_right hlt hR0
    rwa [mul_comm R⁻¹, mul_assoc, inv_mul_cancel₀ hR0.ne', mul_one] at this
  change (u (l, i) : ℝ) / R ^ 2 = 0
  rw [huC (l, i) hl]
  simp

namespace PeriodicGraph

variable {F A : Type*} [Fintype A] (G : PeriodicGraph d F A)

/-! ### 1. Cell estimate (Proposition 5.2, Step 2) -/

/-- **Unit-scale cell estimate (Proposition 5.2, Step 2):** for `d ≥ 2`, there exists `C ≥ 0`
such that for all `Z : Space d`, `i, j : F`, and `l : Site d`, with `k = ⌊Z⌉`,
`|G_{ij}(k - l) - ∫_{C_l(1)} Φ(Z - W) dW| ≤ C / (1 + ‖k - l‖)^{d-1}`. -/
theorem exists_abs_greenKernel_sub_setIntegral_heightCell_one_le
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ (Z : Space d) (i j : F) (l : Site d),
      |G.greenKernel hd hc c i j (nearestSite Z - l) -
          ∫ W in heightCell 1 l,
            ellipticFundamentalSolution (G.bMatrix_posDef hc c) (Z - W)| ≤
        C / (1 + ‖toEuclidean (nearestSite Z - l)‖) ^ (d - 1) := by
  let hB := G.bMatrix_posDef hc c
  let Φ : Space d → ℝ := ellipticFundamentalSolution hB
  obtain ⟨C_G, hC_G_nn, hG⟩ :=
    G.exists_abs_greenKernel_sub_ellipticFundamentalSolution_le hd hc hb hd_drift hh
  obtain ⟨C_lip, hC_lip_nn, hlip⟩ := exists_abs_ellipticFundamentalSolution_sub_le hd hB
  -- Near-field constants: `‖k - l‖ ≤ 2 √d`.
  let S_near : Finset (Site d) := siteBall (0 : Site d) (2 * √(d : ℝ))
  let M_G : ℝ := ∑ i' : F, ∑ j' : F, ∑ m ∈ S_near, |G.greenKernel hd hc c i' j' m|
  have hM_G_nn : 0 ≤ M_G :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM_G_bound : ∀ (i j : F) (m : Site d), ‖toEuclidean m‖ ≤ 2 * √(d : ℝ) →
      |G.greenKernel hd hc c i j m| ≤ M_G := by
    intro i j m hm
    have hmS : m ∈ S_near := by
      rw [mem_siteBall, toEuclidean_zero, dist_zero_right]
      exact hm
    have h1 : |G.greenKernel hd hc c i j m| ≤
        ∑ m' ∈ S_near, |G.greenKernel hd hc c i j m'| :=
      Finset.single_le_sum (f := fun m' => |G.greenKernel hd hc c i j m'|)
        (fun _ _ => abs_nonneg _) hmS
    have h2 : ∑ m' ∈ S_near, |G.greenKernel hd hc c i j m'| ≤
        ∑ j' : F, ∑ m' ∈ S_near, |G.greenKernel hd hc c i j' m'| :=
      Finset.single_le_sum (f := fun j' => ∑ m' ∈ S_near, |G.greenKernel hd hc c i j' m'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j' : F, ∑ m' ∈ S_near, |G.greenKernel hd hc c i j' m'| ≤ M_G :=
      Finset.single_le_sum
        (f := fun i' => ∑ j' : F, ∑ m' ∈ S_near, |G.greenKernel hd hc c i' j' m'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    exact h1.trans (h2.trans h3)
  let M_Φ : ℝ := ∫ U in closedBall (0 : Space d) (3 * √(d : ℝ)), |Φ U|
  have hM_Φ_nn : 0 ≤ M_Φ := integral_nonneg fun _ => abs_nonneg _
  let C_near : ℝ := (M_G + M_Φ) * (1 + 2 * √(d : ℝ)) ^ (d - 1)
  have hC_near_nn : 0 ≤ C_near := by positivity
  -- Far-field constant: `2 √d < ‖k - l‖`.
  let C_far : ℝ := (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) * 2 ^ (d - 1)
  have hC_far_nn : 0 ≤ C_far := by positivity
  refine ⟨max C_near C_far, le_max_of_le_left hC_near_nn, fun Z i j l => ?_⟩
  set k : Site d := nearestSite Z
  set m : Site d := k - l
  set r : ℝ := ‖toEuclidean m‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  by_cases hnear : r ≤ 2 * √(d : ℝ)
  · -- Near case: `‖k - l‖ ≤ 2 √d`.
    have hG_le : |G.greenKernel hd hc c i j m| ≤ M_G := hM_G_bound i j m hnear
    have hΦ_le : |∫ W in heightCell 1 l, Φ (Z - W)| ≤ M_Φ := by
      have hball : Integrable ((closedBall (0 : Space d) (3 * √(d : ℝ))).indicator fun U => |Φ U|)
          volume :=
        (integrable_indicator_iff measurableSet_closedBall).2
          ((locallyIntegrable_ellipticFundamentalSolution hd hB).integrableOn_isCompact
            (isCompact_closedBall 0 _)).norm
      have hsub_int : Integrable (fun W => (closedBall (0 : Space d) (3 * √(d : ℝ))).indicator
          (fun U => |Φ U|) (Z - W)) volume :=
        hball.comp_sub_left Z
      have hcell_int : Integrable ((heightCell 1 l).indicator fun W => |Φ (Z - W)|) volume :=
        (integrable_indicator_iff (measurableSet_heightCell one_pos l)).2
          (integrableOn_ellipticFundamentalSolution_sub_heightCell hd hB one_pos Z l).norm
      calc |∫ W in heightCell 1 l, Φ (Z - W)|
          ≤ ∫ W in heightCell 1 l, |Φ (Z - W)| := by
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (f := fun W => Φ (Z - W))
                (μ := volume.restrict (heightCell 1 l))
        _ = ∫ W, (heightCell 1 l).indicator (fun W => |Φ (Z - W)|) W :=
            (integral_indicator (measurableSet_heightCell one_pos l)).symm
        _ ≤ ∫ W, (closedBall (0 : Space d) (3 * √(d : ℝ))).indicator (fun U => |Φ U|) (Z - W) := by
            refine integral_mono hcell_int hsub_int fun W => ?_
            by_cases hW : W ∈ heightCell 1 l
            · have hZW_diff : ‖(Z - W) - toEuclidean m‖ ≤ √(d : ℝ) :=
                norm_sub_sub_toEuclidean_sub_le hW
              have hZW_mem : Z - W ∈ closedBall (0 : Space d) (3 * √(d : ℝ)) := by
                rw [mem_closedBall_zero_iff]
                have htri : ‖Z - W‖ ≤ ‖(Z - W) - toEuclidean m‖ + ‖toEuclidean m‖ := by
                  simpa [sub_add_cancel] using
                    norm_add_le ((Z - W) - toEuclidean m) (toEuclidean m)
                linarith
              rw [Set.indicator_of_mem hW, Set.indicator_of_mem hZW_mem]
            · rw [Set.indicator_of_notMem hW]
              exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
        _ = ∫ U, (closedBall (0 : Space d) (3 * √(d : ℝ))).indicator (fun U => |Φ U|) U :=
            integral_sub_left_eq_self _ volume Z
        _ = M_Φ := integral_indicator measurableSet_closedBall
    have habs_le : |G.greenKernel hd hc c i j m - ∫ W in heightCell 1 l, Φ (Z - W)| ≤
        M_G + M_Φ :=
      (abs_sub _ _).trans (add_le_add hG_le hΦ_le)
    have hpow : (1 + r) ^ (d - 1) ≤ (1 + 2 * √(d : ℝ)) ^ (d - 1) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (d - 1)
    have hdiv : M_G + M_Φ ≤ C_near / (1 + r) ^ (d - 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc (M_G + M_Φ) * (1 + r) ^ (d - 1)
          ≤ (M_G + M_Φ) * (1 + 2 * √(d : ℝ)) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (add_nonneg hM_G_nn hM_Φ_nn)
        _ = C_near := rfl
    exact habs_le.trans (hdiv.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)))
  · -- Far case: `2 √d < ‖k - l‖`.
    push Not at hnear
    have hsqrt_ge : 1 ≤ √(d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      simpa using Real.sqrt_le_sqrt this
    have hr_gt_one : 1 < r := by linarith
    have hr_pos : 0 < r := by linarith
    have hm_ne : m ≠ 0 := by
      intro h0
      dsimp only [r] at hr_pos
      rw [h0, toEuclidean_zero, norm_zero] at hr_pos
      exact lt_irrefl 0 hr_pos
    have h1 : |G.greenKernel hd hc c i j m - Φ (toEuclidean m)| ≤ C_G / r ^ (d - 1) :=
      hG i j m hm_ne
    have hvol1 : volume.real (heightCell (d := d) 1 l) = 1 := by
      rw [volume_real_heightCell one_pos l]
      simp
    have hfin : volume (heightCell (d := d) 1 l) ≠ ∞ := by
      rw [volume_heightCell one_pos l]
      exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    have h2 : |Φ (toEuclidean m) - ∫ W in heightCell 1 l, Φ (Z - W)| ≤
        (C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) := by
      have hconst : Φ (toEuclidean m) = ∫ _W in heightCell 1 l, Φ (toEuclidean m) := by
        rw [setIntegral_const, smul_eq_mul, hvol1, one_mul]
      have hint_c : IntegrableOn (fun _ : Space d => Φ (toEuclidean m)) (heightCell 1 l) volume :=
        integrableOn_const hfin
      rw [hconst, ← integral_sub hint_c
        (integrableOn_ellipticFundamentalSolution_sub_heightCell hd hB one_pos Z l)]
      have hbound : ‖∫ W in heightCell 1 l, (Φ (toEuclidean m) - Φ (Z - W))‖ ≤
          ((C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1)) * volume.real (heightCell 1 l) := by
        refine norm_setIntegral_le_of_norm_le_const (lt_top_iff_ne_top.2 hfin) fun W hW => ?_
        rw [Real.norm_eq_abs]
        have hdiff : ‖(Z - W) - toEuclidean m‖ ≤ √(d : ℝ) :=
          norm_sub_sub_toEuclidean_sub_le hW
        have hdiff' : ‖toEuclidean m - (Z - W)‖ ≤ √(d : ℝ) := by
          rwa [norm_sub_rev]
        have hZW_ge : r / 2 ≤ ‖Z - W‖ := by
          have htri : ‖toEuclidean m‖ ≤ ‖(Z - W) - toEuclidean m‖ + ‖Z - W‖ := by
            have := norm_add_le (toEuclidean m - (Z - W)) (Z - W)
            rw [sub_add_cancel, norm_sub_rev] at this
            exact this
          linarith
        have hstep := hlip (half_pos hr_pos) (show r / 2 ≤ ‖toEuclidean m‖ by linarith) hZW_ge
        calc |Φ (toEuclidean m) - Φ (Z - W)|
            ≤ C_lip * ‖toEuclidean m - (Z - W)‖ / (r / 2) ^ (d - 1) := hstep
          _ ≤ C_lip * √(d : ℝ) / (r / 2) ^ (d - 1) := by gcongr
          _ = (C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) := by
              rw [div_pow]
              field_simp [hr_pos.ne']
      rw [hvol1, mul_one, Real.norm_eq_abs] at hbound
      exact hbound
    have hsplit : G.greenKernel hd hc c i j m - ∫ W in heightCell 1 l, Φ (Z - W) =
        (G.greenKernel hd hc c i j m - Φ (toEuclidean m)) +
          (Φ (toEuclidean m) - ∫ W in heightCell 1 l, Φ (Z - W)) := by ring
    have hcomb : |G.greenKernel hd hc c i j m - ∫ W in heightCell 1 l, Φ (Z - W)| ≤
        (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) := by
      rw [hsplit]
      calc |(G.greenKernel hd hc c i j m - Φ (toEuclidean m)) +
              (Φ (toEuclidean m) - ∫ W in heightCell 1 l, Φ (Z - W))|
          ≤ |G.greenKernel hd hc c i j m - Φ (toEuclidean m)| +
              |Φ (toEuclidean m) - ∫ W in heightCell 1 l, Φ (Z - W)| := abs_add_le _ _
        _ ≤ C_G / r ^ (d - 1) + (C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) := add_le_add h1 h2
        _ = (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) := (add_div _ _ _).symm
    have hcomp : (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) / r ^ (d - 1) ≤
        C_far / (1 + r) ^ (d - 1) := by
      have h1r : 1 + r ≤ 2 * r := by linarith
      have hpow : (1 + r) ^ (d - 1) ≤ (2 * r) ^ (d - 1) :=
        pow_le_pow_left₀ (by linarith) h1r (d - 1)
      rw [div_le_div_iff₀ (pow_pos hr_pos _) (by positivity)]
      calc (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) * (1 + r) ^ (d - 1)
          ≤ (C_G + C_lip * √(d : ℝ) * 2 ^ (d - 1)) * (2 * r) ^ (d - 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = C_far * r ^ (d - 1) := by
            dsimp only [C_far]
            rw [mul_pow]
            ring
    exact hcomb.trans (hcomp.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- **Cell estimate (Proposition 5.2, Step 2):** for `d ≥ 2`, there exists `C ≥ 0` such that
for all `R > 0`, `X : Space d`, `i, j : F`, and `l : Site d`, with `k = ⌊R X⌉`,
`|R^{d-2} G_{ij}(k - l) + a_R - R^d ∫_{C_l} Φ(X - Y) dY| ≤ C R^{d-2} / (1 + ‖k - l‖)^{d-1}`. -/
theorem exists_abs_greenKernel_add_scaleShift_sub_setIntegral_heightCell_le
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ {R : ℝ}, 0 < R → ∀ (X : Space d) (i j : F) (l : Site d),
      |R ^ (d - 2) * G.greenKernel hd hc c i j (nearestSite (R • X) - l) +
          scaleShift (G.bMatrix_posDef hc c) R -
          R ^ d * (∫ Y in heightCell R l,
            ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))| ≤
        C * R ^ (d - 2) / (1 + ‖toEuclidean (nearestSite (R • X) - l)‖) ^ (d - 1) := by
  let hB := G.bMatrix_posDef hc c
  obtain ⟨C, hC_nn, hcell⟩ :=
    G.exists_abs_greenKernel_sub_setIntegral_heightCell_one_le hd hc hb hd_drift hh
  refine ⟨C, hC_nn, fun {R} hR X i j l => ?_⟩
  rw [pow_mul_setIntegral_heightCell_ellipticFundamentalSolution hd hB hR X l]
  have hring :
      R ^ (d - 2) * G.greenKernel hd hc c i j (nearestSite (R • X) - l) + scaleShift hB R -
          (R ^ (d - 2) * (∫ W in heightCell 1 l,
            ellipticFundamentalSolution hB (R • X - W)) + scaleShift hB R) =
        R ^ (d - 2) * (G.greenKernel hd hc c i j (nearestSite (R • X) - l) -
          (∫ W in heightCell 1 l, ellipticFundamentalSolution hB (R • X - W))) := by
    ring
  rw [hring, abs_mul, abs_of_pos (pow_pos hR (d - 2))]
  calc R ^ (d - 2) * |G.greenKernel hd hc c i j (nearestSite (R • X) - l) -
          ∫ W in heightCell 1 l, ellipticFundamentalSolution hB (R • X - W)|
      ≤ R ^ (d - 2) * (C / (1 + ‖toEuclidean (nearestSite (R • X) - l)‖) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left (hcell (R • X) i j l) (pow_nonneg hR.le _)
    _ = C * R ^ (d - 2) / (1 + ‖toEuclidean (nearestSite (R • X) - l)‖) ^ (d - 1) := by ring

/-! ### 2. Uniform `O(R⁻¹)` approximation and (5.1) (Proposition 5.2, Step 2) -/

/-- **Algebraic representation for (5.1) (Proposition 5.2, Step 2):** using the shifted Green
representation (4.3) and cell decomposition of `Φ * f_n`,
`U_n(X, i) - R^{d-2} G((⌊R X⌉, i), o) - a_R + (Φ * f_n)(X)` equals `-R^{-d}` times the sum over
cells `(l, j)` of the cell error times `η_n(l, j)`. -/
theorem rescaledOdometer_sub_green_sub_scaleShift_add_ellipticNewtonPotential
    [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c)
    {i₀ : F} {n : ℕ} (hn : 1 ≤ n) {u : Site d × F → ℕ} (hu : G.IsOdometer (0, i₀) n u)
    {S : Finset (Site d)} (hS : ∀ l, (∃ j, G.heights (0, i₀) n u (l, j) ≠ 0) → l ∈ S)
    (X : Space d) (i : F) :
    rescaledOdometer u (rootScale d n) i X -
        rootScale d n ^ (d - 2) *
          G.green hd hc c (nearestSite (rootScale d n • X), i) (0, i₀) -
        scaleShift (G.bMatrix_posDef hc c) (rootScale d n) +
        ellipticNewtonPotential (G.bMatrix_posDef hc c)
          (rescaledHeights (G.heights (0, i₀) n u) (rootScale d n)) X =
      -(rootScale d n)⁻¹ ^ d *
        ∑ l ∈ S, ∑ j : F,
          (rootScale d n ^ (d - 2) *
              G.greenKernel hd hc c i j (nearestSite (rootScale d n • X) - l) +
            scaleShift (G.bMatrix_posDef hc c) (rootScale d n) -
            rootScale d n ^ d *
              (∫ Y in heightCell (rootScale d n) l,
                ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
          (G.heights (0, i₀) n u (l, j) : ℝ) := by
  let hB := G.bMatrix_posDef hc c
  set R : ℝ := rootScale d n
  set k : Site d := nearestSite (R • X)
  have hR_pos : 0 < R := rootScale_pos hn
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hRd : R ^ d = (n : ℝ) := rootScale_pow (by omega) n
  have hR2_mul : R ^ 2 * R ^ (d - 2) = R ^ d := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  let S_prod : Finset (Site d × F) := S ×ˢ (Finset.univ : Finset F)
  have hS_prod : ∀ y : Site d × F, G.heights (0, i₀) n u y ≠ 0 → y ∈ S_prod := fun y hy =>
    Finset.mem_product.2 ⟨hS y.1 ⟨y.2, hy⟩, Finset.mem_univ _⟩
  have hrep := hu.eq_green_add_const_sub_sum_heights hd hc hb hd_drift hh hS_prod (k, i)
    ((R ^ (d - 2))⁻¹ * scaleShift hB R)
  have hU_eq : rescaledOdometer u R i X - R ^ (d - 2) * G.green hd hc c (k, i) (0, i₀) -
      scaleShift hB R =
      -R⁻¹ ^ d * ∑ l ∈ S, ∑ j : F,
        (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
          (G.heights (0, i₀) n u (l, j) : ℝ) := by
    rw [rescaledOdometer, hrep, sub_div]
    have hfirst : (n : ℝ) * (G.green hd hc c (k, i) (0, i₀) +
        (R ^ (d - 2))⁻¹ * scaleShift hB R) / R ^ 2 =
        R ^ (d - 2) * G.green hd hc c (k, i) (0, i₀) + scaleShift hB R := by
      rw [← hRd, ← hR2_mul]
      field_simp [hR_ne]
    have hsecond : (∑ y ∈ S_prod, (G.green hd hc c (k, i) y +
          (R ^ (d - 2))⁻¹ * scaleShift hB R) * (G.heights (0, i₀) n u y : ℝ)) / R ^ 2 =
        R⁻¹ ^ d * ∑ l ∈ S, ∑ j : F,
          (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
            (G.heights (0, i₀) n u (l, j) : ℝ) := by
      dsimp only [S_prod]
      rw [Finset.sum_product, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (G.greenKernel hd hc c i j (k - l) + (R ^ (d - 2))⁻¹ * scaleShift hB R) *
          (G.heights (0, i₀) n u (l, j) : ℝ) / R ^ 2 = _
      have hfactor2 : (G.greenKernel hd hc c i j (k - l) + (R ^ (d - 2))⁻¹ * scaleShift hB R) /
          R ^ 2 = R⁻¹ ^ d * (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) := by
        rw [inv_pow, ← hR2_mul]
        field_simp [hR_ne]
      calc (G.greenKernel hd hc c i j (k - l) + (R ^ (d - 2))⁻¹ * scaleShift hB R) *
              (G.heights (0, i₀) n u (l, j) : ℝ) / R ^ 2
          = ((G.greenKernel hd hc c i j (k - l) + (R ^ (d - 2))⁻¹ * scaleShift hB R) / R ^ 2) *
              (G.heights (0, i₀) n u (l, j) : ℝ) := by ring
        _ = R⁻¹ ^ d * (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
              (G.heights (0, i₀) n u (l, j) : ℝ) := by rw [hfactor2]
        _ = R⁻¹ ^ d * ((R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
              (G.heights (0, i₀) n u (l, j) : ℝ)) := by ring
    rw [hfirst, hsecond]
    ring
  have hpot_eq : ellipticNewtonPotential hB (rescaledHeights (G.heights (0, i₀) n u) R) X =
      R⁻¹ ^ d * ∑ l ∈ S, ∑ j : F,
        (R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
          (G.heights (0, i₀) n u (l, j) : ℝ) := by
    have hcomm : ellipticNewtonPotential hB (rescaledHeights (G.heights (0, i₀) n u) R) X =
        ∫ Y, rescaledHeights (G.heights (0, i₀) n u) R Y *
          ellipticFundamentalSolution hB (X - Y) :=
      integral_congr_ae (Eventually.of_forall fun Y => mul_comm _ _)
    rw [hcomm, integral_rescaledHeights_mul_eq_sum hR_pos hS
      (locallyIntegrable_ellipticFundamentalSolution_sub hd hB X), Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inv_pow]
    field_simp [hR_ne]
  rw [hU_eq, hpot_eq]
  have hcombine :
      -(R⁻¹ ^ d) * ∑ l ∈ S, ∑ j : F,
          (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
            (G.heights (0, i₀) n u (l, j) : ℝ) +
        R⁻¹ ^ d * ∑ l ∈ S, ∑ j : F,
          (R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
            (G.heights (0, i₀) n u (l, j) : ℝ) =
      -(R⁻¹ ^ d) * ∑ l ∈ S, ∑ j : F,
        (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R -
          R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
          (G.heights (0, i₀) n u (l, j) : ℝ) := by
    have hsub_inner : ∀ l ∈ S,
        (∑ j : F, (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
            (G.heights (0, i₀) n u (l, j) : ℝ)) -
          (∑ j : F, (R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
            (G.heights (0, i₀) n u (l, j) : ℝ)) =
        ∑ j : F, (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R -
          R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
          (G.heights (0, i₀) n u (l, j) : ℝ) := by
      intro l _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc -(R⁻¹ ^ d) * _ + R⁻¹ ^ d * _
        = -(R⁻¹ ^ d) * ((∑ l ∈ S, ∑ j : F,
              (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
                (G.heights (0, i₀) n u (l, j) : ℝ)) -
            (∑ l ∈ S, ∑ j : F,
              (R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
                (G.heights (0, i₀) n u (l, j) : ℝ))) := by ring
      _ = -(R⁻¹ ^ d) * ∑ l ∈ S,
            ((∑ j : F, (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) + scaleShift hB R) *
                (G.heights (0, i₀) n u (l, j) : ℝ)) -
              (∑ j : F, (R ^ d * (∫ Y in heightCell R l, ellipticFundamentalSolution hB (X - Y))) *
                (G.heights (0, i₀) n u (l, j) : ℝ))) := by rw [Finset.sum_sub_distrib]
      _ = _ := by rw [Finset.sum_congr rfl hsub_inner]
  simpa only [neg_mul] using hcombine

/-- **Uniform `O(R⁻¹)` estimate on compact sets (Proposition 5.2, Step 2, (5.1)):**
for `d ≥ 2` and any compact set `s ⊆ ℝ^d`, there exists `C ≥ 0` such that for every `n ≥ 1`,
every odometer `u` of `n δ_o`, every `X ∈ s`, and every type `i : F`,
`|U_n(X, i) - R^{d-2} G((⌊R X⌉, i), o) - a_R + (Φ * f_n)(X)| ≤ C / R`. -/
theorem exists_abs_rescaledOdometer_sub_green_add_ellipticNewtonPotential_le
    [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F)
    {s : Set (Space d)} (hs : IsCompact s) :
    ∃ C ≥ 0, ∀ (n : ℕ), 1 ≤ n → ∀ {u : Site d × F → ℕ}, G.IsOdometer (0, i₀) n u →
      ∀ X ∈ s, ∀ i : F,
        |rescaledOdometer u (rootScale d n) i X -
            rootScale d n ^ (d - 2) *
              G.green hd hc c (nearestSite (rootScale d n • X), i) (0, i₀) -
            scaleShift (G.bMatrix_posDef hc c) (rootScale d n) +
            ellipticNewtonPotential (G.bMatrix_posDef hc c)
              (rescaledHeights (G.heights (0, i₀) n u) (rootScale d n)) X| ≤
          C / rootScale d n := by
  have : Nonempty F := ⟨i₀⟩
  obtain ⟨C_conf, hconf⟩ := G.exists_confinement hd hc hb hd_drift i₀
  obtain ⟨C_cell, hC_cell_nn, hcell⟩ :=
    G.exists_abs_greenKernel_add_scaleShift_sub_setIntegral_heightCell_le hd hc hb hd_drift hh
  obtain ⟨M₀, hM₀⟩ := hs.isBounded.subset_closedBall (0 : Space d)
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let C_conf' : ℝ := max C_conf 0
  have hC_conf'_nn : 0 ≤ C_conf' := le_max_right _ _
  let K : ℝ := max (G.totalThreshold : ℝ) 0
  have hK_nn : 0 ≤ K := le_max_right _ _
  let C_shell : ℝ := 2 * (d : ℝ) * unitBallVolume d * (1 + √(d : ℝ)) ^ d
  have hC_shell_nn : 0 ≤ C_shell := by
    have hω := (unitBallVolume_pos d).le
    positivity
  let L_coeff : ℝ := M + √(d : ℝ) / 2 + C_conf'
  have hL_nn : 0 ≤ L_coeff := by positivity
  let C : ℝ := C_cell * K * C_shell * (L_coeff + 2)
  refine ⟨C, by positivity, fun n hn {u} hu X hXs i => ?_⟩
  set R : ℝ := rootScale d n
  set k : Site d := nearestSite (R • X)
  have hR_pos : 0 < R := rootScale_pos hn
  have hR_ge : 1 ≤ R := one_le_rootScale hn
  have hR_ne : R ≠ 0 := hR_pos.ne'
  set S : Finset (Site d) := siteBall (0 : Site d) (C_conf' * R)
  have hS : ∀ l, (∃ j, G.heights (0, i₀) n u (l, j) ≠ 0) → l ∈ S := by
    rintro l ⟨j, hj⟩
    rw [mem_siteBall, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hgt : C_conf * R < ‖toEuclidean (l, j).1‖ := by
      have : C_conf * R ≤ C_conf' * R :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le
      linarith
    exact hj (hconf n hn hu (l, j) hgt).2
  rw [G.rescaledOdometer_sub_green_sub_scaleShift_add_ellipticNewtonPotential
    hd hc hb hd_drift hh hn hu hS X i]
  rw [abs_mul, abs_neg, abs_of_pos (pow_pos (inv_pos.2 hR_pos) d)]
  have hsum_le : |∑ l ∈ S, ∑ j : F,
        (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) +
          scaleShift (G.bMatrix_posDef hc c) R -
          R ^ d * (∫ Y in heightCell R l,
            ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
        (G.heights (0, i₀) n u (l, j) : ℝ)| ≤
      C_cell * R ^ (d - 2) * K *
        ∑ l ∈ S, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) := by
    calc |∑ l ∈ S, ∑ j : F,
            (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) +
              scaleShift (G.bMatrix_posDef hc c) R -
              R ^ d * (∫ Y in heightCell R l,
                ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
            (G.heights (0, i₀) n u (l, j) : ℝ)|
        ≤ ∑ l ∈ S, |∑ j : F,
            (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) +
              scaleShift (G.bMatrix_posDef hc c) R -
              R ^ d * (∫ Y in heightCell R l,
                ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
            (G.heights (0, i₀) n u (l, j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ S, (C_cell * R ^ (d - 2) * K) * (1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hinner : |∑ j : F,
                (R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) +
                  scaleShift (G.bMatrix_posDef hc c) R -
                  R ^ d * (∫ Y in heightCell R l,
                    ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
                (G.heights (0, i₀) n u (l, j) : ℝ)| ≤
              ∑ j : F, (C_cell * R ^ (d - 2) / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) *
                (G.heights (0, i₀) n u (l, j) : ℝ) := by
            calc |∑ j : F, _|
                ≤ ∑ j : F, |(R ^ (d - 2) * G.greenKernel hd hc c i j (k - l) +
                    scaleShift (G.bMatrix_posDef hc c) R -
                    R ^ d * (∫ Y in heightCell R l,
                      ellipticFundamentalSolution (G.bMatrix_posDef hc c) (X - Y))) *
                    (G.heights (0, i₀) n u (l, j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : F, (C_cell * R ^ (d - 2) / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) *
                    (G.heights (0, i₀) n u (l, j) : ℝ) := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  have hη_nn : (0 : ℝ) ≤ (G.heights (0, i₀) n u (l, j) : ℝ) :=
                    Int.cast_nonneg (hu.heights_nonneg hb (l, j))
                  rw [abs_mul, abs_of_nonneg hη_nn]
                  exact mul_le_mul_of_nonneg_right (hcell hR_pos X i j l) hη_nn
          have hη_sum : ∑ j : F, (G.heights (0, i₀) n u (l, j) : ℝ) ≤ K := by
            have h1 : ∑ j : F, (G.heights (0, i₀) n u (l, j) : ℝ) ≤
                ∑ j : F, (G.threshold j : ℝ) :=
              Finset.sum_le_sum fun j _ => Int.cast_le.2 (hu.heights_le hb (l, j))
            have h2 : ∑ j : F, (G.threshold j : ℝ) = (G.totalThreshold : ℝ) := by
              simp [totalThreshold]
            exact h1.trans (h2.le.trans (le_max_left _ _))
          calc |∑ j : F, _|
              ≤ (C_cell * R ^ (d - 2) / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) *
                  ∑ j : F, (G.heights (0, i₀) n u (l, j) : ℝ) := by
                rwa [Finset.mul_sum]
            _ ≤ (C_cell * R ^ (d - 2) / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) * K :=
                mul_le_mul_of_nonneg_left hη_sum (by positivity)
            _ = (C_cell * R ^ (d - 2) * K) * (1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) := by
                ring
      _ = C_cell * R ^ (d - 2) * K *
            ∑ l ∈ S, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) := by
          rw [← Finset.mul_sum]
  have hS_sub : S ⊆ siteBall k (L_coeff * R) := by
    intro l hl
    rw [mem_siteBall] at hl ⊢
    rw [toEuclidean_zero, dist_zero_right] at hl
    have hX_norm : ‖X‖ ≤ M := (mem_closedBall_zero_iff.1 (hM₀ hXs)).trans (le_max_left _ _)
    have hk_norm : ‖toEuclidean k‖ ≤ (M + √(d : ℝ) / 2) * R := by
      have h1 : ‖R • X - toEuclidean k‖ ≤ √(d : ℝ) / 2 :=
        norm_sub_toEuclidean_nearestSite_le (R • X)
      have htri : ‖toEuclidean k‖ ≤ ‖R • X‖ + ‖R • X - toEuclidean k‖ := by
        have := norm_add_le (R • X) (toEuclidean k - R • X)
        rw [add_sub_cancel, norm_sub_rev] at this
        exact this
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le] at htri
      have hRX : R * ‖X‖ ≤ M * R := by
        calc R * ‖X‖ ≤ R * M := mul_le_mul_of_nonneg_left hX_norm hR_pos.le
          _ = M * R := mul_comm _ _
      have hsq : √(d : ℝ) / 2 ≤ √(d : ℝ) / 2 * R := le_mul_of_one_le_right (by positivity) hR_ge
      linarith
    have htri : dist (toEuclidean l) (toEuclidean k) ≤ ‖toEuclidean l‖ + ‖toEuclidean k‖ := by
      rw [dist_eq_norm]
      exact norm_sub_le _ _
    dsimp only [L_coeff]
    linarith
  have hsum_ball : ∑ l ∈ S, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) ≤
      C_shell * (L_coeff + 2) * R := by
    calc ∑ l ∈ S, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)
        ≤ ∑ l ∈ siteBall k (L_coeff * R), 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => by positivity
      _ ≤ C_shell * (L_coeff * R + 2) :=
          sum_siteBall_inv_one_add_norm_pow_le (by omega) k (mul_nonneg hL_nn hR_pos.le)
      _ ≤ C_shell * ((L_coeff + 2) * R) := by
          refine mul_le_mul_of_nonneg_left ?_ hC_shell_nn
          nlinarith
      _ = C_shell * (L_coeff + 2) * R := by ring
  have hR_cancel : R⁻¹ ^ d * (C_cell * R ^ (d - 2) * K * (C_shell * (L_coeff + 2) * R)) = C / R := by
    have hRd : R ^ d = R ^ 2 * R ^ (d - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    rw [inv_pow, hRd]
    dsimp only [C]
    field_simp [hR_ne]
  calc R⁻¹ ^ d * |∑ l ∈ S, _|
      ≤ R⁻¹ ^ d * (C_cell * R ^ (d - 2) * K *
          ∑ l ∈ S, 1 / (1 + ‖toEuclidean (k - l)‖) ^ (d - 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ R⁻¹ ^ d * (C_cell * R ^ (d - 2) * K * (C_shell * (L_coeff + 2) * R)) := by
        gcongr
    _ = C / R := hR_cancel

/-- **Locally uniform vanishing of the discretization error in (5.1) (Proposition 5.2, Step 2):**
along any sequence `n k → ∞` with odometers `u k`,
`U_{n_k}(X, i) - R_k^{d-2} G((⌊R_k X⌉, i), o) - a_{R_k} + (Φ * f_{n_k})(X) → 0`
locally uniformly on `ℝ^d`. -/
theorem tendstoLocallyUniformly_rescaledOdometer_sub_green_add_ellipticNewtonPotential
    [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {u : ℕ → Site d × F → ℕ}
    (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k)) (i : F) :
    TendstoLocallyUniformly
      (fun k X =>
        rescaledOdometer (u k) (rootScale d (n k)) i X -
          rootScale d (n k) ^ (d - 2) *
            G.green hd hc c (nearestSite (rootScale d (n k) • X), i) (0, i₀) -
          scaleShift (G.bMatrix_posDef hc c) (rootScale d (n k)) +
          ellipticNewtonPotential (G.bMatrix_posDef hc c)
            (rescaledHeights (G.heights (0, i₀) (n k) (u k)) (rootScale d (n k))) X)
      (fun _ => 0) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro s hs
  obtain ⟨C, hC_nn, hC⟩ :=
    G.exists_abs_rescaledOdometer_sub_green_add_ellipticNewtonPotential_le hd hc hb hd_drift hh i₀ hs
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hRlim : Tendsto (fun k => C / rootScale d (n k)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (rootScale d (n k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_rootScale (by omega) hn)
    simpa [div_eq_mul_inv] using h1.const_mul C
  filter_upwards [hn.eventually_ge_atTop 1, hRlim.eventually (gt_mem_nhds hε)] with k hnk hCk X hXs
  rw [Real.dist_eq, zero_sub, abs_neg]
  exact (hC (n k) hnk (hu k) X hXs i).trans_lt hCk

/-! ### 3. Subsequential convergence and `IsLimitPotential` (Proposition 5.2, Step 3) -/

/-- **Uniform convergence of the rescaled Green pole off the origin (Proposition 5.2, Step 3):**
for `d ≥ 2`, `ε > 0`, and `R k → ∞`,
`R k ^ (d - 2) * G((⌊R k • X⌉, i), (0, i₀)) + a_{R k} → Φ(X)` uniformly on `{X | ε ≤ ‖X‖}`. -/
theorem tendstoUniformlyOn_green_add_scaleShift_of_norm_ge
    [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ i : F)
    {ε : ℝ} (hε : 0 < ε) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    TendstoUniformlyOn
      (fun k X => R k ^ (d - 2) * G.green hd hc c (nearestSite (R k • X), i) (0, i₀) +
        scaleShift (G.bMatrix_posDef hc c) (R k))
      (ellipticFundamentalSolution (G.bMatrix_posDef hc c)) atTop {X | ε ≤ ‖X‖} := by
  have : Nonempty F := ⟨i₀⟩
  let hB := G.bMatrix_posDef hc c
  let Φ : Space d → ℝ := ellipticFundamentalSolution hB
  obtain ⟨C_G, hC_G_nn, hG⟩ :=
    G.exists_abs_green_sub_ellipticFundamentalSolution_le hd hc hb hd_drift hh
  obtain ⟨C_lip, hC_lip_nn, hlip⟩ := exists_abs_ellipticFundamentalSolution_sub_le hd hB
  let C_tot : ℝ := C_G * (2 / ε) ^ (d - 1) + C_lip * (√(d : ℝ) / 2) / (ε / 2) ^ (d - 1)
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  have hClim : Tendsto (fun k => C_tot / R k) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (R k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
    simpa [div_eq_mul_inv] using h1.const_mul C_tot
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [hR.eventually_ge_atTop (max 1 (√(d : ℝ) / ε)),
    hClim.eventually (gt_mem_nhds hδ)] with k hk_R hk_δ X hX
  have hXε : ε ≤ ‖X‖ := hX
  set r : ℝ := R k
  have hr_ge1 : 1 ≤ r := (le_max_left _ _).trans hk_R
  have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hr_ge_sqrt : √(d : ℝ) / ε ≤ r := (le_max_right _ _).trans hk_R
  set l : Site d := nearestSite (r • X)
  have hdiff_X : ‖r⁻¹ • toEuclidean l - X‖ ≤ √(d : ℝ) / (2 * r) := by
    have h := heightCell_subset_closedBall hr_pos l (show X ∈ heightCell r l from rfl)
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at h
    exact h
  have hrad_le : √(d : ℝ) / (2 * r) ≤ ε / 2 := by
    have h1 : √(d : ℝ) ≤ r * ε := (div_le_iff₀ hε).1 hr_ge_sqrt
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hscaled_ge : ε / 2 ≤ ‖r⁻¹ • toEuclidean l‖ := by
    have htri : ‖X‖ ≤ ‖r⁻¹ • toEuclidean l‖ + ‖r⁻¹ • toEuclidean l - X‖ := by
      have := norm_add_le (r⁻¹ • toEuclidean l) (X - r⁻¹ • toEuclidean l)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    linarith
  have hl_ge : r * (ε / 2) ≤ ‖toEuclidean l‖ := by
    have hnorm : ‖r⁻¹ • toEuclidean l‖ = r⁻¹ * ‖toEuclidean l‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le)]
    rw [hnorm] at hscaled_ge
    have := mul_le_mul_of_nonneg_left hscaled_ge hr_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hr_ne, one_mul] at this
  have hl_pos : 0 < ‖toEuclidean l‖ := lt_of_lt_of_le (by positivity) hl_ge
  have hl_euc_ne : toEuclidean l ≠ 0 := norm_pos_iff.1 hl_pos
  have hl_ne : l ≠ 0 := fun h0 => hl_euc_ne (by simp [h0])
  have hscale : r ^ (d - 2) * Φ (toEuclidean l) + scaleShift hB r = Φ (r⁻¹ • toEuclidean l) :=
    ellipticFundamentalSolution_inv_smul hd hB hr_pos hl_euc_ne
  have h1 : |r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r -
        Φ (r⁻¹ • toEuclidean l)| ≤ C_G * (2 / ε) ^ (d - 1) / r := by
    rw [← hscale]
    have hring : r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r -
          (r ^ (d - 2) * Φ (toEuclidean l) + scaleShift hB r) =
        r ^ (d - 2) * (G.green hd hc c (l, i) (0, i₀) - Φ (toEuclidean l)) := by ring
    rw [hring, abs_mul, abs_of_pos (pow_pos hr_pos _)]
    have hG_l := hG (l, i) (0, i₀) hl_ne
    simp only [sub_zero] at hG_l
    have hpow_le : (r * (ε / 2)) ^ (d - 1) ≤ ‖toEuclidean l‖ ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hl_ge (d - 1)
    have hr_pow : r ^ (d - 1) = r * r ^ (d - 2) := by
      conv_lhs => rw [show d - 1 = 1 + (d - 2) by omega]
      rw [pow_add, pow_one]
    calc r ^ (d - 2) * |G.green hd hc c (l, i) (0, i₀) - Φ (toEuclidean l)|
        ≤ r ^ (d - 2) * (C_G / ‖toEuclidean l‖ ^ (d - 1)) :=
          mul_le_mul_of_nonneg_left hG_l (pow_nonneg hr_pos.le _)
      _ ≤ r ^ (d - 2) * (C_G / (r * (ε / 2)) ^ (d - 1)) := by gcongr
      _ = C_G * (2 / ε) ^ (d - 1) / r := by
          rw [mul_pow, div_pow, div_pow, hr_pow]
          field_simp [hr_ne, hε.ne']
  have h2 : |Φ (r⁻¹ • toEuclidean l) - Φ X| ≤
      C_lip * (√(d : ℝ) / 2) / (ε / 2) ^ (d - 1) / r := by
    have hstep := hlip (half_pos hε) hscaled_ge (show ε / 2 ≤ ‖X‖ by linarith)
    calc |Φ (r⁻¹ • toEuclidean l) - Φ X|
        ≤ C_lip * ‖r⁻¹ • toEuclidean l - X‖ / (ε / 2) ^ (d - 1) := hstep
      _ ≤ C_lip * (√(d : ℝ) / (2 * r)) / (ε / 2) ^ (d - 1) := by gcongr
      _ = C_lip * (√(d : ℝ) / 2) / (ε / 2) ^ (d - 1) / r := by
          field_simp [hr_ne, hε.ne']
  rw [Real.dist_eq, abs_sub_comm]
  have htri : |r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r - Φ X| ≤
      |r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r - Φ (r⁻¹ • toEuclidean l)| +
      |Φ (r⁻¹ • toEuclidean l) - Φ X| := by
    have hsplit : r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r - Φ X =
        (r ^ (d - 2) * G.green hd hc c (l, i) (0, i₀) + scaleShift hB r -
          Φ (r⁻¹ • toEuclidean l)) + (Φ (r⁻¹ • toEuclidean l) - Φ X) := by ring
    rw [hsplit]
    exact abs_add_le _ _
  have hsum : C_G * (2 / ε) ^ (d - 1) / r +
      C_lip * (√(d : ℝ) / 2) / (ε / 2) ^ (d - 1) / r = C_tot / r :=
    (add_div _ _ _).symm
  linarith

/-- For `n = 0`, the final stable configuration of `0 δ_o` vanishes identically. -/
private lemma heights_zero_eq_zero [Fintype F] [DecidableEq F] (hb : G.IsBalanced)
    {i₀ : F} {u : Site d × F → ℕ} (hu : G.IsOdometer (0, i₀) 0 u) (x : Site d × F) :
    G.heights (0, i₀) 0 u x = 0 := by
  obtain ⟨S, -, -, hS0, -⟩ := hu.exists_support_finset_heights hb
  have hS : ∀ y, G.heights (0, i₀) 0 u y ≠ 0 → y ∈ S := fun y hy => by
    by_contra hyS
    exact hy (hS0 y hyS)
  have hsum : ∑ y ∈ S, G.heights (0, i₀) 0 u y = 0 := by
    simpa using hu.sum_heights_eq hb hS
  by_cases hx : x ∈ S
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hu.heights_nonneg hb y).1 hsum x hx
  · exact hS0 x hx

/-- **Proposition 5.2 (subsequential convergence of rescaled heights and odometers, (5.1)).**
For `d ≥ 2`, a periodic digraph `G` satisfying (H1)–(H3), a harmonic offset `c`, and any sequence
`n k → ∞` with odometers `u k` of `n k δ_o`, there exist a strictly increasing subsequence `ψ` and
a measurable density `f : ℝ^d → ℝ` such that, letting `U = Φ - Φ * f`:
* `f_{n_{ψ j}} → f` weakly-* in `L^∞(ℝ^d)`;
* for every type `i`, `U_{n_{ψ j}}(X, i) - R_{ψ j}^{d-2} G((⌊R_{ψ j} X⌉, i), o) - a_{R_{ψ j}} →
  -(Φ * f)(X)` locally uniformly on `ℝ^d` ((5.1));
* for every `ε > 0` and every type `i`, `U_{n_{ψ j}}(·, i) → U` uniformly on `{X | ε ≤ ‖X‖}`;
* `Φ * f` is `C¹` on `ℝ^d` and satisfies `-B : D² (Φ * f) = f` weakly on `ℝ^d`;
* `(U, f)` satisfies `IsLimitPotential hB (G.totalThreshold : ℝ) U f` (condition (i) of
  Theorem 1.1). -/
theorem exists_subseq_rescaledOdometer_limit
    [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (i₀ : F)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {u : ℕ → Site d × F → ℕ}
    (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : Space d → ℝ,
      (∀ φ : Space d → ℝ, Integrable φ volume →
        Tendsto (fun j =>
          ∫ X, rescaledHeights (G.heights (0, i₀) (n (ψ j)) (u (ψ j)))
            (rootScale d (n (ψ j))) X * φ X)
          atTop (𝓝 (∫ X, f X * φ X))) ∧
      (∀ i : F,
        TendstoLocallyUniformly
          (fun j X =>
            rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X -
              rootScale d (n (ψ j)) ^ (d - 2) *
                G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) -
              scaleShift (G.bMatrix_posDef hc c) (rootScale d (n (ψ j))))
          (fun X => -ellipticNewtonPotential (G.bMatrix_posDef hc c) f X) atTop) ∧
      (∀ ε : ℝ, 0 < ε → ∀ i : F,
        TendstoUniformlyOn
          (fun j X => rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X)
          (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
            ellipticNewtonPotential (G.bMatrix_posDef hc c) f X)
          atTop {X | ε ≤ ‖X‖}) ∧
      ContDiff ℝ 1 (ellipticNewtonPotential (G.bMatrix_posDef hc c) f) ∧
      IsWeakEllipticEqOn (G.bMatrix c)
        (ellipticNewtonPotential (G.bMatrix_posDef hc c) f) (-f) Set.univ ∧
      IsLimitPotential (G.bMatrix_posDef hc c) (G.totalThreshold : ℝ)
        (fun X => ellipticFundamentalSolution (G.bMatrix_posDef hc c) X -
          ellipticNewtonPotential (G.bMatrix_posDef hc c) f X) f := by
  let hB := G.bMatrix_posDef hc c
  let Φ : Space d → ℝ := ellipticFundamentalSolution hB
  obtain ⟨C_conf, hconf⟩ := G.exists_confinement hd hc hb hd_drift i₀
  let η : ℕ → Site d × F → ℤ := fun k => G.heights (0, i₀) (n k) (u k)
  have hη0 : ∀ k x, 0 ≤ η k x := fun k x => (hu k).heights_nonneg hb x
  have hηK : ∀ k l, ∑ j : F, (η k (l, j) : ℝ) ≤ (G.totalThreshold : ℝ) := fun k l => by
    have h1 : ∑ j : F, (η k (l, j) : ℝ) ≤ ∑ j : F, (G.threshold j : ℝ) :=
      Finset.sum_le_sum fun j _ => Int.cast_le.2 ((hu k).heights_le hb (l, j))
    simpa [totalThreshold] using h1
  have hηmass : ∀ k, ∑ᶠ x, η k x = (n k : ℤ) := fun k => (hu k).finsum_heights_eq hb
  have hηC : ∀ k x, C_conf * rootScale d (n k) < ‖SandpileBall.toEuclidean x.1‖ → η k x = 0 := by
    intro k x hx
    rcases Nat.eq_zero_or_pos (n k) with h0 | hpos
    · have hu0 : G.IsOdometer (0, i₀) 0 (u k) := h0 ▸ hu k
      have h := G.heights_zero_eq_zero hb hu0 x
      simpa [η, h0] using h
    · exact (hconf (n k) hpos (hu k) x hx).2
  -- Step 1: extract the subsequence and weak-* limit `f`.
  obtain ⟨ψ, hψ, f, hfm, hf_bounds, hf_int, hfC, hweak, hpot_all⟩ :=
    exists_subseq_rescaledHeights_limit hd hn hη0 hηK hηmass hηC
  have hnψ : Tendsto (fun j => n (ψ j)) atTop atTop := hn.comp hψ.tendsto_atTop
  have hpot : TendstoLocallyUniformly
      (fun j => ellipticNewtonPotential hB (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))))
      (ellipticNewtonPotential hB f) atTop := hpot_all hB
  -- Step 2: deduce (5.1) from the discretization error and `Φ * f_j → Φ * f`.
  have h51 : ∀ i : F,
      TendstoLocallyUniformly
        (fun j X =>
          rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X -
            rootScale d (n (ψ j)) ^ (d - 2) *
              G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) -
            scaleShift hB (rootScale d (n (ψ j))))
        (fun X => -ellipticNewtonPotential hB f X) atTop := by
    intro i
    have hdisc := G.tendstoLocallyUniformly_rescaledOdometer_sub_green_add_ellipticNewtonPotential
      hd hc hb hd_drift hh i₀ hnψ (fun j => hu (ψ j)) i
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro s hs
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hdisc s hs) (δ / 2) (half_pos hδ)
    have h2 := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 hpot s hs) (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with j hj1 hj2 X hX
    have h1' := hj1 X hX
    have h2' := hj2 X hX
    rw [Real.dist_eq] at h1' h2' ⊢
    have hsplit :
        -ellipticNewtonPotential hB f X -
            (rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X -
              rootScale d (n (ψ j)) ^ (d - 2) *
                G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) -
              scaleShift hB (rootScale d (n (ψ j)))) =
          (0 - (rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X -
              rootScale d (n (ψ j)) ^ (d - 2) *
                G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) -
              scaleShift hB (rootScale d (n (ψ j))) +
              ellipticNewtonPotential hB (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))) X)) +
          (ellipticNewtonPotential hB (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))) X -
            ellipticNewtonPotential hB f X) := by ring
    rw [hsplit]
    have h2'' : |ellipticNewtonPotential hB (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))) X -
        ellipticNewtonPotential hB f X| < δ / 2 := by
      rwa [abs_sub_comm]
    calc |_| ≤ |0 - _| + |ellipticNewtonPotential hB (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))) X -
          ellipticNewtonPotential hB f X| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1' h2''
      _ = δ := add_halves δ
  -- Step 3: uniform convergence of `U_n(·, i) → Φ - Φ * f` on compact subsets of `{|X| ≥ ε}`.
  let U : Space d → ℝ := fun X => Φ X - ellipticNewtonPotential hB f X
  have hU_cpt : ∀ (ε : ℝ), 0 < ε → ∀ (i : F) {s : Set (Space d)}, IsCompact s →
      s ⊆ {X | ε ≤ ‖X‖} →
      TendstoUniformlyOn
        (fun j X => rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X) U atTop s := by
    intro ε hε i s hs hsε
    have hpole := G.tendstoUniformlyOn_green_add_scaleShift_of_norm_ge hd hc hb hd_drift hh i₀ i hε
      (tendsto_rootScale (d := d) (by omega) hnψ)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have h1 := Metric.tendstoUniformlyOn_iff.1
      (tendstoLocallyUniformly_iff_forall_isCompact.1 (h51 i) s hs) (δ / 2) (half_pos hδ)
    have h2 := Metric.tendstoUniformlyOn_iff.1 hpole (δ / 2) (half_pos hδ)
    filter_upwards [h1, h2] with j hj1 hj2 X hX
    have h1' := hj1 X hX
    have h2' := hj2 X (hsε hX)
    rw [Real.dist_eq] at h1' h2' ⊢
    have hsplit : U X - rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X =
        (Φ X - (rootScale d (n (ψ j)) ^ (d - 2) *
            G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) +
          scaleShift hB (rootScale d (n (ψ j))))) +
        (-ellipticNewtonPotential hB f X -
          (rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X -
            rootScale d (n (ψ j)) ^ (d - 2) *
              G.green hd hc c (nearestSite (rootScale d (n (ψ j)) • X), i) (0, i₀) -
            scaleShift hB (rootScale d (n (ψ j))))) := by
      dsimp only [U]
      ring
    rw [hsplit]
    calc |_| ≤ |Φ X - _| + |-ellipticNewtonPotential hB f X - _| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h2' h1'
      _ = δ := add_halves δ
  have hU_pt : ∀ X : Space d, X ≠ 0 →
      Tendsto (fun j => rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i₀ X) atTop (𝓝 (U X)) := by
    intro X hX
    have hX_pos : 0 < ‖X‖ := norm_pos_iff.2 hX
    have hunif := hU_cpt ‖X‖ hX_pos i₀ (isCompact_singleton (x := X))
      (Set.singleton_subset_iff.2 (le_rfl : ‖X‖ ≤ ‖X‖))
    exact hunif.tendsto_at (Set.mem_singleton X)
  have hU_nonneg : ∀ X : Space d, X ≠ 0 → 0 ≤ U X := fun X hX =>
    ge_of_tendsto (hU_pt X hX) (Eventually.of_forall fun j => by
      dsimp only [rescaledOdometer]
      positivity)
  have hU_zero : ∀ X : Space d, max 0 (C_conf + √(d : ℝ)) < ‖X‖ → U X = 0 := by
    intro X hX
    have hX_ne : X ≠ 0 := norm_pos_iff.1 ((le_max_left _ _).trans_lt hX)
    have hX_gt : C_conf + √(d : ℝ) < ‖X‖ := (le_max_right _ _).trans_lt hX
    have hev : ∀ᶠ j in atTop, rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i₀ X = 0 := by
      filter_upwards [hnψ.eventually_ge_atTop 1] with j hnj
      exact rescaledOdometer_eq_zero_of_norm_gt (one_le_rootScale hnj)
        (fun x hx => (hconf (n (ψ j)) hnj (hu (ψ j)) x hx).1) i₀ hX_gt
    exact tendsto_nhds_unique (hU_pt X hX_ne) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hU_unif : ∀ (ε : ℝ), 0 < ε → ∀ (i : F),
      TendstoUniformlyOn
        (fun j X => rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X) U atTop
        {X | ε ≤ ‖X‖} := by
    intro ε hε i
    let M : ℝ := max 0 (C_conf + √(d : ℝ)) + 1
    let s : Set (Space d) := {X : Space d | ε ≤ ‖X‖} ∩ closedBall (0 : Space d) M
    have hs_closed : IsClosed {X : Space d | ε ≤ ‖X‖} :=
      isClosed_le continuous_const continuous_norm
    have hs_cpt : IsCompact s := (isCompact_closedBall (0 : Space d) M).inter_left hs_closed
    have h_on_s := hU_cpt ε hε i hs_cpt Set.inter_subset_left
    rw [Metric.tendstoUniformlyOn_iff] at h_on_s ⊢
    intro δ hδ
    filter_upwards [h_on_s δ hδ, hnψ.eventually_ge_atTop 1] with j hjs hnj X hXε
    by_cases hXM : ‖X‖ ≤ M
    · exact hjs X ⟨hXε, mem_closedBall_zero_iff.2 hXM⟩
    · push Not at hXM
      have hX_big : max 0 (C_conf + √(d : ℝ)) < ‖X‖ := by dsimp only [M] at hXM; linarith
      have hX_gt : C_conf + √(d : ℝ) < ‖X‖ := (le_max_right _ _).trans_lt hX_big
      have hUX : U X = 0 := hU_zero X hX_big
      have hUj : rescaledOdometer (u (ψ j)) (rootScale d (n (ψ j))) i X = 0 :=
        rescaledOdometer_eq_zero_of_norm_gt (one_le_rootScale hnj)
          (fun x hx => (hconf (n (ψ j)) hnj (hu (ψ j)) x hx).1) i hX_gt
      rw [hUX, hUj, dist_self]
      exact hδ
  have hfb : ∃ M, ∀ Y, |f Y| ≤ M :=
    ⟨(G.totalThreshold : ℝ), fun Y => by
      rw [abs_of_nonneg (hf_bounds Y).1]
      exact (hf_bounds Y).2⟩
  have hfc : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Space d) C_conf) hfC
  refine ⟨ψ, hψ, f, hweak, h51, hU_unif,
    contDiff_one_ellipticNewtonPotential hd hB hfm hfb hfc,
    isWeakEllipticEqOn_ellipticNewtonPotential hd hB hfm hfb hfc, ?_⟩
  refine ⟨hfm, hf_bounds, hf_int, ⟨C_conf, fun X hX => hfC X (by rwa [mem_closedBall_zero_iff, not_le])⟩,
    fun _ _ => rfl, hU_nonneg, ⟨max 0 (C_conf + √(d : ℝ)), hU_zero⟩⟩

end PeriodicGraph

end RandomSandpile
