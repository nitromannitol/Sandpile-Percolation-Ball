/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/LimitTests.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.HeightLimit


open SandpileBall

/-!
# The quadratic tests for limits of rescaled odometers (Proposition 6.3)

Let `G` be a connected, balanced, zero-drift `ℤ^d`-periodic directed multigraph (`d ≥ 2`) with
finitely many types `F`, a harmonic offset `c`, and matrix set `Γ = G.gammaSet c`. Let `o = (0, i₀)`
be a source, `n k → ∞`, `u k` the odometer of `n k` grains at `o`, `R k = (n k)^{1/d}`, and
`U : Space d → ℝ` a function continuous off `0` such that the rescaled odometers `U_k(·, i)`
converge to `U` uniformly on `{|X| ≥ ε}` for every `ε > 0` and every type `i`.

This file proves Proposition 6.3 of the note on periodic digraphs: `U` satisfies the quadratic
tests (`SatisfiesQuadraticTests (G.gammaSet c) U`).

## Main results

1. **Positions and convergence at harmonic positions.**
   * `PeriodicGraph.norm_harmonicPos_sub_toEuclidean_le`: `‖h(x) - k(x)‖ ≤ max_i ‖c_i‖`.
   * `PeriodicGraph.eventually_abs_div_sq_sub_lt_of_tendstoUniformlyOn`: uniformly over vertices `y`
     with `h(y) / R_k` in a compact set avoiding `0`, `u_k(y) / R_k² - U(h(y) / R_k) → 0`.
2. **The lower test (Proposition 6.3, Step 1).**
   * `PeriodicGraph.mem_gammaSet_of_touchesBelow`: if a quadratic polynomial with symmetric Hessian
     `S` touches `U` from below at `a ≠ 0`, then `S ∈ Γ_G` (via Lemma 6.1 and Proposition 6.2).
3. **The upper test (Proposition 6.3, Step 2).**
   * `PeriodicGraph.notMem_symInterior_gammaSet_of_touchesAbove`: if one touches `U` from above at
     `a ≠ 0` with `U a > 0`, then `S ∉ symInterior Γ_G` (via Proposition 6.2 and least action).
4. **Conclusion (Proposition 6.3).**
   * `PeriodicGraph.satisfiesQuadraticTests_of_tendstoUniformlyOn`:
     `SatisfiesQuadraticTests (G.gammaSet c) U`.
-/

namespace RandomSandpile

namespace PeriodicGraph

open Filter Topology Metric Set
open scoped Matrix

variable {d : ℕ} {F A : Type*} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype A]

/-! ### 1. Positions and convergence at harmonic positions -/

section Positions

omit [DecidableEq F] [Fintype A]

omit [Fintype F] [Nonempty F] in
/-- The Euclidean harmonic position `h(x) ∈ ℝ^d` of a vertex `x = (k, i)`. -/
noncomputable def harmonicPos (c : F → Fin d → ℝ) (x : Site d × F) : Space d :=
  WithLp.toLp 2 (harmonicMap c x)

omit [Fintype F] [Nonempty F] in
/-- The rescaled harmonic position `h(x) / R ∈ ℝ^d` of a vertex `x`. -/
noncomputable def rescaledHarmonic (c : F → Fin d → ℝ) (R : ℝ) (x : Site d × F) : Space d :=
  R⁻¹ • harmonicPos c x

omit [Fintype F] [Nonempty F] in
@[simp]
theorem harmonicPos_apply (c : F → Fin d → ℝ) (x : Site d × F) (j : Fin d) :
    harmonicPos c x j = (x.1 j : ℝ) + c x.2 j := rfl

omit [Fintype F] [Nonempty F] in
@[simp]
theorem rescaledHarmonic_apply (c : F → Fin d → ℝ) (R : ℝ) (x : Site d × F) (j : Fin d) :
    rescaledHarmonic c R x j = R⁻¹ * ((x.1 j : ℝ) + c x.2 j) := rfl

/-- The maximum Euclidean norm `max_i ‖c_i‖` of the type offsets. -/
noncomputable def offsetBound (c : F → Fin d → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ‖WithLp.toLp 2 (c i)‖

theorem offsetBound_nonneg (c : F → Fin d → ℝ) :
    0 ≤ offsetBound c :=
  (norm_nonneg (WithLp.toLp 2 (c (Classical.arbitrary F)))).trans
    (Finset.le_sup' (fun i => ‖WithLp.toLp 2 (c i)‖) (Finset.mem_univ _))

theorem norm_offset_le_offsetBound (c : F → Fin d → ℝ) (i : F) :
    ‖WithLp.toLp 2 (c i)‖ ≤ offsetBound c :=
  Finset.le_sup' (fun j => ‖WithLp.toLp 2 (c j)‖) (Finset.mem_univ i)

omit [Fintype F] [Nonempty F] in
theorem harmonicPos_sub_toEuclidean (c : F → Fin d → ℝ) (x : Site d × F) :
    harmonicPos c x - toEuclidean x.1 = WithLp.toLp 2 (c x.2) := by
  ext j
  simp [harmonicPos, harmonicMap]

/-- The harmonic position differs from the cell center by at most `max_i ‖c_i‖`:
`‖h(x) - k(x)‖ ≤ offsetBound c` (Proposition 6.3). -/
theorem norm_harmonicPos_sub_toEuclidean_le
    (c : F → Fin d → ℝ) (x : Site d × F) :
    ‖harmonicPos c x - toEuclidean x.1‖ ≤ offsetBound c := by
  rw [harmonicPos_sub_toEuclidean]
  exact norm_offset_le_offsetBound c x.2

/-- After rescaling by `R > 0`, the harmonic position and cell center differ by at most
`offsetBound c / R` (Proposition 6.3). -/
theorem norm_rescaledHarmonic_sub_rescaledCell_le
    (c : F → Fin d → ℝ) {R : ℝ} (hR : 0 < R) (x : Site d × F) :
    ‖rescaledHarmonic c R x - rescaledCell R x‖ ≤ offsetBound c / R := by
  have hsub : rescaledHarmonic c R x - rescaledCell R x =
      R⁻¹ • (harmonicPos c x - toEuclidean x.1) := by
    simp [rescaledHarmonic, rescaledCell, smul_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_harmonicPos_sub_toEuclidean_le c x) (inv_nonneg.2 hR.le)

omit [Fintype F] [Nonempty F] in
/-- `nearestSite` recovers an integer lattice point. -/
@[simp]
theorem nearestSite_toEuclidean (k : Site d) : nearestSite (toEuclidean k) = k := by
  funext j
  simp only [nearestSite, toEuclidean_apply, Int.ceil_eq_iff]
  exact ⟨by linarith, by linarith⟩

omit [Fintype F] [Nonempty F] in
/-- At the rescaled cell center `k(x) / R` (`R > 0`), the rescaled odometer equals `u(x) / R²`. -/
theorem rescaledOdometer_rescaledCell {R : ℝ} (hR : 0 < R)
    (u : Site d × F → ℕ) (x : Site d × F) :
    rescaledOdometer u R x.2 (rescaledCell R x) = (u x : ℝ) / R ^ 2 := by
  simp only [rescaledOdometer, rescaledCell]
  rw [smul_inv_smul₀ hR.ne', nearestSite_toEuclidean]

omit [Fintype F] [Nonempty F] in
/-- Every point `Z ∈ ℝ^d` lies within distance `√d / 2` of `nearestSite Z`. -/
theorem norm_toEuclidean_nearestSite_sub_le (Z : Space d) :
    ‖toEuclidean (nearestSite Z) - Z‖ ≤ √(d : ℝ) / 2 := by
  have hsq : ‖toEuclidean (nearestSite Z) - Z‖ ^ 2 ≤ (√(d : ℝ) / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ j : Fin d, ‖(toEuclidean (nearestSite Z) - Z) j‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      intro j
      rw [PiLp.sub_apply, toEuclidean_apply, nearestSite, Real.norm_eq_abs, sq_abs]
      have h1 : Z j - 1 / 2 ≤ (⌈Z j - 1 / 2⌉ : ℝ) := Int.le_ceil _
      have h2 : (⌈Z j - 1 / 2⌉ : ℝ) < Z j - 1 / 2 + 1 := Int.ceil_lt_add_one _
      have habs : |(⌈Z j - 1 / 2⌉ : ℝ) - Z j| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [sq_abs ((⌈Z j - 1 / 2⌉ : ℝ) - Z j)]
    calc ∑ j : Fin d, ‖(toEuclidean (nearestSite Z) - Z) j‖ ^ 2
        ≤ ∑ _ : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
      _ = (d : ℝ) * (1 / 2 : ℝ) ^ 2 := by simp
      _ = (√(d : ℝ) / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

omit [Fintype F] [Nonempty F] in
/-- For `R > 0`, `rescaledCell R (nearestSite (R • a), i)` is within `√d / (2 R)` of `a`. -/
theorem norm_rescaledCell_nearestSite_sub_le {R : ℝ} (hR : 0 < R) (a : Space d) (i : F) :
    ‖rescaledCell R (nearestSite (R • a), i) - a‖ ≤ √(d : ℝ) / (2 * R) := by
  have hsub : rescaledCell R (nearestSite (R • a), i) - a =
      R⁻¹ • (toEuclidean (nearestSite (R • a)) - R • a) := by
    rw [rescaledCell, smul_sub, inv_smul_smul₀ hR.ne']
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR)]
  calc R⁻¹ * ‖toEuclidean (nearestSite (R • a)) - R • a‖
      ≤ R⁻¹ * (√(d : ℝ) / 2) :=
        mul_le_mul_of_nonneg_left (norm_toEuclidean_nearestSite_sub_le (R • a)) (inv_nonneg.2 hR.le)
    _ = √(d : ℝ) / (2 * R) := by ring

/-- For `R > 0`, `rescaledHarmonic c R (nearestSite (R • a), i)` is within
`(√d / 2 + offsetBound c) / R` of `a`. -/
theorem norm_rescaledHarmonic_nearestSite_sub_le
    (c : F → Fin d → ℝ) {R : ℝ} (hR : 0 < R) (a : Space d) (i : F) :
    ‖rescaledHarmonic c R (nearestSite (R • a), i) - a‖ ≤
      (√(d : ℝ) / 2 + offsetBound c) / R := by
  have h1 := norm_rescaledHarmonic_sub_rescaledCell_le c hR (nearestSite (R • a), i)
  have h2 := norm_rescaledCell_nearestSite_sub_le hR a i
  have htri : ‖rescaledHarmonic c R (nearestSite (R • a), i) - a‖ ≤
      ‖rescaledHarmonic c R (nearestSite (R • a), i) - rescaledCell R (nearestSite (R • a), i)‖ +
        ‖rescaledCell R (nearestSite (R • a), i) - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hsum : offsetBound c / R + √(d : ℝ) / (2 * R) = (√(d : ℝ) / 2 + offsetBound c) / R := by
    ring
  linarith

/-- If `R k → ∞`, then `rescaledHarmonic c (R k) (nearestSite (R k • a), i) → a`. -/
theorem tendsto_rescaledHarmonic_nearestSite
    (c : F → Fin d → ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (a : Space d) (i : F) :
    Tendsto (fun k => rescaledHarmonic c (R k) (nearestSite (R k • a), i)) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hbd_lim : Tendsto (fun k => (√(d : ℝ) / 2 + offsetBound c) / R k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hR).const_mul (√(d : ℝ) / 2 + offsetBound c)
  filter_upwards [hR.eventually_gt_atTop 0, hbd_lim.eventually (Iio_mem_nhds hε)] with k hk hlt
  rw [dist_eq_norm]
  exact (norm_rescaledHarmonic_nearestSite_sub_le c hk a i).trans_lt hlt

/-- For `R > 0`, only finitely many vertices `x` have `h(x) / R ∈ closedBall a r`. -/
theorem finite_rescaledHarmonic_mem_closedBall
    (c : F → Fin d → ℝ) {R : ℝ} (hR : 0 < R) (a : Space d) (r : ℝ) :
    {x : Site d × F | rescaledHarmonic c R x ∈ closedBall a r}.Finite := by
  set M : ℝ := R * (‖a‖ + max r 0) + offsetBound c
  set N : ℕ := Nat.ceil M
  let box : Finset (Site d × F) :=
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ)) ×ˢ Finset.univ
  refine box.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨Fintype.mem_piFinset.2 fun j => Finset.mem_Icc.2 ?_, Finset.mem_univ _⟩
  have hxball : ‖rescaledHarmonic c R x - a‖ ≤ r := by
    simpa [mem_closedBall, dist_eq_norm] using hx
  have hnorm_res : ‖rescaledHarmonic c R x‖ ≤ ‖a‖ + max r 0 := by
    have htri : ‖rescaledHarmonic c R x‖ ≤ ‖rescaledHarmonic c R x - a‖ + ‖a‖ :=
      norm_le_norm_sub_add _ _
    linarith [le_max_left r 0]
  have hnorm_h : ‖harmonicPos c x‖ ≤ R * (‖a‖ + max r 0) := by
    have hmul : ‖R • rescaledHarmonic c R x‖ = R * ‖rescaledHarmonic c R x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    have hcancel : R • rescaledHarmonic c R x = harmonicPos c x := by
      simp [rescaledHarmonic, smul_inv_smul₀ hR.ne']
    rw [← hcancel, hmul]
    exact mul_le_mul_of_nonneg_left hnorm_res hR.le
  have hnorm_k : ‖toEuclidean x.1‖ ≤ M := by
    have htri : ‖toEuclidean x.1‖ ≤ ‖harmonicPos c x‖ + ‖harmonicPos c x - toEuclidean x.1‖ := by
      have := norm_sub_le (harmonicPos c x) (harmonicPos c x - toEuclidean x.1)
      simpa using this
    linarith [norm_harmonicPos_sub_toEuclidean_le c x]
  have hcoord : |(x.1 j : ℝ)| ≤ (N : ℝ) := by
    have hj : |(x.1 j : ℝ)| ≤ ‖toEuclidean x.1‖ := by
      simpa [toEuclidean_apply, Real.norm_eq_abs] using
        PiLp.norm_apply_le (p := 2) (toEuclidean x.1) j
    exact hj.trans (hnorm_k.trans (Nat.le_ceil M))
  rw [abs_le] at hcoord
  exact ⟨by exact_mod_cast hcoord.1, by exact_mod_cast hcoord.2⟩

/-- **Convergence at harmonic positions (Proposition 6.3).** If `U` is continuous off `0`, `R k → ∞`,
and `rescaledOdometer (u k) (R k) i → U` uniformly on `{|X| ≥ ε}` for every `ε > 0` and type `i`,
then uniformly over vertices `y` with `h(y) / R k` in a compact set `K` avoiding `0`,
`u k y / (R k)² - U (h(y) / R k) → 0`. -/
theorem eventually_abs_div_sq_sub_lt_of_tendstoUniformlyOn
    (c : F → Fin d → ℝ) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ} (hUc : ContinuousOn U {X | X ≠ 0})
    (hconv : ∀ ε > 0, ∀ i : F,
      TendstoUniformlyOn (fun k X => rescaledOdometer (u k) (R k) i X) U atTop {X | ε ≤ ‖X‖})
    {K : Set (Space d)} (hK : IsCompact K) (hK0 : (0 : Space d) ∉ K)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∀ y : Site d × F, rescaledHarmonic c (R k) y ∈ K →
      |(u k y : ℝ) / (R k) ^ 2 - U (rescaledHarmonic c (R k) y)| < δ := by
  by_cases hKne : K.Nonempty
  · -- Find positive lower bound `m` and upper bound `M` on `‖X‖` over `K`.
    obtain ⟨X₀, hX₀K, hX₀min⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
    have hm : 0 < ‖X₀‖ := norm_pos_iff.2 fun h => hK0 (h ▸ hX₀K)
    obtain ⟨M, hKM⟩ := hK.isBounded.subset_closedBall (0 : Space d)
    set r₀ : ℝ := ‖X₀‖ / 2 with hr₀_def
    have hr₀ : 0 < r₀ := half_pos hm
    -- The compact annulus `K' = closedBall 0 (M + r₀) \ ball 0 r₀` avoids `0` and contains a
    -- `r₀`-neighborhood of `K`.
    let K' : Set (Space d) := closedBall (0 : Space d) (M + r₀) \ ball (0 : Space d) r₀
    have hK'comp : IsCompact K' := isCompact_closedBall (0 : Space d) (M + r₀) |>.diff isOpen_ball
    have hK'sub : K' ⊆ {X : Space d | X ≠ 0} := by
      intro X hX h0
      rw [h0] at hX
      exact hX.2 (mem_ball_self hr₀)
    have huc : UniformContinuousOn U K' :=
      hK'comp.uniformContinuousOn_of_continuous (hUc.mono hK'sub)
    obtain ⟨η, hη, hucη⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (half_pos hδ)
    -- Uniform convergence of `rescaledOdometer` over all types `i` on `{X | r₀ ≤ ‖X‖}`.
    have hconv_all : ∀ᶠ k in atTop, ∀ i : F, ∀ X : Space d, r₀ ≤ ‖X‖ →
        |rescaledOdometer (u k) (R k) i X - U X| < δ / 2 := by
      have hfin := (Finset.eventually_all Finset.univ).2 fun i _ =>
        Metric.tendstoUniformlyOn_iff.1 (hconv r₀ hr₀ i) (δ / 2) (half_pos hδ)
      filter_upwards [hfin] with k hk i X hX
      have hdist := hk i (Finset.mem_univ i) X hX
      rwa [Real.dist_eq, abs_sub_comm] at hdist
    -- `offsetBound c / R k` eventually drops below `min r₀ η`.
    have hmin_pos : 0 < min r₀ η := lt_min hr₀ hη
    have hoff_lim : Tendsto (fun k => offsetBound c / R k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hR).const_mul (offsetBound c)
    filter_upwards [hR.eventually_gt_atTop 0, hconv_all,
      hoff_lim.eventually (Iio_mem_nhds hmin_pos)] with k hkR hkconv hkoff y hyK
    set Y : Space d := rescaledHarmonic c (R k) y
    set X : Space d := rescaledCell (R k) y
    have hYX : ‖Y - X‖ < min r₀ η :=
      (norm_rescaledHarmonic_sub_rescaledCell_le c hkR y).trans_lt hkoff
    have hYX_r₀ : ‖Y - X‖ < r₀ := hYX.trans_le (min_le_left _ _)
    have hYX_η : ‖Y - X‖ < η := hYX.trans_le (min_le_right _ _)
    have hY_norm_ge : ‖X₀‖ ≤ ‖Y‖ := hX₀min hyK
    have hY_norm_le : ‖Y‖ ≤ M := mem_closedBall_zero_iff.1 (hKM hyK)
    have hY_in : Y ∈ K' := by
      refine ⟨mem_closedBall_zero_iff.2 (by linarith), ?_⟩
      rw [mem_ball_zero_iff]
      linarith [hr₀_def]
    have hX_norm_ge : r₀ ≤ ‖X‖ := by
      have htri : ‖Y‖ ≤ ‖X‖ + ‖Y - X‖ := by
        have := norm_add_le X (Y - X)
        simpa [add_sub_cancel] using this
      linarith [hr₀_def]
    have hX_norm_le : ‖X‖ ≤ M + r₀ := by
      have htri : ‖X‖ ≤ ‖Y‖ + ‖Y - X‖ := by
        have := norm_sub_le Y (Y - X)
        simpa using this
      linarith
    have hX_in : X ∈ K' := by
      refine ⟨mem_closedBall_zero_iff.2 hX_norm_le, ?_⟩
      rw [mem_ball_zero_iff]
      linarith
    have h1 : |(u k y : ℝ) / (R k) ^ 2 - U X| < δ / 2 := by
      rw [← rescaledOdometer_rescaledCell hkR (u k) y]
      exact hkconv y.2 X hX_norm_ge
    have h2 : |U X - U Y| < δ / 2 := by
      have hdist : dist X Y < η := by rwa [dist_eq_norm, norm_sub_rev]
      simpa [Real.dist_eq] using hucη X hX_in Y hY_in hdist
    calc |(u k y : ℝ) / (R k) ^ 2 - U Y|
        = |((u k y : ℝ) / (R k) ^ 2 - U X) + (U X - U Y)| := by ring_nf
      _ ≤ |(u k y : ℝ) / (R k) ^ 2 - U X| + |U X - U Y| := abs_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact Eventually.of_forall fun k y hy => by simp [hKne] at hy

end Positions

/-! ### 2. The lower test (Proposition 6.3, Step 1) -/

section QuadPolyHelpers

omit [Fintype F] [DecidableEq F] [Nonempty F] [Fintype A]

/-- Scaling the vector argument of a quadratic form scales the value by `t²`. -/
theorem quadForm_smul_vec (S : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (X : Fin d → ℝ) :
    quadForm S (t • X) = t ^ 2 * quadForm S X := by
  simp only [quadForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Rescaling a quadratic polynomial on `ℝ^d`:
`R² P(X / R) = quadPoly S (R • v) (R² * b) X`. -/
theorem quadPoly_scale {R : ℝ} (hR : 0 < R) (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (b : ℝ) (X : Fin d → ℝ) :
    quadPoly S (R • v) (R ^ 2 * b) X =
      R ^ 2 * quadPolyOn S v b (R⁻¹ • WithLp.toLp 2 X) := by
  have hRne : R ≠ 0 := hR.ne'
  simp only [quadPoly, quadPolyOn, WithLp.ofLp_smul, quadForm_smul_vec,
    dotProduct_smul, smul_dotProduct, smul_eq_mul]
  field_simp [hRne]

/-- Subtracting `(ε / 2) ‖Y - a‖²` from `quadPolyOn S v b` shifts the Hessian by `-ε I`. -/
theorem quadPolyOn_sub_half_mul_norm_sub_sq (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (b ε : ℝ) (a Y : Space d) :
    quadPolyOn S v b Y - (ε / 2) * ‖Y - a‖ ^ 2 =
      quadPolyOn (S - ε • (1 : Matrix (Fin d) (Fin d) ℝ))
        (v + ε • WithLp.ofLp a) (b - (ε / 2) * ‖a‖ ^ 2) Y := by
  have hnorm_sub : ‖Y - a‖ ^ 2 = ∑ j : Fin d, (Y j - a j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  have hnorm_a : ‖a‖ ^ 2 = ∑ j : Fin d, (a j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsum_sub : ∑ j : Fin d, (Y j - a j) ^ 2 =
      (∑ j : Fin d, (Y j) ^ 2) - 2 * (∑ j : Fin d, a j * Y j) + ∑ j : Fin d, (a j) ^ 2 := by
    have hterm : ∀ j : Fin d, (Y j - a j) ^ 2 = (Y j) ^ 2 - 2 * (a j * Y j) + (a j) ^ 2 :=
      fun j => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [quadPolyOn, quadForm_sub_matrix, quadForm_smul_one, add_dotProduct,
    smul_dotProduct, smul_eq_mul]
  rw [hnorm_sub, hnorm_a, hsum_sub]
  change quadForm S (WithLp.ofLp Y) + v ⬝ᵥ WithLp.ofLp Y + b -
      ε / 2 * ((∑ j, (Y j) ^ 2) - 2 * (∑ j, a j * Y j) + ∑ j, (a j) ^ 2) =
    quadForm S (WithLp.ofLp Y) - ε / 2 * ∑ j, (Y j) ^ 2 +
      (v ⬝ᵥ WithLp.ofLp Y + ε * ∑ j, a j * Y j) + (b - ε / 2 * ∑ j, (a j) ^ 2)
  ring

private theorem continuous_quadPolyOn_aux (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (b : ℝ) : Continuous (quadPolyOn S v b) := by
  have heq : quadPolyOn S v b = fun Y : Space d =>
      (∑ i : Fin d, Y i * ∑ j : Fin d, S i j * Y j) / 2 +
        (∑ i : Fin d, v i * Y i) + b := by
    funext Y
    simp [quadPolyOn, quadForm, dotProduct, Matrix.mulVec]
  rw [heq]
  have h1 : Continuous fun Y : Space d => ∑ i : Fin d, Y i * ∑ j : Fin d, S i j * Y j :=
    continuous_finsetSum _ fun i _ => (PiLp.continuous_apply 2 _ i).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (PiLp.continuous_apply 2 _ j))
  have h2 : Continuous fun Y : Space d => ∑ i : Fin d, v i * Y i :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (PiLp.continuous_apply 2 _ i)
  exact ((h1.div_const 2).add h2).add continuous_const

end QuadPolyHelpers

omit [Fintype F] [Nonempty F] in
/-- The incoming Laplacian of an odometer is at most the type threshold `K_• = D_• - 1`
everywhere. -/
theorem IsOdometer.laplacian_le_threshold {G : PeriodicGraph d F A} (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u) (y : Site d × F) :
    G.laplacian (fun z => (u z : ℤ)) y ≤ G.threshold y.2 := by
  have h1 := hu.heights_le hb y
  have h2 := pointMass_nonneg o n y
  change pointMass o n y + G.laplacian (fun z => (u z : ℤ)) y ≤ (G.outDeg y.2 : ℤ) - 1 at h1
  rw [threshold]
  omega

/-- **Proposition 6.3, Step 1 (lower test).** If a quadratic polynomial with symmetric Hessian `S`
touches the limit `U` from below at `a ≠ 0`, then `S ∈ Γ_G`. The proof minimizes
`u_k - R_k² P_ε(h / R_k)` over `{x : h(x) / R_k ∈ closedBall a r}`, applies Lemma 6.1
(`mem_gammaSet_of_min_contact`), and lets `ε → 0` using closedness of `Γ_G` (Proposition 6.2). -/
theorem mem_gammaSet_of_touchesBelow (G : PeriodicGraph d F A)
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift) (hd : 2 ≤ d)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℕ → Site d × F → ℕ} (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k))
    {U : Space d → ℝ} (hUc : ContinuousOn U {X | X ≠ 0})
    (hconv : ∀ ε > 0, ∀ i : F,
      TendstoUniformlyOn (fun k X => rescaledOdometer (u k) (rootScale d (n k)) i X) U atTop
        {X | ε ≤ ‖X‖})
    {a : Space d} (ha : a ≠ 0) {S : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {b : ℝ}
    (hS : S.IsSymm) (htouch : TouchesBelow (quadPolyOn S v b) U a) :
    S ∈ G.gammaSet c := by
  set R : ℕ → ℝ := fun k => rootScale d (n k)
  have hRlim : Tendsto R atTop atTop := tendsto_rootScale (by omega) hn
  -- Show `S - ε I ∈ Γ_G` for every `ε > 0`, then conclude by closedness (Proposition 6.2).
  have hmem_eps : ∀ ε : ℝ, 0 < ε → S - ε • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ G.gammaSet c := by
    intro ε hε
    set Sε : Matrix (Fin d) (Fin d) ℝ := S - ε • (1 : Matrix (Fin d) (Fin d) ℝ)
    set vε : Fin d → ℝ := v + ε • WithLp.ofLp a
    set bε : ℝ := b - (ε / 2) * ‖a‖ ^ 2
    have hSε : Sε.IsSymm := hS.sub (Matrix.isSymm_one.smul ε)
    have hPε : ∀ Y : Space d,
        quadPolyOn Sε vε bε Y = quadPolyOn S v b Y - (ε / 2) * ‖Y - a‖ ^ 2 :=
      fun Y => (quadPolyOn_sub_half_mul_norm_sub_sq S v b ε a Y).symm
    -- Choose a closed ball around `a` avoiding `0` on which `quadPolyOn S v b ≤ U`.
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 htouch.2
    set r : ℝ := min (r₁ / 2) (‖a‖ / 2)
    have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hr : 0 < r := lt_min (half_pos hr₁) (half_pos ha_pos)
    have h0_notMem : (0 : Space d) ∉ closedBall a r := by
      intro h0
      rw [mem_closedBall, dist_zero_left] at h0
      have : r ≤ ‖a‖ / 2 := min_le_right _ _
      linarith
    have hge_ball : ∀ Y ∈ closedBall a r,
        (ε / 2) * ‖Y - a‖ ^ 2 ≤ U Y - quadPolyOn Sε vε bε Y := by
      intro Y hY
      have hdist : dist Y a < r₁ :=
        (mem_closedBall.1 hY).trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))
      have hle := hball₁ hdist
      rw [hPε Y]
      linarith
    have hzero_a : U a - quadPolyOn Sε vε bε a = 0 := by
      rw [hPε a, sub_self, norm_zero, htouch.1]
      ring
    -- Reference sequence of vertices `y_ref k = (⌊R_k a⌉, i₀)` converging to `a`.
    let y_ref : ℕ → Site d × F := fun k => (nearestSite (R k • a), i₀)
    have hy_ref_lim : Tendsto (fun k => rescaledHarmonic c (R k) (y_ref k)) atTop (𝓝 a) :=
      tendsto_rescaledHarmonic_nearestSite c hRlim a i₀
    -- Shift past finitely many indices so `R k > 0` and `y_ref k` lies in `closedBall a r`.
    have hev_init : ∀ᶠ k in atTop,
        0 < R k ∧ rescaledHarmonic c (R k) (y_ref k) ∈ closedBall a r :=
      (hRlim.eventually_gt_atTop 0).and (hy_ref_lim.eventually (closedBall_mem_nhds a hr))
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 hev_init
    let R' : ℕ → ℝ := fun k => R (k + K₀)
    let u' : ℕ → Site d × F → ℕ := fun k => u (k + K₀)
    have hR'pos : ∀ k, 0 < R' k := fun k => (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1
    have hR'lim : Tendsto R' atTop atTop := hRlim.comp (tendsto_add_atTop_nat K₀)
    let Sset : ℕ → Set (Site d × F) := fun k =>
      {y : Site d × F | rescaledHarmonic c (R' k) y ∈ closedBall a r}
    have hSfin : ∀ k, (Sset k).Finite := fun k =>
      finite_rescaledHarmonic_mem_closedBall c (hR'pos k) a r
    have hy_ref_mem : ∀ k, y_ref (k + K₀) ∈ Sset k := fun k =>
      (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2
    -- Minimize `u'_k - R'_k² P_ε(h / R'_k)` over the finite nonempty set `Sset k`.
    have hex_min : ∀ k, ∃ x₀ ∈ Sset k, ∀ y ∈ Sset k,
        (u' k x₀ : ℝ) - quadPoly Sε (R' k • vε) ((R' k) ^ 2 * bε) (harmonicMap c x₀) ≤
          (u' k y : ℝ) - quadPoly Sε (R' k • vε) ((R' k) ^ 2 * bε) (harmonicMap c y) := by
      intro k
      have hne : (hSfin k).toFinset.Nonempty :=
        ⟨y_ref (k + K₀), (hSfin k).mem_toFinset.2 (hy_ref_mem k)⟩
      obtain ⟨x₀, hx₀, hx₀min⟩ := (hSfin k).toFinset.exists_min_image
        (fun y => (u' k y : ℝ) - quadPoly Sε (R' k • vε) ((R' k) ^ 2 * bε) (harmonicMap c y)) hne
      exact ⟨x₀, (hSfin k).mem_toFinset.1 hx₀, fun y hy => hx₀min y ((hSfin k).mem_toFinset.2 hy)⟩
    choose x hx_mem hx_min using hex_min
    -- The minimizers satisfy `h(x_k) / R'_k → a`.
    have hx_lim : Tendsto (fun k => rescaledHarmonic c (R' k) (x k)) atTop (𝓝 a) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      set η : ℝ := (ε / 2) * δ ^ 2 with hη_def
      have hη : 0 < η := by positivity
      have huc_ball := eventually_abs_div_sq_sub_lt_of_tendstoUniformlyOn c hRlim hUc hconv
        (isCompact_closedBall a r) h0_notMem (show 0 < η / 3 by positivity)
      have huc_shift : ∀ᶠ k in atTop, ∀ y : Site d × F, y ∈ Sset k →
          |(u' k y : ℝ) / (R' k) ^ 2 - U (rescaledHarmonic c (R' k) y)| < η / 3 :=
        (tendsto_add_atTop_nat K₀).eventually huc_ball
      have hU_cont_a : ContinuousAt U a := hUc.continuousAt (isOpen_ne.mem_nhds ha)
      have hdiff_cont : ContinuousAt (fun Y => U Y - quadPolyOn Sε vε bε Y) a :=
        hU_cont_a.sub (continuous_quadPolyOn_aux Sε vε bε).continuousAt
      have hy_ref_lim' : Tendsto (fun k => rescaledHarmonic c (R' k) (y_ref (k + K₀)))
          atTop (𝓝 a) := hy_ref_lim.comp (tendsto_add_atTop_nat K₀)
      have hdiff_lim : Tendsto
          (fun k => U (rescaledHarmonic c (R' k) (y_ref (k + K₀))) -
            quadPolyOn Sε vε bε (rescaledHarmonic c (R' k) (y_ref (k + K₀))))
          atTop (𝓝 0) := by
        simpa [Function.comp_def, hzero_a] using hdiff_cont.tendsto.comp hy_ref_lim'
      filter_upwards [huc_shift, hdiff_lim.eventually (Iio_mem_nhds (show 0 < η / 3 by positivity))]
        with k hk_uc hk_ref
      set Xk : Space d := rescaledHarmonic c (R' k) (x k)
      set Yk : Space d := rescaledHarmonic c (R' k) (y_ref (k + K₀))
      have hRsq : 0 < (R' k) ^ 2 := sq_pos_of_pos (hR'pos k)
      have hmin_div : (u' k (x k) : ℝ) / (R' k) ^ 2 - quadPolyOn Sε vε bε Xk ≤
          (u' k (y_ref (k + K₀)) : ℝ) / (R' k) ^ 2 - quadPolyOn Sε vε bε Yk := by
        have hm := hx_min k (y_ref (k + K₀)) (hy_ref_mem k)
        rw [quadPoly_scale (hR'pos k), quadPoly_scale (hR'pos k)] at hm
        change (u' k (x k) : ℝ) - (R' k) ^ 2 * quadPolyOn Sε vε bε Xk ≤
          (u' k (y_ref (k + K₀)) : ℝ) - (R' k) ^ 2 * quadPolyOn Sε vε bε Yk at hm
        have hdiv := div_le_div_of_nonneg_right hm hRsq.le
        have h1 : ((u' k (x k) : ℝ) - (R' k) ^ 2 * quadPolyOn Sε vε bε Xk) / (R' k) ^ 2 =
            (u' k (x k) : ℝ) / (R' k) ^ 2 - quadPolyOn Sε vε bε Xk := by
          rw [sub_div, mul_div_cancel_left₀ _ hRsq.ne']
        have h2 : ((u' k (y_ref (k + K₀)) : ℝ) - (R' k) ^ 2 * quadPolyOn Sε vε bε Yk) /
            (R' k) ^ 2 =
            (u' k (y_ref (k + K₀)) : ℝ) / (R' k) ^ 2 - quadPolyOn Sε vε bε Yk := by
          rw [sub_div, mul_div_cancel_left₀ _ hRsq.ne']
        rwa [h1, h2] at hdiv
      have hux : -(η / 3) < (u' k (x k) : ℝ) / (R' k) ^ 2 - U Xk ∧
          (u' k (x k) : ℝ) / (R' k) ^ 2 - U Xk < η / 3 := abs_lt.1 (hk_uc (x k) (hx_mem k))
      have huy : -(η / 3) < (u' k (y_ref (k + K₀)) : ℝ) / (R' k) ^ 2 - U Yk ∧
          (u' k (y_ref (k + K₀)) : ℝ) / (R' k) ^ 2 - U Yk < η / 3 :=
        abs_lt.1 (hk_uc (y_ref (k + K₀)) (hy_ref_mem k))
      have hquad_lt : (ε / 2) * ‖Xk - a‖ ^ 2 < (ε / 2) * δ ^ 2 := by
        have hge := hge_ball Xk (hx_mem k)
        linarith [hη_def]
      have hsq_lt : ‖Xk - a‖ ^ 2 < δ ^ 2 := by
        have hhalf : 0 < ε / 2 := half_pos hε
        nlinarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (Xk - a)]
    -- Hence the translated domains `Sset k - k(x_k)` exhaust `ℤ^d × F`.
    have hexh : ∀ y : Site d × F, ∀ᶠ k in atTop, (y.1 + (x k).1, y.2) ∈ Sset k := by
      intro y
      set C_y : ℝ := ‖toEuclidean y.1‖ + 2 * offsetBound c
      have hCy_lim : Tendsto (fun k => C_y / R' k) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hR'lim).const_mul C_y
      filter_upwards [hx_lim.eventually (ball_mem_nhds a (half_pos hr)),
        hCy_lim.eventually (Iio_mem_nhds (half_pos hr))] with k hxk hkC
      have hshift_eq : harmonicPos c (y.1 + (x k).1, y.2) - harmonicPos c (x k) =
          toEuclidean y.1 + WithLp.toLp 2 (c y.2) - WithLp.toLp 2 (c (x k).2) := by
        ext j
        simp [harmonicPos, harmonicMap]
        ring
      have hshift_norm : ‖harmonicPos c (y.1 + (x k).1, y.2) - harmonicPos c (x k)‖ ≤ C_y := by
        rw [hshift_eq]
        calc ‖toEuclidean y.1 + WithLp.toLp 2 (c y.2) - WithLp.toLp 2 (c (x k).2)‖
            ≤ ‖toEuclidean y.1 + WithLp.toLp 2 (c y.2)‖ + ‖WithLp.toLp 2 (c (x k).2)‖ :=
              norm_sub_le _ _
          _ ≤ ‖toEuclidean y.1‖ + ‖WithLp.toLp 2 (c y.2)‖ + ‖WithLp.toLp 2 (c (x k).2)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ ‖toEuclidean y.1‖ + offsetBound c + offsetBound c :=
              add_le_add (add_le_add le_rfl (norm_offset_le_offsetBound c y.2))
                (norm_offset_le_offsetBound c (x k).2)
          _ = C_y := by ring
      have hres_diff :
          ‖rescaledHarmonic c (R' k) (y.1 + (x k).1, y.2) - rescaledHarmonic c (R' k) (x k)‖ ≤
            C_y / R' k := by
        have hsub : rescaledHarmonic c (R' k) (y.1 + (x k).1, y.2) -
            rescaledHarmonic c (R' k) (x k) =
            (R' k)⁻¹ • (harmonicPos c (y.1 + (x k).1, y.2) - harmonicPos c (x k)) := by
          simp [rescaledHarmonic, smul_sub]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hR'pos k)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hshift_norm (inv_nonneg.2 (hR'pos k).le)
      have hxk_dist : ‖rescaledHarmonic c (R' k) (x k) - a‖ < r / 2 := by
        simpa [mem_ball, dist_eq_norm] using hxk
      have htri : ‖rescaledHarmonic c (R' k) (y.1 + (x k).1, y.2) - a‖ ≤
          ‖rescaledHarmonic c (R' k) (y.1 + (x k).1, y.2) - rescaledHarmonic c (R' k) (x k)‖ +
            ‖rescaledHarmonic c (R' k) (x k) - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      show rescaledHarmonic c (R' k) (y.1 + (x k).1, y.2) ∈ closedBall a r
      rw [mem_closedBall, dist_eq_norm]
      linarith
    -- Apply Lemma 6.1 (`mem_gammaSet_of_min_contact`).
    exact G.mem_gammaSet_of_min_contact hc hb hd_drift hh
      (q := fun k z => (u' k z : ℤ)) (U := Sset) (x := x)
      (M := fun _ => Sε) (v := fun k => R' k • vε) (a := fun k => (R' k) ^ 2 * bε)
      (fun _ => hSε) tendsto_const_nhds
      (fun k y _ => (hu (k + K₀)).laplacian_le_threshold hb y)
      (fun k y hy => by simpa using hx_min k y hy)
      hexh
  -- Let `ε = 1 / (m + 1) → 0` and use closedness of `Γ_G` (Proposition 6.2).
  have hlim : Tendsto (fun m : ℕ => S - (1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
      atTop (𝓝 S) := by
    have h1 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 ((0 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul tendsto_const_nhds
    simpa using tendsto_const_nhds.sub h1
  exact (G.isClosed_gammaSet hc hb hd_drift hh).mem_of_tendsto hlim
    (Eventually.of_forall fun m => hmem_eps _ (by positivity))

/-! ### 3. The upper test (Proposition 6.3, Step 2) -/

/-- **Proposition 6.3, Step 2 (upper test).** If a quadratic polynomial with symmetric Hessian `S`
touches the limit `U` from above at `a ≠ 0` with `U a > 0`, then `S ∉ symInterior Γ_G`.
The proof assumes `S ∈ symInterior Γ_G`, extracts a witness `q` from the `ε`-characterization of
Proposition 6.2 (`mem_gammaSet_iff_forall_pos`), shifts `q` by an integer harmonic slope
(Lemma 2.2), and takes the minimum with `u_k` near `a` to contradict the least action principle
(`IsOdometer.le_of_laplacian_le`). -/
theorem notMem_symInterior_gammaSet_of_touchesAbove (G : PeriodicGraph d F A)
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift) (hd : 2 ≤ d)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℕ → Site d × F → ℕ} (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k))
    {U : Space d → ℝ} (hUc : ContinuousOn U {X | X ≠ 0})
    (hconv : ∀ ε > 0, ∀ i : F,
      TendstoUniformlyOn (fun k X => rescaledOdometer (u k) (rootScale d (n k)) i X) U atTop
        {X | ε ≤ ‖X‖})
    {a : Space d} (ha : a ≠ 0) (hUa : 0 < U a)
    {S : Matrix (Fin d) (Fin d) ℝ} {v : Fin d → ℝ} {b : ℝ}
    (hS : S.IsSymm) (htouch : TouchesAbove (quadPolyOn S v b) U a) :
    S ∉ symInterior (G.gammaSet c) := by
  intro hSint
  -- Step 1: Extract `ε > 0` with `S + 2 ε I ∈ Γ_G`.
  obtain ⟨T, hT, hTeq⟩ := hSint
  let gcurve : ℝ → {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} := fun t =>
    ⟨T.1 + (2 * t) • (1 : Matrix (Fin d) (Fin d) ℝ), T.2.add (Matrix.isSymm_one.smul (2 * t))⟩
  have hgcurve : Continuous gcurve := Continuous.subtype_mk (by fun_prop) _
  have hgcurve0 : gcurve 0 = T := Subtype.ext (by simp [gcurve])
  have hpre : gcurve ⁻¹' interior {M : {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} |
      M.1 ∈ G.gammaSet c} ∈ 𝓝 (0 : ℝ) :=
    hgcurve.continuousAt.preimage_mem_nhds (by rw [hgcurve0]; exact isOpen_interior.mem_nhds hT)
  have hev_eps : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      gcurve t ∈ interior {M : {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} | M.1 ∈ G.gammaSet c} :=
    nhdsWithin_le_nhds hpre
  obtain ⟨ε, hεint, hε⟩ := (hev_eps.and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
  have hS2ε : S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ G.gammaSet c := by
    have hmem : gcurve ε ∈ {M : {M : Matrix (Fin d) (Fin d) ℝ // M.IsSymm} | M.1 ∈ G.gammaSet c} :=
      interior_subset hεint
    simpa [gcurve, hTeq] using hmem
  -- Step 2: Switch to a rational harmonic offset `c₀` with `c₀ i₀ = 0`, and apply Proposition 6.2.
  obtain ⟨c₀, hc₀_zero, hc₀⟩ := G.exists_harmonicOffset hc hb hd_drift i₀
  let c₀R : F → Fin d → ℝ := fun i j => (c₀ i j : ℝ)
  have hc₀R_zero : c₀R i₀ = 0 := by
    funext j
    simp [c₀R, hc₀_zero]
  have hS2ε₀ : S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ) ∈ G.gammaSet c₀R := by
    rwa [G.gammaSet_eq_of_isHarmonicOffset hc hb hd_drift hh hc₀]
  have hS2ε_symm : (S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsSymm :=
    hS.add (Matrix.isSymm_one.smul (2 * ε))
  obtain ⟨q, hqL, hq_lb⟩ :=
    (G.mem_gammaSet_iff_forall_pos hc hb hd_drift hc₀ hS2ε_symm).1 hS2ε₀ ε hε
  have hSε_eq : (S + (2 * ε) • (1 : Matrix (Fin d) (Fin d) ℝ)) -
      ε • (1 : Matrix (Fin d) (Fin d) ℝ) = S + ε • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hSε_eq] at hq_lb
  obtain ⟨D, hDpos, hD⟩ := exists_nat_mul_integral c₀
  have hDposR : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hDpos
  -- Step 3: Choose a closed ball around `a` avoiding `0` where `U ≤ P` and `P ≥ U a / 2 > 0`.
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.eventually_nhds_iff.1 htouch.2
  have hP_pos_nhds : ∀ᶠ Y in 𝓝 a, U a / 2 < quadPolyOn S v b Y :=
    (continuous_quadPolyOn_aux S v b).continuousAt.eventually
      (Ioi_mem_nhds (by linarith [htouch.1, hUa]))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hP_pos_nhds
  set r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (‖a‖ / 2)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hr : 0 < r := lt_min (lt_min (half_pos hr₁) (half_pos hr₂)) (half_pos ha_pos)
  have h0_notMem : (0 : Space d) ∉ closedBall a r := by
    intro h0
    rw [mem_closedBall, dist_zero_left] at h0
    have : r ≤ ‖a‖ / 2 := min_le_right _ _
    linarith
  have hU_le_P : ∀ Y ∈ closedBall a r, U Y ≤ quadPolyOn S v b Y := by
    intro Y hY
    have hdist : dist Y a < r₁ :=
      (mem_closedBall.1 hY).trans_lt
        (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hr₁))
    exact hball₁ hdist
  have hP_ge_half : ∀ Y ∈ closedBall a r, U a / 2 ≤ quadPolyOn S v b Y := by
    intro Y hY
    have hdist : dist Y a < r₂ :=
      (mem_closedBall.1 hY).trans_lt
        (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr₂))
    exact (hball₂ hdist).le
  -- Step 4: Build integer barriers `v_fn k` from `q` and integer harmonic slopes `w k`.
  set R : ℕ → ℝ := fun k => rootScale d (n k)
  have hRlim : Tendsto R atTop atTop := tendsto_rootScale (by omega) hn
  let k_site : ℕ → Site d := fun k => nearestSite (R k • a)
  let g : Fin d → ℝ := S *ᵥ WithLp.ofLp a + v
  let m_site : ℕ → Site d := fun k j => ⌊R k * g j / (D : ℝ)⌋
  let p_vec : ℕ → Fin d → ℝ := fun k j => (D : ℝ) * (m_site k j : ℝ)
  choose w hwL hwval using fun k => G.exists_integer_harmonic c₀ hc₀ hD (m_site k)
  have hw0 : ∀ k, w k (0, i₀) = 0 := by
    intro k
    apply Int.cast_injective (α := ℝ)
    rw [hwval k (0, i₀), Int.cast_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [harmonicMap, hc₀_zero]
  let v_fn : ℕ → Site d × F → ℤ := fun k y =>
    (u k (k_site k, i₀) : ℤ) - 1 + q (y.1 - k_site k, y.2) - q (0, i₀) +
      w k (y.1 - k_site k, y.2)
  have hv_center : ∀ k, v_fn k (k_site k, i₀) = (u k (k_site k, i₀) : ℤ) - 1 := by
    intro k
    simp [v_fn, hw0 k]
  have hv_lap : ∀ k y, G.laplacian (v_fn k) y ≤ G.threshold y.2 := by
    intro k y
    have hlin : G.laplacian (v_fn k) y =
        G.laplacian (fun z => q (z.1 + (-k_site k), z.2)) y +
          G.laplacian (fun z => w k (z.1 + (-k_site k), z.2)) y := by
      simp only [laplacian, v_fn, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hsub : ∀ s : Site d, s - k_site k = s + (-k_site k) := fun s => sub_eq_add_neg s _
      rw [hsub, hsub]
      ring
    rw [hlin, G.laplacian_translate, G.laplacian_translate, congrFun (hwL k) _, Pi.zero_apply,
      add_zero]
    exact hqL (y.1 + (-k_site k), y.2)
  -- Step 5: Uniform lower bound on `v_fn k / (R k)²` over `{y : h₀(y) / R k ∈ closedBall a r}`.
  have hp_err : ∀ k (Z : Space d),
      |(p_vec k - R k • g) ⬝ᵥ WithLp.ofLp Z| ≤ (d : ℝ) * (D : ℝ) * ‖Z‖ := by
    intro k Z
    have hcoord : ∀ j : Fin d, |p_vec k j - R k * g j| ≤ (D : ℝ) := by
      intro j
      dsimp only [p_vec, m_site]
      have hfl : (⌊R k * g j / (D : ℝ)⌋ : ℝ) ≤ R k * g j / (D : ℝ) := Int.floor_le _
      have hlt : R k * g j / (D : ℝ) < (⌊R k * g j / (D : ℝ)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      have h1 : (D : ℝ) * (⌊R k * g j / (D : ℝ)⌋ : ℝ) ≤ R k * g j := by
        have := mul_le_mul_of_nonneg_left hfl hDposR.le
        rwa [mul_div_cancel₀ _ hDposR.ne'] at this
      have h2 : R k * g j < (D : ℝ) * ((⌊R k * g j / (D : ℝ)⌋ : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hlt hDposR
        rwa [mul_div_cancel₀ _ hDposR.ne'] at this
      exact abs_le.2 ⟨by linarith, by linarith⟩
    calc |(p_vec k - R k • g) ⬝ᵥ WithLp.ofLp Z|
        = |∑ j : Fin d, (p_vec k j - R k * g j) * Z j| := rfl
      _ ≤ ∑ j : Fin d, |(p_vec k j - R k * g j) * Z j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin d, |p_vec k j - R k * g j| * |Z j| :=
          Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ _ : Fin d, (D : ℝ) * ‖Z‖ := Finset.sum_le_sum fun j _ => by
          have hj : |Z j| ≤ ‖Z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) Z j
          exact mul_le_mul (hcoord j) hj (abs_nonneg _) hDposR.le
      _ = (d : ℝ) * (D : ℝ) * ‖Z‖ := by simp [mul_assoc]
  have hh_diff : ∀ k (y : Site d × F), 0 < R k →
      harmonicMap c₀R (y.1 - k_site k, y.2) =
        R k • WithLp.ofLp (rescaledHarmonic c₀R (R k) y -
          rescaledHarmonic c₀R (R k) (k_site k, i₀)) := by
    intro k y hRk
    funext j
    simp only [harmonicMap, Pi.smul_apply, WithLp.ofLp_sub, Pi.sub_apply,
      rescaledHarmonic_apply, smul_eq_mul, hc₀R_zero, Pi.zero_apply, add_zero]
    push_cast
    field_simp [hRk.ne']
    ring
  let F_quad : Space d → ℝ := quadPolyOn (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) g 0
  have hF_taylor : ∀ Y : Space d,
      U a + F_quad (Y - a) = quadPolyOn S v b Y + (ε / 2) * ‖Y - a‖ ^ 2 := by
    intro Y
    have hpoly := quadPoly_add hS v b (WithLp.ofLp a) (WithLp.ofLp (Y - a))
    have hadd : WithLp.ofLp a + WithLp.ofLp (Y - a) = WithLp.ofLp Y := by
      funext j
      simp
    rw [hadd] at hpoly
    have hnorm : quadForm (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (WithLp.ofLp (Y - a)) =
        (ε / 2) * ‖Y - a‖ ^ 2 := by
      rw [quadForm_smul_one, EuclideanSpace.norm_sq_eq]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.norm_eq_abs, sq_abs]
    have hPa : quadPoly S v b (WithLp.ofLp a) = U a := htouch.1
    have hPY : quadPoly S v b (WithLp.ofLp Y) = quadPolyOn S v b Y := rfl
    change U a + (quadForm (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (WithLp.ofLp (Y - a)) +
      g ⬝ᵥ WithLp.ofLp (Y - a) + 0) = quadPolyOn S v b Y + (ε / 2) * ‖Y - a‖ ^ 2
    rw [quadForm_add_matrix, hnorm]
    dsimp only [g]
    linarith
  have hv_div_lb : ∀ k (y : Site d × F), 0 < R k →
      let Y := rescaledHarmonic c₀R (R k) y
      let Xk := rescaledHarmonic c₀R (R k) (k_site k, i₀)
      (u k (k_site k, i₀) : ℝ) / (R k) ^ 2 + (-1 - (q (0, i₀) : ℝ)) / (R k) ^ 2 +
        F_quad (Y - Xk) + ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) / R k ≤
          (v_fn k y : ℝ) / (R k) ^ 2 := by
    intro k y hRk Y Xk
    have hRsq : 0 < (R k) ^ 2 := sq_pos_of_pos hRk
    have hq_y := hq_lb (y.1 - k_site k, y.2)
    have hw_y := hwval k (y.1 - k_site k, y.2)
    rw [hh_diff k y hRk] at hq_y hw_y
    have hw_dot : (w k (y.1 - k_site k, y.2) : ℝ) =
        (R k) ^ 2 * (g ⬝ᵥ WithLp.ofLp (Y - Xk)) +
          R k * ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) := by
      have hdot : (w k (y.1 - k_site k, y.2) : ℝ) =
          p_vec k ⬝ᵥ (R k • WithLp.ofLp (Y - Xk)) := hw_y
      have hdecomp : p_vec k = R k • g + (p_vec k - R k • g) := by abel
      calc (w k (y.1 - k_site k, y.2) : ℝ)
          = p_vec k ⬝ᵥ (R k • WithLp.ofLp (Y - Xk)) := hdot
        _ = (R k • g + (p_vec k - R k • g)) ⬝ᵥ (R k • WithLp.ofLp (Y - Xk)) :=
            congrArg (· ⬝ᵥ _) hdecomp
        _ = (R k) ^ 2 * (g ⬝ᵥ WithLp.ofLp (Y - Xk)) +
              R k * ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) := by
            rw [add_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
              smul_eq_mul, smul_eq_mul, smul_eq_mul]
            ring
    have hq_scaled : (R k) ^ 2 * quadForm (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ))
        (WithLp.ofLp (Y - Xk)) ≤ (q (y.1 - k_site k, y.2) : ℝ) := by
      rwa [quadForm_smul_vec] at hq_y
    have hv_cast : (v_fn k y : ℝ) = (u k (k_site k, i₀) : ℝ) - 1 +
        (q (y.1 - k_site k, y.2) : ℝ) - (q (0, i₀) : ℝ) +
        (w k (y.1 - k_site k, y.2) : ℝ) := by
      simp [v_fn]
    have hnum : (u k (k_site k, i₀) : ℝ) + (-1 - (q (0, i₀) : ℝ)) +
        (R k) ^ 2 * F_quad (Y - Xk) +
        R k * ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) ≤ (v_fn k y : ℝ) := by
      rw [hv_cast, hw_dot]
      change (u k (k_site k, i₀) : ℝ) + (-1 - (q (0, i₀) : ℝ)) +
          (R k) ^ 2 * (quadForm (S + ε • (1 : Matrix (Fin d) (Fin d) ℝ)) (WithLp.ofLp (Y - Xk)) +
            g ⬝ᵥ WithLp.ofLp (Y - Xk) + 0) +
          R k * ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) ≤ _
      linarith
    have hdiv := div_le_div_of_nonneg_right hnum hRsq.le
    have hlhs : ((u k (k_site k, i₀) : ℝ) + (-1 - (q (0, i₀) : ℝ)) +
        (R k) ^ 2 * F_quad (Y - Xk) +
        R k * ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk))) / (R k) ^ 2 =
        (u k (k_site k, i₀) : ℝ) / (R k) ^ 2 + (-1 - (q (0, i₀) : ℝ)) / (R k) ^ 2 +
          F_quad (Y - Xk) + ((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) / R k := by
      have hRne : R k ≠ 0 := hRk.ne'
      field_simp [hRne]
    rwa [hlhs] at hdiv
  -- Step 6: Choose a single large `k` where all error terms are `< η` and arrows have step `< r/2`.
  set η : ℝ := min (U a / 4) ((ε / 2) * (r / 2) ^ 2 / 3) with hη_def
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hXk_lim : Tendsto (fun k => rescaledHarmonic c₀R (R k) (k_site k, i₀)) atTop (𝓝 a) :=
    tendsto_rescaledHarmonic_nearestSite c₀R hRlim a i₀
  have huc_ball : ∀ᶠ k in atTop, ∀ y : Site d × F,
      rescaledHarmonic c₀R (R k) y ∈ closedBall a r →
        |(u k y : ℝ) / (R k) ^ 2 - U (rescaledHarmonic c₀R (R k) y)| < η :=
    eventually_abs_div_sq_sub_lt_of_tendstoUniformlyOn c₀R hRlim hUc hconv
      (isCompact_closedBall a r) h0_notMem hη
  have huc_center : ∀ᶠ k in atTop,
      |(u k (k_site k, i₀) : ℝ) / (R k) ^ 2 - U a| < η / 4 := by
    have huc8 := eventually_abs_div_sq_sub_lt_of_tendstoUniformlyOn c₀R hRlim hUc hconv
      (isCompact_closedBall a r) h0_notMem (show 0 < η / 8 by positivity)
    have hU_cont_a : ContinuousAt U a := hUc.continuousAt (isOpen_ne.mem_nhds ha)
    have hUX_lim : Tendsto (fun k => U (rescaledHarmonic c₀R (R k) (k_site k, i₀)))
        atTop (𝓝 (U a)) := hU_cont_a.tendsto.comp hXk_lim
    have hUX_near : ∀ᶠ k in atTop,
        |U (rescaledHarmonic c₀R (R k) (k_site k, i₀)) - U a| < η / 8 := by
      filter_upwards [Metric.tendsto_nhds.1 hUX_lim (η / 8) (by positivity)] with k hk
      simpa [Real.dist_eq] using hk
    filter_upwards [huc8, hXk_lim.eventually (closedBall_mem_nhds a hr), hUX_near] with
      k hk8 hk_mem hkU
    have h1 := hk8 (k_site k, i₀) hk_mem
    calc |(u k (k_site k, i₀) : ℝ) / (R k) ^ 2 - U a|
        = |((u k (k_site k, i₀) : ℝ) / (R k) ^ 2 -
            U (rescaledHarmonic c₀R (R k) (k_site k, i₀))) +
            (U (rescaledHarmonic c₀R (R k) (k_site k, i₀)) - U a)| := by ring_nf
      _ ≤ |(u k (k_site k, i₀) : ℝ) / (R k) ^ 2 -
            U (rescaledHarmonic c₀R (R k) (k_site k, i₀))| +
          |U (rescaledHarmonic c₀R (R k) (k_site k, i₀)) - U a| := abs_add_le _ _
      _ < η / 8 + η / 8 := add_lt_add h1 hkU
      _ = η / 4 := by ring
  have hconst_err : ∀ᶠ k in atTop, |(-1 - (q (0, i₀) : ℝ)) / (R k) ^ 2| < η / 4 := by
    have hRsq_lim : Tendsto (fun k => (R k) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hRlim
    have hlim : Tendsto (fun k => (-1 - (q (0, i₀) : ℝ)) / (R k) ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hRsq_lim).const_mul (-1 - (q (0, i₀) : ℝ))
    filter_upwards [Metric.tendsto_nhds.1 hlim (η / 4) (by positivity)] with k hk
    rwa [Real.dist_eq, sub_zero] at hk
  have hF_uc : UniformContinuousOn F_quad (closedBall (0 : Space d) (r + 1)) :=
    (isCompact_closedBall (0 : Space d) (r + 1)).uniformContinuousOn_of_continuous
      (continuous_quadPolyOn_aux _ _ _).continuousOn
  obtain ⟨δF, hδF, hF_uc_δ⟩ :=
    Metric.uniformContinuousOn_iff.1 hF_uc (η / 4) (by positivity)
  have hslope_err : ∀ᶠ k in atTop, (d : ℝ) * (D : ℝ) * (r + 1) / R k < η / 4 := by
    have hlim : Tendsto (fun k => (d : ℝ) * (D : ℝ) * (r + 1) / R k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp hRlim).const_mul ((d : ℝ) * (D : ℝ) * (r + 1))
    exact hlim.eventually (Iio_mem_nhds (by positivity))
  set M_arrow : ℝ := ∑ e : A, ‖WithLp.toLp 2 (G.arrowVec c₀R e)‖
  have harrow_err : ∀ᶠ k in atTop, M_arrow / R k < r / 2 := by
    have hlim : Tendsto (fun k => M_arrow / R k) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hRlim).const_mul M_arrow
    exact hlim.eventually (Iio_mem_nhds (half_pos hr))
  have hXk_close : ∀ᶠ k in atTop,
      ‖rescaledHarmonic c₀R (R k) (k_site k, i₀) - a‖ < min (min (r / 2) 1) δF := by
    have hpos : 0 < min (min (r / 2) 1) δF := lt_min (lt_min (half_pos hr) one_pos) hδF
    filter_upwards [Metric.tendsto_nhds.1 hXk_lim _ hpos] with k hk
    simpa [dist_eq_norm] using hk
  have hev_all :=
    (hRlim.eventually_gt_atTop 0).and
      (huc_ball.and
        (huc_center.and
          (hconst_err.and
            (hslope_err.and
              (harrow_err.and hXk_close)))))
  obtain ⟨k, hRk, hk_uc, hk_center, hk_const, hk_slope, hk_arrow, hk_Xk⟩ := hev_all.exists
  have hRsq : 0 < (R k) ^ 2 := sq_pos_of_pos hRk
  set Xk : Space d := rescaledHarmonic c₀R (R k) (k_site k, i₀)
  have hk_Xk_r : ‖Xk - a‖ < r / 2 :=
    hk_Xk.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hk_Xk_1 : ‖Xk - a‖ < 1 :=
    hk_Xk.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hk_Xk_δF : ‖Xk - a‖ < δF := hk_Xk.trans_le (min_le_right _ _)
  -- Combine the four error bounds for every vertex `y` with `h₀(y) / R k ∈ closedBall a r`.
  have hv_good : ∀ y : Site d × F, rescaledHarmonic c₀R (R k) y ∈ closedBall a r →
      quadPolyOn S v b (rescaledHarmonic c₀R (R k) y) +
        (ε / 2) * ‖rescaledHarmonic c₀R (R k) y - a‖ ^ 2 - η ≤ (v_fn k y : ℝ) / (R k) ^ 2 := by
    intro y hy
    set Y : Space d := rescaledHarmonic c₀R (R k) y
    have hYa : ‖Y - a‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hYXk_norm : ‖Y - Xk‖ ≤ r + 1 := by
      have htri : ‖Y - Xk‖ ≤ ‖Y - a‖ + ‖Xk - a‖ := by
        have := norm_sub_le (Y - a) (Xk - a)
        simpa [sub_sub_sub_cancel_right] using this
      linarith
    have hYa_ball : Y - a ∈ closedBall (0 : Space d) (r + 1) := by
      rw [mem_closedBall_zero_iff]; linarith
    have hYXk_ball : Y - Xk ∈ closedBall (0 : Space d) (r + 1) := by
      rw [mem_closedBall_zero_iff]; exact hYXk_norm
    have hF_diff : |F_quad (Y - Xk) - F_quad (Y - a)| < η / 4 := by
      have hdist : dist (Y - Xk) (Y - a) < δF := by
        have heq : (Y - Xk) - (Y - a) = -(Xk - a) := by abel
        rw [dist_eq_norm, heq, norm_neg]
        exact hk_Xk_δF
      simpa [Real.dist_eq] using hF_uc_δ (Y - Xk) hYXk_ball (Y - a) hYa_ball hdist
    have hp_div : |((p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)) / R k| < η / 4 := by
      rw [abs_div, abs_of_pos hRk]
      have h1 : |(p_vec k - R k • g) ⬝ᵥ WithLp.ofLp (Y - Xk)| ≤
          (d : ℝ) * (D : ℝ) * (r + 1) :=
        (hp_err k (Y - Xk)).trans (mul_le_mul_of_nonneg_left hYXk_norm (by positivity))
      exact (div_le_div_of_nonneg_right h1 hRk.le).trans_lt hk_slope
    have hlb := hv_div_lb k y hRk
    dsimp only at hlb
    have h1 := (abs_lt.1 hk_center).1
    have h2 := (abs_lt.1 hk_const).1
    have h3 := (abs_lt.1 hF_diff).1
    have h4 := (abs_lt.1 hp_div).1
    have htay := hF_taylor Y
    linarith
  have hv_nonneg : ∀ y : Site d × F, rescaledHarmonic c₀R (R k) y ∈ closedBall a r →
      0 ≤ v_fn k y := by
    intro y hy
    have h1 := hv_good y hy
    have h2 := hP_ge_half _ hy
    have h3 : 0 ≤ (ε / 2) * ‖rescaledHarmonic c₀R (R k) y - a‖ ^ 2 := by positivity
    have h4 : η ≤ U a / 4 := min_le_left _ _
    have hdiv_pos : (0 : ℝ) < (v_fn k y : ℝ) / (R k) ^ 2 := by linarith
    have hpos : (0 : ℝ) < (v_fn k y : ℝ) := by
      have := mul_pos hdiv_pos hRsq
      rwa [div_mul_cancel₀ _ hRsq.ne'] at this
    exact_mod_cast hpos.le
  have hu_lt_v_ring : ∀ y : Site d × F, rescaledHarmonic c₀R (R k) y ∈ closedBall a r →
      r / 2 ≤ ‖rescaledHarmonic c₀R (R k) y - a‖ → (u k y : ℤ) < v_fn k y := by
    intro y hy hring
    have h1 := hv_good y hy
    have h2 := hU_le_P _ hy
    have h3 := (abs_lt.1 (hk_uc y hy)).2
    have h4 : η ≤ (ε / 2) * (r / 2) ^ 2 / 3 := min_le_right _ _
    have hsq : (r / 2) ^ 2 ≤ ‖rescaledHarmonic c₀R (R k) y - a‖ ^ 2 :=
      pow_le_pow_left₀ (half_pos hr).le hring 2
    have hquad : (ε / 2) * (r / 2) ^ 2 ≤
        (ε / 2) * ‖rescaledHarmonic c₀R (R k) y - a‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (half_pos hε).le
    have hdiv_lt : (u k y : ℝ) / (R k) ^ 2 < (v_fn k y : ℝ) / (R k) ^ 2 := by linarith
    have hlt_real : (u k y : ℝ) < (v_fn k y : ℝ) := by
      have := mul_lt_mul_of_pos_right hdiv_lt hRsq
      rwa [div_mul_cancel₀ _ hRsq.ne', div_mul_cancel₀ _ hRsq.ne'] at this
    exact_mod_cast hlt_real
  -- Step 7: Define `u_tilde = min (u k, v_fn k)` inside `ball a r`, and `u k` outside.
  classical
  let u_tilde : Site d × F → ℕ := fun y =>
    if rescaledHarmonic c₀R (R k) y ∈ ball a r then min (u k y) (v_fn k y).toNat else u k y
  have hu_tilde_le_u : ∀ y : Site d × F, (u_tilde y : ℤ) ≤ (u k y : ℤ) := by
    intro y
    dsimp only [u_tilde]
    split_ifs
    · exact_mod_cast Nat.min_le_left _ _
    · exact le_rfl
  have hu_tilde_ball : ∀ y : Site d × F, rescaledHarmonic c₀R (R k) y ∈ ball a r →
      (u_tilde y : ℤ) = min (u k y : ℤ) (v_fn k y) := by
    intro y hy
    have hnn := hv_nonneg y (ball_subset_closedBall hy)
    simp only [u_tilde, hy, ite_true, Nat.cast_min, Int.toNat_of_nonneg hnn]
  -- Check that `n_k δ_o + L u_tilde ≤ K_•` everywhere.
  have hstab : ∀ x : Site d × F,
      pointMass (0, i₀) (n k) x + G.laplacian (fun y => (u_tilde y : ℤ)) x ≤
        (G.outDeg x.2 : ℤ) - 1 := by
    intro x
    by_cases heq : (u_tilde x : ℤ) = (u k x : ℤ)
    · have hlap := G.laplacian_le_laplacian_of_eq_of_le (v := fun y => (u_tilde y : ℤ))
        (φ := fun y => (u k y : ℤ)) heq (fun e _ => hu_tilde_le_u _)
      have hht := (hu k).heights_le hb x
      change pointMass (0, i₀) (n k) x + G.laplacian (fun y => (u k y : ℤ)) x ≤
        (G.outDeg x.2 : ℤ) - 1 at hht
      linarith
    · -- Since `u_tilde x ≠ u k x`, `x` lies in `ball a (r / 2)`, away from `o`, and all its
      -- in-neighbors lie in `ball a r`.
      have hx_ball : rescaledHarmonic c₀R (R k) x ∈ ball a r := by
        by_contra hnot
        exact heq (by simp only [u_tilde, hnot, ite_false])
      have hx_min : (u_tilde x : ℤ) = min (u k x : ℤ) (v_fn k x) := hu_tilde_ball x hx_ball
      have hx_eq_v : (u_tilde x : ℤ) = v_fn k x := by
        rw [hx_min] at heq ⊢
        rcases min_cases (u k x : ℤ) (v_fn k x) with ⟨h, _⟩ | ⟨h, _⟩
        · exact absurd h heq
        · exact h
      have hv_lt_u : v_fn k x < (u k x : ℤ) := by
        have hle : (u_tilde x : ℤ) ≤ (u k x : ℤ) := hu_tilde_le_u x
        rw [hx_eq_v] at heq hle
        exact lt_of_le_of_ne hle heq
      have hx_inner : ‖rescaledHarmonic c₀R (R k) x - a‖ < r / 2 := by
        by_contra hge
        have hlt := hu_lt_v_ring x (ball_subset_closedBall hx_ball) (not_lt.1 hge)
        omega
      have hx_ne_o : x ≠ (0, i₀) := by
        intro hxo
        apply h0_notMem
        have hzero : rescaledHarmonic c₀R (R k) (0, i₀) = 0 := by
          ext j
          simp [rescaledHarmonic_apply, hc₀R_zero]
        rw [← hzero, ← hxo]
        exact ball_subset_closedBall hx_ball
      have hpm : pointMass (0, i₀) (n k) x = 0 := by simp [pointMass, hx_ne_o]
      have hpred_le : ∀ e : A, G.tgt e = x.2 →
          (u_tilde (x.1 - G.shift e, G.src e) : ℤ) ≤ v_fn k (x.1 - G.shift e, G.src e) := by
        intro e he
        have hstep : ‖rescaledHarmonic c₀R (R k) (x.1 - G.shift e, G.src e) -
            rescaledHarmonic c₀R (R k) x‖ ≤ M_arrow / R k := by
          have hsub : rescaledHarmonic c₀R (R k) (x.1 - G.shift e, G.src e) -
              rescaledHarmonic c₀R (R k) x =
              (R k)⁻¹ • (-WithLp.toLp 2 (G.arrowVec c₀R e)) := by
            ext j
            have hsh := congrFun (G.harmonicMap_shift c₀R he) j
            simp only [PiLp.sub_apply, rescaledHarmonic_apply, PiLp.smul_apply,
              PiLp.neg_apply, smul_eq_mul]
            change (R k)⁻¹ * harmonicMap c₀R (x.1 - G.shift e, G.src e) j -
                (R k)⁻¹ * harmonicMap c₀R x j = (R k)⁻¹ * -G.arrowVec c₀R e j
            rw [hsh, Pi.sub_apply]
            ring
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hRk), norm_neg,
            div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hRk.le)
          exact Finset.single_le_sum (f := fun e' : A => ‖WithLp.toLp 2 (G.arrowVec c₀R e')‖)
            (fun e' _ => norm_nonneg _) (Finset.mem_univ e)
        have hpred_ball : rescaledHarmonic c₀R (R k) (x.1 - G.shift e, G.src e) ∈ ball a r := by
          rw [mem_ball, dist_eq_norm]
          have htri : ‖rescaledHarmonic c₀R (R k) (x.1 - G.shift e, G.src e) - a‖ ≤
              ‖rescaledHarmonic c₀R (R k) (x.1 - G.shift e, G.src e) -
                rescaledHarmonic c₀R (R k) x‖ +
              ‖rescaledHarmonic c₀R (R k) x - a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          linarith
        rw [hu_tilde_ball _ hpred_ball]
        exact min_le_right _ _
      have hlap := G.laplacian_le_laplacian_of_eq_of_le (v := fun y => (u_tilde y : ℤ))
        (φ := v_fn k) hx_eq_v hpred_le
      have hvL := hv_lap k x
      rw [threshold] at hvL
      rw [hpm, zero_add]
      exact hlap.trans hvL
  -- Step 8: Least action gives `u k ≤ u_tilde`, contradicting `u_tilde (k_site k, i₀) < u k (...)`.
  have hle : u k ≤ u_tilde := (hu k).le_of_laplacian_le hb hstab
  have hcenter_ball : rescaledHarmonic c₀R (R k) (k_site k, i₀) ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]
    change ‖Xk - a‖ < r
    linarith
  have hcenter_le : (u k (k_site k, i₀) : ℤ) ≤ (u_tilde (k_site k, i₀) : ℤ) := by
    exact_mod_cast hle (k_site k, i₀)
  have hcenter_min := hu_tilde_ball (k_site k, i₀) hcenter_ball
  have hcenter_lt : (u_tilde (k_site k, i₀) : ℤ) ≤ (u k (k_site k, i₀) : ℤ) - 1 := by
    rw [hcenter_min, hv_center k]
    exact min_le_right _ _
  omega

/-! ### 4. Conclusion (Proposition 6.3) -/

/-- **Proposition 6.3.** Every limit `U` of rescaled odometers satisfies the quadratic tests
(condition (ii) of Theorem 1.1(c)): at every `X ≠ 0`, any quadratic polynomial with symmetric
Hessian touching `U` from below has Hessian in `Γ_G`, and if `U X > 0`, any touching `U` from
above has Hessian outside `symInterior Γ_G`. -/
theorem satisfiesQuadraticTests_of_tendstoUniformlyOn (G : PeriodicGraph d F A)
    (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift) (hd : 2 ≤ d)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {u : ℕ → Site d × F → ℕ} (hu : ∀ k, G.IsOdometer (0, i₀) (n k) (u k))
    {U : Space d → ℝ} (hUc : ContinuousOn U {X | X ≠ 0})
    (hconv : ∀ ε > 0, ∀ i : F,
      TendstoUniformlyOn (fun k X => rescaledOdometer (u k) (rootScale d (n k)) i X) U atTop
        {X | ε ≤ ‖X‖}) :
    SatisfiesQuadraticTests (G.gammaSet c) U :=
  fun _ ha _ _ _ hS =>
    ⟨G.mem_gammaSet_of_touchesBelow hc hb hd_drift hd hh hn hu hUc hconv ha hS,
     fun hUa => G.notMem_symInterior_gammaSet_of_touchesAbove hc hb hd_drift hd hh hn hu hUc hconv
       ha hUa hS⟩

end PeriodicGraph

end RandomSandpile
