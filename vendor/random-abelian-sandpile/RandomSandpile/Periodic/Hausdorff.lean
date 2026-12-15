/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Hausdorff.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Confinement
import RandomSandpile.Periodic.LimitTests


open SandpileBall

/-!
# Hausdorff convergence of the toppled sets (Theorem 1.1(b))

Let `G` be a connected, balanced, zero-drift `ℤ^d`-periodic directed multigraph (`d ≥ 2`) with
finite nonempty set of types `F`, a harmonic offset `c`, and source `o = (0, i₀)`. For each `n`,
let `u n` be the odometer of `n δ_o`, `R n = rootScale d n = n^{1/d}`, and let `U : Space d → ℝ`
be the limit odometer with `0 ∈ K := closure {X ≠ 0 : U X > 0}`.

Assuming confinement and the uniform convergence (a) of `rescaledOdometer (u n) (R n) i` to `U`
off neighborhoods of `0`, this file proves Theorem 1.1(b) of the note on periodic digraphs:

1. **Uniform approximation of `K` by rescaled toppled sets.** The source `o` topples for
   `n ≥ D_{i₀}` (`IsOdometer.pos_source_of_outDeg_le`); confinement and (a) show that `K` is
   compact (`isCompact_closure_pos_of_confinement`), and every point of `K` lies within `δ` of the
   rescaled toppled set for all large `n`, uniformly (`eventually_exists_toppled_dist_lt`).
2. **No accumulation of toppled vertices outside `K`.** By quadratic growth (Lemma 3.3,
   `exists_quadratic_growth`) at radius `r = ε R` and uniform convergence (a), every toppled vertex
   has rescaled cell within `δ` of `K` for all large `n`
   (`eventually_forall_toppled_exists_mem_closure_dist_lt`).
3. **Hausdorff convergence of the rescaled toppled sets.** Combining items 1 and 2 yields
   `Metric.hausdorffEDist (rescaledCell (rootScale d n) '' {x | 0 < u n x}) K → 0`
   (`tendsto_hausdorffEDist_toppled`, first clause of Theorem 1.1(b)).
4. **Hausdorff convergence of the rescaled height supports.** By the last-toppling lemma
   (Lemma 3.1, `IsOdometer.exists_closed_walk_vertex_pos`) and
   `eq_source_or_exists_arrow_of_heights_pos`, the rescaled supports of `u n` and `heights` lie
   within `O(1 / R n)` in Hausdorff distance (`hausdorffEDist_toppled_heights_le`,
   `tendsto_hausdorffEDist_toppled_heights`), yielding
   `Metric.hausdorffEDist (rescaledCell (rootScale d n) '' {x | 0 < G.heights (0, i₀) n (u n) x}) K → 0`
   (`tendsto_hausdorffEDist_heights`, second clause of Theorem 1.1(b)).
-/

namespace RandomSandpile

namespace PeriodicGraph

open Filter Topology Metric Set
open scoped ENNReal

variable {d : ℕ} {F A : Type*} [Fintype F] [DecidableEq F] [Fintype A]

/-! ### 1. Origin toppling, compactness of `K`, and uniform approximation of `K` -/

section Item1

omit [Fintype F] in
/-- For a balanced periodic graph, the source `o` topples whenever `n ≥ D_{o.2}`
(Theorem 1.1(b)). -/
theorem IsOdometer.pos_source_of_outDeg_le {G : PeriodicGraph d F A} (hb : G.IsBalanced)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    (hn : G.outDeg o.2 ≤ n) : 0 < u o := by
  by_contra h0
  have hu0 : u o = 0 := by omega
  have hlap : 0 ≤ G.laplacian (fun x => (u x : ℤ)) o :=
    G.laplacian_apply_nonneg_of_eq_zero (fun x => Int.natCast_nonneg (u x)) (by simp [hu0])
  have hlt : G.heights o n u o < (G.outDeg o.2 : ℤ) := hu.heights_lt_outDeg hb o
  have hdef : G.heights o n u o = (n : ℤ) + G.laplacian (fun x => (u x : ℤ)) o := by
    simp [heights, pointMass]
  omega

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- If `U X → ∞` as `X → 0` (`X ≠ 0`) in dimension `d ≥ 1`, then
`0 ∈ closure {X ≠ 0 : U X > 0}` (Theorem 1.1(b)). -/
theorem zero_mem_closure_pos_of_tendsto_atTop (hd : 0 < d) {U : Space d → ℝ}
    (hU : Tendsto U (𝓝[≠] (0 : Space d)) atTop) :
    (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨r, hr_pos, hr⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hU.eventually_gt_atTop 0))
  let δ : ℝ := min ε r / 2
  have hδ_pos : 0 < δ := by positivity
  let e : Space d := WithLp.toLp 2 (fun j : Fin d => if j = ⟨0, hd⟩ then δ else 0)
  have he_sq : ‖e‖ ^ 2 = δ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ j : Fin d, ‖e j‖ ^ 2 = ‖δ‖ ^ 2 := by
      rw [Finset.sum_eq_single ⟨0, hd⟩]
      · simp [e]
      · intro j _ hj
        simp [e, hj]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.norm_eq_abs, sq_abs]
  have he_norm : ‖e‖ = δ := by
    have h := congrArg Real.sqrt he_sq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hδ_pos.le] at h
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he_norm
    linarith
  have he_lt_r : dist e 0 < r := by
    rw [dist_zero_right, he_norm]
    exact lt_of_lt_of_le (half_lt_self (lt_min hε hr_pos)) (min_le_right ε r)
  have he_lt_ε : dist (0 : Space d) e < ε := by
    rw [dist_zero_left, he_norm]
    exact lt_of_lt_of_le (half_lt_self (lt_min hε hr_pos)) (min_le_left ε r)
  exact ⟨e, ⟨he_ne, hr he_lt_r he_ne⟩, he_lt_ε⟩

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- Confinement and uniform convergence (a) imply that the limit `U` vanishes outside the closed
ball of radius `max C 0` (Theorem 1.1(b)). -/
theorem eq_zero_of_confinement_of_tendstoUniformlyOn (hd : 0 < d) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ} {C : ℝ}
    (hconf : ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
      u n x = 0)
    (hunif : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i₀ X) U atTop
        {X | ε ≤ ‖X‖})
    {X : Space d} (hX : max C 0 < ‖X‖) : U X = 0 := by
  have hX_pos : 0 < ‖X‖ := lt_of_le_of_lt (le_max_right C 0) hX
  have hC_lt : C < ‖X‖ := lt_of_le_of_lt (le_max_left C 0) hX
  have hlim : Tendsto (fun n => rescaledOdometer (u n) (rootScale d n) i₀ X) atTop (𝓝 (U X)) :=
    (hunif ‖X‖ hX_pos).tendsto_at (le_rfl : ‖X‖ ≤ ‖X‖)
  have hR_top : Tendsto (fun n => rootScale d n) atTop atTop := tendsto_rootScale hd tendsto_id
  have hmul_top : Tendsto (fun n => (‖X‖ - C) * rootScale d n) atTop atTop :=
    Tendsto.const_mul_atTop (sub_pos.2 hC_lt) hR_top
  have hzero : ∀ᶠ n in atTop, rescaledOdometer (u n) (rootScale d n) i₀ X = 0 := by
    filter_upwards [eventually_ge_atTop 1, hmul_top.eventually_gt_atTop (√(d : ℝ) / 2)] with
      n hn hbig
    have hR_pos : 0 < rootScale d n := rootScale_pos hn
    have hnear := norm_toEuclidean_nearestSite_sub_le (rootScale d n • X)
    have htri : ‖rootScale d n • X‖ ≤
        ‖toEuclidean (nearestSite (rootScale d n • X)) - rootScale d n • X‖ +
          ‖toEuclidean (nearestSite (rootScale d n • X))‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (rootScale d n • X - toEuclidean (nearestSite (rootScale d n • X)))
          (toEuclidean (nearestSite (rootScale d n • X))) |>.trans_eq (by
            rw [norm_sub_rev])
    have hsmul : ‖rootScale d n • X‖ = rootScale d n * ‖X‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR_pos]
    have hgt : C * rootScale d n < ‖toEuclidean (nearestSite (rootScale d n • X))‖ := by
      nlinarith
    have hu0 : u n (nearestSite (rootScale d n • X), i₀) = 0 :=
      hconf n hn (nearestSite (rootScale d n • X), i₀) hgt
    simp [rescaledOdometer, hu0]
  have hlim0 : Tendsto (fun n => rescaledOdometer (u n) (rootScale d n) i₀ X) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
  exact tendsto_nhds_unique hlim hlim0

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- Confinement and uniform convergence (a) imply that `K = closure {X ≠ 0 : U X > 0}` is compact
(Theorem 1.1(b)). -/
theorem isCompact_closure_pos_of_confinement (hd : 0 < d) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ} {C : ℝ}
    (hconf : ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
      u n x = 0)
    (hunif : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i₀ X) U atTop
        {X | ε ≤ ‖X‖}) :
    IsCompact (closure {X : Space d | X ≠ 0 ∧ 0 < U X}) := by
  have hsub : {X : Space d | X ≠ 0 ∧ 0 < U X} ⊆ closedBall (0 : Space d) (max C 0) := by
    intro X hX
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have h0 := eq_zero_of_confinement_of_tendstoUniformlyOn hd hconf hunif hgt
    linarith [hX.2]
  exact (isCompact_closedBall (0 : Space d) (max C 0)).of_isClosed_subset isClosed_closure
    (closure_minimal hsub isClosed_closedBall)

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- **Theorem 1.1(b), inclusion of `K` in neighborhoods of the rescaled toppled set.** Under
confinement and uniform convergence (a), for every `δ > 0` and all sufficiently large `n`, every
point of `K = closure {X ≠ 0 : U X > 0}` is within distance `δ` of the rescaled toppled set. -/
theorem eventually_exists_toppled_dist_lt (hd : 0 < d) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ} {C : ℝ}
    (hconf : ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
      u n x = 0)
    (hunif : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i₀ X) U atTop
        {X | ε ≤ ‖X‖})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ Y ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X},
      ∃ x : Site d × F, 0 < u n x ∧ dist Y (rescaledCell (rootScale d n) x) < δ := by
  let K : Set (Space d) := closure {X : Space d | X ≠ 0 ∧ 0 < U X}
  have hK_cpt : IsCompact K := isCompact_closure_pos_of_confinement hd hconf hunif
  have hcov : K ⊆ ⋃ z ∈ {X : Space d | X ≠ 0 ∧ 0 < U X}, ball z (δ / 2) := by
    intro Y hY
    obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.1 hY (δ / 2) (half_pos hδ)
    exact mem_biUnion hz (mem_ball.2 hdist)
  obtain ⟨b, hb_sub, hb_fin, hb_cov⟩ :=
    hK_cpt.elim_finite_subcover_image (fun _ _ => isOpen_ball) hcov
  have hR_top : Tendsto (fun n => rootScale d n) atTop atTop := tendsto_rootScale hd tendsto_id
  have herr_lim : Tendsto (fun n => √(d : ℝ) / (2 * rootScale d n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (√(d : ℝ) / 2) * (rootScale d n)⁻¹) atTop (𝓝 ((√(d : ℝ) / 2) * 0)) :=
      (tendsto_inv_atTop_zero.comp hR_top).const_mul (√(d : ℝ) / 2)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h1
  have hpt : ∀ z ∈ hb_fin.toFinset,
      ∀ᶠ n in atTop, 0 < u n (nearestSite (rootScale d n • z), i₀) ∧
        dist z (rescaledCell (rootScale d n) (nearestSite (rootScale d n • z), i₀)) < δ / 2 := by
    intro z hz
    have hz_mem : z ∈ {X : Space d | X ≠ 0 ∧ 0 < U X} := hb_sub (hb_fin.mem_toFinset.1 hz)
    have hz_norm : 0 < ‖z‖ := norm_pos_iff.2 hz_mem.1
    have hlim : Tendsto (fun n => rescaledOdometer (u n) (rootScale d n) i₀ z) atTop (𝓝 (U z)) :=
      (hunif ‖z‖ hz_norm).tendsto_at (le_rfl : ‖z‖ ≤ ‖z‖)
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Ioi_mem_nhds hz_mem.2),
      herr_lim.eventually (Iio_mem_nhds (half_pos hδ))] with n hn hpos herr
    have hR_pos : 0 < rootScale d n := rootScale_pos hn
    refine ⟨?_, ?_⟩
    · have hdiv : 0 < (u n (nearestSite (rootScale d n • z), i₀) : ℝ) / rootScale d n ^ 2 := hpos
      have hcast : (0 : ℝ) < (u n (nearestSite (rootScale d n • z), i₀) : ℝ) :=
        (div_pos_iff_of_pos_right (pow_pos hR_pos 2)).1 hdiv
      exact Nat.cast_pos.1 hcast
    · rw [dist_comm, dist_eq_norm]
      exact (norm_rescaledCell_nearestSite_sub_le hR_pos z i₀).trans_lt herr
  filter_upwards [(Filter.eventually_all_finset hb_fin.toFinset).2 hpt] with n hn Y hY
  obtain ⟨z, hz_b, hYz⟩ := mem_iUnion₂.1 (hb_cov hY)
  have hz_fin : z ∈ hb_fin.toFinset := hb_fin.mem_toFinset.2 hz_b
  obtain ⟨hu_pos, hzx⟩ := hn z hz_fin
  refine ⟨(nearestSite (rootScale d n • z), i₀), hu_pos, ?_⟩
  have hYz' : dist Y z < δ / 2 := mem_ball.1 hYz
  calc dist Y (rescaledCell (rootScale d n) (nearestSite (rootScale d n • z), i₀))
      ≤ dist Y z + dist z (rescaledCell (rootScale d n) (nearestSite (rootScale d n • z), i₀)) :=
        dist_triangle _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add hYz' hzx
    _ = δ := add_halves δ

end Item1

/-! ### 2. No accumulation of toppled vertices outside `K` (Lemma 3.3) -/

section Item2

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- Uniform convergence (a) of the nonnegative rescaled odometers implies `U X ≥ 0` for all
`X ≠ 0` (Theorem 1.1(b)). -/
theorem nonneg_of_tendstoUniformlyOn_rescaledOdometer {i₀ : F}
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i₀ X) U atTop
        {X | ε ≤ ‖X‖})
    {X : Space d} (hX : X ≠ 0) : 0 ≤ U X := by
  have hlim : Tendsto (fun n => rescaledOdometer (u n) (rootScale d n) i₀ X) atTop (𝓝 (U X)) :=
    (hunif ‖X‖ (norm_pos_iff.2 hX)).tendsto_at (le_rfl : ‖X‖ ≤ ‖X‖)
  exact ge_of_tendsto' hlim fun n => div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- If `0 ∈ K = closure {X ≠ 0 : U X > 0}` and `U` is the limit of rescaled odometers off `0`,
then `U` vanishes outside `K` (Theorem 1.1(b)). -/
theorem eq_zero_of_notMem_closure_pos {i₀ : F}
    {u : ℕ → Site d × F → ℕ} {U : Space d → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε →
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i₀ X) U atTop
        {X | ε ≤ ‖X‖})
    (h0K : (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X})
    {X : Space d} (hX : X ∉ closure {X : Space d | X ≠ 0 ∧ 0 < U X}) : U X = 0 := by
  have hX_ne : X ≠ 0 := fun h0 => hX (h0 ▸ h0K)
  have hnn : 0 ≤ U X := nonneg_of_tendstoUniformlyOn_rescaledOdometer hunif hX_ne
  have hnpos : ¬ (0 < U X) := fun hpos => hX (subset_closure ⟨hX_ne, hpos⟩)
  linarith

/-- **Theorem 1.1(b), no toppled vertices accumulate outside `K`.** By quadratic growth
(Lemma 3.3, `exists_quadratic_growth`) with `r = (δ / 4) R` and uniform convergence (a), for every
`δ > 0` and all sufficiently large `n`, every toppled vertex has rescaled cell within distance `δ`
of `K = closure {X ≠ 0 : U X > 0}`. -/
theorem eventually_forall_toppled_exists_mem_closure_dist_lt {G : PeriodicGraph d F A}
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} (hu : ∀ n, G.IsOdometer (0, i₀) n (u n))
    {U : Space d → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ i : F,
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i X) U atTop
        {X | ε ≤ ‖X‖})
    (h0K : (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X})
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ x : Site d × F, 0 < u n x →
      ∃ Y ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X},
        dist (rescaledCell (rootScale d n) x) Y < δ := by
  have : Nonempty F := ⟨i₀⟩
  let K : Set (Space d) := closure {X : Space d | X ≠ 0 ∧ 0 < U X}
  obtain ⟨κ, J, hκ_pos, hJ_pos, hgrowth⟩ :=
    G.exists_quadratic_growth hc hb hd_drift (by omega) hh
  have hcell_harm : ∀ x y : Site d × F,
      ‖toEuclidean y.1 - toEuclidean x.1‖ ≤
        ‖harmonicPoint c y - harmonicPoint c x‖ + 2 * offsetBound c := by
    intro x y
    have hdiff : toEuclidean y.1 - toEuclidean x.1 =
        (harmonicPoint c y - harmonicPoint c x) -
          (harmonicPos c y - toEuclidean y.1) +
          (harmonicPos c x - toEuclidean x.1) := by
      ext j
      simp [harmonicPoint, harmonicPos]
    rw [hdiff]
    have h1 := norm_add_le
      ((harmonicPoint c y - harmonicPoint c x) - (harmonicPos c y - toEuclidean y.1))
      (harmonicPos c x - toEuclidean x.1)
    have h2 := norm_sub_le
      (harmonicPoint c y - harmonicPoint c x) (harmonicPos c y - toEuclidean y.1)
    linarith [norm_harmonicPos_sub_toEuclidean_le c y, norm_harmonicPos_sub_toEuclidean_le c x]
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  have hR_top : Tendsto (fun n => rootScale d n) atTop atTop :=
    tendsto_rootScale (by omega) tendsto_id
  have hεR_top : Tendsto (fun n => ε * rootScale d n) atTop atTop :=
    Tendsto.const_mul_atTop hε_pos hR_top
  have hunif_all : ∀ᶠ n in atTop, ∀ i : F, ∀ Y : Space d, δ / 2 ≤ ‖Y‖ →
      dist (U Y) (rescaledOdometer (u n) (rootScale d n) i Y) < κ * ε ^ 2 := by
    rw [Filter.eventually_all]
    intro i
    exact Metric.tendstoUniformlyOn_iff.1 (hunif (δ / 2) (half_pos hδ) i) (κ * ε ^ 2)
      (by positivity)
  filter_upwards [eventually_ge_atTop 1,
    hεR_top.eventually_gt_atTop (J + 2 * offsetBound c), hunif_all] with n hn hbig hclose
  intro x hux
  set R : ℝ := rootScale d n
  have hR_pos : 0 < R := rootScale_pos hn
  by_contra hfar
  push Not at hfar
  -- Since `0 ∈ K`, `‖k(x) / R‖ ≥ δ`, so `‖h(x) - h(o)‖ > ε R + J`.
  have hX0 : δ ≤ ‖rescaledCell R x‖ := by
    simpa [dist_zero_right] using hfar 0 h0K
  have hkx_ge : δ * R ≤ ‖toEuclidean x.1‖ := by
    have hnorm : ‖rescaledCell R x‖ = R⁻¹ * ‖toEuclidean x.1‖ := by
      rw [rescaledCell, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR_pos)]
    rw [hnorm] at hX0
    have h1 := mul_le_mul_of_nonneg_right hX0 hR_pos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hR_pos.ne'] at h1
  have hxo : ε * R + J < ‖harmonicPoint c x - harmonicPoint c (0, i₀)‖ := by
    have h1 := hcell_harm (0, i₀) x
    simp only [toEuclidean_zero, sub_zero] at h1
    have hεR_pos : 0 < ε * R := mul_pos hε_pos hR_pos
    have hδ_eq : δ * R = 4 * (ε * R) := by dsimp [ε]; ring
    linarith
  -- Apply Lemma 3.3 (`exists_quadratic_growth`) at radius `r = ε R`.
  obtain ⟨y, _, hy_dist, hy_u⟩ := hgrowth (hu n) hux (mul_pos hε_pos hR_pos) hxo
  have huy_ge : κ * ε ^ 2 ≤ rescaledOdometer (u n) R y.2 (rescaledCell R y) := by
    rw [rescaledOdometer_rescaledCell hR_pos]
    have hux_nn : (0 : ℝ) ≤ (u n x : ℝ) := Nat.cast_nonneg _
    have h1 : κ * ε ^ 2 * R ^ 2 ≤ (u n y : ℝ) := by
      have hsq : κ * (ε * R) ^ 2 = κ * ε ^ 2 * R ^ 2 := by ring
      linarith
    exact (le_div_iff₀ (pow_pos hR_pos 2)).2 h1
  -- The rescaled cell of `y` lies within `δ / 2` of that of `x`, hence outside `K` and with
  -- `‖k(y) / R‖ ≥ δ / 2`.
  have hdist_xy : dist (rescaledCell R x) (rescaledCell R y) < δ / 2 := by
    rw [dist_comm, dist_eq_norm]
    have hsub : rescaledCell R y - rescaledCell R x =
        R⁻¹ • (toEuclidean y.1 - toEuclidean x.1) := by
      simp [rescaledCell, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR_pos), inv_mul_eq_div,
      div_lt_iff₀ hR_pos]
    have h1 := hcell_harm x y
    have hδ2 : δ / 2 * R = 2 * (ε * R) := by dsimp [ε]; ring
    linarith
  have hY_far : ∀ Z ∈ K, δ / 2 < dist (rescaledCell R y) Z := by
    intro Z hZ
    have htri := dist_triangle (rescaledCell R x) (rescaledCell R y) Z
    have hxZ := hfar Z hZ
    linarith
  have hY_notK : rescaledCell R y ∉ K := by
    intro hmem
    have h0 := hY_far (rescaledCell R y) hmem
    rw [dist_self] at h0
    linarith
  have hY_norm : δ / 2 ≤ ‖rescaledCell R y‖ := by
    have h0 := hY_far 0 h0K
    rw [dist_zero_right] at h0
    exact h0.le
  have hUY : U (rescaledCell R y) = 0 :=
    eq_zero_of_notMem_closure_pos (fun ε' hε' => hunif ε' hε' i₀) h0K hY_notK
  have hbad := hclose y.2 (rescaledCell R y) hY_norm
  rw [hUY, Real.dist_eq, zero_sub, abs_neg] at hbad
  linarith [le_abs_self (rescaledOdometer (u n) R y.2 (rescaledCell R y))]

end Item2

/-! ### 3. Hausdorff convergence of the rescaled toppled sets (Theorem 1.1(b)) -/

section Item3

omit [Fintype F] [DecidableEq F] [Fintype A] in
/-- If every point of `s` is within distance `δ` of `t` and every point of `t` is within distance
`δ` of `s`, then `Metric.hausdorffEDist s t ≤ ENNReal.ofReal δ`. -/
theorem hausdorffEDist_le_ofReal_of_forall_dist_le {s t : Set (Space d)} {δ : ℝ}
    (hs : ∀ X ∈ s, ∃ Y ∈ t, dist X Y ≤ δ)
    (ht : ∀ Y ∈ t, ∃ X ∈ s, dist Y X ≤ δ) :
    Metric.hausdorffEDist s t ≤ ENNReal.ofReal δ := by
  refine Metric.hausdorffEDist_le_of_infEDist ?_ ?_
  · intro X hX
    obtain ⟨Y, hY, hdist⟩ := hs X hX
    exact (Metric.infEDist_le_edist_of_mem hY).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)
  · intro Y hY
    obtain ⟨X, hX, hdist⟩ := ht Y hY
    exact (Metric.infEDist_le_edist_of_mem hX).trans
      (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist)

/-- **Theorem 1.1(b), Hausdorff convergence of the rescaled toppled sets.** Assuming confinement,
uniform convergence (a) of the rescaled odometers to `U` off neighborhoods of `0`, and
`0 ∈ closure {X ≠ 0 : U X > 0}`, the rescaled toppled sets converge in Hausdorff distance to
`closure {X ≠ 0 : U X > 0}`. -/
theorem tendsto_hausdorffEDist_toppled {G : PeriodicGraph d F A}
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} (hu : ∀ n, G.IsOdometer (0, i₀) n (u n))
    {U : Space d → ℝ}
    (hconf : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F,
      C * rootScale d n < ‖toEuclidean x.1‖ → u n x = 0)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ i : F,
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i X) U atTop
        {X | ε ≤ ‖X‖})
    (h0K : (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X}) :
    Tendsto (fun n => Metric.hausdorffEDist
        (rescaledCell (rootScale d n) '' {x | 0 < u n x}) (closure {X | X ≠ 0 ∧ 0 < U X}))
      atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hconf
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  let r : ℝ≥0∞ := min ε 1
  have hr_pos : 0 < r := lt_min hε zero_lt_one
  have hr_ne_top : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right ε 1)
  let δ : ℝ := r.toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hr_pos.ne' hr_ne_top
  have hδ_le : ENNReal.ofReal δ ≤ ε := (ENNReal.ofReal_toReal hr_ne_top).le.trans (min_le_left ε 1)
  have h1 := eventually_exists_toppled_dist_lt (by omega) hC (fun ε' hε' => hunif ε' hε' i₀) hδ_pos
  have h2 := eventually_forall_toppled_exists_mem_closure_dist_lt hd hc hb hd_drift hh hu hunif
    h0K hδ_pos
  filter_upwards [h1, h2] with n hn1 hn2
  refine (hausdorffEDist_le_ofReal_of_forall_dist_le ?_ ?_).trans hδ_le
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Y, hYK, hdist⟩ := hn2 x hx
    exact ⟨Y, hYK, hdist.le⟩
  · intro Y hYK
    obtain ⟨x, hx, hdist⟩ := hn1 Y hYK
    exact ⟨rescaledCell (rootScale d n) x, ⟨x, hx, rfl⟩, hdist.le⟩

end Item3

/-! ### 4. Hausdorff distance between rescaled supports of `u` and `heights` (Lemma 3.1) -/

section Item4

omit [Fintype F] [DecidableEq F] in
/-- A bound on the Euclidean cell displacement of any single arrow of `G`. -/
noncomputable def shiftBound (G : PeriodicGraph d F A) : ℝ :=
  ∑ a : A, ‖toEuclidean (G.shift a)‖

omit [Fintype F] [DecidableEq F] in
theorem shiftBound_nonneg (G : PeriodicGraph d F A) : 0 ≤ G.shiftBound :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

omit [Fintype F] [DecidableEq F] in
/-- Along any single arrow `x → y`, the Euclidean cell displacement is at most `G.shiftBound`. -/
theorem norm_toEuclidean_sub_le_of_arrow {G : PeriodicGraph d F A} {x y : Site d × F}
    (h : G.Arrow x y) : ‖toEuclidean y.1 - toEuclidean x.1‖ ≤ G.shiftBound := by
  obtain ⟨a, _, _, hshift⟩ := h
  have hsub : toEuclidean y.1 - toEuclidean x.1 = toEuclidean (G.shift a) := by
    rw [hshift, toEuclidean_add, add_sub_cancel_left]
  rw [hsub]
  exact Finset.single_le_sum (f := fun b => ‖toEuclidean (G.shift b)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ a)

omit [Fintype F] [DecidableEq F] in
/-- Along a directed walk of length `j` from `x` to `y`, the Euclidean cell displacement is at most
`j * G.shiftBound`. -/
theorem norm_toEuclidean_sub_le_of_arrowWalk {G : PeriodicGraph d F A} {j : ℕ}
    {x y : Site d × F} (h : G.ArrowWalk j x y) :
    ‖toEuclidean y.1 - toEuclidean x.1‖ ≤ (j : ℝ) * G.shiftBound := by
  induction j generalizing x with
  | zero =>
    obtain rfl : x = y := h
    simp
  | succ j ih =>
    obtain ⟨z, hxz, hzy⟩ := h
    have h1 := norm_toEuclidean_sub_le_of_arrow hxz
    have h2 := ih hzy
    have htri : ‖toEuclidean y.1 - toEuclidean x.1‖ ≤
        ‖toEuclidean y.1 - toEuclidean z.1‖ + ‖toEuclidean z.1 - toEuclidean x.1‖ := by
      simpa [sub_add_sub_cancel] using
        norm_add_le (toEuclidean y.1 - toEuclidean z.1) (toEuclidean z.1 - toEuclidean x.1)
    push_cast
    linarith

omit [Fintype F] in
/-- **Theorem 1.1(b), `O(1/R)` Hausdorff bound between toppled and height supports.** By
Lemma 3.1 (`IsOdometer.exists_closed_walk_vertex_pos`), every toppled vertex is within `card A`
arrows of a vertex with positive final height; conversely, by
`eq_source_or_exists_arrow_of_heights_pos`, every vertex with positive final height is either the
source `o` (which topples when `n ≥ D_{o.2}`) or an out-neighbor of a toppled vertex. -/
theorem hausdorffEDist_toppled_heights_le {G : PeriodicGraph d F A}
    (hd : 0 < d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} (hu : G.IsOdometer o n u)
    (hn : G.outDeg o.2 ≤ n) {R : ℝ} (hR : 0 < R) :
    Metric.hausdorffEDist
        (rescaledCell R '' {x | 0 < u x})
        (rescaledCell R '' {x | 0 < G.heights o n u x}) ≤
      ENNReal.ofReal (((Fintype.card A : ℝ) * G.shiftBound) / R) := by
  have : Nonempty A := nonempty_arrow_of_pos hc hd
  have hcard_ge : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := A)
  have hbd_nn : 0 ≤ G.shiftBound := G.shiftBound_nonneg
  have hM_le : G.shiftBound ≤ (Fintype.card A : ℝ) * G.shiftBound :=
    le_mul_of_one_le_left hbd_nn hcard_ge
  refine hausdorffEDist_le_ofReal_of_forall_dist_le ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, y, hj, hwalk, -, hy_ge⟩ :=
      hu.exists_closed_walk_vertex_pos hc hb hd_drift (Nat.ne_of_gt hx)
    refine ⟨rescaledCell R y, ⟨y, lt_of_lt_of_le zero_lt_one hy_ge, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : rescaledCell R x - rescaledCell R y =
        R⁻¹ • (toEuclidean x.1 - toEuclidean y.1) := by
      simp [rescaledCell, smul_sub]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), norm_sub_rev,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hR.le
    calc ‖toEuclidean y.1 - toEuclidean x.1‖
        ≤ (j : ℝ) * G.shiftBound := norm_toEuclidean_sub_le_of_arrowWalk hwalk
      _ ≤ (Fintype.card A : ℝ) * G.shiftBound :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj) hbd_nn
  · rintro _ ⟨z, hz, rfl⟩
    rcases G.eq_source_or_exists_arrow_of_heights_pos hz with hzo | ⟨w, hwu, hwz⟩
    · rw [hzo]
      refine ⟨rescaledCell R o, ⟨o, hu.pos_source_of_outDeg_le hb hn, rfl⟩, ?_⟩
      rw [dist_self]
      positivity
    · refine ⟨rescaledCell R w, ⟨w, hwu, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : rescaledCell R z - rescaledCell R w =
          R⁻¹ • (toEuclidean z.1 - toEuclidean w.1) := by
        simp [rescaledCell, smul_sub]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((norm_toEuclidean_sub_le_of_arrow hwz).trans hM_le) hR.le

omit [Fintype F] in
/-- The Hausdorff distance between the rescaled toppled set and the rescaled height support tends
to `0` as `n → ∞` (Theorem 1.1(b), Lemma 3.1). -/
theorem tendsto_hausdorffEDist_toppled_heights {G : PeriodicGraph d F A}
    (hd : 0 < d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {o : Site d × F} {u : ℕ → Site d × F → ℕ} (hu : ∀ n, G.IsOdometer o n (u n)) :
    Tendsto (fun n => Metric.hausdorffEDist
        (rescaledCell (rootScale d n) '' {x | 0 < u n x})
        (rescaledCell (rootScale d n) '' {x | 0 < G.heights o n (u n) x}))
      atTop (𝓝 0) := by
  have hR_top : Tendsto (fun n => rootScale d n) atTop atTop := tendsto_rootScale hd tendsto_id
  have hreal : Tendsto (fun n => ((Fintype.card A : ℝ) * G.shiftBound) / rootScale d n)
      atTop (𝓝 0) := by
    have h1 := (tendsto_inv_atTop_zero.comp hR_top).const_mul ((Fintype.card A : ℝ) * G.shiftBound)
    simpa [div_eq_mul_inv] using h1
  have henn : Tendsto
      (fun n => ENNReal.ofReal (((Fintype.card A : ℝ) * G.shiftBound) / rootScale d n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds henn
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (G.outDeg o.2)] with n hn1 hnD
  exact hausdorffEDist_toppled_heights_le hd hc hb hd_drift (hu n) hnD (rootScale_pos hn1)

/-- **Theorem 1.1(b), Hausdorff convergence of the rescaled height supports.** Combining
`tendsto_hausdorffEDist_toppled` and `tendsto_hausdorffEDist_toppled_heights` (via Lemma 3.1 and
Lemma 3.3) shows that the rescaled support of `G.heights (0, i₀) n (u n)` converges in Hausdorff
distance to `closure {X ≠ 0 : U X > 0}`. -/
theorem tendsto_hausdorffEDist_heights {G : PeriodicGraph d F A}
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {i₀ : F}
    {u : ℕ → Site d × F → ℕ} (hu : ∀ n, G.IsOdometer (0, i₀) n (u n))
    {U : Space d → ℝ}
    (hconf : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F,
      C * rootScale d n < ‖toEuclidean x.1‖ → u n x = 0)
    (hunif : ∀ ε : ℝ, 0 < ε → ∀ i : F,
      TendstoUniformlyOn (fun n X => rescaledOdometer (u n) (rootScale d n) i X) U atTop
        {X | ε ≤ ‖X‖})
    (h0K : (0 : Space d) ∈ closure {X : Space d | X ≠ 0 ∧ 0 < U X}) :
    Tendsto (fun n => Metric.hausdorffEDist
        (rescaledCell (rootScale d n) '' {x | 0 < G.heights (0, i₀) n (u n) x})
        (closure {X | X ≠ 0 ∧ 0 < U X}))
      atTop (𝓝 0) := by
  have h1 := tendsto_hausdorffEDist_toppled hd hc hb hd_drift hh hu hconf hunif h0K
  have h2 := tendsto_hausdorffEDist_toppled_heights (by omega) hc hb hd_drift hu
  have hsum : Tendsto (fun n =>
      Metric.hausdorffEDist
        (rescaledCell (rootScale d n) '' {x | 0 < u n x})
        (rescaledCell (rootScale d n) '' {x | 0 < G.heights (0, i₀) n (u n) x}) +
      Metric.hausdorffEDist
        (rescaledCell (rootScale d n) '' {x | 0 < u n x})
        (closure {X | X ≠ 0 ∧ 0 < U X})) atTop (𝓝 0) := by
    simpa using h2.add h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall fun n => ?_)
  rw [Metric.hausdorffEDist_comm
    (s := rescaledCell (rootScale d n) '' {x | 0 < u n x})
    (t := rescaledCell (rootScale d n) '' {x | 0 < G.heights (0, i₀) n (u n) x})]
  exact Metric.hausdorffEDist_triangle

end Item4

end PeriodicGraph

end RandomSandpile
