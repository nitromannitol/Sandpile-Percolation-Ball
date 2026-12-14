import SandpilePercolationBall.Lifts.LiftCoordinate

/-!
# Differences of harmonic functions across a bond

Section 2.1 of the proof, paragraph "Differences". Fix a center `x` of the infinite cluster `V`
and lifts `L` of the harmonic polynomials of degree at most one at `x` beyond the scale `T₀`
(`IsLift ω x T₀ C 1 L`). For a site `y ∈ V` at distance at most one from `x` (a neighbouring pair
`e = (x, y)`, whether the bond joining them is open or closed), write `D_e h = h x - h y` and
`ξ_e = Φ x - Φ y` for a coordinate lift `Φ` at `x`. Then:

* `|ξ_e| ≤ (1 + 2 C) T₀` (`IsLift.norm_sub_le`);
* `(dif)`: for `h` harmonic on `V ∩ B_s(x)` with `s ≥ T₀`, there is a vector `A` with
  `|A| ≤ C² N_s(h) / s` and `|D_e h - ⟪ξ_e, A⟫| ≤ 2 C (T₀ / s)^{2 - 1/16} N_s(h)`
  (`IsLift.exists_abs_sub_sub_inner_le`), hence
  `|D_e h| ≤ (C² (1 + 2 C) + 2 C) (T₀ / s) N_s(h)` (`IsLift.abs_sub_le_mul_ballSup`).

For `(dif)`, the approximation property `(ad)` of order one gives the lift `Q` of a harmonic
polynomial `P` of degree at most one with `N_{T₀}(h - Q) ≤ C (T₀ / s)^{2 - 1/16} N_s(h)`. The
constant part of `P` lifts to a constant, and its linear part `X ↦ ⟪A, X⟫` lifts to `⟪A, Φ⟫` up
to a constant (`apply_innerPoly`), so that `D_e Q = ⟪ξ_e, A⟫`. Norm equivalence on `B_s` bounds
`A`, and `|D_e (h - Q)| ≤ 2 N_{T₀}(h - Q)` since `x` and `y` lie in `B_{T₀}(x)`. The bound on
`ξ_e` follows from the lift error `C |u| T₀^{1 - 1/8}` of the linear forms `X ↦ ⟪u, X⟫` at the
scale `T₀`.

At a center all of whose scales `s ≥ T₀` are good, the same bounds hold for every coordinate lift
at `x`, with constants depending only on `d`, `a`, `θ`, `C₀` and `Cg`
(`exists_norm_sub_le_of_isCoordinateLift`, `exists_abs_sub_sub_inner_le`).

## Main definitions

* `innerPoly u`: the linear form `X ↦ ⟪u, X⟫` as a homogeneous harmonic polynomial of degree one.

## Main results

* `exists_eq_innerPoly`: every homogeneous harmonic polynomial of degree one is a linear form.
* `apply_innerPoly`: the lift of `X ↦ ⟪u, X⟫` is `⟪u, coordinateLift L₁⟫`.
* `IsLift.norm_sub_le`, `IsLift.exists_abs_sub_sub_inner_le`, `IsLift.abs_sub_le_mul_ballSup`.
* `exists_norm_sub_le_of_isCoordinateLift`, `exists_abs_sub_sub_inner_le`: the same at a center
  with good scales.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Linear polynomials -/

/-- The linear form `X ↦ ⟪u, X⟫`, a homogeneous harmonic polynomial of degree one. -/
noncomputable def innerPoly (u : Space d) : homHarmonicPolys d 1 :=
  ⟨fun X => ⟪u, X⟫_ℝ, harmonicOnNhd_continuousLinearMap (innerSL ℝ u), fun t X => by
    simp [inner_smul_right]⟩

@[simp]
theorem innerPoly_apply (u X : Space d) : (innerPoly u : Space d → ℝ) X = ⟪u, X⟫_ℝ :=
  rfl

theorem polyNorm_innerPoly_le (u : Space d) : polyNorm (innerPoly u : Space d → ℝ) ≤ ‖u‖ :=
  polyNorm_le fun X hX => (abs_real_inner_le_norm u X).trans
    (mul_le_of_le_one_right (norm_nonneg u) hX)

theorem norm_le_polyNorm_innerPoly (u : Space d) :
    ‖u‖ ≤ polyNorm (innerPoly u : Space d → ℝ) := by
  rcases eq_or_ne u 0 with rfl | hu
  · simpa using polyNorm_nonneg _
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hX : ‖‖u‖⁻¹ • u‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu'.ne']
  have hc : Continuous (innerPoly u : Space d → ℝ) := continuous_const.inner continuous_id
  have h := abs_le_polyNorm hc hX
  rw [innerPoly_apply, real_inner_smul_right, real_inner_self_eq_norm_sq] at h
  have h₁ : ‖u‖⁻¹ * ‖u‖ ^ 2 = ‖u‖ := by
    field_simp
  rwa [h₁, abs_of_pos hu'] at h

/-- **Homogeneous harmonic polynomials of degree one are linear forms.** -/
theorem exists_eq_innerPoly (P : homHarmonicPolys d 1) : ∃ u : Space d, P = innerPoly u := by
  refine ⟨(toDual ℝ (Space d)).symm (fderiv ℝ (P : Space d → ℝ) 0),
    Subtype.ext (funext fun X => ?_)⟩
  have h := congrFun (homComponent_self_of_mem_homHarmonicPolys P.2) X
  rw [innerPoly_apply, toDual_symm_apply, ← h]
  simp [homComponent, iteratedFDeriv_one_apply]

/-- **The lift of a linear form.** The lift of `X ↦ ⟪u, X⟫` is `⟪u, Φ⟫`, where `Φ` is the
coordinate lift built from `L₁`. -/
theorem apply_innerPoly (L₁ : homHarmonicPolys d 1 →ₗ[ℝ] (Site d → ℝ)) (u : Space d)
    (z : Site d) : L₁ (innerPoly u) z = ⟪u, coordinateLift L₁ z⟫_ℝ := by
  have h : innerPoly u = ∑ i, u i • coordPoly i := Subtype.ext (funext fun X => by
    simp [PiLp.inner_apply, Finset.sum_apply, mul_comm])
  rw [h, map_sum]
  simp [Finset.sum_apply, PiLp.inner_apply, mul_comm]

/-! ### Differences at a center with lifts of degree one -/

private theorem center_mem_clusterBall {ω : Config d} {x : Site d} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ infiniteCluster ω) : x ∈ clusterBall ω x r :=
  mem_clusterBall.2 ⟨hx, by rwa [dist_self]⟩

private theorem near_mem_clusterBall {ω : Config d} {x y : Site d} {r : ℝ} (hr : 1 < r)
    (hy : y ∈ infiniteCluster ω) (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) :
    y ∈ clusterBall ω x r :=
  mem_clusterBall.2 ⟨hy, hxy.trans_lt hr⟩

namespace IsLift

variable {ω : Config d} {x y : Site d} {T₀ C : ℝ}
  {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- In every direction `u`, the coordinate lift is within `C |u| s^{1 - 1/8}` of the coordinates
on `V ∩ B_s(x)`. -/
theorem abs_inner_coordinateLift_sub_le (hL : IsLift ω x T₀ C 1 L) (u : Space d) {s : ℝ}
    (hs : T₀ ≤ s) {z : Site d} (hz : z ∈ clusterBall ω x s) :
    |⟪u, coordinateLift (L 1) z⟫_ℝ - ⟪u, toEuclidean z - toEuclidean x⟫_ℝ| ≤
      C * ‖u‖ * s ^ ((1 : ℝ) - 1 / 8) := by
  have h := (hL.isHomLift 1 le_rfl).abs_sub_le (innerPoly u) s hs z hz
  rw [apply_innerPoly, innerPoly_apply, Nat.cast_one] at h
  have hs0 : 0 ≤ s := dist_nonneg.trans (mem_clusterBall.1 hz).2.le
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (polyNorm_innerPoly_le u) hL.nonneg) (Real.rpow_nonneg hs0 _))

/-- The increments of a coordinate lift at `x` between sites of the infinite cluster are those of
`coordinateLift (L 1)`. -/
theorem sub_eq_of_isCoordinateLift (hL : IsLift ω x T₀ C 1 L) (hT₀ : 0 < T₀)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω x Φ) {z w : Site d}
    (hz : z ∈ infiniteCluster ω) (hw : w ∈ infiniteCluster ω) :
    Φ z - Φ w = coordinateLift (L 1) z - coordinateLift (L 1) w := by
  obtain ⟨c, hc⟩ := hL.exists_eq_add hT₀ (hL.isCoordinateLift hT₀) hΦ
  rw [hc z hz, hc w hw]
  abel

/-- **The size of `ξ_e`.** For sites `x, y` of the infinite cluster at distance at most one,
`|Φ x - Φ y| ≤ (1 + 2 C) T₀` for every coordinate lift `Φ` at `x`. -/
theorem norm_sub_le (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀) (hx : x ∈ infiniteCluster ω)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω x Φ) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) :
    ‖Φ x - Φ y‖ ≤ (1 + 2 * C) * T₀ := by
  rw [hL.sub_eq_of_isCoordinateLift (by linarith) hΦ hx hy]
  set v := coordinateLift (L 1) x - coordinateLift (L 1) y with hv
  have h₁ := hL.abs_inner_coordinateLift_sub_le v le_rfl
    (center_mem_clusterBall (r := T₀) (by linarith) hx)
  have h₂ := hL.abs_inner_coordinateLift_sub_le v le_rfl (near_mem_clusterBall hT₀ hy hxy)
  rw [sub_self, inner_zero_right, sub_zero] at h₁
  have h₃ : |⟪v, toEuclidean y - toEuclidean x⟫_ℝ| ≤ ‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
      (by rw [← dist_eq_norm]; exact hxy))
  have hT : T₀ ^ ((1 : ℝ) - 1 / 8) ≤ T₀ := by
    calc T₀ ^ ((1 : ℝ) - 1 / 8) ≤ T₀ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT₀.le (by norm_num)
      _ = T₀ := Real.rpow_one T₀
  have hCv : C * ‖v‖ * T₀ ^ ((1 : ℝ) - 1 / 8) ≤ C * ‖v‖ * T₀ :=
    mul_le_mul_of_nonneg_left hT (mul_nonneg hL.nonneg (norm_nonneg _))
  have hv1 : ‖v‖ ≤ ‖v‖ * T₀ := le_mul_of_one_le_right (norm_nonneg _) hT₀.le
  have hvv : ‖v‖ ^ 2 = ⟪v, coordinateLift (L 1) x⟫_ℝ - ⟪v, coordinateLift (L 1) y⟫_ℝ := by
    rw [← inner_sub_right, ← hv, real_inner_self_eq_norm_sq]
  have hkey : ‖v‖ * ‖v‖ ≤ ‖v‖ * ((1 + 2 * C) * T₀) := by
    have := abs_le.1 h₁
    have := abs_le.1 h₂
    have := abs_le.1 h₃
    linarith
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (by linarith [hL.nonneg]) (by linarith)
  · exact le_of_mul_le_mul_left hkey hpos

/-- The lift of a harmonic polynomial of degree at most one is a constant plus `⟪A, Φ⟫`, where `A`
is the coefficient of its linear part and `Φ = coordinateLift (L 1)`. -/
theorem liftOf_one_apply (hL : IsLift ω x T₀ C 1 L) (P : harmonicPolys d 1) {A : Space d}
    (hA : homComponentLinearMap d 1 1 P = innerPoly A) (z : Site d) :
    liftOf L 1 P z =
      homComponent 0 (P : Space d → ℝ) 0 + ⟪A, coordinateLift (L 1) z⟫_ℝ := by
  rw [liftOf_apply, Finset.sum_range_succ, Finset.sum_range_one, hL.zero_eq, hA, apply_innerPoly]
  rfl

/-- **`(dif)`.** Let `h` be harmonic on `V ∩ B_s(x)` with `s ≥ T₀`. There is a vector `A` with
`|A| ≤ C² N_s(h) / s` such that for every site `y` of the infinite cluster at distance at most one
from `x`, `|D_e h - ⟪ξ_e, A⟫| ≤ 2 C (T₀ / s)^{2 - 1/16} N_s(h)`, where `D_e h = h x - h y` and
`ξ_e = Φ x - Φ y` for a coordinate lift `Φ` at `x`. -/
theorem exists_abs_sub_sub_inner_le (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀)
    (hx : x ∈ infiniteCluster ω) {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω x Φ) {s : ℝ}
    (hs : T₀ ≤ s) {h : Site d → ℝ} (hh : ∀ z ∈ clusterBall ω x s, laplacian ω h z = 0) :
    ∃ A : Space d, ‖A‖ ≤ C ^ 2 * ballSup ω x s h / s ∧
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        |h x - h y - ⟪Φ x - Φ y, A⟫_ℝ| ≤
          2 * C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * ballSup ω x s h := by
  obtain ⟨P, hP₁, hP₂⟩ := hL.exists_ballSup_sub_le s hs h hh
  obtain ⟨A, hA⟩ := exists_eq_innerPoly (homComponentLinearMap d 1 1 P)
  have hs0 : 0 < s := by linarith
  refine ⟨A, ?_, fun y hy hxy => ?_⟩
  · have h₁ := hL.sum_pow_mul_polyNorm_le s hs P
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_one] at h₁
    have h₂ : polyNorm (homComponent 1 (P : Space d → ℝ)) =
        polyNorm (innerPoly A : Space d → ℝ) := by
      rw [← hA, coe_homComponentLinearMap]
    have h₃ : 0 ≤ s ^ 0 * polyNorm (homComponent 0 (P : Space d → ℝ)) :=
      mul_nonneg (pow_nonneg hs0.le 0) (polyNorm_nonneg _)
    rw [le_div_iff₀ hs0]
    calc ‖A‖ * s ≤ s * polyNorm (homComponent 1 (P : Space d → ℝ)) := by
          rw [h₂, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_polyNorm_innerPoly A) hs0.le
      _ ≤ C * ballSup ω x s (liftOf L 1 P) := by linarith
      _ ≤ C * (C * ballSup ω x s h) := mul_le_mul_of_nonneg_left hP₂ hL.nonneg
      _ = C ^ 2 * ballSup ω x s h := by ring
  · have hQ : liftOf L 1 P x - liftOf L 1 P y = ⟪Φ x - Φ y, A⟫_ℝ := by
      rw [hL.liftOf_one_apply P hA, hL.liftOf_one_apply P hA,
        hL.sub_eq_of_isCoordinateLift (by linarith) hΦ hx hy, inner_sub_left,
        real_inner_comm A (coordinateLift (L 1) x), real_inner_comm A (coordinateLift (L 1) y)]
      ring
    have hN := hP₁ T₀ le_rfl hs
    have hexp : ((1 : ℕ) : ℝ) + 1 - 1 / 16 = (2 : ℝ) - 1 / 16 := by norm_num
    rw [hexp] at hN
    have h₁ := abs_le_ballSup (h := h - liftOf L 1 P)
      (center_mem_clusterBall (r := T₀) (by linarith) hx)
    have h₂ := abs_le_ballSup (h := h - liftOf L 1 P) (near_mem_clusterBall hT₀ hy hxy)
    simp only [Pi.sub_apply] at h₁ h₂
    have h₃ : h x - h y - ⟪Φ x - Φ y, A⟫_ℝ =
        (h x - liftOf L 1 P x) - (h y - liftOf L 1 P y) := by
      rw [← hQ]
      ring
    rw [h₃]
    calc |(h x - liftOf L 1 P x) - (h y - liftOf L 1 P y)|
        ≤ |h x - liftOf L 1 P x| + |h y - liftOf L 1 P y| := abs_sub _ _
      _ ≤ 2 * ballSup ω x T₀ (h - liftOf L 1 P) := by linarith
      _ ≤ 2 * (C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * ballSup ω x s h) := by linarith
      _ = 2 * C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * ballSup ω x s h := by ring

/-- **Differences of harmonic functions.** Let `h` be harmonic on `V ∩ B_s(x)` with `s ≥ T₀`.
For every site `y` of the infinite cluster at distance at most one from `x`,
`|h x - h y| ≤ (C² (1 + 2 C) + 2 C) (T₀ / s) N_s(h)`. -/
theorem abs_sub_le_mul_ballSup (hL : IsLift ω x T₀ C 1 L) (hT₀ : 1 < T₀)
    (hx : x ∈ infiniteCluster ω) {s : ℝ} (hs : T₀ ≤ s) {h : Site d → ℝ}
    (hh : ∀ z ∈ clusterBall ω x s, laplacian ω h z = 0) (hy : y ∈ infiniteCluster ω)
    (hxy : dist (toEuclidean y) (toEuclidean x) ≤ 1) :
    |h x - h y| ≤ (C ^ 2 * (1 + 2 * C) + 2 * C) * (T₀ / s) * ballSup ω x s h := by
  have hΦ := hL.isCoordinateLift (by linarith)
  obtain ⟨A, hA, hdif⟩ := hL.exists_abs_sub_sub_inner_le hT₀ hx hΦ hs hh
  have h₁ := hdif y hy hxy
  have h₂ := hL.norm_sub_le hT₀ hx hΦ hy hxy
  set Φ := coordinateLift (L 1)
  set N := ballSup ω x s h
  have hs0 : 0 < s := by linarith
  have hN : 0 ≤ N := ballSup_nonneg
  have hC := hL.nonneg
  have hr0 : 0 < T₀ / s := div_pos (by linarith) hs0
  have hr1 : T₀ / s ≤ 1 := (div_le_one hs0).2 hs
  have hrpow : (T₀ / s) ^ ((2 : ℝ) - 1 / 16) ≤ T₀ / s := by
    calc (T₀ / s) ^ ((2 : ℝ) - 1 / 16) ≤ (T₀ / s) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num)
      _ = T₀ / s := Real.rpow_one _
  have h₃ : |⟪Φ x - Φ y, A⟫_ℝ| ≤ C ^ 2 * (1 + 2 * C) * (T₀ / s) * N := by
    calc |⟪Φ x - Φ y, A⟫_ℝ| ≤ ‖Φ x - Φ y‖ * ‖A‖ := abs_real_inner_le_norm _ _
      _ ≤ ((1 + 2 * C) * T₀) * (C ^ 2 * N / s) :=
          mul_le_mul h₂ hA (norm_nonneg _) (by positivity)
      _ = C ^ 2 * (1 + 2 * C) * (T₀ / s) * N := by ring
  have h₄ : 2 * C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * N ≤ 2 * C * (T₀ / s) * N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by linarith)) hN
  calc |h x - h y| ≤ |h x - h y - ⟪Φ x - Φ y, A⟫_ℝ| + |⟪Φ x - Φ y, A⟫_ℝ| := by
        have := abs_add_le (h x - h y - ⟪Φ x - Φ y, A⟫_ℝ) ⟪Φ x - Φ y, A⟫_ℝ
        rwa [sub_add_cancel] at this
    _ ≤ 2 * C * (T₀ / s) * N + C ^ 2 * (1 + 2 * C) * (T₀ / s) * N := by linarith
    _ = (C ^ 2 * (1 + 2 * C) + 2 * C) * (T₀ / s) * N := by ring

end IsLift

/-! ### Differences at a center with good scales -/

/-- Lifts of degree at most one at a center all of whose scales `s ≥ T₀` are good, `T₀ ≥ 2`. -/
theorem exists_isLift_one {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      ∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsLift ω x T₀ C 1 L := by
  obtain ⟨C, T₁, hC, -, hL⟩ := exists_isLift hd ha hθ C₀ Cg 1
  exact ⟨C, max T₁ 2, hC, le_max_right _ _, fun ω g T hg hG x T₀ hT₀ hgood =>
    hL ω g T hg hG x T₀ ((le_max_left _ _).trans hT₀) hgood⟩

/-- **The size of `ξ_e`.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`, `C₀` and
`Cg`, with the following property. Let `g` be the normalized Green function with `(dg)` beyond
the thresholds `T`, and let `x` be a site of the infinite cluster all of whose scales `s ≥ T₀`
are good, with `T₀ ≥ T₁`. Then `|Φ x - Φ y| ≤ C T₀` for every coordinate lift `Φ` at `x` and every
site `y` of the infinite cluster at distance at most one from `x`. -/
theorem exists_norm_sub_le_of_isCoordinateLift {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ →
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        ‖Φ x - Φ y‖ ≤ C * T₀ := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  refine ⟨1 + 2 * C, T₁, by linarith, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx Φ hΦ y hy hxy
  obtain ⟨L, hL⟩ := hL ω g T hg hG x T₀ hT₀ hgood
  exact hL.norm_sub_le (by linarith) hx hΦ hy hxy

/-- **`(dif)` at a center with good scales.** There are `C` and `T₁ ≥ 2`, depending only on `d`,
`a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized Green function
with `(dg)` beyond the thresholds `T`, let `x` be a site of the infinite cluster all of whose
scales `s ≥ T₀` are good, with `T₀ ≥ T₁`, and let `Φ` be a coordinate lift at `x`. For every `h`
harmonic on `V ∩ B_s(x)` with `s ≥ T₀` there is a vector `A` with `|A| ≤ C N_s(h) / s` such that
for every site `y` of the infinite cluster at distance at most one from `x`,
`|D_e h - ⟪ξ_e, A⟫| ≤ C (T₀ / s)^{2 - 1/16} N_s(h)` and `|D_e h| ≤ C (T₀ / s) N_s(h)`, where
`D_e h = h x - h y` and `ξ_e = Φ x - Φ y`. -/
theorem exists_abs_sub_sub_inner_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ Φ : Site d → Space d, IsCoordinateLift ω x Φ →
      ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ z ∈ clusterBall ω x s, laplacian ω h z = 0) →
      ∃ A : Space d, ‖A‖ ≤ C * ballSup ω x s h / s ∧
        ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
          |h x - h y - ⟪Φ x - Φ y, A⟫_ℝ| ≤
            C * (T₀ / s) ^ ((2 : ℝ) - 1 / 16) * ballSup ω x s h ∧
          |h x - h y| ≤ C * (T₀ / s) * ballSup ω x s h := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  have hC₃ : 0 ≤ C ^ 2 * (2 * C) := by positivity
  have hC₁ : C ^ 2 ≤ C ^ 2 * (1 + 2 * C) + 2 * C := by linarith
  have hC₂ : 2 * C ≤ C ^ 2 * (1 + 2 * C) + 2 * C := by linarith [sq_nonneg C]
  refine ⟨C ^ 2 * (1 + 2 * C) + 2 * C, T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx Φ hΦ s hs h hh
  obtain ⟨L, hL⟩ := hL ω g T hg hG x T₀ hT₀ hgood
  have hT₀' : 1 < T₀ := by linarith
  have hs0 : 0 < s := by linarith
  have hN : 0 ≤ ballSup ω x s h := ballSup_nonneg
  obtain ⟨A, hA, hdif⟩ := hL.exists_abs_sub_sub_inner_le hT₀' hx hΦ hs hh
  refine ⟨A, hA.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC₁ hN) hs0.le), fun y hy hxy => ⟨(hdif y hy hxy).trans ?_,
    hL.abs_sub_le_mul_ballSup hT₀' hx hs hh hy hxy⟩⟩
  have hp : 0 ≤ (T₀ / s) ^ ((2 : ℝ) - 1 / 16) :=
    Real.rpow_nonneg (div_nonneg (by linarith) hs0.le) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ hp) hN

end SandpileBall
