import SandpilePercolationBall.Lifts.Differences
import SandpilePercolationBall.Green.Flip
import SandpilePercolationBall.Green.NearSource
import SandpilePercolationBall.Green.MixedKernelGamma

/-!
# The gradient of the Green function at a bond

Let `g` be the Green function of the infinite cluster `V` normalized at infinity by `Γ`, with the
bound `(dg)` beyond the thresholds `T` (`HasGreenAsymptotics`). For a bond `i = (x_i, k)` with
both endpoints `x_i` and `y_i = x_i + e_k` in `V` (open or closed), write
`D_i h = h x_i - h y_i` and `ξ_i = Φ x_i - Φ y_i` for a coordinate lift `Φ`. This file proves the
first half of the estimate `(mixed)` of the manuscript: if all scales `s ≥ T₀` are good at `x_i`,
then for poles `y ∈ V` at distance `|y - x_i| ≥ r / 2`, `r ≥ T₀²`,

  `|D_i g(·, y) - ξ_i · ∇Γ(x_i - y)| ≤ C T₀ r^{1 - d - 1/32}`,

where `ξ_i · ∇Γ(x_i - y) = ⟪ξ_i, y - x_i⟫ / (d ω_d a |y - x_i|^d)`
(`exists_abs_bondDiff_green_sub_le`). The factor `T₀` comes from `(dif)`: differences across a
bond of functions harmonic on `V ∩ B_s(x_i)` cost `T₀ / s` relative to their size.

## Proof

Fix `y` and the scale `s = r^{3/4}`. On `V ∩ B_s(x_i)`, the function `g(·, y)` is harmonic, and by
`(dg)`, the Taylor expansion of `Γ(|y - ·|)` at `x_i` and the lift bound it is within
`C (r^{2 - d - 1/2} + s² / r^d + r^{1 - d} s^{1 - 1/8})` of the affine function
`Γ(|y - x_i|) + ∇Γ · (Φ - Φ x_i)`, which is harmonic on `V`. The difference of the two across
the bond `i` is then bounded by `(dif)`, at the cost `C T₀ / s`
(`abs_sub_sub_inner_le_of_abs_le`, `abs_green_sub_sub_le_of_scale`). The three error terms give
`r^{-1/4}`, `r^{-1/4}` and `r^{-3/32}` relative to `T₀ r^{1-d}`.

## Main results

* `exists_lift_bounds`: the size of `ξ_i`, the lift bound and `(dif)` at a center with good
  scales, with one constant.
* `threshold_le_of_forall_isGoodScale`: good scales at `x` bound the Green thresholds at every
  site.
* `abs_sub_sub_inner_le_of_abs_le`: differences of harmonic functions that are close to an affine
  function of the coordinate lift.
* `abs_green_sub_sub_le_of_scale`: the one-sided estimate at a fixed scale.
* `exists_abs_bondDiff_green_sub_le`: the one-sided estimate.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}


/-! ### The lift bounds at a center with good scales -/

/-- The center of a ball of the infinite cluster lies in it. -/
private theorem self_mem_clusterBall {ω : Config d} {x : Site d} {s : ℝ} (hs : 0 < s)
    (hx : x ∈ infiniteCluster ω) : x ∈ clusterBall ω x s :=
  mem_clusterBall.2 ⟨hx, by rwa [dist_self]⟩

/-- The two endpoints of a bond are at Euclidean distance one. -/
theorem dist_toEuclidean_add_unitVec (x : Site d) (k : Fin d) :
    dist (toEuclidean (x + unitVec k)) (toEuclidean x) = 1 := by
  rw [dist_eq_norm, toEuclidean_add, add_sub_cancel_left, norm_toEuclidean_unitVec]

namespace IsLift

variable {ω : Config d} {x : Site d} {T₀ C : ℝ}
  {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- **The lift bound.** On `V ∩ B_s(x)`, `s ≥ T₀`, the increments of a coordinate lift `Φ` from
the center are within `2 C s^{1 - 1/8}` of those of the identity. -/
theorem norm_sub_sub_sub_le (hL : IsLift ω x T₀ C 1 L) (hT₀ : 0 < T₀)
    (hx : x ∈ infiniteCluster ω) {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω x Φ) {s : ℝ}
    (hs : T₀ ≤ s) {y : Site d} (hy : y ∈ clusterBall ω x s) :
    ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ 2 * C * s ^ ((1 : ℝ) - 1 / 8) := by
  rw [hL.sub_eq_of_isCoordinateLift hT₀ hΦ (mem_clusterBall.1 hy).1 hx]
  obtain ⟨v, hv⟩ : ∃ v : Space d, v = coordinateLift (L 1) y - coordinateLift (L 1) x -
      (toEuclidean y - toEuclidean x) := ⟨_, rfl⟩
  rw [← hv]
  have h₁ := hL.abs_inner_coordinateLift_sub_le v hs hy
  have h₂ := hL.abs_inner_coordinateLift_sub_le v hs (self_mem_clusterBall (by linarith) hx)
  rw [sub_self, inner_zero_right, sub_zero] at h₂
  have hvv : ‖v‖ ^ 2 = ⟪v, coordinateLift (L 1) y⟫_ℝ - ⟪v, coordinateLift (L 1) x⟫_ℝ -
      ⟪v, toEuclidean y - toEuclidean x⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 2 [hv]
    rw [inner_sub_right, inner_sub_right]
  have hkey : ‖v‖ * ‖v‖ ≤ ‖v‖ * (2 * C * s ^ ((1 : ℝ) - 1 / 8)) := by
    have := abs_le.1 h₁
    have := abs_le.1 h₂
    have e₁ : ‖v‖ * ‖v‖ = ‖v‖ ^ 2 := by ring
    have e₂ : ‖v‖ * (2 * C * s ^ ((1 : ℝ) - 1 / 8)) =
        2 * (C * ‖v‖ * s ^ ((1 : ℝ) - 1 / 8)) := by ring
    linarith
  rcases (norm_nonneg v).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (mul_nonneg (by norm_num) hL.nonneg)
      (Real.rpow_nonneg (by linarith) _)
  · exact le_of_mul_le_mul_left hkey hpos

end IsLift

/-- **The lift bounds at a center with good scales.** There are `C` and `T₁ ≥ 2`, depending only
on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized Green
function with `(dg)` beyond the thresholds `T`, and let `x` be a site of the infinite cluster all
of whose scales `s ≥ T₀` are good, with `T₀ ≥ T₁`. For every coordinate lift `Φ` (at any center):
* `|Φ x - Φ y| ≤ C T₀` for every site `y` of the infinite cluster at distance at most one from
  `x`;
* `|Φ y - Φ x - (y - x)| ≤ C s^{1 - 1/8}` on `V ∩ B_s(x)` for `s ≥ T₀`;
* `|h x - h y| ≤ C (T₀ / s) N_s(h)` for `h` harmonic on `V ∩ B_s(x)`, `s ≥ T₀`, and every site `y`
  of the infinite cluster at distance at most one from `x`. -/
theorem exists_lift_bounds {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      (∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        ‖Φ x - Φ y‖ ≤ C * T₀) ∧
      (∀ s, T₀ ≤ s → ∀ y ∈ clusterBall ω x s,
        ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ C * s ^ ((1 : ℝ) - 1 / 8)) ∧
      (∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ w ∈ clusterBall ω x s, laplacian ω h w = 0) →
        ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
          |h x - h y| ≤ C * (T₀ / s) * ballSup ω x s h) := by
  obtain ⟨C, T₁, hC, hT₁, hL⟩ := exists_isLift_one hd ha hθ C₀ Cg
  have hC₁ : 0 ≤ C ^ 2 * (1 + 2 * C) := by positivity
  refine ⟨C ^ 2 * (1 + 2 * C) + 2 * C + (1 + 2 * C), T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx z Φ hΦ
  obtain ⟨L, hL⟩ := hL ω g T hg hG x T₀ hT₀ hgood
  have hΦx : IsCoordinateLift ω x Φ := hΦ.of_center
  have hT₀' : 1 < T₀ := by linarith
  refine ⟨fun y hy hxy => ?_, fun s hs y hy => ?_, fun s hs h hh y hy hxy => ?_⟩
  · refine (hL.norm_sub_le hT₀' hx hΦx hy hxy).trans
      (mul_le_mul_of_nonneg_right ?_ (by linarith))
    linarith
  · refine (hL.norm_sub_sub_sub_le (by linarith) hx hΦx hs hy).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _))
    linarith
  · refine (hL.abs_sub_le_mul_ballSup hT₀' hx hs hh hy hxy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
        (div_nonneg (by linarith) (by linarith))) ballSup_nonneg)
    linarith

/-- **Thresholds seen from a center with good scales.** If all scales `s ≥ T₀` are good at `x`,
then the Green threshold at any site `y` of the infinite cluster is at most
`max T₀ |y - x| / 10`. -/
theorem threshold_le_of_forall_isGoodScale {ω : Config d} {θ C₀ T₀ : ℝ} {T : Site d → ℝ}
    {x : Site d} (hgood : ∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) {y : Site d}
    (hy : y ∈ infiniteCluster ω) :
    T y ≤ max T₀ (dist (toEuclidean y) (toEuclidean x)) / 10 := by
  refine (hgood _ (le_max_left _ _)).2 y hy ?_
  have h₁ := le_max_right T₀ (dist (toEuclidean y) (toEuclidean x))
  have h₂ : 0 ≤ dist (toEuclidean y) (toEuclidean x) := dist_nonneg
  linarith

/-! ### Approximation by affine functions of the coordinate lift -/

/-- **Differences of an approximately affine harmonic function.** Suppose that the differences
across the bond `(x, x')` of functions harmonic on `V ∩ B_s(x)` are bounded by `M N_s`, and that
`h` is harmonic on `V ∩ B_s(x)` and within `N` of `c + ⟪v, Φ - Φ x⟫` there, for a function `Φ`
harmonic on `V`. Then `|h x - h x' - ⟪v, Φ x - Φ x'⟫| ≤ M N`. -/
theorem abs_sub_sub_inner_le_of_abs_le {ω : Config d} {x x' : Site d} {s M N c : ℝ}
    {Φ : Site d → Space d} (hΦ : ∀ w ∈ infiniteCluster ω, laplacian ω Φ w = 0)
    (hdif : ∀ h : Site d → ℝ, (∀ w ∈ clusterBall ω x s, laplacian ω h w = 0) →
      |h x - h x'| ≤ M * ballSup ω x s h)
    (hM : 0 ≤ M) (hN : 0 ≤ N) {h : Site d → ℝ}
    (hh : ∀ w ∈ clusterBall ω x s, laplacian ω h w = 0) (v : Space d)
    (happrox : ∀ w ∈ clusterBall ω x s, |h w - c - ⟪v, Φ w - Φ x⟫_ℝ| ≤ N) :
    |h x - h x' - ⟪v, Φ x - Φ x'⟫_ℝ| ≤ M * N := by
  set H : Site d → ℝ := fun w => h w - c - ⟪v, Φ w - Φ x⟫_ℝ with hH
  have hHarm : ∀ w ∈ clusterBall ω x s, laplacian ω H w = 0 := by
    intro w hw
    have hΦw : laplacian ω (fun z => Φ z - Φ x) w = 0 := by
      rw [laplacian_sub_apply, laplacian_const, hΦ w (mem_clusterBall.1 hw).1, sub_zero]
    have hinner : laplacian ω (fun z => ⟪v, Φ z - Φ x⟫_ℝ) w = 0 := by
      have := map_laplacian (innerSL ℝ v) ω (fun z => Φ z - Φ x) w
      rw [hΦw, map_zero] at this
      simpa using this.symm
    rw [hH, laplacian_sub_apply ω (fun z => h z - c), laplacian_sub_apply, laplacian_const,
      hh w hw, hinner]
    simp
  have h₁ := hdif H hHarm
  have h₂ : ballSup ω x s H ≤ N := ballSup_le hN happrox
  have h₃ : H x - H x' = h x - h x' - ⟪v, Φ x - Φ x'⟫_ℝ := by
    simp only [hH, sub_self, inner_zero_right]
    rw [show Φ x - Φ x' = -(Φ x' - Φ x) by abel, inner_neg_right]
    ring
  rw [← h₃]
  exact h₁.trans (mul_le_mul_of_nonneg_left h₂ hM)
/-! ### The gradient of the Green function in the first variable -/

/-- **The one-sided estimate at a fixed scale.** Let `y` be a site of the infinite cluster at
distance `ρ = |y - x|` from `x`, with Green threshold `T(y) ≤ ρ / 2`, and let `0 < s ≤ ρ / 4`.
Suppose that the differences across the bond `(x, x')` of functions harmonic on `V ∩ B_s(x)` are
bounded by `M N_s`, and that the coordinate lift `Φ` satisfies the lift bound `Λ` on
`V ∩ B_s(x)`. Then `g(x, y) - g(x', y)` is `κ ⟪Φ x - Φ x', y - x⟫ / ρ^d`, `κ = 1 / (d ω_d a)`, up
to `M` times the sum of the error `|Cg| (ρ/2)^{2 - d - 1/2}` of `(dg)`, the Taylor error
`K s² / ρ^d` of `Γ(|y - ·|)` and the lift error `κ ρ^{1-d} Λ`. -/
theorem abs_green_sub_sub_le_of_scale {a Cg K M Λ s : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} {T : Site d → ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hK0 : 0 ≤ K)
    (hK : ∀ X W₀ W : Space d, W₀ ≠ X → ‖W - W₀‖ ≤ ‖X - W₀‖ / 4 →
      |fundamentalSolution d a ‖X - W‖ - fundamentalSolution d a ‖X - W₀‖ -
          (d * unitBallVolume d * a)⁻¹ * (⟪X - W₀, W - W₀⟫_ℝ / ‖X - W₀‖ ^ d)| ≤
        K * ‖W - W₀‖ ^ 2 / ‖X - W₀‖ ^ d)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    {x x' y : Site d} {Φ : Site d → Space d}
    (hΦ : ∀ w ∈ infiniteCluster ω, laplacian ω Φ w = 0)
    (hdif : ∀ h : Site d → ℝ, (∀ w ∈ clusterBall ω x s, laplacian ω h w = 0) →
      |h x - h x'| ≤ M * ballSup ω x s h) (hM : 0 ≤ M)
    (hlift : ∀ w ∈ clusterBall ω x s, ‖Φ w - Φ x - (toEuclidean w - toEuclidean x)‖ ≤ Λ)
    (hΛ : 0 ≤ Λ) (hy : y ∈ infiniteCluster ω) (hs : 0 < s)
    (hsy : s ≤ dist (toEuclidean y) (toEuclidean x) / 4)
    (hTy : T y ≤ dist (toEuclidean y) (toEuclidean x) / 2) :
    |g x y - g x' y - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ x - Φ x', toEuclidean y - toEuclidean x⟫_ℝ / ‖toEuclidean y - toEuclidean x‖ ^ d)| ≤
      M * (|Cg| * (dist (toEuclidean y) (toEuclidean x) / 2) ^ (2 - (d : ℝ) - 1 / 2) +
        K * s ^ 2 / dist (toEuclidean y) (toEuclidean x) ^ d +
        (d * unitBallVolume d * a)⁻¹ * dist (toEuclidean y) (toEuclidean x) /
          dist (toEuclidean y) (toEuclidean x) ^ d * Λ) := by
  set X := toEuclidean x
  set Y := toEuclidean y
  set ρ := dist Y X with hρ
  set κ := (d * unitBallVolume d * a)⁻¹ with hκ
  have hρ0 : 0 < ρ := by linarith
  have hρn : ‖Y - X‖ = ρ := by rw [hρ, dist_eq_norm]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hκ0 : 0 ≤ κ := inv_nonneg.2 (by have := unitBallVolume_pos d; positivity)
  set v : Space d := (κ * (ρ ^ d)⁻¹) • (Y - X) with hv
  have hvinner : ∀ w, ⟪v, w⟫_ℝ = κ * (⟪Y - X, w⟫_ℝ / ρ ^ d) := fun w => by
    rw [hv, real_inner_smul_left]
    ring
  have hvnorm : ‖v‖ = κ * ρ / ρ ^ d := by
    rw [hv, norm_smul, hρn, Real.norm_of_nonneg (by positivity)]
    ring
  -- `g(·, y)` is harmonic on `V ∩ B_s(x)`, which does not contain `y`
  have hfar : ∀ w ∈ clusterBall ω x s, 3 * ρ / 4 ≤ dist (toEuclidean w) Y := by
    intro w hw
    have h₁ := (mem_clusterBall.1 hw).2
    have h₂ := dist_triangle Y (toEuclidean w) X
    rw [dist_comm Y (toEuclidean w)] at h₂
    linarith
  have hne : ∀ w ∈ clusterBall ω x s, w ≠ y := by
    intro w hw hwy
    have := hfar w hw
    rw [hwy, dist_self] at this
    linarith
  have hh : ∀ w ∈ clusterBall ω x s, laplacian ω (fun z => g z y) w = 0 := by
    intro w hw
    rw [(hg y hy).1 w (mem_clusterBall.1 hw).1]
    simp [hne w hw]
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hN : 0 ≤ |Cg| * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) + K * s ^ 2 / ρ ^ d +
      κ * ρ / ρ ^ d * Λ := by positivity
  have key := abs_sub_sub_inner_le_of_abs_le hΦ hdif hM hN hh v
    (c := fundamentalSolution d a ρ) ?_
  · rw [hρn]
    rw [hvinner, real_inner_comm (Φ x - Φ x') (Y - X)] at key
    exact key
  intro w hw
  set W := toEuclidean w
  obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
  have hWX : ‖W - X‖ ≤ s := by rw [← dist_eq_norm]; exact hwx.le
  -- the error of `(dg)`
  have h₁ : |g w y - fundamentalSolution d a (dist W Y)| ≤
      |Cg| * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) := by
    have hwy := hfar w hw
    refine (hG y hy w hwV (hne w hw) (by linarith)).trans ?_
    calc Cg * dist W Y ^ (2 - (d : ℝ) - 1 / 2)
        ≤ |Cg| * dist W Y ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self Cg) (Real.rpow_nonneg dist_nonneg _)
      _ ≤ |Cg| * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hp) (abs_nonneg Cg)
  -- the Taylor error of `Γ(|y - ·|)`
  have h₂ : |fundamentalSolution d a ‖Y - W‖ - fundamentalSolution d a ρ -
      κ * (⟪Y - X, W - X⟫_ℝ / ρ ^ d)| ≤ K * s ^ 2 / ρ ^ d := by
    have hXY : X ≠ Y := fun h => by rw [hρ, h, dist_self] at hρ0; exact lt_irrefl _ hρ0
    have := hK Y X W hXY (by rw [hρn]; linarith)
    rw [hρn] at this
    refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hWX 2) hK0) (by positivity))
  -- the lift error
  have h₃ : |⟪v, (W - X) - (Φ w - Φ x)⟫_ℝ| ≤ κ * ρ / ρ ^ d * Λ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hvnorm, norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (hlift w hw) (by positivity)
  have hid : g w y - fundamentalSolution d a ρ - ⟪v, Φ w - Φ x⟫_ℝ =
      (g w y - fundamentalSolution d a (dist W Y)) +
        (fundamentalSolution d a ‖Y - W‖ - fundamentalSolution d a ρ -
          κ * (⟪Y - X, W - X⟫_ℝ / ρ ^ d)) + ⟪v, (W - X) - (Φ w - Φ x)⟫_ℝ := by
    rw [inner_sub_right v (W - X) (Φ w - Φ x), hvinner (W - X), dist_comm W Y,
      dist_eq_norm Y W]
    ring
  rw [hid]
  exact (abs_add_three _ _ _).trans (by linarith)
/-! ### Scalar algebra -/

/-- `(u^n)^q = u^m` when `n q = m`. -/
theorem pow_rpow_eq_pow_of_mul_eq {u q : ℝ} (hu : 0 ≤ u) {n m : ℕ} (h : (n : ℝ) * q = m) :
    (u ^ n) ^ q = u ^ m := by
  rw [← Real.rpow_natCast u n, ← Real.rpow_mul hu, h, Real.rpow_natCast]

/-- `(u^n)^q ≤ u^m` when `u ≥ 1` and `n q ≤ m`. -/
theorem pow_rpow_le_pow_of_mul_le {u q : ℝ} (hu : 1 ≤ u) {n m : ℕ} (h : (n : ℝ) * q ≤ m) :
    (u ^ n) ^ q ≤ u ^ m := by
  rw [← Real.rpow_natCast u n, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast u m]
  exact Real.rpow_le_rpow_of_exponent_le hu h

/-- For `ρ ≥ t / 2 > 0`, `(ρ / 2)^{2 - d - 1/2} ≤ 4^d t^{3/2} / t^d`. -/
private theorem half_rpow_le {t ρ : ℝ} (ht : 0 < t) (hρ : t ≤ 2 * ρ) (hd : 2 ≤ d) :
    (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) ≤ 4 ^ d * t ^ (3 / 2 : ℝ) / t ^ d := by
  have hp : (2 - (d : ℝ) - 1 / 2) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have ht4 : 0 < t / 4 := by positivity
  calc (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) ≤ (t / 4) ^ (2 - (d : ℝ) - 1 / 2) :=
        Real.rpow_le_rpow_of_nonpos ht4 (by linarith) hp
    _ = (t / 4) ^ (3 / 2 : ℝ) / (t / 4) ^ d := by
        rw [show (2 - (d : ℝ) - 1 / 2) = 3 / 2 - (d : ℕ) by ring, Real.rpow_sub ht4,
          Real.rpow_natCast]
    _ ≤ t ^ (3 / 2 : ℝ) / (t / 4) ^ d := by
        gcongr
        linarith
    _ = 4 ^ d * t ^ (3 / 2 : ℝ) / t ^ d := by
        rw [div_pow]
        field_simp

/-- For `ρ ≥ t / 2 > 0`, `1 / ρ^d ≤ 2^d / t^d` and `ρ / ρ^d ≤ 2^d t / t^d`. -/
private theorem inv_pow_le {t ρ : ℝ} (ht : 0 < t) (hρ : t ≤ 2 * ρ) (hd : 1 ≤ d) :
    1 / ρ ^ d ≤ 2 ^ d / t ^ d ∧ ρ / ρ ^ d ≤ 2 ^ d * t / t ^ d := by
  have hρ0 : 0 < ρ := by linarith
  have h₁ : (t / 2) ^ d ≤ ρ ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
  refine ⟨?_, ?_⟩
  · calc 1 / ρ ^ d ≤ 1 / (t / 2) ^ d := one_div_le_one_div_of_le (by positivity) h₁
      _ = 2 ^ d / t ^ d := by rw [div_pow]; field_simp
  · obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    have h₂ : (t / 2) ^ m ≤ ρ ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    calc ρ / ρ ^ (m + 1) = 1 / ρ ^ m := by rw [pow_succ]; field_simp
      _ ≤ 1 / (t / 2) ^ m := one_div_le_one_div_of_le (by positivity) h₂
      _ = 2 ^ m * t / t ^ (m + 1) := by rw [div_pow, pow_succ]; field_simp
      _ ≤ 2 ^ (m + 1) * t / t ^ (m + 1) := by
          gcongr
          · norm_num
          · omega

/-- The scalar bound behind the one-sided estimate, at the scale `s = u^24`, `u = r^{1/32}`. -/
private theorem step_one_bound {u ρ T₀ Cp Cg K κ : ℝ} (hu : 2 ≤ u) (hρ : u ^ 32 ≤ 2 * ρ)
    (hCp : 0 ≤ Cp) (hCg : 0 ≤ Cg) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T₀) (hd : 2 ≤ d) :
    Cp * (T₀ / u ^ 24) * (Cg * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) + K * (u ^ 24) ^ 2 / ρ ^ d +
        κ * ρ / ρ ^ d * (Cp * (u ^ 24) ^ ((1 : ℝ) - 1 / 8))) ≤
      Cp * (Cg * 4 ^ d + K * 2 ^ d + κ * 2 ^ d * Cp) * T₀ *
        (u ^ 32) ^ (1 - (d : ℝ) - 1 / 32) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set R := (u ^ 32) ^ d with hR
  have hR0 : 0 < R := by positivity
  have e₁ : (u ^ 24) ^ ((1 : ℝ) - 1 / 8) = u ^ 21 :=
    pow_rpow_eq_pow_of_mul_eq hu0.le (by norm_num)
  have e₂ : (u ^ 32) ^ (1 - (d : ℝ) - 1 / 32) = u ^ 31 / R := by
    rw [hR, ← pow_mul, ← Real.rpow_natCast u 32, ← Real.rpow_mul hu0.le,
      show ((32 : ℕ) : ℝ) * (1 - (d : ℝ) - 1 / 32) = ((31 : ℕ) : ℝ) - ((32 * d : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_sub hu0, Real.rpow_natCast, Real.rpow_natCast]
  have e₃ : (u ^ 32) ^ (3 / 2 : ℝ) = u ^ 48 := pow_rpow_eq_pow_of_mul_eq hu0.le (by norm_num)
  have b₁ := half_rpow_le (t := u ^ 32) (by positivity) hρ hd
  rw [e₃] at b₁
  obtain ⟨b₂, b₃⟩ := inv_pow_le (d := d) (t := u ^ 32) (by positivity) hρ (by omega)
  rw [e₁, e₂]
  have hpow : ∀ k ≤ 31, u ^ k ≤ u ^ 31 := fun k hk => pow_le_pow_right₀ hu1 hk
  have t₁ : Cp * (T₀ / u ^ 24) * (Cg * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2)) ≤
      Cp * Cg * 4 ^ d * T₀ * (u ^ 31 / R) := by
    calc Cp * (T₀ / u ^ 24) * (Cg * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2))
        ≤ Cp * (T₀ / u ^ 24) * (Cg * (4 ^ d * u ^ 48 / R)) := by gcongr
      _ = Cp * Cg * 4 ^ d * T₀ * (u ^ 24 / R) := by field_simp
      _ ≤ Cp * Cg * 4 ^ d * T₀ * (u ^ 31 / R) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hpow 24 (by norm_num)) hR0.le) (by positivity)
  have t₂ : Cp * (T₀ / u ^ 24) * (K * (u ^ 24) ^ 2 / ρ ^ d) ≤
      Cp * K * 2 ^ d * T₀ * (u ^ 31 / R) := by
    calc Cp * (T₀ / u ^ 24) * (K * (u ^ 24) ^ 2 / ρ ^ d)
        = Cp * (T₀ / u ^ 24) * (K * (u ^ 24) ^ 2 * (1 / ρ ^ d)) := by ring
      _ ≤ Cp * (T₀ / u ^ 24) * (K * (u ^ 24) ^ 2 * (2 ^ d / R)) := by gcongr
      _ = Cp * K * 2 ^ d * T₀ * (u ^ 24 / R) := by field_simp
      _ ≤ Cp * K * 2 ^ d * T₀ * (u ^ 31 / R) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hpow 24 (by norm_num)) hR0.le) (by positivity)
  have t₃ : Cp * (T₀ / u ^ 24) * (κ * ρ / ρ ^ d * (Cp * u ^ 21)) ≤
      Cp * (κ * 2 ^ d * Cp) * T₀ * (u ^ 31 / R) := by
    calc Cp * (T₀ / u ^ 24) * (κ * ρ / ρ ^ d * (Cp * u ^ 21))
        = Cp * (T₀ / u ^ 24) * (κ * (ρ / ρ ^ d) * (Cp * u ^ 21)) := by ring
      _ ≤ Cp * (T₀ / u ^ 24) * (κ * (2 ^ d * u ^ 32 / R) * (Cp * u ^ 21)) := by gcongr
      _ = Cp * (κ * 2 ^ d * Cp) * T₀ * (u ^ 29 / R) := by field_simp
      _ ≤ Cp * (κ * 2 ^ d * Cp) * T₀ * (u ^ 31 / R) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hpow 29 (by norm_num)) hR0.le) (by positivity)
  have hsplit : Cp * (T₀ / u ^ 24) * (Cg * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2) +
      K * (u ^ 24) ^ 2 / ρ ^ d + κ * ρ / ρ ^ d * (Cp * u ^ 21)) =
      Cp * (T₀ / u ^ 24) * (Cg * (ρ / 2) ^ (2 - (d : ℝ) - 1 / 2)) +
        Cp * (T₀ / u ^ 24) * (K * (u ^ 24) ^ 2 / ρ ^ d) +
        Cp * (T₀ / u ^ 24) * (κ * ρ / ρ ^ d * (Cp * u ^ 21)) := by ring
  rw [hsplit]
  have hfin : Cp * Cg * 4 ^ d * T₀ * (u ^ 31 / R) + Cp * K * 2 ^ d * T₀ * (u ^ 31 / R) +
      Cp * (κ * 2 ^ d * Cp) * T₀ * (u ^ 31 / R) =
      Cp * (Cg * 4 ^ d + K * 2 ^ d + κ * 2 ^ d * Cp) * T₀ * (u ^ 31 / R) := by ring
  linarith

/-! ### The one-sided estimate -/

/-- **The gradient of the Green function at a bond.** There are `C` and `T₁ ≥ 2`, depending only
on `d`, `a`, `θ`, `C₀` and `Cg`, with the following property. Let `g` be the normalized Green
function with `(dg)` beyond the thresholds `T`, let `i = (x_i, k)` be a bond with both endpoints
`x_i` and `y_i = x_i + e_k` in the infinite cluster, such that all scales `s ≥ T₀` are good at
`x_i`, with `T₀ ≥ T₁`, and let `Φ` be a coordinate lift, `ξ_i = Φ x_i - Φ y_i`. Then for all
`r ≥ T₀²` and all sites `y` of the infinite cluster with `|y - x_i| ≥ r / 2`,
`|D_i g(·, y) - ξ_i · ∇Γ(x_i - y)| ≤ C T₀ r^{1 - d - 1/32}`, where
`ξ_i · ∇Γ(x_i - y) = ⟪ξ_i, y - x_i⟫ / (d ω_d a |y - x_i|^d)`.

The proof subtracts from `g(·, y)` the constant and the linear Taylor term of `Γ(|y - ·|)` at
`x_i`, the latter corrected by the coordinate lift, and applies `(dif)` at the scale
`s = r^{3/4}`. -/
theorem exists_abs_bondDiff_green_sub_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (i : Bond d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ r : ℝ, T₀ ^ 2 ≤ r → ∀ y ∈ infiniteCluster ω,
        r ≤ 2 * dist (toEuclidean y) (toEuclidean i.1) →
        |bondDiff (fun x => g x y) i - (d * unitBallVolume d * a)⁻¹ *
            (⟪Φ i.1 - Φ (i.1 + unitVec i.2), toEuclidean y - toEuclidean i.1⟫_ℝ /
              ‖toEuclidean y - toEuclidean i.1‖ ^ d)| ≤
          C * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) := by
  obtain ⟨Cp, Tp, hCp, hTp, hP⟩ := exists_lift_bounds hd ha hθ C₀ Cg
  obtain ⟨K, hK0, hK⟩ := exists_abs_fundamentalSolution_norm_sub_sub_le (a := a) hd ha
  have hκ0 : 0 ≤ (d * unitBallVolume d * a)⁻¹ :=
    inv_nonneg.2 (by have := unitBallVolume_pos d; positivity)
  refine ⟨Cp * (|Cg| * 4 ^ d + K * 2 ^ d + (d * unitBallVolume d * a)⁻¹ * 2 ^ d * Cp),
    max Tp (2 ^ 16), by positivity, le_max_of_le_left hTp, ?_⟩
  intro ω g T hg hG i T₀ hT₀ hgood hx hx' z Φ hΦ r hr y hy hry
  obtain ⟨-, hlift, hdif⟩ :=
    hP ω g T hg hG i.1 T₀ ((le_max_left _ _).trans hT₀) hgood hx z Φ hΦ
  have hT₀16 : (2 : ℝ) ^ 16 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT₀0 : 0 ≤ T₀ := le_trans (by norm_num) hT₀16
  have hr0 : 0 ≤ r := (sq_nonneg T₀).trans hr
  set u := r ^ (1 / 32 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr0 _
  have hu32 : u ^ 32 = r := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have hT₀u : T₀ ≤ u ^ 16 := by
    have h : T₀ ^ 2 ≤ (u ^ 16) ^ 2 := by rw [← pow_mul, hu32]; exact hr
    exact (pow_le_pow_iff_left₀ hT₀0 (by positivity) (by norm_num)).1 h
  have hu2 : 2 ≤ u :=
    (pow_le_pow_iff_left₀ (by norm_num) hu0 (by norm_num : (16 : ℕ) ≠ 0)).1
      (hT₀16.trans hT₀u)
  set ρ := dist (toEuclidean y) (toEuclidean i.1) with hρ
  have hs : T₀ ≤ u ^ 24 := hT₀u.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsρ : u ^ 24 ≤ ρ / 4 := by
    have h8 : (8 : ℝ) ≤ u ^ 8 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hu2 8)
    have h₁ : u ^ 24 * 8 ≤ u ^ 32 := by
      calc u ^ 24 * 8 ≤ u ^ 24 * u ^ 8 := by gcongr
        _ = u ^ 32 := by ring
    linarith
  have hTy : T y ≤ ρ / 2 := by
    have h₁ := threshold_le_of_forall_isGoodScale hgood hy
    have hρ0 : 0 ≤ ρ := dist_nonneg
    rw [max_eq_right (by linarith)] at h₁
    linarith
  have hM : 0 ≤ Cp * (T₀ / u ^ 24) := by positivity
  have hcore := abs_green_sub_sub_le_of_scale hd ha hK0 hK hg hG hΦ.laplacian_eq_zero
    (fun h hh => hdif (u ^ 24) hs h hh _ hx' (dist_toEuclidean_add_unitVec i.1 i.2).le) hM
    (fun w hw => hlift (u ^ 24) hs w hw) (by positivity) hy (by positivity) hsρ hTy
  refine hcore.trans ?_
  rw [← hu32]
  exact step_one_bound hu2 (by rw [hu32]; exact hry) hCp (abs_nonneg Cg) hK0 hκ0 hT₀0 hd

end SandpileBall
