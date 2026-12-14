import SandpilePercolationBall.Lifts.ApproximationCutoff
import SandpilePercolationBall.Lifts.ApproximationScale
import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Green.PotentialLimitLattice
import SandpilePercolationBall.Green.PotentialLimitKernel
import SandpilePercolationBall.Green.Representation
import SandpilePercolationBall.Green.Asymptotics

/-!
# Lattice lifts of harmonic polynomials at one scale

Second half of the paragraph "Approximation in both directions" of Section 2.1 (harmonic
polynomials from the Green estimate). Let `P` be harmonic on `ℝ^d` with `|P| ≤ B` on the ball of
radius `4`, let `χ₀` be the smooth cutoff equal to one on `B_2` and vanishing off `B_3`, and
`F = -a Δ(χ₀ P)` (`cutoffSource`), so that `Γ ⋆ F = χ₀ P` and `F` vanishes off the annulus
`2 ≤ |Y| ≤ 3`. At the center `z` and scale `s`, the *local lift*
`H_s(x) = θ⁻¹ s⁻² ∑_{y ∈ V} g_s(x, y) F((y - z) / s)` (`localLift`) is harmonic on `V ∩ B_{2s}(z)`
(`laplacian_localLift`), and at a good scale (`IsGoodScale`) it is within `C B s^{-1/8}` of
`P((· - z) / s)` on `V ∩ B_s(z)` (`exists_abs_localLift_sub_le`).

The proof uses the separation of the observation sites (`|x - z| < s`) from the charged sites
(`2 s ≤ |y - z| ≤ 3 s`):
* the Green step (`abs_sum_shiftedGreen_sub_sum_le`): by `(dg)` and the scaling identity of
  `Γ`, `s^{-2} g_s(x, y) = s^{-d} Γ(|X_x - Y_y|) + O(s^{-2} s^{3/2 - d})`, and there are `O(s^d)`
  charged sites, so the error is `O(B s^{-1/2})`;
* the density step (`abs_inv_pow_mul_sum_sub_integral_le`): the test `Y ↦ Γ(|X - Y|) F(Y)` is
  bounded and Lipschitz uniformly in `|X| ≤ 1`, so the density estimate replaces the lattice
  sum by `θ ∫ Γ(|X - Y|) F(Y) dY = θ P(X)` up to `O(B s^{-1/8})`.

The exponent `1/8` is that of the density estimate; the manuscript's `δ = 1/16` is weaker.

## Main definitions

* `localLift d a θ ω g P z s`: the local lift `H_s`.

## Main results

* `laplacian_localLift`: `L H_s = 0` on `V ∩ B_{2s}(z)`.
* `exists_abs_localLift_sub_le`: `|H_s(x) - P((x - z) / s)| ≤ C B s^{-1/8}` on `V ∩ B_s(z)`.
* `exists_localLift_approximation`: both statements together.
-/

namespace SandpileBall

open Finset Metric MeasureTheory Laplacian InnerProductSpace

variable {d : ℕ} {a θ : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}
  {P : Space d → ℝ} {z : Site d} {s : ℝ}

/-- The local lift `H_s(x) = θ⁻¹ s⁻² ∑_{y ∈ V} g_s(x, y) F((y - z) / s)` of `P` at the center
`z` and scale `s`, where `F = cutoffSource d a P = -a Δ(χ₀ P)` and `g_s = shiftedGreen d a s g`.
The sum runs over the sites of the infinite cluster `V` in `B_{4s}(z)`, which carry all the
charge since `F` vanishes off the ball of radius `3`. -/
noncomputable def localLift (d : ℕ) (a θ : ℝ) (ω : Config d) (g : Site d → Site d → ℝ)
    (P : Space d → ℝ) (z : Site d) (s : ℝ) (x : Site d) : ℝ :=
  θ⁻¹ * (s⁻¹ ^ 2 * ∑ y ∈ clusterBall ω z (4 * s),
    shiftedGreen d a s g x y * cutoffSource d a P (s⁻¹ • (toEuclidean y - toEuclidean z)))

/-- The norm of a scaled position: `‖s⁻¹ (x - z)‖ = |x - z| / s`. -/
lemma norm_inv_smul_toEuclidean_sub (hs : 0 < s) (x z : Site d) :
    ‖s⁻¹ • (toEuclidean x - toEuclidean z)‖ = dist (toEuclidean x) (toEuclidean z) / s := by
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs, dist_eq_norm, inv_mul_eq_div]

/-- **Harmonicity of the local lift.** `L H_s = 0` on `V ∩ B_{2s}(z)`: the Laplacian of the
potential is its charge `θ⁻¹ s⁻² F((· - z) / s)`, which vanishes on `B_{2s}(z)`. -/
theorem laplacian_localLift (hg : IsNormalizedGreenFunction d a ω g) (hΔP : ∀ X, Δ P X = 0)
    (hs : 0 < s) {x : Site d} (hx : x ∈ clusterBall ω z (2 * s)) :
    laplacian ω (localLift d a θ ω g P z s) x = 0 := by
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  set F : Site d → ℝ := fun y => cutoffSource d a P (s⁻¹ • (toEuclidean y - toEuclidean z))
    with hF
  set c : ℝ := if d = 2 then Real.log s / (2 * Real.pi * a) else 0 with hc
  have hsplit : localLift d a θ ω g P z s = fun x => θ⁻¹ * (s⁻¹ ^ 2 *
      ((∑ y ∈ clusterBall ω z (4 * s), g x y * F y) +
        c * ∑ y ∈ clusterBall ω z (4 * s), F y)) := by
    funext x
    simp only [localLift, shiftedGreen, add_mul, sum_add_distrib, mul_sum, hF, hc]
  rw [hsplit, laplacian_const_mul_apply, laplacian_const_mul_apply, laplacian_add_apply,
    laplacian_const, hg.laplacian_sum_mul (coe_clusterBall_subset z (4 * s)) F hxV]
  have hFx : F x = 0 := cutoffSource_eq_zero_of_norm_lt hΔP (by
    rw [norm_inv_smul_toEuclidean_sub hs, div_lt_iff₀ hs]
    linarith)
  split_ifs <;> simp [hFx]

/-! ### The Green function step -/

/-- `s^d s^{-2} s^{2 - d - 1/2} = s^{-1/2}` for `s > 0`. -/
private lemma pow_mul_inv_pow_mul_rpow_eq {s : ℝ} (hs : 0 < s) (d : ℕ) :
    s ^ d * s⁻¹ ^ 2 * s ^ (2 - (d : ℝ) - 1 / 2) = s ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_natCast, inv_pow, ← Real.rpow_two, ← Real.rpow_neg hs.le,
    ← Real.rpow_add hs, ← Real.rpow_add hs]
  congr 1
  ring

/-- **The Green function step.** Let `F` be bounded by `B_F` and vanish outside the scaled annulus
`2 ≤ |Y| ≤ 3`. For `x ∈ V ∩ B_s(z)`, replacing the scaled Green function
`s^{-2} g_s(x, y)` by the scaled kernel `s^{-d} Γ(|X_x - Y_y|)` in the potential of the charge
`F((· - z) / s)` costs at most `|C| B_F 11^d s^{-1/2}`: the charged sites are at distance at least
`s` from `x`, where `(dg)` applies, by the scaling identity of `Γ`. -/
theorem abs_sum_shiftedGreen_sub_sum_le (hd : 2 ≤ d) {Cg : ℝ}
    (hG : HasGreenAsymptotics d a Cg ω g T) (hs : 1 ≤ s) (hT : GreenScaleAt ω T z s)
    {F : Space d → ℝ} {BF : ℝ} (hF : ∀ Y, |F Y| ≤ BF) (hF0 : ∀ Y, F Y ≠ 0 → 2 ≤ ‖Y‖)
    (hF3 : ∀ Y, F Y ≠ 0 → ‖Y‖ ≤ 3) {x : Site d} (hx : x ∈ clusterBall ω z s) :
    |s⁻¹ ^ 2 * ∑ y ∈ clusterBall ω z (4 * s),
          shiftedGreen d a s g x y * F (s⁻¹ • (toEuclidean y - toEuclidean z)) -
        s⁻¹ ^ d * ∑ y ∈ clusterBall ω z (4 * s),
          fundamentalSolution d a ‖s⁻¹ • (toEuclidean x - toEuclidean z) -
            s⁻¹ • (toEuclidean y - toEuclidean z)‖ * F (s⁻¹ • (toEuclidean y - toEuclidean z))| ≤
      |Cg| * BF * 11 ^ d * s ^ (-(1 / 2 : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have hBF : 0 ≤ BF := (abs_nonneg _).trans (hF 0)
  have he : 2 - (d : ℝ) - 1 / 2 ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  obtain ⟨hxV, hxz⟩ := mem_clusterBall.1 hx
  set S := clusterBall ω z (4 * s) with hS
  set Y : Site d → Space d := fun y => s⁻¹ • (toEuclidean y - toEuclidean z) with hY
  have hterm : ∀ y ∈ S, |s⁻¹ ^ 2 * (shiftedGreen d a s g x y * F (Y y)) -
      s⁻¹ ^ d * (fundamentalSolution d a ‖Y x - Y y‖ * F (Y y))| ≤
        s⁻¹ ^ 2 * (|Cg| * s ^ (2 - (d : ℝ) - 1 / 2) * BF) := by
    intro y hy
    rcases eq_or_ne (F (Y y)) 0 with h0 | h0
    · simp only [h0, mul_zero, sub_zero, abs_zero]
      positivity
    obtain ⟨hyV, -⟩ := mem_clusterBall.1 hy
    have hY2 := hF0 _ h0
    have hY3 := hF3 _ h0
    simp only [hY, norm_inv_smul_toEuclidean_sub hs0] at hY2 hY3
    rw [le_div_iff₀ hs0] at hY2
    rw [div_le_iff₀ hs0] at hY3
    -- The pair is at distance `r ≥ s`.
    set r := dist (toEuclidean x) (toEuclidean y) with hr
    have hxy : s ≤ r := by
      have := dist_triangle (toEuclidean y) (toEuclidean x) (toEuclidean z)
      rw [dist_comm (toEuclidean y) (toEuclidean x)] at this
      linarith
    have hne : x ≠ y := by
      rintro rfl
      rw [hr, dist_self] at hxy
      linarith
    have hTy : T y ≤ r := (hT y hyV (by linarith)).trans (by linarith)
    have hXY : ‖Y x - Y y‖ = s⁻¹ * r := by
      simp only [hY, ← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hs0, hr, dist_eq_norm]
    have hr0 : 0 < r := hs0.trans_le hxy
    have key : s⁻¹ ^ 2 * (shiftedGreen d a s g x y * F (Y y)) -
        s⁻¹ ^ d * (fundamentalSolution d a ‖Y x - Y y‖ * F (Y y)) =
          s⁻¹ ^ 2 * ((g x y - fundamentalSolution d a r) * F (Y y)) := by
      rw [hXY, ← mul_assoc (s⁻¹ ^ d), inv_pow_mul_fundamentalSolution_inv_mul hs0 hr0,
        shiftedGreen]
      ring
    rw [key, abs_mul, abs_of_nonneg (by positivity), abs_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (hF _) (abs_nonneg _) (by positivity))
      (by positivity)
    calc |g x y - fundamentalSolution d a r| ≤ Cg * r ^ (2 - (d : ℝ) - 1 / 2) :=
          hG y hyV x hxV hne hTy
      _ ≤ |Cg| * r ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cg| * s ^ (2 - (d : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs0 hxy he) (abs_nonneg _)
  have hcard : (S.card : ℝ) ≤ (11 * s) ^ d := by
    refine (card_le_of_forall_dist_le z (R := 4 * s) (by positivity) fun y hy => ?_).trans ?_
    · rw [dist_comm]
      exact (mem_clusterBall.1 hy).2.le
    · exact pow_le_pow_left₀ (by positivity) (by linarith) d
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  calc |∑ y ∈ S, (s⁻¹ ^ 2 * (shiftedGreen d a s g x y * F (Y y)) -
          s⁻¹ ^ d * (fundamentalSolution d a ‖Y x - Y y‖ * F (Y y)))|
      ≤ ∑ y ∈ S, s⁻¹ ^ 2 * (|Cg| * s ^ (2 - (d : ℝ) - 1 / 2) * BF) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)
    _ = S.card * (s⁻¹ ^ 2 * (|Cg| * s ^ (2 - (d : ℝ) - 1 / 2) * BF)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (11 * s) ^ d * (s⁻¹ ^ 2 * (|Cg| * s ^ (2 - (d : ℝ) - 1 / 2) * BF)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = |Cg| * BF * 11 ^ d * (s ^ d * s⁻¹ ^ 2 * s ^ (2 - (d : ℝ) - 1 / 2)) := by ring
    _ = |Cg| * BF * 11 ^ d * s ^ (-(1 / 2 : ℝ)) := by rw [pow_mul_inv_pow_mul_rpow_eq hs0]

/-! ### The density step -/

/-- The kernel `Y ↦ Γ(|X - Y|)` with the radius clamped to `[1, 4]`. It is bounded and Lipschitz,
and agrees with `Γ(|X - Y|)` where `1 ≤ |X - Y| ≤ 4`. -/
private noncomputable def clampedKernel (d : ℕ) (a : ℝ) (X Y : Space d) : ℝ :=
  fundamentalSolution d a (max (min ‖X - Y‖ 4) 1)

private lemma clampedKernel_eq {X Y : Space d} (h₁ : 1 ≤ ‖X - Y‖) (h₄ : ‖X - Y‖ ≤ 4) :
    clampedKernel d a X Y = fundamentalSolution d a ‖X - Y‖ := by
  rw [clampedKernel, min_eq_left h₄, max_eq_left h₁]

private lemma abs_clampedKernel_sub_le (hd : 2 ≤ d) (ha : 0 < a) (X Y Y' : Space d) :
    |clampedKernel d a X Y - clampedKernel d a X Y'| ≤
      ‖Y - Y'‖ / (d * unitBallVolume d * a) := by
  have h := abs_fundamentalSolution_sub_le hd ha one_pos (le_max_right (min ‖X - Y‖ 4) 1)
    (le_max_right (min ‖X - Y'‖ 4) 1)
  rw [one_pow, mul_one] at h
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc |max (min ‖X - Y‖ 4) 1 - max (min ‖X - Y'‖ 4) 1|
      ≤ |min ‖X - Y‖ 4 - min ‖X - Y'‖ 4| := abs_max_sub_max_le_abs _ _ _
    _ ≤ max |‖X - Y‖ - ‖X - Y'‖| |4 - 4| := abs_min_sub_min_le_max _ _ _ _
    _ = |‖X - Y‖ - ‖X - Y'‖| := by
        rw [sub_self, abs_zero]
        exact max_eq_left (abs_nonneg _)
    _ ≤ ‖(X - Y) - (X - Y')‖ := abs_norm_sub_norm_le _ _
    _ = ‖Y - Y'‖ := by rw [sub_sub_sub_cancel_left, norm_sub_rev]

private lemma abs_clampedKernel_le (hd : 2 ≤ d) (ha : 0 < a) (X Y : Space d) :
    |clampedKernel d a X Y| ≤
      |fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a) := by
  have h := abs_fundamentalSolution_sub_le hd ha one_pos (le_max_right (min ‖X - Y‖ 4) 1) le_rfl
  rw [one_pow, mul_one] at h
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h₃ : |max (min ‖X - Y‖ 4) 1 - 1| ≤ 3 := by
    have h₁ := le_max_right (min ‖X - Y‖ 4) 1
    have h₄ := max_le (min_le_right ‖X - Y‖ 4) (by norm_num : (1 : ℝ) ≤ 4)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hdiff := h.trans (div_le_div_of_nonneg_right h₃ (by positivity))
  calc |clampedKernel d a X Y|
      = |(fundamentalSolution d a (max (min ‖X - Y‖ 4) 1) - fundamentalSolution d a 1) +
          fundamentalSolution d a 1| := by rw [clampedKernel, sub_add_cancel]
    _ ≤ |fundamentalSolution d a (max (min ‖X - Y‖ 4) 1) - fundamentalSolution d a 1| +
          |fundamentalSolution d a 1| := abs_add_le _ _
    _ ≤ |fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a) := by linarith

/-- **The density step.** Let `F` be bounded by `B_F`, `L_F`-Lipschitz, and vanish outside the
scaled annulus `2 ≤ |Y| ≤ 3`, and let `|X| ≤ 1`. If the density estimate holds at the center `z`
and scale `s`, the scaled sum `s^{-d} ∑_{y ∈ V} Γ(|X - Y_y|) F(Y_y)`, `Y_y = (y - z) / s`, is within
`|C₀| (L + B) s^{-1/8}` of `θ ∫ Γ(|X - Y|) F(Y) dY`, where `L` and `B` are the Lipschitz constant
and the bound of the test `Y ↦ Γ(|X - Y|) F(Y)`. This test is smooth since the singularity of `Γ`
at `Y = X` lies off the support of `F`; we use the kernel with radius clamped to `[1, 4]`. -/
theorem abs_inv_pow_mul_sum_sub_integral_le (hd : 2 ≤ d) (ha : 0 < a) {C₀ : ℝ} (hs : 0 < s)
    (hdens : HasDensityAt ω θ 10 C₀ z s) {F : Space d → ℝ} {BF LF : ℝ} (hLF0 : 0 ≤ LF)
    (hF : ∀ Y, |F Y| ≤ BF) (hLF : ∀ Y Y', |F Y - F Y'| ≤ LF * ‖Y - Y'‖)
    (hF0 : ∀ Y, F Y ≠ 0 → 2 ≤ ‖Y‖) (hF3 : ∀ Y, F Y ≠ 0 → ‖Y‖ ≤ 3) {X : Space d}
    (hX : ‖X‖ ≤ 1) :
    |s⁻¹ ^ d * ∑ y ∈ clusterBall ω z (4 * s),
          fundamentalSolution d a ‖X - s⁻¹ • (toEuclidean y - toEuclidean z)‖ *
            F (s⁻¹ • (toEuclidean y - toEuclidean z)) -
        θ * ∫ Y, fundamentalSolution d a ‖X - Y‖ * F Y| ≤
      |C₀| * ((BF / (d * unitBallVolume d * a) +
          (|fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a)) * LF) +
        (|fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a)) * BF) *
        s ^ (-(1 / 8 : ℝ)) := by
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hBF : 0 ≤ BF := (abs_nonneg _).trans (hF 0)
  set KΓ := |fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a) with hKΓ
  have hKΓ0 : 0 ≤ KΓ := by positivity
  set φ : Space d → ℝ := fun Y => clampedKernel d a X Y * F Y with hφ
  -- The test is `Y ↦ Γ(|X - Y|) F(Y)`.
  have hφeq : ∀ Y, φ Y = fundamentalSolution d a ‖X - Y‖ * F Y := by
    intro Y
    rcases eq_or_ne (F Y) 0 with h0 | h0
    · simp only [hφ, h0, mul_zero]
    · have h₂ := hF0 Y h0
      have h₃ := hF3 Y h0
      have h₁ : 1 ≤ ‖X - Y‖ := by
        have := norm_sub_norm_le Y X
        rw [norm_sub_rev] at this
        linarith
      have h₄ : ‖X - Y‖ ≤ 4 := by
        have := norm_sub_le X Y
        linarith
      simp only [hφ, clampedKernel_eq h₁ h₄]
  have hφb : ∀ Y, |φ Y| ≤ KΓ * BF := fun Y => by
    rw [abs_mul]
    exact mul_le_mul (abs_clampedKernel_le hd ha X Y) (hF Y) (abs_nonneg _) hKΓ0
  have hLφ0 : 0 ≤ BF / (d * unitBallVolume d * a) + KΓ * LF := by positivity
  have hφL : ∀ Y Y', dist (φ Y) (φ Y') ≤
      ((⟨_, hLφ0⟩ : NNReal) : ℝ) * dist Y Y' := by
    intro Y Y'
    rw [Real.dist_eq, dist_eq_norm]
    change |φ Y - φ Y'| ≤ (BF / (d * unitBallVolume d * a) + KΓ * LF) * ‖Y - Y'‖
    have hsplit : φ Y - φ Y' = (clampedKernel d a X Y - clampedKernel d a X Y') * F Y +
        clampedKernel d a X Y' * (F Y - F Y') := by
      simp only [hφ]
      ring
    rw [hsplit]
    calc |(clampedKernel d a X Y - clampedKernel d a X Y') * F Y +
            clampedKernel d a X Y' * (F Y - F Y')|
        ≤ |clampedKernel d a X Y - clampedKernel d a X Y'| * |F Y| +
            |clampedKernel d a X Y'| * |F Y - F Y'| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ ‖Y - Y'‖ / (d * unitBallVolume d * a) * BF + KΓ * (LF * ‖Y - Y'‖) :=
          add_le_add (mul_le_mul (abs_clampedKernel_sub_le hd ha X Y Y') (hF Y) (abs_nonneg _)
            (by positivity)) (mul_le_mul (abs_clampedKernel_le hd ha X Y') (hLF Y Y')
              (abs_nonneg _) hKΓ0)
      _ = (BF / (d * unitBallVolume d * a) + KΓ * LF) * ‖Y - Y'‖ := by ring
  have hφ3 : ∀ Y, 3 < ‖Y‖ → φ Y = 0 := fun Y hY => by
    rw [hφeq]
    by_contra hne
    linarith [hF3 Y (right_ne_zero_of_mul hne)]
  have h := hdens φ ⟨_, hLφ0⟩ (KΓ * BF) 0 10 (LipschitzWith.of_dist_le_mul hφL) hφb
    (fun Y hY => hφ3 Y (by linarith)) (by simp)
  -- The sum over the sites of `V` in the scaled ball of radius `10` is the sum over `B_{4s}(z)`.
  have hset : {y | y ∈ infiniteCluster ω ∧
        s⁻¹ • (toEuclidean y - toEuclidean z) ∈ ball (0 : Space d) 10} ∩
        Function.support (fun y => φ (s⁻¹ • (toEuclidean y - toEuclidean z))) =
      ↑(clusterBall ω z (4 * s)) ∩
        Function.support (fun y => φ (s⁻¹ • (toEuclidean y - toEuclidean z))) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Function.mem_support, Finset.mem_coe,
      mem_clusterBall, mem_ball_zero_iff]
    refine ⟨fun ⟨⟨hV, _⟩, hne⟩ => ⟨⟨hV, ?_⟩, hne⟩, fun ⟨⟨hV, _⟩, hne⟩ => ⟨⟨hV, ?_⟩, hne⟩⟩
    all_goals
      have h3 := not_lt.1 fun h' => hne (hφ3 _ h')
      rw [norm_inv_smul_toEuclidean_sub hs, div_le_iff₀ hs] at h3
    · linarith
    · rw [norm_inv_smul_toEuclidean_sub hs, div_lt_iff₀ hs]
      linarith
  rw [finsum_mem_eq_sum_of_inter_support_eq _ hset] at h
  have hint : ∫ Y in ball (0 : Space d) 10, φ Y = ∫ Y, fundamentalSolution d a ‖X - Y‖ * F Y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun Y hY => hφ3 Y (by
      rw [mem_ball_zero_iff, not_lt] at hY
      linarith)]
    exact integral_congr_ae (Filter.Eventually.of_forall hφeq)
  have hsd : s ^ (-(d : ℝ)) = s⁻¹ ^ d := by
    rw [Real.rpow_neg hs.le, Real.rpow_natCast, inv_pow]
  rw [hint, hsd] at h
  simp only [hφeq] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_abs_self _) (le_of_eq rfl) ?_ (abs_nonneg _)) (by positivity))
  exact add_nonneg hLφ0 (by positivity)

/-! ### The local lift approximates the polynomial -/

/-- **Continuum to discrete.** Let `P` be harmonic on `ℝ^d` (`C²` with `ΔP = 0`) with
`|P| ≤ B` on the closed ball of radius `4`. At a good center `z` and scale `s ≥ 1`, the local lift
`H_s` is within `C B s^{-1/8}` of `P((· - z) / s)` on `V ∩ B_s(z)`, with `C` depending only on
`d`, `a`, `θ`, the density constant `C₀` and the Green constant `Cg`.

Write `F = -a Δ(χ₀ P)`, so that `Γ ⋆ F = χ₀ P = P` on `B_2` (`newtonPotential_cutoffSource`). The
Green step replaces `s^{-2} g_s` by the scaled kernel at cost `O(B s^{-1/2})`, the charged sites
being at distance at least `s` from `x`; the density step replaces the lattice sum of the scaled
kernel by `θ Γ ⋆ F` at cost `O(B s^{-1/8})`. -/
theorem exists_abs_localLift_sub_le (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      HasGreenAsymptotics d a Cg ω g T →
      ∀ (P : Space d → ℝ) (B : ℝ), ContDiff ℝ 2 P → (∀ X, Δ P X = 0) →
      (∀ X ∈ closedBall (0 : Space d) 4, |P X| ≤ B) →
      ∀ (z : Site d) (s : ℝ), 1 ≤ s → IsGoodScale ω θ C₀ T z s →
      ∀ x ∈ clusterBall ω z s,
        |localLift d a θ ω g P z s x - P (s⁻¹ • (toEuclidean x - toEuclidean z))| ≤
          C * B * s ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_abs_cutoffSource_le d a
  have hω := unitBallVolume_pos d
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set KΓ := |fundamentalSolution d a 1| + 3 / (d * unitBallVolume d * a) with hKΓ
  have hKΓ0 : 0 ≤ KΓ := by positivity
  refine ⟨θ⁻¹ * (|Cg| * CF * 11 ^ d +
    |C₀| * ((CF / (d * unitBallVolume d * a) + KΓ * CF) + KΓ * CF)), by positivity, ?_⟩
  intro ω g T hG P B hP hΔP hPB z s hs hgood x hx
  have hs0 : 0 < s := by linarith
  obtain ⟨hFb, hFL⟩ := hCF P B hP hΔP hPB
  have hB : 0 ≤ B := (abs_nonneg _).trans (hPB 0 (mem_closedBall_self (by norm_num)))
  have hF0 : ∀ Y, cutoffSource d a P Y ≠ 0 → 2 ≤ ‖Y‖ := fun Y hY =>
    not_lt.1 fun h => hY (cutoffSource_eq_zero_of_norm_lt hΔP h)
  have hF3 : ∀ Y, cutoffSource d a P Y ≠ 0 → ‖Y‖ ≤ 3 := fun Y hY =>
    not_lt.1 fun h => hY (cutoffSource_eq_zero_of_three_lt_norm h)
  set X := s⁻¹ • (toEuclidean x - toEuclidean z) with hXdef
  have hX : ‖X‖ ≤ 1 := by
    rw [hXdef, norm_inv_smul_toEuclidean_sub hs0, div_le_one hs0]
    exact (mem_clusterBall.1 hx).2.le
  have hGr := abs_sum_shiftedGreen_sub_sum_le hd hG hs hgood.2 hFb hF0 hF3 hx
  have hDe := abs_inv_pow_mul_sum_sub_integral_le hd ha hs0 hgood.1
    (by positivity : 0 ≤ CF * B) hFb hFL hF0 hF3 hX
  have hPX : ∫ Y, fundamentalSolution d a ‖X - Y‖ * cutoffSource d a P Y = P X :=
    newtonPotential_cutoffSource_of_norm_le hd ha hP (hX.trans (by norm_num))
  rw [hPX] at hDe
  set G := s⁻¹ ^ 2 * ∑ y ∈ clusterBall ω z (4 * s),
    shiftedGreen d a s g x y * cutoffSource d a P (s⁻¹ • (toEuclidean y - toEuclidean z))
    with hG'
  set D := s⁻¹ ^ d * ∑ y ∈ clusterBall ω z (4 * s),
    fundamentalSolution d a ‖X - s⁻¹ • (toEuclidean y - toEuclidean z)‖ *
      cutoffSource d a P (s⁻¹ • (toEuclidean y - toEuclidean z)) with hD
  have hsplit : localLift d a θ ω g P z s x - P X = θ⁻¹ * ((G - D) + (D - θ * P X)) := by
    rw [localLift, ← hG']
    field_simp
    ring
  have hrpow : s ^ (-(1 / 2 : ℝ)) ≤ s ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hθ)]
  calc θ⁻¹ * |G - D + (D - θ * P X)| ≤ θ⁻¹ * (|G - D| + |D - θ * P X|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ θ⁻¹ * (|Cg| * (CF * B) * 11 ^ d * s ^ (-(1 / 2 : ℝ)) +
          |C₀| * ((CF * B / (d * unitBallVolume d * a) + KΓ * (CF * B)) + KΓ * (CF * B)) *
            s ^ (-(1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hGr hDe) (by positivity)
    _ ≤ θ⁻¹ * (|Cg| * (CF * B) * 11 ^ d * s ^ (-(1 / 8 : ℝ)) +
          |C₀| * ((CF * B / (d * unitBallVolume d * a) + KΓ * (CF * B)) + KΓ * (CF * B)) *
            s ^ (-(1 / 8 : ℝ))) := by gcongr
    _ = θ⁻¹ * (|Cg| * CF * 11 ^ d +
          |C₀| * ((CF / (d * unitBallVolume d * a) + KΓ * CF) + KΓ * CF)) * B *
            s ^ (-(1 / 8 : ℝ)) := by ring

/-- **Lattice lifts of harmonic polynomials at one scale.** There is a constant `C`, depending
only on `d`, `a`, `θ`, the density constant `C₀` and the constant `Cg` of `(dg)`, with the
following property. Let `g` be the normalized Green function with `(dg)` beyond the thresholds
`T`, and let `P` be harmonic on `ℝ^d` with `|P| ≤ B` on the closed ball of radius `4`. At a good
center `z` and scale `s ≥ 1`, the local lift `H_s` is harmonic on `V ∩ B_{2s}(z)` and within
`C B s^{-1/8}` of `P((· - z) / s)` on `V ∩ B_s(z)`. -/
theorem exists_localLift_approximation (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (P : Space d → ℝ) (B : ℝ), ContDiff ℝ 2 P → (∀ X, Δ P X = 0) →
      (∀ X ∈ closedBall (0 : Space d) 4, |P X| ≤ B) →
      ∀ (z : Site d) (s : ℝ), 1 ≤ s → IsGoodScale ω θ C₀ T z s →
      (∀ x ∈ clusterBall ω z (2 * s), laplacian ω (localLift d a θ ω g P z s) x = 0) ∧
      ∀ x ∈ clusterBall ω z s,
        |localLift d a θ ω g P z s x - P (s⁻¹ • (toEuclidean x - toEuclidean z))| ≤
          C * B * s ^ (-(1 / 8 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_localLift_sub_le hd ha hθ C₀ Cg
  exact ⟨C, hC0, fun ω g T hg hG P B hP hΔP hPB z s hs hgood =>
    ⟨fun _ hx => laplacian_localLift hg hΔP (by linarith) hx,
      hC ω g T hG P B hP hΔP hPB z s hs hgood⟩⟩

end SandpileBall
