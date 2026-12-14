import SandpilePercolationBall.Green.VisibleCloseLift
import SandpilePercolationBall.Green.VisibleCloseTaylor
import SandpilePercolationBall.Green.VisibleDiscreteTestClose

/-!
# The field of two close dipoles

Section 4.3 of the proof ("Seeing one or two changes"), the field of `f = a₁ b₁ + a₂ b₂` for two
dipoles at a separation `s = |x₂ - x₁|` small compared with the distance to the observation
point. Let `g` be a normalized Green function, symmetric on the infinite cluster `V`, with `(dg)`
beyond the thresholds `T`, let `b_i = (x_i, k_i)` be bonds with both endpoints in `V`, all scales
`≥ T₀` being good at `x_i`, let `Φ` be a coordinate lift and `ξ_i = Φ x_i - Φ y_i`. The moments
`A_i = a_i ξ_i` may be large (`|a_i| ≍ l² N / s`), so the per-pole estimates of
`VisibleDiscreteField` do not suffice.

`exists_abs_dipolePotential_sub_le_close`: if `T₀ ≤ s`, `4 s < ρ`, `4 ρ ≤ r` and `|x - x₁| ≥ r`,
then `|G f(x) - ∑_i A_i · ∇Γ(x - x_i)|` is at most `C` times
`(r^{3/2-d} + ρ³ / r^{d+1} + ρ^{7/8} / r^{d-1}) F + (s^{7/8} S₁ + T₀² S₀) / r^d + s² S₁ / r^{d+1}`,
where `S₁ = ∑ |a_i ξ_i|`, `S₀ = ∑ |a_i|` and
`F = |B₁| / ρ + s S₁ / ρ² + T₀² (1 + s ρ^{-15/16}) S₀ / ρ²`, `B₁ = ∑ a_i ξ_i`.

## Proof

By symmetry `G f(x) = ∑ a_i D_i u` with `u = g(·, x)`, harmonic on `V ∩ B_ρ(x₁)`. Let `v` be the
lift at `x₁` (`jetLift`) of the second-order Taylor polynomial of `Ψ = Γ(|x - ·|)` at `x₁`: the
gradient `G` of `Ψ` is lifted by the coordinate lift, and its Hessian `t H` (`poleHessian`,
`t = κ (d + 1) / |x - x₁|^d`, `H` in the trace-free unit ball) by the quadratic lifts.

* On `V ∩ B_ρ(x₁)`, `|u - v|` is at most the `(dg)` error `C r^{3/2-d}`, the third-order Taylor
  remainder `C ρ³ / r^{d+1}` of `Ψ` and the lift errors `C ρ^{7/8} / r^{d-1}`. The pairing of the
  harmonic function `u - v` with two close dipoles is bounded by `F` times its size
  (`abs_sum_mul_bondDiff_le_of_lt`).
* `∑ a_i D_i v = ⟪G, B₁⟫ + a₂ ⟪ξ₂, t H (x₂ - x₁)⟫` up to `t C (s^{7/8} S₁ + T₀² S₀)`
  (`abs_sum_mul_bondDiff_jetLift_sub_le`), and this is the dipole-plus-Hessian field
  `B₁ · ∇Γ(x - x₁) + (A₂ ⊗ (x₂ - x₁)) : D²Γ(x - x₁)`.
* This differs from the two-pole field `A₁ · ∇Γ(x - x₁) + A₂ · ∇Γ(x - x₂)` by the first-order
  Taylor remainder of the dipole field, `C |A₂| s² / r^{d+1}`
  (`exists_abs_dipoleKernel_sub_sub_le`).
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- `D^{3/2 - d} ≤ 2^d r^{3/2 - d}` for `0 < r ≤ 2 D` and `d ≥ 2`. -/
private theorem rpow_three_halves_sub_le {r D : ℝ} (hd : 2 ≤ d) (hr : 0 < r)
    (hrD : r ≤ 2 * D) : D ^ ((3 : ℝ) / 2 - d) ≤ 2 ^ d * r ^ ((3 : ℝ) / 2 - d) := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (3 : ℝ) / 2 - d ≤ 0 := by linarith
  have h₁ : D ^ ((3 : ℝ) / 2 - d) ≤ (r / 2) ^ ((3 : ℝ) / 2 - d) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) he
  have h₂ : (2 : ℝ) ^ (-(d : ℝ)) ≤ 2 ^ ((3 : ℝ) / 2 - d) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  rw [Real.rpow_neg zero_le_two, Real.rpow_natCast] at h₂
  have h₃ : ((2 : ℝ) ^ ((3 : ℝ) / 2 - d))⁻¹ ≤ 2 ^ d := by
    calc ((2 : ℝ) ^ ((3 : ℝ) / 2 - d))⁻¹ ≤ ((2 ^ d)⁻¹)⁻¹ := inv_anti₀ (by positivity) h₂
      _ = 2 ^ d := inv_inv _
  rw [Real.div_rpow hr.le zero_le_two, div_eq_mul_inv] at h₁
  calc D ^ ((3 : ℝ) / 2 - d) ≤ r ^ ((3 : ℝ) / 2 - d) * (2 ^ ((3 : ℝ) / 2 - d))⁻¹ := h₁
    _ ≤ r ^ ((3 : ℝ) / 2 - d) * 2 ^ d :=
        mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hr.le _)
    _ = 2 ^ d * r ^ ((3 : ℝ) / 2 - d) := mul_comm _ _

/-- `x₁ + x₂ + x₃ ≤ (a + b + c) (P + Q + S)` when `x₁ ≤ a P`, `x₂ ≤ b Q`, `x₃ ≤ c S` and all of
`a, b, c, P, Q, S` are nonnegative. -/
private theorem close_add_add_le {x₁ x₂ x₃ a b c P Q S : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hS : 0 ≤ S) (h₁ : x₁ ≤ a * P) (h₂ : x₂ ≤ b * Q)
    (h₃ : x₃ ≤ c * S) : x₁ + x₂ + x₃ ≤ (a + b + c) * (P + Q + S) := by
  nlinarith [mul_nonneg ha hQ, mul_nonneg ha hS, mul_nonneg hb hP, mul_nonneg hb hS,
    mul_nonneg hc hP, mul_nonneg hc hQ]

/-- `|p + q - w| ≤ |p| + |q| + |w|`. -/
private theorem abs_add_sub_le_add_add (p q w : ℝ) : |p + q - w| ≤ |p| + |q| + |w| := by
  linarith [abs_sub (p + q) w, abs_add_le p q]

/-- **The field of two close dipoles.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`,
`θ`, `C₀` and `Cg`, with the following property. Let `g` be a normalized Green function,
symmetric on the infinite cluster, with `(dg)` beyond the thresholds `T`; let `b_i = (x_i, k_i)`,
`i = 1, 2`, be bonds with both endpoints in the infinite cluster, all scales `≥ T₀ ≥ T₁` being
good at `x_i`; let `Φ` be a coordinate lift, `ξ_i = Φ x_i - Φ y_i`, `B₁ = ∑ a_i ξ_i`,
`S₁ = ∑ |a_i ξ_i|`, `S₀ = ∑ |a_i|` and `s = |x₂ - x₁|`. If `T₀ ≤ s`, `4 s < ρ` and `4 ρ ≤ r`, then
for every site `x` of the infinite cluster with `|x - x₁| ≥ r`,
`|G f(x) - ∑_i (a_i ξ_i) · ∇Γ(x - x_i)|` is at most `C` times
`(r^{3/2-d} + ρ³ / r^{d+1} + ρ^{7/8} / r^{d-1}) F + (s^{7/8} S₁ + T₀² S₀) / r^d + s² S₁ / r^{d+1}`
with `F = |B₁| / ρ + s S₁ / ρ² + T₀² (1 + s ρ^{-15/16}) S₀ / ρ²`. -/
theorem exists_abs_dipolePotential_sub_le_close {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ r ρ : ℝ, T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      4 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) < ρ → 4 * ρ ≤ r →
      ∀ x ∈ infiniteCluster ω, r ≤ dist (toEuclidean x) (toEuclidean (b 0).1) →
        |dipolePotential g b c x - ∑ i, dipoleKernel d a (toEuclidean (b i).1)
            (c i • liftDiff Φ (b i)) (toEuclidean x)| ≤
          C * ((r ^ ((3 : ℝ) / 2 - d) + ρ ^ 3 / r ^ (d + 1) + ρ ^ ((7 : ℝ) / 8) / r ^ (d - 1)) *
              (‖∑ i, c i • liftDiff Φ (b i)‖ / ρ +
                dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) *
                  (∑ i, ‖c i • liftDiff Φ (b i)‖) / ρ ^ 2 +
                T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) /
                  ρ ^ ((15 : ℝ) / 16)) * (∑ i, |c i|) / ρ ^ 2) +
            (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ^ ((7 : ℝ) / 8) *
                ∑ i, ‖c i • liftDiff Φ (b i)‖ + T₀ ^ 2 * ∑ i, |c i|) / r ^ d +
            dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ^ 2 *
              (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ (d + 1)) := by
  obtain ⟨Cd, Td, hCd, hTd, hdif⟩ := exists_abs_sub_le_drop hd ha hθ C₀ Cg
  obtain ⟨C₂, T₂, hC₂, -, hL2⟩ := exists_isLift hd ha hθ C₀ Cg 2
  obtain ⟨C₁, T₃, hC₁, -, hL1⟩ := exists_isLift hd ha hθ C₀ Cg 1
  obtain ⟨KT, hKT, hTay⟩ := exists_abs_fundamentalSolution_norm_sub_sub_sub_le (a := a) hd ha
  obtain ⟨KD, hKD, hDip⟩ := exists_abs_dipoleKernel_sub_sub_le (a := a) hd ha
  have hd1 : (1 : ℕ) ≤ d := by omega
  have hκ0 : 0 < (d * unitBallVolume d * a)⁻¹ := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  set κ := (d * unitBallVolume d * a)⁻¹ with hκ
  set CL := max (max C₁ C₂) 1 with hCL
  have hCL0 : 0 ≤ CL := zero_le_one.trans (le_max_right _ _)
  have hCg0 : 0 ≤ max Cg 0 := le_max_right _ _
  set Ct := CL ^ 2 + 2 * CL ^ 2 * (4 * CL ^ 3 + 8 * CL ^ 2 + CL + 2) + 27 * Cd * CL with hCt
  set CE := max Cg 0 * 2 ^ d + KT + CL * κ * (1 + (d + 1) / 2) with hCE
  have hCt0 : 0 ≤ Ct := by positivity
  have hCE0 : 0 ≤ CE := by positivity
  refine ⟨Ct * (CE + 1) + κ * (d + 1) * (4 * CL ^ 3 + 8 * CL ^ 2 + CL + 2) + KD,
    max Td (max T₂ T₃), by positivity, le_max_of_le_left hTd, ?_⟩
  intro ω g T hg hG hsymm b c T₀ hT₀ hgood hx hy z Φ hΦ r ρ hTs hsρ hρr x hxV hrx
  have hTd' : Td ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT₂' : T₂ ≤ T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₀
  have hT₃' : T₃ ≤ T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₀
  have hT₀2 : 2 ≤ T₀ := hTd.trans hTd'
  have hT₀0 : 0 < T₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by linarith
  have hTρ : T₀ ≤ ρ := by linarith
  -- lifts at the initial sites, and `(dif)`
  obtain ⟨L, hL⟩ := hL2 ω g T hg hG (b 0).1 T₀ hT₂' (hgood 0)
  obtain ⟨L', hL'⟩ := hL2 ω g T hg hG (b 1).1 T₀ hT₂' (hgood 1)
  obtain ⟨L'', hL''⟩ := hL1 ω g T hg hG (b 1).1 T₀ hT₃' (hgood 1)
  have hC₂L : C₂ ≤ CL := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁L : C₁ ≤ CL := (le_max_left _ _).trans (le_max_left _ _)
  replace hL := hL.mono_const hT₀0 hC₂L
  replace hL' := hL'.mono_const hT₀0 hC₂L
  replace hL'' := hL''.mono_const hT₀0 hC₁L
  obtain ⟨v₀, hv₀⟩ := exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hg hG (hgood 0)
    (hL.isCoordinateLift_one (by norm_num) hT₀0) hΦ
  have hΦL : ∀ i, liftDiff Φ (b i) =
      coordinateLift (L 1) (b i).1 - coordinateLift (L 1) ((b i).1 + unitVec (b i).2) :=
    fun i => by
      rw [liftDiff, hv₀ _ (hx i), hv₀ _ (hy i)]
      abel
  have hD : ∀ i ρ' (u : Site d → ℝ), T₀ ≤ ρ' →
      (∀ w ∈ clusterBall ω (b i).1 ρ', laplacian ω u w = 0) →
      |bondDiff u (b i)| ≤
        Cd * (‖liftDiff Φ (b i)‖ / ρ' + T₀ ^ 2 / ρ' ^ ((2 : ℝ) - 1 / 16)) *
          ballSup ω (b i).1 ρ' u :=
    fun i ρ' u hρ' hu => hdif ω g T hg hG (b i).1 T₀ hTd' (hgood i) (hx i) z Φ hΦ ρ' hρ' u hu _
      (hy i) (dist_toEuclidean_add_unitVec _ _).le
  -- the jet of `Ψ = Γ(|x - ·|)` at `x₁`
  set R := ‖toEuclidean x - toEuclidean (b 0).1‖ with hRdef
  have hRd : dist (toEuclidean x) (toEuclidean (b 0).1) = R := dist_eq_norm _ _
  rw [hRd] at hrx
  have hR0 : 0 < R := by linarith
  have hX₁X : toEuclidean (b 0).1 ≠ toEuclidean x := fun h => by
    rw [hRdef, h, sub_self, norm_zero] at hR0
    exact lt_irrefl _ hR0
  set G : Space d := (κ / R ^ d) • (toEuclidean x - toEuclidean (b 0).1) with hGdef
  set t := κ * (d + 1) / R ^ d with htdef
  have ht0 : 0 < t := by positivity
  set H := t⁻¹ • poleHessian d a (toEuclidean (b 0).1) (toEuclidean x) with hHdef
  have hHmem : H ∈ traceFreeUnitBall d := inv_smul_poleHessian_mem_traceFreeUnitBall ha ht0 le_rfl
  have hG_inner : ∀ h : Space d, ⟪G, h⟫_ℝ = dipoleKernel d a (toEuclidean (b 0).1) h
      (toEuclidean x) := fun h => by
    rw [hGdef, real_inner_smul_left, dipoleKernel, real_inner_comm h, ← hRdef]
    ring
  have hH_inner : ∀ u w : Space d, t * ⟪u, H.toEuclideanLin w⟫_ℝ =
      dipoleDerivKernel d a (toEuclidean (b 0).1) u w (toEuclidean x) := fun u w => by
    rw [hHdef, map_smul, LinearMap.smul_apply, real_inner_smul_right,
      inner_toEuclideanLin_poleHessian, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
  -- the size of `u - v` on `V ∩ B_ρ(x₁)`
  set Eb := r ^ ((3 : ℝ) / 2 - d) + ρ ^ 3 / r ^ (d + 1) + ρ ^ ((7 : ℝ) / 8) / r ^ (d - 1)
    with hEb
  have hEb0 : 0 < Eb := by positivity
  have hball : ∀ y ∈ clusterBall ω (b 0).1 ρ,
      |g y x - jetLift L (fundamentalSolution d a R) G t H y| ≤ (CE + 1) * Eb := by
    intro y hy
    obtain ⟨hyV, hyx₁⟩ := mem_clusterBall.1 hy
    have hY : ‖toEuclidean y - toEuclidean (b 0).1‖ < ρ := by rwa [← dist_eq_norm]
    have hYX : 3 * R / 4 ≤ dist (toEuclidean y) (toEuclidean x) := by
      have h₁ := dist_triangle (toEuclidean x) (toEuclidean y) (toEuclidean (b 0).1)
      rw [hRd, dist_comm (toEuclidean x)] at h₁
      linarith
    have hyx : y ≠ x := fun h => by
      rw [h, dist_self] at hYX
      linarith
    -- `(dg)` with pole `x`
    have hTx : T x ≤ dist (toEuclidean y) (toEuclidean x) := by
      have h₁ := (hgood 0 R (by linarith)).2 x hxV (by rw [hRd]; linarith)
      linarith
    have hdg := hG x hxV y hyV hyx hTx
    rw [show (2 : ℝ) - d - 1 / 2 = 3 / 2 - d by ring, dist_eq_norm,
      norm_sub_rev (toEuclidean y)] at hdg
    have hdg' : |g y x - fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖| ≤
        max Cg 0 * 2 ^ d * r ^ ((3 : ℝ) / 2 - d) := by
      refine hdg.trans ?_
      have h₁ := rpow_three_halves_sub_le hd hr0
        (show r ≤ 2 * ‖toEuclidean x - toEuclidean y‖ by
          rw [← dist_eq_norm, dist_comm]; linarith)
      calc Cg * ‖toEuclidean x - toEuclidean y‖ ^ ((3 : ℝ) / 2 - d)
          ≤ max Cg 0 * ‖toEuclidean x - toEuclidean y‖ ^ ((3 : ℝ) / 2 - d) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (norm_nonneg _) _)
        _ ≤ max Cg 0 * (2 ^ d * r ^ ((3 : ℝ) / 2 - d)) := mul_le_mul_of_nonneg_left h₁ hCg0
        _ = max Cg 0 * 2 ^ d * r ^ ((3 : ℝ) / 2 - d) := by ring
    -- the Taylor remainder of `Ψ`
    have hT₃ := hTay (toEuclidean x) (toEuclidean (b 0).1) (toEuclidean y) hX₁X
      (by rw [← hRdef]; linarith)
    rw [← hRdef] at hT₃
    have hT₃' : KT * ‖toEuclidean y - toEuclidean (b 0).1‖ ^ 3 / R ^ (d + 1) ≤
        KT * (ρ ^ 3 / r ^ (d + 1)) := by
      rw [← mul_div_assoc]
      gcongr
    -- the lift errors
    have hlift := abs_jetLift_sub_le hL hTρ hy (fundamentalSolution d a R) G ht0.le hHmem
    have hGn : ‖G‖ = κ / R ^ d * R := by
      rw [hGdef, norm_smul, Real.norm_of_nonneg (by positivity), ← hRdef]
    rw [hGn] at hlift
    have hlift' := jetLift_errors_le hd1 hκ0.le hCL0 hr0 hrx hρ0.le (by linarith)
    -- the combination
    have e : g y x - jetLift L (fundamentalSolution d a R) G t H y =
        (g y x - fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖) +
          (fundamentalSolution d a ‖toEuclidean x - toEuclidean y‖ -
            fundamentalSolution d a R -
            dipoleKernel d a (toEuclidean (b 0).1) (toEuclidean y - toEuclidean (b 0).1)
              (toEuclidean x) -
            dipoleDerivKernel d a (toEuclidean (b 0).1) (toEuclidean y - toEuclidean (b 0).1)
              (toEuclidean y - toEuclidean (b 0).1) (toEuclidean x) / 2) -
          (jetLift L (fundamentalSolution d a R) G t H y -
            (fundamentalSolution d a R + ⟪G, toEuclidean y - toEuclidean (b 0).1⟫_ℝ +
              t * (⟪toEuclidean y - toEuclidean (b 0).1,
                H.toEuclideanLin (toEuclidean y - toEuclidean (b 0).1)⟫_ℝ / 2))) := by
      rw [hG_inner, ← hH_inner]
      ring
    rw [e]
    refine (abs_add_sub_le_add_add _ _ _).trans ?_
    have hsum : max Cg 0 * 2 ^ d * r ^ ((3 : ℝ) / 2 - d) + KT * (ρ ^ 3 / r ^ (d + 1)) +
        CL * κ * (1 + (d + 1) / 2) * (ρ ^ ((7 : ℝ) / 8) / r ^ (d - 1)) ≤ CE * Eb :=
      close_add_add_le (mul_nonneg hCg0 (by positivity)) hKT
      (by positivity : 0 ≤ CL * κ * (1 + (d + 1) / 2)) (by positivity) (by positivity)
      (by positivity) le_rfl le_rfl le_rfl
    have hEb1 : CE * Eb ≤ (CE + 1) * Eb := by linarith
    have hT₃'' := hT₃.trans hT₃'
    have hl'' := hlift.trans hlift'
    linarith
  -- the pairing of the harmonic function `u - v` with the two dipoles
  set v := jetLift L (fundamentalSolution d a R) G t H with hvdef
  set E' := (CE + 1) * Eb with hE'def
  have hE' : 0 < E' := by positivity
  have hh : ∀ w ∈ clusterBall ω (b 0).1 ρ,
      laplacian ω (fun y => E'⁻¹ * (g y x - v y)) w = 0 := by
    intro w hw
    obtain ⟨hwV, hwx₁⟩ := mem_clusterBall.1 hw
    have hwx : w ≠ x := fun h => by
      rw [h, hRd] at hwx₁
      linarith
    rw [laplacian_const_mul_apply, laplacian_sub_apply, (hg x hxV).1 w hwV,
      laplacian_jetLift hL _ G t H hwV]
    simp only [hwx, ↓reduceIte, sub_zero, mul_zero]
  have hN : ballSup ω (b 0).1 ρ (fun y => E'⁻¹ * (g y x - v y)) ≤ 1 :=
    ballSup_le zero_le_one fun y hy => by
      rw [abs_mul, abs_of_pos (inv_pos.2 hE'), inv_mul_le_iff₀ hE', mul_one]
      exact hball y hy
  set F := ‖∑ i, c i • liftDiff Φ (b i)‖ / ρ +
    dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * (∑ i, ‖c i • liftDiff Φ (b i)‖) / ρ ^ 2 +
    T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) / ρ ^ ((15 : ℝ) / 16)) *
      (∑ i, |c i|) / ρ ^ 2 with hFdef
  have htest : |∑ i, c i * bondDiff (fun y => E'⁻¹ * (g y x - v y)) (b i)| ≤ Ct * F :=
    abs_sum_mul_bondDiff_le_of_lt c hL hL' hL'' (by linarith) hTs hsρ hx hy hΦ.of_center hΦL
      hCd hD hh hN
  have hsplit : ∑ i, c i * bondDiff (fun y => E'⁻¹ * (g y x - v y)) (b i) =
      E'⁻¹ * (∑ i, c i * bondDiff (fun y => g y x) (b i) - ∑ i, c i * bondDiff v (b i)) := by
    simp only [bondDiff, Fin.sum_univ_two]
    ring
  rw [hsplit, abs_mul, abs_of_pos (inv_pos.2 hE'), inv_mul_le_iff₀ hE'] at htest
  -- the pairing of the jet
  have hA := abs_sum_mul_bondDiff_jetLift_sub_le c hL hL' hL'' (by linarith) hTs hx hy
    hΦ.of_center hΦL (fundamentalSolution d a R) G ht0.le hHmem
  rw [← hvdef] at hA
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) with hsdef
  set S₁ := ∑ i, ‖c i • liftDiff Φ (b i)‖ with hS₁def
  set S₀ := ∑ i, |c i| with hS₀def
  set K := 4 * CL ^ 3 + 8 * CL ^ 2 + CL + 2 with hKdef
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hs0 : 0 ≤ s := dist_nonneg
  have hF0 : 0 ≤ F :=
    add_nonneg (add_nonneg (div_nonneg (norm_nonneg _) hρ0.le)
      (div_nonneg (mul_nonneg hs0 hS₁) (sq_nonneg _)))
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _)
        (add_nonneg zero_le_one (div_nonneg hs0 (Real.rpow_nonneg hρ0.le _)))) hS₀)
        (sq_nonneg _))
  have hK0 : 0 ≤ K := by positivity
  have hP₂ : 0 ≤ (s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / r ^ d :=
    div_nonneg (add_nonneg (mul_nonneg (Real.rpow_nonneg hs0 _) hS₁)
      (mul_nonneg (sq_nonneg _) hS₀)) (pow_nonneg hr0.le _)
  have hP₃ : 0 ≤ s ^ 2 * S₁ / r ^ (d + 1) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hS₁) (pow_nonneg hr0.le _)
  have hA' : t * K * (s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) ≤
      κ * (d + 1) * K * ((s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / r ^ d) := by
    rw [htdef, show κ * (d + 1) / R ^ d * K * (s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) =
      κ * (d + 1) * K * ((s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / R ^ d) by ring]
    have hnum : 0 ≤ s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀ :=
      add_nonneg (mul_nonneg (Real.rpow_nonneg hs0 _) hS₁) (mul_nonneg (sq_nonneg T₀) hS₀)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum (pow_pos hr0 d)
      (pow_le_pow_left₀ hr0.le hrx d)) (mul_nonneg (by positivity) hK0)
  -- the first-order expansion of the dipole field of the second pole
  have hw : ‖toEuclidean (b 1).1 - toEuclidean (b 0).1‖ = s := (dist_eq_norm _ _).symm
  have hE5 := hDip (toEuclidean x) (toEuclidean (b 0).1) (toEuclidean (b 1).1)
    (c 1 • liftDiff Φ (b 1)) hX₁X (by rw [hw, ← hRdef]; linarith)
  rw [hw, ← hRdef] at hE5
  have hA₂ : ‖c 1 • liftDiff Φ (b 1)‖ ≤ S₁ := by
    rw [hS₁def, Fin.sum_univ_two]
    linarith [norm_nonneg (c 0 • liftDiff Φ (b 0))]
  have hE5' : KD * ‖c 1 • liftDiff Φ (b 1)‖ * s ^ 2 / R ^ (d + 1) ≤
      KD * (s ^ 2 * S₁ / r ^ (d + 1)) := by
    rw [show KD * ‖c 1 • liftDiff Φ (b 1)‖ * s ^ 2 / R ^ (d + 1) =
      KD * (s ^ 2 * ‖c 1 • liftDiff Φ (b 1)‖ / R ^ (d + 1)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (mul_nonneg (sq_nonneg _) hS₁)
      (mul_le_mul_of_nonneg_left hA₂ (sq_nonneg _)) (pow_pos hr0 _)
      (pow_le_pow_left₀ hr0.le hrx _)) hKD
  -- the combination
  have hlin : ⟪G, ∑ i, c i • liftDiff Φ (b i)⟫_ℝ + t * (c 1 * ⟪liftDiff Φ (b 1),
      H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ) =
      dipoleKernel d a (toEuclidean (b 0).1) (c 0 • liftDiff Φ (b 0)) (toEuclidean x) +
        dipoleKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1)) (toEuclidean x) +
        dipoleDerivKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1))
          (toEuclidean (b 1).1 - toEuclidean (b 0).1) (toEuclidean x) := by
    rw [Fin.sum_univ_two, inner_add_right, hG_inner, hG_inner, ← hH_inner,
      real_inner_smul_left]
  rw [hlin] at hA
  rw [dipolePotential_eq_sum_bondDiff hsymm c hx hy hxV]
  have e : ∑ i, c i * bondDiff (fun z => g z x) (b i) -
      ∑ i, dipoleKernel d a (toEuclidean (b i).1) (c i • liftDiff Φ (b i)) (toEuclidean x) =
      (∑ i, c i * bondDiff (fun y => g y x) (b i) - ∑ i, c i * bondDiff v (b i)) +
        (∑ i, c i * bondDiff v (b i) -
          (dipoleKernel d a (toEuclidean (b 0).1) (c 0 • liftDiff Φ (b 0)) (toEuclidean x) +
            dipoleKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1)) (toEuclidean x) +
            dipoleDerivKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1))
              (toEuclidean (b 1).1 - toEuclidean (b 0).1) (toEuclidean x))) -
        (dipoleKernel d a (toEuclidean (b 1).1) (c 1 • liftDiff Φ (b 1)) (toEuclidean x) -
          dipoleKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1)) (toEuclidean x) -
          dipoleDerivKernel d a (toEuclidean (b 0).1) (c 1 • liftDiff Φ (b 1))
            (toEuclidean (b 1).1 - toEuclidean (b 0).1) (toEuclidean x)) := by
    simp only [Fin.sum_univ_two]
    ring
  rw [e]
  refine (abs_add_sub_le_add_add _ _ _).trans ?_
  have hsum : Ct * (CE + 1) * (Eb * F) +
      κ * (d + 1) * K * ((s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / r ^ d) +
      KD * (s ^ 2 * S₁ / r ^ (d + 1)) ≤
      (Ct * (CE + 1) + κ * (d + 1) * K + KD) *
        (Eb * F + (s ^ ((7 : ℝ) / 8) * S₁ + T₀ ^ 2 * S₀) / r ^ d + s ^ 2 * S₁ / r ^ (d + 1)) :=
    close_add_add_le (mul_nonneg hCt0 (by linarith)) (mul_nonneg (by positivity) hK0) hKD
      (mul_nonneg hEb0.le hF0) hP₂ hP₃ le_rfl le_rfl le_rfl
  have hE'F : E' * (Ct * F) = Ct * (CE + 1) * (Eb * F) := by
    rw [hE'def]
    ring
  have hA'' := hA.trans hA'
  have hE5'' := hE5.trans hE5'
  rw [hE'F] at htest
  linarith

end SandpileBall
