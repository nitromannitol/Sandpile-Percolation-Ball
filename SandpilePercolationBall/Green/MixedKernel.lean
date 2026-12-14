import SandpilePercolationBall.Green.MixedKernelGradient

/-!
# The mixed kernel

Let `g` be a symmetric Green function of the infinite cluster `V` normalized at infinity by `Γ`,
with the bound `(dg)` beyond the thresholds `T`. For bonds `i = (x_i, k)` and `j = (x_j, l)` with
all four endpoints in `V` (open or closed), write `b_i = δ_{x_i} - δ_{y_i}`, `y_i = x_i + e_k`,
`ξ_i = Φ x_i - Φ y_i` for a coordinate lift `Φ`, and
`K_ij = b_iᵀ G b_j = D_j D_i g = g(x_i, x_j) - g(y_i, x_j) - g(x_i, y_j) + g(y_i, y_j)`.
This file proves the display `(mixed)` of the manuscript: if all scales `s ≥ T₀` are good at
`x_i` and at `x_j`, and `r = |x_i - x_j| ≥ T₀²`, then with `n = (x_i - x_j) / r`,

  `|K_ij - ξ_iᵀ (I - d n nᵀ) ξ_j / (d ω_d a r^d)| ≤ C T₀² r^{-d - 1/128}`

(`exists_abs_bondDiff_bondDiff_green_sub_le`). The leading term is `-ξ_iᵀ D²Γ(x_i - x_j) ξ_j`
for the Hessian `D²Γ` of `X ↦ Γ(|X|)`, in every dimension `d ≥ 2`
(`exists_abs_bondDiff_bondDiff_green_add_fderiv_fderiv_le`). The factor `T₀²` collects the
polylogarithmic thresholds: one `T₀` from `|ξ_i|` and from `(dif)` at `x_i`, one from `(dif)` at
`x_j`.

## Proof

By symmetry, `F(y) = D_i g(·, y)` agrees on `V` with `y ↦ g(y, x_i) - g(y, y_i)`, which is
harmonic on `V` away from `x_i` and `y_i`. By the one-sided estimate
(`exists_abs_bondDiff_green_sub_le`), `F` is within `C T₀ r^{1 - d - 1/32}` of the dipole
potential `Ψ(y) = ξ_i · ∇Γ(x_i - y)` on `V ∩ B_s(x_j)`, `s = r^{63/64}`. Subtracting the constant
and the linear Taylor term of `Ψ` at `x_j`, corrected by the coordinate lift, leaves a harmonic
function of size `C T₀ (r^{1 - d - 1/32} + s² r^{-1-d} + r^{-d} s^{1 - 1/8})` on `V ∩ B_s(x_j)`,
whose difference across `j` costs a further `C T₀ / s` by `(dif)`
(`abs_green_sub_sub_green_sub_sub_le_of_scale`). Relative to `T₀² r^{-d}` the three terms give
`r^{-1/64}`, `r^{-1/64}` and `r^{-63/512}`.

## Main results

* `abs_green_sub_sub_green_sub_sub_le_of_scale`: the mixed kernel at a fixed scale.
* `exists_abs_bondDiff_bondDiff_green_sub_le`: the estimate `(mixed)`.
* `exists_abs_bondDiff_bondDiff_green_add_fderiv_fderiv_le`: the same, with the leading term
  written as `-ξ_iᵀ D²Γ(x_i - x_j) ξ_j`.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- **The mixed kernel at a fixed scale.** Let `(x, x')` and `(z, z')` be pairs of neighbouring
sites of the infinite cluster at distance `r = |x - z| ≥ 2`, let `g` be a symmetric normalized
Green function, and let `0 < s ≤ r / 4`. Suppose that `D g(·, w) = g(x, w) - g(x', w)` is within
`A` of the dipole potential `κ ⟪ξ, w - x⟫ / |w - x|^d` on `V ∩ B_s(z)`, where `ξ = Φ x - Φ x'` and
`κ = 1 / (d ω_d a)`, that the differences across `(z, z')` of functions harmonic on `V ∩ B_s(z)`
are bounded by `M N_s`, and that `Φ` satisfies the lift bound `Λ` on `V ∩ B_s(z)`. Then the
difference of `D g(·, z) - D g(·, z')` and the derivative of the dipole potential at `z` in the
direction `ξ' = Φ z - Φ z'` is bounded by `M` times the sum of `A`, the Taylor error
`K |ξ| s² / r^{d+1}` and the lift error `κ (d + 1) |ξ| r^{-d} Λ`. -/
theorem abs_green_sub_sub_green_sub_sub_le_of_scale {a K M Λ A s : ℝ} {ω : Config d}
    {g : Site d → Site d → ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hK0 : 0 ≤ K)
    (hK : ∀ X W₀ W ξ : Space d, W₀ ≠ X → ‖W - W₀‖ ≤ ‖X - W₀‖ / 4 →
      |(d * unitBallVolume d * a)⁻¹ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪ξ, W₀ - X⟫_ℝ / ‖W₀ - X‖ ^ d) -
          (d * unitBallVolume d * a)⁻¹ * (⟪ξ, W - W₀⟫_ℝ / ‖X - W₀‖ ^ d -
            d * ⟪ξ, X - W₀⟫_ℝ * ⟪X - W₀, W - W₀⟫_ℝ / ‖X - W₀‖ ^ (d + 2))| ≤
        K * ‖ξ‖ * ‖W - W₀‖ ^ 2 / ‖X - W₀‖ ^ (d + 1))
    (hg : IsNormalizedGreenFunction d a ω g)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    {x x' z z' : Site d} {Φ : Site d → Space d} (hx : x ∈ infiniteCluster ω)
    (hx' : x' ∈ infiniteCluster ω) (hz : z ∈ infiniteCluster ω) (hz' : z' ∈ infiniteCluster ω)
    (hxx' : dist (toEuclidean x') (toEuclidean x) ≤ 1)
    (hΦ : ∀ w ∈ infiniteCluster ω, laplacian ω Φ w = 0)
    (hdif : ∀ h : Site d → ℝ, (∀ w ∈ clusterBall ω z s, laplacian ω h w = 0) →
      |h z - h z'| ≤ M * ballSup ω z s h) (hM : 0 ≤ M)
    (hlift : ∀ w ∈ clusterBall ω z s, ‖Φ w - Φ z - (toEuclidean w - toEuclidean z)‖ ≤ Λ)
    (hΛ : 0 ≤ Λ) (hA : 0 ≤ A)
    (hstep : ∀ w ∈ clusterBall ω z s, |g x w - g x' w - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ x - Φ x', toEuclidean w - toEuclidean x⟫_ℝ /
          ‖toEuclidean w - toEuclidean x‖ ^ d)| ≤ A)
    (hs : 0 < s) (hsr : s ≤ dist (toEuclidean x) (toEuclidean z) / 4)
    (hr : 2 ≤ dist (toEuclidean x) (toEuclidean z)) :
    |(g x z - g x' z) - (g x z' - g x' z') - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ x - Φ x', Φ z - Φ z'⟫_ℝ / dist (toEuclidean x) (toEuclidean z) ^ d -
          d * ⟪Φ x - Φ x', toEuclidean x - toEuclidean z⟫_ℝ *
            ⟪toEuclidean x - toEuclidean z, Φ z - Φ z'⟫_ℝ /
              dist (toEuclidean x) (toEuclidean z) ^ (d + 2))| ≤
      M * (A + K * ‖Φ x - Φ x'‖ * s ^ 2 / dist (toEuclidean x) (toEuclidean z) ^ (d + 1) +
        (d * unitBallVolume d * a)⁻¹ * (d + 1) * ‖Φ x - Φ x'‖ /
          dist (toEuclidean x) (toEuclidean z) ^ d * Λ) := by
  set X := toEuclidean x
  set Z := toEuclidean z
  set r := dist X Z with hr_def
  set ξ := Φ x - Φ x' with hξ
  set κ := (d * unitBallVolume d * a)⁻¹ with hκ
  have hr0 : 0 < r := by linarith
  have hrn : ‖X - Z‖ = r := by rw [hr_def, dist_eq_norm]
  have hκ0 : 0 ≤ κ := inv_nonneg.2 (by have := unitBallVolume_pos d; positivity)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  -- the corrected linear Taylor term of the dipole potential at `z`
  set v : Space d := κ • ((r ^ d)⁻¹ • ξ - (d * ⟪ξ, X - Z⟫_ℝ * (r ^ (d + 2))⁻¹) • (X - Z))
    with hv
  have hvinner : ∀ w, ⟪v, w⟫_ℝ =
      κ * (⟪ξ, w⟫_ℝ / r ^ d - d * ⟪ξ, X - Z⟫_ℝ * ⟪X - Z, w⟫_ℝ / r ^ (d + 2)) := fun w => by
    rw [hv, real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    ring
  have hvnorm : ‖v‖ ≤ κ * (d + 1) * ‖ξ‖ / r ^ d := by
    have h₁ : |d * ⟪ξ, X - Z⟫_ℝ * (r ^ (d + 2))⁻¹| * ‖X - Z‖ ≤ d * ‖ξ‖ / r ^ d := by
      rw [abs_mul, abs_mul, abs_of_nonneg hd0, abs_of_pos (inv_pos.2 (pow_pos hr0 _)), hrn]
      calc d * |⟪ξ, X - Z⟫_ℝ| * (r ^ (d + 2))⁻¹ * r ≤ d * (‖ξ‖ * r) * (r ^ (d + 2))⁻¹ * r := by
            gcongr
            exact (abs_real_inner_le_norm _ _).trans_eq (by rw [hrn])
        _ = d * ‖ξ‖ / r ^ d := by rw [pow_add]; field_simp
    have h₂ : ‖(r ^ d)⁻¹ • ξ‖ = ‖ξ‖ / r ^ d := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    calc ‖v‖ = κ * ‖(r ^ d)⁻¹ • ξ - (d * ⟪ξ, X - Z⟫_ℝ * (r ^ (d + 2))⁻¹) • (X - Z)‖ := by
          rw [hv, norm_smul, Real.norm_of_nonneg hκ0]
      _ ≤ κ * (‖ξ‖ / r ^ d + d * ‖ξ‖ / r ^ d) := by
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [h₂, norm_smul, Real.norm_eq_abs]
          linarith
      _ = κ * (d + 1) * ‖ξ‖ / r ^ d := by ring
  -- `y ↦ g(y, x) - g(y, x')` is harmonic on `V ∩ B_s(z)`
  have hfar : ∀ w ∈ clusterBall ω z s, w ≠ x ∧ w ≠ x' := by
    intro w hw
    have h₁ := (mem_clusterBall.1 hw).2
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at h₁
      linarith
    · rw [h] at h₁
      have h₄ := dist_triangle X (toEuclidean x') Z
      rw [dist_comm X (toEuclidean x')] at h₄
      linarith
  have hharm : ∀ w ∈ clusterBall ω z s,
      laplacian ω (fun y => g y x - g y x') w = 0 := by
    intro w hw
    have hwV := (mem_clusterBall.1 hw).1
    obtain ⟨hwx, hwx'⟩ := hfar w hw
    rw [laplacian_sub_apply ω (fun y => g y x) (fun y => g y x'), (hg x hx).1 w hwV,
      (hg x' hx').1 w hwV]
    simp [hwx, hwx']
  have hN : 0 ≤ A + K * ‖ξ‖ * s ^ 2 / r ^ (d + 1) + κ * (d + 1) * ‖ξ‖ / r ^ d * Λ := by
    positivity
  have key := abs_sub_sub_inner_le_of_abs_le hΦ hdif hM hN hharm v
    (c := κ * (⟪ξ, Z - X⟫_ℝ / ‖Z - X‖ ^ d)) ?_
  · rw [hvinner, hsymm z hz x hx, hsymm z hz x' hx', hsymm z' hz' x hx,
      hsymm z' hz' x' hx'] at key
    exact key
  intro w hw
  set W := toEuclidean w
  obtain ⟨hwV, hwz⟩ := mem_clusterBall.1 hw
  have hWZ : ‖W - Z‖ ≤ s := by rw [← dist_eq_norm]; exact hwz.le
  -- the one-sided estimate
  have h₁ := hstep w hw
  -- the Taylor error of the dipole potential
  have h₂ : |κ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d) - κ * (⟪ξ, Z - X⟫_ℝ / ‖Z - X‖ ^ d) -
      ⟪v, W - Z⟫_ℝ| ≤ K * ‖ξ‖ * s ^ 2 / r ^ (d + 1) := by
    have hZX : Z ≠ X := fun h => by rw [hr_def, h, dist_self] at hr0; exact lt_irrefl _ hr0
    have := hK X Z W ξ hZX (by rw [hrn]; linarith)
    rw [hrn] at this
    rw [hvinner]
    refine this.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hWZ 2) (by positivity)) (by positivity))
  -- the lift error
  have h₃ : |⟪v, (W - Z) - (Φ w - Φ z)⟫_ℝ| ≤ κ * (d + 1) * ‖ξ‖ / r ^ d * Λ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev]
    exact mul_le_mul hvnorm (hlift w hw) (norm_nonneg _) (by positivity)
  have hid : g w x - g w x' - κ * (⟪ξ, Z - X⟫_ℝ / ‖Z - X‖ ^ d) - ⟪v, Φ w - Φ z⟫_ℝ =
      (g x w - g x' w - κ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d)) +
        (κ * (⟪ξ, W - X⟫_ℝ / ‖W - X‖ ^ d) - κ * (⟪ξ, Z - X⟫_ℝ / ‖Z - X‖ ^ d) -
          ⟪v, W - Z⟫_ℝ) + ⟪v, (W - Z) - (Φ w - Φ z)⟫_ℝ := by
    rw [inner_sub_right v (W - Z) (Φ w - Φ z), hsymm w hwV x hx, hsymm w hwV x' hx']
    ring
  rw [hid]
  exact (abs_add_three _ _ _).trans (by linarith)
/-- The scalar bound behind the mixed kernel, at the scale `s = u^126`, `u = r^{1/128}`. -/
private theorem step_two_bound {u T₀ Cp C₁ K κ ξn : ℝ} (hu : 2 ≤ u) (hCp : 0 ≤ Cp)
    (hC₁ : 0 ≤ C₁) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hT₀ : 0 ≤ T₀)
    (hξ : ξn ≤ Cp * T₀) :
    Cp * (T₀ / u ^ 126) * (C₁ * T₀ * (u ^ 128) ^ (1 - (d : ℝ) - 1 / 32) +
        K * ξn * (u ^ 126) ^ 2 / (u ^ 128) ^ (d + 1) +
        κ * (d + 1) * ξn / (u ^ 128) ^ d * (Cp * (u ^ 126) ^ ((1 : ℝ) - 1 / 8))) ≤
      Cp * (C₁ + K * Cp + κ * (d + 1) * Cp * Cp) * T₀ ^ 2 *
        (u ^ 128) ^ (-(d : ℝ) - 1 / 128) := by
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set R := (u ^ 128) ^ d with hR
  have hR0 : 0 < R := by positivity
  have e₁ : (u ^ 128) ^ (1 - (d : ℝ) - 1 / 32) = u ^ 124 / R := by
    rw [hR, ← pow_mul, ← Real.rpow_natCast u 128, ← Real.rpow_mul hu0.le,
      show ((128 : ℕ) : ℝ) * (1 - (d : ℝ) - 1 / 32) = ((124 : ℕ) : ℝ) - ((128 * d : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_sub hu0, Real.rpow_natCast, Real.rpow_natCast]
  have e₂ : (u ^ 128) ^ (-(d : ℝ) - 1 / 128) = (u * R)⁻¹ := by
    rw [hR, ← pow_mul, ← Real.rpow_natCast u 128, ← Real.rpow_mul hu0.le,
      show ((128 : ℕ) : ℝ) * (-(d : ℝ) - 1 / 128) = -((1 + 128 * d : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_neg hu0.le, Real.rpow_natCast, pow_add, pow_one]
  have e₃ : (u ^ 128) ^ (d + 1) = R * u ^ 128 := by rw [hR, pow_succ]
  have b : (u ^ 126) ^ ((1 : ℝ) - 1 / 8) ≤ u ^ 111 :=
    pow_rpow_le_pow_of_mul_le hu1 (by norm_num)
  rw [e₁, e₂, e₃]
  have hinv : 1 / u ≤ 1 := (div_le_one hu0).2 hu1
  have hinv' : 1 / u ^ 14 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hu1)
  have t₁ : Cp * (T₀ / u ^ 126) * (C₁ * T₀ * (u ^ 124 / R)) ≤
      Cp * C₁ * T₀ ^ 2 * (u * R)⁻¹ := by
    have e : Cp * (T₀ / u ^ 126) * (C₁ * T₀ * (u ^ 124 / R)) =
        Cp * C₁ * T₀ ^ 2 * (u * R)⁻¹ * (1 / u) := by
      field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) hinv
  have t₂ : Cp * (T₀ / u ^ 126) * (K * ξn * (u ^ 126) ^ 2 / (R * u ^ 128)) ≤
      Cp * (K * Cp) * T₀ ^ 2 * (u * R)⁻¹ := by
    have e : Cp * (T₀ / u ^ 126) * (K * (Cp * T₀) * (u ^ 126) ^ 2 / (R * u ^ 128)) =
        Cp * (K * Cp) * T₀ ^ 2 * (u * R)⁻¹ * (1 / u) := by
      field_simp
    calc Cp * (T₀ / u ^ 126) * (K * ξn * (u ^ 126) ^ 2 / (R * u ^ 128))
        ≤ Cp * (T₀ / u ^ 126) * (K * (Cp * T₀) * (u ^ 126) ^ 2 / (R * u ^ 128)) := by gcongr
      _ = Cp * (K * Cp) * T₀ ^ 2 * (u * R)⁻¹ * (1 / u) := e
      _ ≤ Cp * (K * Cp) * T₀ ^ 2 * (u * R)⁻¹ := mul_le_of_le_one_right (by positivity) hinv
  have t₃ : Cp * (T₀ / u ^ 126) * (κ * (d + 1) * ξn / R * (Cp * (u ^ 126) ^ ((1 : ℝ) - 1 / 8))) ≤
      Cp * (κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ := by
    have e : Cp * (T₀ / u ^ 126) * (κ * (d + 1) * (Cp * T₀) / R * (Cp * u ^ 111)) =
        Cp * (κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ * (1 / u ^ 14) := by
      field_simp
    calc Cp * (T₀ / u ^ 126) * (κ * (d + 1) * ξn / R * (Cp * (u ^ 126) ^ ((1 : ℝ) - 1 / 8)))
        ≤ Cp * (T₀ / u ^ 126) * (κ * (d + 1) * (Cp * T₀) / R * (Cp * u ^ 111)) := by gcongr
      _ = Cp * (κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ * (1 / u ^ 14) := e
      _ ≤ Cp * (κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ :=
          mul_le_of_le_one_right (by positivity) hinv'
  have hsplit : Cp * (T₀ / u ^ 126) * (C₁ * T₀ * (u ^ 124 / R) +
      K * ξn * (u ^ 126) ^ 2 / (R * u ^ 128) +
      κ * (d + 1) * ξn / R * (Cp * (u ^ 126) ^ ((1 : ℝ) - 1 / 8))) =
      Cp * (T₀ / u ^ 126) * (C₁ * T₀ * (u ^ 124 / R)) +
        Cp * (T₀ / u ^ 126) * (K * ξn * (u ^ 126) ^ 2 / (R * u ^ 128)) +
        Cp * (T₀ / u ^ 126) * (κ * (d + 1) * ξn / R * (Cp * (u ^ 126) ^ ((1 : ℝ) - 1 / 8))) := by
    ring
  have hfin : Cp * C₁ * T₀ ^ 2 * (u * R)⁻¹ + Cp * (K * Cp) * T₀ ^ 2 * (u * R)⁻¹ +
      Cp * (κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ =
      Cp * (C₁ + K * Cp + κ * (d + 1) * Cp * Cp) * T₀ ^ 2 * (u * R)⁻¹ := by ring
  rw [hsplit]
  linarith

/-- **The mixed kernel `(mixed)`.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`,
`C₀` and `Cg`, with the following property. Let `g` be a symmetric normalized Green function
with `(dg)` beyond the thresholds `T`, and let `i = (x_i, k)` and `j = (x_j, l)` be bonds with all
four endpoints in the infinite cluster (open or closed), such that all scales `s ≥ T₀` are good at
`x_i` and at `x_j`, with `T₀ ≥ T₁`. Let `Φ` be a coordinate lift, `ξ_i = Φ x_i - Φ y_i`,
`ξ_j = Φ x_j - Φ y_j`, `r = |x_i - x_j|` and `n = (x_i - x_j) / r`. If `r ≥ T₀²`, then
`K_ij = b_iᵀ G b_j = D_j D_i g` satisfies
`|K_ij - ξ_iᵀ (I - d n nᵀ) ξ_j / (d ω_d a r^d)| ≤ C T₀² r^{-d - 1/128}`.

By symmetry, `y ↦ D_i g(·, y)` is harmonic away from `x_i, y_i`; it is close to the dipole
potential `ξ_i · ∇Γ(x_i - y)` near `x_j` (`exists_abs_bondDiff_green_sub_le`), and the
corrected linear Taylor term of the dipole potential at `x_j` and `(dif)` at the scale
`s = r^{63/64}` give the result. -/
theorem exists_abs_bondDiff_bondDiff_green_sub_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      T₀ ^ 2 ≤ dist (toEuclidean i.1) (toEuclidean j.1) →
      |bondDiff (fun y => bondDiff (fun x => g x y) i) j -
          (⟪Φ i.1 - Φ (i.1 + unitVec i.2), Φ j.1 - Φ (j.1 + unitVec j.2)⟫_ℝ -
            d * ⟪Φ i.1 - Φ (i.1 + unitVec i.2), (dist (toEuclidean i.1) (toEuclidean j.1))⁻¹ •
                (toEuclidean i.1 - toEuclidean j.1)⟫_ℝ *
              ⟪Φ j.1 - Φ (j.1 + unitVec j.2), (dist (toEuclidean i.1) (toEuclidean j.1))⁻¹ •
                (toEuclidean i.1 - toEuclidean j.1)⟫_ℝ) /
            (d * unitBallVolume d * a * dist (toEuclidean i.1) (toEuclidean j.1) ^ d)| ≤
        C * T₀ ^ 2 * dist (toEuclidean i.1) (toEuclidean j.1) ^ (-(d : ℝ) - 1 / 128) := by
  obtain ⟨C₁, T₁', hC₁, hT₁', hone⟩ := exists_abs_bondDiff_green_sub_le hd ha hθ C₀ Cg
  obtain ⟨Cp, Tp, hCp, hTp, hP⟩ := exists_lift_bounds hd ha hθ C₀ Cg
  obtain ⟨K, hK0, hK⟩ := exists_abs_dipole_sub_sub_le (a := a) hd ha
  have hD : 0 < (d : ℝ) * unitBallVolume d * a := by
    have := unitBallVolume_pos d
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hκ0 : 0 ≤ (d * unitBallVolume d * a)⁻¹ := inv_nonneg.2 hD.le
  refine ⟨Cp * (C₁ + K * Cp + (d * unitBallVolume d * a)⁻¹ * (d + 1) * Cp * Cp),
    max (max T₁' Tp) (2 ^ 64), by positivity, le_max_of_le_left (le_max_of_le_left hT₁'), ?_⟩
  intro ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hx hx' hz hz' z₀ Φ hΦ hr
  have hT₀₁ : T₁' ≤ T₀ := (le_max_left _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀p : Tp ≤ T₀ := (le_max_right _ _).trans ((le_max_left _ _).trans hT₀)
  have hT₀64 : (2 : ℝ) ^ 64 ≤ T₀ := (le_max_right _ _).trans hT₀
  have hT₀0 : 0 ≤ T₀ := le_trans (by norm_num) hT₀64
  obtain ⟨hξ, -, -⟩ := hP ω g T hg hG i.1 T₀ hT₀p hgi hx z₀ Φ hΦ
  obtain ⟨-, hlift, hdif⟩ := hP ω g T hg hG j.1 T₀ hT₀p hgj hz z₀ Φ hΦ
  set r := dist (toEuclidean i.1) (toEuclidean j.1) with hr_def
  have hr0 : 0 ≤ r := dist_nonneg
  set u := r ^ (1 / 128 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hr0 _
  have hu128 : u ^ 128 = r := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hr0]
    norm_num
  have hT₀u : T₀ ≤ u ^ 64 := by
    have h : T₀ ^ 2 ≤ (u ^ 64) ^ 2 := by rw [← pow_mul, hu128]; exact hr
    exact (pow_le_pow_iff_left₀ hT₀0 (pow_nonneg hu0 _) (by norm_num)).1 h
  have hu2 : 2 ≤ u :=
    (pow_le_pow_iff_left₀ (by norm_num) hu0 (by norm_num : (64 : ℕ) ≠ 0)).1
      (hT₀64.trans hT₀u)
  have hs : T₀ ≤ u ^ 126 := hT₀u.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hsr : u ^ 126 ≤ r / 4 := by
    have h4 : (2 : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by norm_num) hu2 2
    have h₁ : u ^ 126 * 4 ≤ u ^ 128 := by
      calc u ^ 126 * 4 ≤ u ^ 126 * u ^ 2 := by gcongr; linarith
        _ = u ^ 128 := by ring
    linarith
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ u ^ 128 := le_trans hu2 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hs0 : 0 < u ^ 126 := by positivity
  have hstep : ∀ w ∈ clusterBall ω j.1 (u ^ 126),
      |g i.1 w - g (i.1 + unitVec i.2) w - (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ i.1 - Φ (i.1 + unitVec i.2), toEuclidean w - toEuclidean i.1⟫_ℝ /
          ‖toEuclidean w - toEuclidean i.1‖ ^ d)| ≤
        C₁ * T₀ * r ^ (1 - (d : ℝ) - 1 / 32) := by
    intro w hw
    obtain ⟨hwV, hwj⟩ := mem_clusterBall.1 hw
    have htri := dist_triangle (toEuclidean i.1) (toEuclidean w) (toEuclidean j.1)
    rw [← hr_def] at htri
    exact hone ω g T hg hG i T₀ hT₀₁ hgi hx hx' z₀ Φ hΦ r hr w hwV
      (by rw [dist_comm]; linarith)
  have hM : 0 ≤ Cp * (T₀ / u ^ 126) := by positivity
  have hcore := abs_green_sub_sub_green_sub_sub_le_of_scale hd ha hK0 hK hg hsymm hx hx' hz hz'
    (dist_toEuclidean_add_unitVec i.1 i.2).le hΦ.laplacian_eq_zero
    (fun h hh => hdif (u ^ 126) hs h hh _ hz' (dist_toEuclidean_add_unitVec j.1 j.2).le) hM
    (fun w hw => hlift (u ^ 126) hs w hw) (by positivity) (by positivity) hstep hs0 hsr hr2
  have hr0' : r ≠ 0 := by linarith
  have hlead : (⟪Φ i.1 - Φ (i.1 + unitVec i.2), Φ j.1 - Φ (j.1 + unitVec j.2)⟫_ℝ -
      d * ⟪Φ i.1 - Φ (i.1 + unitVec i.2), r⁻¹ • (toEuclidean i.1 - toEuclidean j.1)⟫_ℝ *
        ⟪Φ j.1 - Φ (j.1 + unitVec j.2), r⁻¹ • (toEuclidean i.1 - toEuclidean j.1)⟫_ℝ) /
      (d * unitBallVolume d * a * r ^ d) =
      (d * unitBallVolume d * a)⁻¹ *
        (⟪Φ i.1 - Φ (i.1 + unitVec i.2), Φ j.1 - Φ (j.1 + unitVec j.2)⟫_ℝ / r ^ d -
          d * ⟪Φ i.1 - Φ (i.1 + unitVec i.2), toEuclidean i.1 - toEuclidean j.1⟫_ℝ *
            ⟪toEuclidean i.1 - toEuclidean j.1, Φ j.1 - Φ (j.1 + unitVec j.2)⟫_ℝ /
              r ^ (d + 2)) := by
    rw [real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (toEuclidean i.1 - toEuclidean j.1) (Φ j.1 - Φ (j.1 + unitVec j.2)),
      pow_add]
    field_simp
  rw [hlead]
  rw [← hr_def] at hcore
  refine hcore.trans ?_
  rw [← hu128]
  exact step_two_bound (d := d) hu2 hCp hC₁ hK0 hκ0 hT₀0
    (hξ _ hx' (dist_toEuclidean_add_unitVec i.1 i.2).le)

/-- **The mixed kernel as a Hessian of `Γ`.** With the constants of
`exists_abs_bondDiff_bondDiff_green_sub_le`, `|K_ij - (-ξ_iᵀ D²Γ(x_i - x_j) ξ_j)| ≤
C T₀² r^{-d - 1/128}`, where `D²Γ` is the Hessian of `X ↦ Γ(|X|)`
(`neg_fderiv_fderiv_fundamentalSolution_norm_apply`). -/
theorem exists_abs_bondDiff_bondDiff_green_add_fderiv_fderiv_le {a θ : ℝ} (hd : 2 ≤ d)
    (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      (∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x) →
      ∀ (i j : Bond d) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T i.1 s) → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T j.1 s) →
      i.1 ∈ infiniteCluster ω → i.1 + unitVec i.2 ∈ infiniteCluster ω →
      j.1 ∈ infiniteCluster ω → j.1 + unitVec j.2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      T₀ ^ 2 ≤ dist (toEuclidean i.1) (toEuclidean j.1) →
      |bondDiff (fun y => bondDiff (fun x => g x y) i) j +
          fderiv ℝ (fderiv ℝ fun X : Space d => fundamentalSolution d a ‖X‖)
            (toEuclidean i.1 - toEuclidean j.1) (Φ i.1 - Φ (i.1 + unitVec i.2))
            (Φ j.1 - Φ (j.1 + unitVec j.2))| ≤
        C * T₀ ^ 2 * dist (toEuclidean i.1) (toEuclidean j.1) ^ (-(d : ℝ) - 1 / 128) := by
  obtain ⟨C, T₁, hC, hT₁, h⟩ := exists_abs_bondDiff_bondDiff_green_sub_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, fun ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hx hx' hz hz' z Φ hΦ hr => ?_⟩
  have key := h ω g T hg hG hsymm i j T₀ hT₀ hgi hgj hx hx' hz hz' z Φ hΦ hr
  have hX : toEuclidean i.1 - toEuclidean j.1 ≠ 0 := by
    intro h0
    rw [dist_eq_norm, h0, norm_zero] at hr
    have hT0 : 0 < T₀ := by linarith
    have := pow_pos hT0 2
    linarith
  have e := neg_fderiv_fderiv_fundamentalSolution_norm_apply (a := a) hd hX
    (Φ i.1 - Φ (i.1 + unitVec i.2)) (Φ j.1 - Φ (j.1 + unitVec j.2))
  rw [← dist_eq_norm] at e
  rw [← e, sub_neg_eq_add] at key
  exact key

end SandpileBall
