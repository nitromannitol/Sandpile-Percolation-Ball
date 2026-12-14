import SandpilePercolationBall.Green.VisibleDiscreteLift

/-!
# Lifts of second-order jets paired with two close dipoles

Section 4.3 of the proof ("Seeing one or two changes"), close dipoles. Let `L` lift the harmonic
polynomials of degree at most two at a center `x₁`. For a constant `c₀`, a vector `G`, a scalar
`t ≥ 0` and a trace-free symmetric matrix `H` of operator norm at most one, the lift of the jet
`Y ↦ c₀ + ⟪G, Y⟫ + t ⟪Y, H Y⟫ / 2` is
`v = c₀ + ⟪G, Φ_L⟫ + t Q_H` (`jetLift`), where `Φ_L` is the coordinate lift built from `L` and
`Q_H = L₂ (quadraticPoly H)`. It is harmonic on the infinite cluster (`laplacian_jetLift`).

* `abs_jetLift_sub_le`: on `V ∩ B_ρ(x₁)`, `ρ ≥ T₀`, the lift is within
  `C |G| ρ^{7/8} + t C ρ^{15/8} / 2` of the jet at `y - x₁`.
* `abs_sum_mul_bondDiff_jetLift_sub_le`: for two bonds `b_i = (x_i, k_i)` with drops `ξ_i`, at
  separation `s = |x₂ - x₁| ≥ T₀`, the pairing `∑ a_i D_i v` is
  `⟪G, B₁⟫ + t a₂ ⟪ξ₂, H (x₂ - x₁)⟫`, `B₁ = ∑ a_i ξ_i`, up to
  `t (K₀ + 1) (s^{7/8} ∑ |a_i ξ_i| + T₀² ∑ |a_i|)`, `K₀ = 4 C³ + 8 C² + C + 1`.
* `jetLift_errors_le`: for the jet of `Γ(|x - ·|)` the lift errors are `O(ρ^{7/8} / r^{d-1})`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- The lift `c₀ + ⟪G, Φ_L⟫ + t Q_H` of the jet `Y ↦ c₀ + ⟪G, Y⟫ + t ⟪Y, H Y⟫ / 2`, where `Φ_L`
is the coordinate lift built from `L₁` and `Q_H = L₂ (quadraticPoly H)`. -/
noncomputable def jetLift (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)) (c₀ : ℝ)
    (G : Space d) (t : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) (y : Site d) : ℝ :=
  c₀ + ⟪G, coordinateLift (L 1) y⟫_ℝ + t * L 2 (quadraticPoly H) y

variable {ω : Config d} {T₀ C : ℝ} {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- The lift of a jet is harmonic on the infinite cluster. -/
theorem laplacian_jetLift {x₁ : Site d} (hL : IsLift ω x₁ T₀ C 2 L) (c₀ : ℝ) (G : Space d)
    (t : ℝ) (H : Matrix (Fin d) (Fin d) ℝ) {y : Site d} (hy : y ∈ infiniteCluster ω) :
    laplacian ω (jetLift L c₀ G t H) y = 0 := by
  have e : jetLift L c₀ G t H =
      fun w => (c₀ + L 1 (innerPoly G) w) + t * L 2 (quadraticPoly H) w := by
    funext w
    rw [jetLift, apply_innerPoly]
  rw [e, laplacian_add_apply, laplacian_add_apply, laplacian_const, laplacian_const_mul_apply,
    (hL.isHomLift 1 (by norm_num)).laplacian_eq_zero _ y hy,
    (hL.isHomLift 2 le_rfl).laplacian_eq_zero _ y hy]
  simp

/-- **The lift error of a jet.** On `V ∩ B_ρ(x₁)`, `ρ ≥ T₀`, the lift `v` of the jet
`Y ↦ c₀ + ⟪G, Y⟫ + t ⟪Y, H Y⟫ / 2` satisfies
`|v(y) - (c₀ + ⟪G, y - x₁⟫ + t ⟪y - x₁, H (y - x₁)⟫ / 2)| ≤ C |G| ρ^{7/8} + t C ρ^{15/8} / 2`. -/
theorem abs_jetLift_sub_le {x₁ : Site d} (hL : IsLift ω x₁ T₀ C 2 L) {ρ : ℝ} (hρ : T₀ ≤ ρ)
    {y : Site d} (hy : y ∈ clusterBall ω x₁ ρ) (c₀ : ℝ) (G : Space d) {t : ℝ} (ht : 0 ≤ t)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceFreeUnitBall d) :
    |jetLift L c₀ G t H y -
        (c₀ + ⟪G, toEuclidean y - toEuclidean x₁⟫_ℝ +
          t * (⟪toEuclidean y - toEuclidean x₁,
            H.toEuclideanLin (toEuclidean y - toEuclidean x₁)⟫_ℝ / 2))| ≤
      C * ‖G‖ * ρ ^ ((7 : ℝ) / 8) + t * (C / 2 * ρ ^ ((15 : ℝ) / 8)) := by
  have hC := hL.nonneg
  have hρ0 : 0 ≤ ρ := dist_nonneg.trans (mem_clusterBall.1 hy).2.le
  have h₁ := (hL.isHomLift 1 (by norm_num)).abs_sub_le (innerPoly G) ρ hρ y hy
  rw [apply_innerPoly, innerPoly_apply, Nat.cast_one,
    show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at h₁
  have h₁' : |⟪G, coordinateLift (L 1) y⟫_ℝ - ⟪G, toEuclidean y - toEuclidean x₁⟫_ℝ| ≤
      C * ‖G‖ * ρ ^ ((7 : ℝ) / 8) :=
    h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (polyNorm_innerPoly_le G) hC) (Real.rpow_nonneg hρ0 _))
  have h₂ := (hL.isHomLift 2 le_rfl).abs_sub_le (quadraticPoly H) ρ hρ y hy
  rw [quadraticPoly_apply hH.2.1, show ((2 : ℕ) : ℝ) - 1 / 8 = 15 / 8 by norm_num] at h₂
  have h₂' : |L 2 (quadraticPoly H) y - ⟪toEuclidean y - toEuclidean x₁,
      H.toEuclideanLin (toEuclidean y - toEuclidean x₁)⟫_ℝ / 2| ≤ C / 2 * ρ ^ ((15 : ℝ) / 8) := by
    refine h₂.trans ?_
    have h := mul_le_mul_of_nonneg_left (polyNorm_quadraticPoly_le hH) hC
    calc C * polyNorm (quadraticPoly H : Space d → ℝ) * ρ ^ ((15 : ℝ) / 8)
        ≤ C * (1 / 2) * ρ ^ ((15 : ℝ) / 8) :=
          mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ0 _)
      _ = C / 2 * ρ ^ ((15 : ℝ) / 8) := by ring
  have e : jetLift L c₀ G t H y -
      (c₀ + ⟪G, toEuclidean y - toEuclidean x₁⟫_ℝ +
        t * (⟪toEuclidean y - toEuclidean x₁,
          H.toEuclideanLin (toEuclidean y - toEuclidean x₁)⟫_ℝ / 2)) =
      (⟪G, coordinateLift (L 1) y⟫_ℝ - ⟪G, toEuclidean y - toEuclidean x₁⟫_ℝ) +
        t * (L 2 (quadraticPoly H) y - ⟪toEuclidean y - toEuclidean x₁,
          H.toEuclideanLin (toEuclidean y - toEuclidean x₁)⟫_ℝ / 2) := by
    rw [jetLift]
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add h₁' ?_)
  rw [abs_mul, abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left h₂' ht

/-- `|a₀ D₀ + a₁ D₁| ≤ (K + 1) (σ (|a₀| n₀ + |a₁| n₁) + T (|a₀| + |a₁|))` when
`|D₀| ≤ (1 + C) T`, `|D₁| ≤ K (n₁ σ + T)`, `C ≤ K` and all of `K, T, σ, n_i` are nonnegative. -/
private theorem abs_add_mul_le_core {a₀ a₁ D₀ D₁ C K T σ n₀ n₁ : ℝ} (hKC : C ≤ K)
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hσ : 0 ≤ σ) (hn₀ : 0 ≤ n₀) (hn₁ : 0 ≤ n₁)
    (hD₀ : |D₀| ≤ (1 + C) * T) (hD₁ : |D₁| ≤ K * (n₁ * σ + T)) :
    |a₀ * D₀ + a₁ * D₁| ≤ (K + 1) * (σ * (|a₀| * n₀ + |a₁| * n₁) + T * (|a₀| + |a₁|)) := by
  have e₀ : |a₀ * D₀| ≤ |a₀| * ((1 + C) * T) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hD₀ (abs_nonneg _)
  have e₁ : |a₁ * D₁| ≤ |a₁| * (K * (n₁ * σ + T)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hD₁ (abs_nonneg _)
  have h₁ := mul_nonneg (sub_nonneg.2 hKC) (mul_nonneg hT (abs_nonneg a₀))
  have h₂ := mul_nonneg (by linarith : (0 : ℝ) ≤ K + 1)
    (mul_nonneg hσ (mul_nonneg (abs_nonneg a₀) hn₀))
  have h₃ := mul_nonneg hσ (mul_nonneg (abs_nonneg a₁) hn₁)
  have h₄ := mul_nonneg hT (abs_nonneg a₁)
  have := abs_add_le (a₀ * D₀) (a₁ * D₁)
  nlinarith

/-- **Two close dipoles paired with the lift of a jet.** Let `L` lift the harmonic polynomials of
degree at most two at `x₁`, `L'` (degree two) and `L''` (degree one) at `x₂`, all beyond
`1 < T₀ ≤ s = |x₂ - x₁|` with constant `C`. Let `Φ` be a coordinate lift with the drops `ξ_i` of
the coordinate lift built from `L`, `B₁ = a₁ ξ₁ + a₂ ξ₂`, `t ≥ 0` and `H` trace-free symmetric of
operator norm at most one. For the lift `v` of the jet `Y ↦ c₀ + ⟪G, Y⟫ + t ⟪Y, H Y⟫ / 2`,
`|∑ a_i D_i v - (⟪G, B₁⟫ + t a₂ ⟪ξ₂, H (x₂ - x₁)⟫)| ≤
  t (K₀ + 1) (s^{7/8} ∑ |a_i ξ_i| + T₀² ∑ |a_i|)` with `K₀ = 4 C³ + 8 C² + C + 1`. -/
theorem abs_sum_mul_bondDiff_jetLift_sub_le {b : Fin 2 → Bond d} (c : Fin 2 → ℝ)
    {L' L'' : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hL : IsLift ω (b 0).1 T₀ C 2 L) (hL' : IsLift ω (b 1).1 T₀ C 2 L')
    (hL'' : IsLift ω (b 1).1 T₀ C 1 L'') (hT₀ : 1 < T₀)
    (hTs : T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
    (hx : ∀ i, (b i).1 ∈ infiniteCluster ω)
    (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω (b 1).1 Φ)
    (hΦL : ∀ i, liftDiff Φ (b i) =
      coordinateLift (L 1) (b i).1 - coordinateLift (L 1) ((b i).1 + unitVec (b i).2))
    (c₀ : ℝ) (G : Space d) {t : ℝ} (ht : 0 ≤ t) {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H ∈ traceFreeUnitBall d) :
    |∑ i, c i * bondDiff (jetLift L c₀ G t H) (b i) -
        (⟪G, ∑ i, c i • liftDiff Φ (b i)⟫_ℝ + t * (c 1 * ⟪liftDiff Φ (b 1),
          H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ))| ≤
      t * (4 * C ^ 3 + 8 * C ^ 2 + C + 2) *
        (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ^ ((7 : ℝ) / 8) *
            ∑ i, ‖c i • liftDiff Φ (b i)‖ + T₀ ^ 2 * ∑ i, |c i|) := by
  have hC := hL.nonneg
  have hdec : ∀ i, bondDiff (jetLift L c₀ G t H) (b i) =
      ⟪G, liftDiff Φ (b i)⟫_ℝ + t * bondDiff (L 2 (quadraticPoly H)) (b i) := by
    intro i
    rw [hΦL i, inner_sub_right]
    simp only [bondDiff, jetLift]
    ring
  have hlin : ∑ i, c i * ⟪G, liftDiff Φ (b i)⟫_ℝ = ⟪G, ∑ i, c i • liftDiff Φ (b i)⟫_ℝ := by
    rw [inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]
  have hsplit : ∑ i, c i * bondDiff (jetLift L c₀ G t H) (b i) -
      (⟪G, ∑ i, c i • liftDiff Φ (b i)⟫_ℝ + t * (c 1 * ⟪liftDiff Φ (b 1),
        H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ)) =
      t * (c 0 * bondDiff (L 2 (quadraticPoly H)) (b 0) +
        c 1 * (bondDiff (L 2 (quadraticPoly H)) (b 1) - ⟪liftDiff Φ (b 1),
          H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ)) := by
    rw [← hlin]
    simp only [hdec, Fin.sum_univ_two]
    ring
  rw [hsplit, abs_mul, abs_of_nonneg ht, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ ht
  have hD₀ : |bondDiff (L 2 (quadraticPoly H)) (b 0)| ≤ (1 + C) * T₀ ^ 2 :=
    (hL.isHomLift 2 le_rfl).abs_sub_quadraticPoly_le hC hT₀ (hx 0) (hy 0)
      (dist_toEuclidean_add_unitVec _ _).le hH
  have hD₁ : |bondDiff (L 2 (quadraticPoly H)) (b 1) - ⟪liftDiff Φ (b 1),
      H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ| ≤
      (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * (‖liftDiff Φ (b 1)‖ *
        dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) :=
    abs_sub_sub_inner_quadraticPoly_le (hL.isHomLift 2 le_rfl) (hL'.isHomLift 2 le_rfl) hL''
      hT₀ hTs le_rfl (hx 1) (hy 1) (dist_toEuclidean_add_unitVec _ _).le hΦ hH
  rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num] at hD₁
  rw [Fin.sum_univ_two, Fin.sum_univ_two, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, show 4 * C ^ 3 + 8 * C ^ 2 + C + 2 = 4 * C ^ 3 + 8 * C ^ 2 + C + 1 + 1 by
      ring]
  exact abs_add_mul_le_core (by linarith [pow_nonneg hC 3, sq_nonneg C]) (by positivity)
    (sq_nonneg _) (Real.rpow_nonneg dist_nonneg _) (norm_nonneg _) (norm_nonneg _) hD₀ hD₁

/-- `κ R / R^d ≤ κ / r^{d-1}` for `0 < r ≤ R`, `κ ≥ 0` and `d ≥ 1`. -/
theorem div_pow_mul_le_div_pow_sub_one {κ r R : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hr : 0 < r)
    (hrR : r ≤ R) : κ / R ^ d * R ≤ κ / r ^ (d - 1) := by
  have hR : 0 < R := hr.trans_le hrR
  have e : κ / R ^ d * R = κ / R ^ (d - 1) := by
    rw [show R ^ d = R ^ (d - 1) * R by rw [← pow_succ, Nat.sub_add_cancel hd]]
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_left hκ (pow_pos hr _) (pow_le_pow_left₀ hr.le hrR _)

/-- The lift errors of the jet of `Γ(|x - ·|)` at `x₁`, whose gradient has size `κ R / R^d`
and whose Hessian has size `κ (d + 1) / R^d`, `R = |x - x₁|`: for `0 ≤ ρ ≤ r ≤ R`,
`C (κ R / R^d) ρ^{7/8} + (κ (d + 1) / R^d) (C / 2) ρ^{15/8}` is at most
`C κ (1 + (d + 1) / 2) ρ^{7/8} / r^{d-1}`. -/
theorem jetLift_errors_le {κ r R ρ C : ℝ} (hd : 1 ≤ d) (hκ : 0 ≤ κ) (hC : 0 ≤ C)
    (hr : 0 < r) (hrR : r ≤ R) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) :
    C * (κ / R ^ d * R) * ρ ^ ((7 : ℝ) / 8) +
        κ * (d + 1) / R ^ d * (C / 2 * ρ ^ ((15 : ℝ) / 8)) ≤
      C * κ * (1 + (d + 1) / 2) * (ρ ^ ((7 : ℝ) / 8) / r ^ (d - 1)) := by
  have hR : 0 < R := hr.trans_le hrR
  have hq : 0 ≤ ρ ^ ((7 : ℝ) / 8) := Real.rpow_nonneg hρ _
  have e : ρ ^ ((15 : ℝ) / 8) = ρ ^ ((7 : ℝ) / 8) * ρ := by
    rw [show (15 : ℝ) / 8 = 7 / 8 + 1 by norm_num, Real.rpow_add' hρ (by norm_num),
      Real.rpow_one]
  have h₁ := div_pow_mul_le_div_pow_sub_one hd hκ hr hrR
  have h₂ := div_pow_mul_le_div_pow_sub_one hd (by positivity : 0 ≤ κ * (d + 1)) hr hrR
  have h₃ : κ * (d + 1) / R ^ d * ρ ≤ κ * (d + 1) / R ^ d * R :=
    mul_le_mul_of_nonneg_left (hρr.trans hrR) (by positivity)
  have e₁ : C * (κ / R ^ d * R) * ρ ^ ((7 : ℝ) / 8) ≤
      C * (κ / r ^ (d - 1)) * ρ ^ ((7 : ℝ) / 8) := by gcongr
  have e₂ : κ * (d + 1) / R ^ d * (C / 2 * ρ ^ ((15 : ℝ) / 8)) ≤
      κ * (d + 1) / r ^ (d - 1) * (C / 2 * ρ ^ ((7 : ℝ) / 8)) := by
    rw [e]
    calc κ * (d + 1) / R ^ d * (C / 2 * (ρ ^ ((7 : ℝ) / 8) * ρ))
        = κ * (d + 1) / R ^ d * ρ * (C / 2 * ρ ^ ((7 : ℝ) / 8)) := by ring
      _ ≤ κ * (d + 1) / r ^ (d - 1) * (C / 2 * ρ ^ ((7 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_right (h₃.trans h₂) (by positivity)
  have e₃ : C * (κ / r ^ (d - 1)) * ρ ^ ((7 : ℝ) / 8) +
      κ * (d + 1) / r ^ (d - 1) * (C / 2 * ρ ^ ((7 : ℝ) / 8)) =
      C * κ * (1 + (d + 1) / 2) * (ρ ^ ((7 : ℝ) / 8) / r ^ (d - 1)) := by
    ring
  linarith

end SandpileBall
