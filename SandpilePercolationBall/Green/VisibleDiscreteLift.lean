import SandpilePercolationBall.Green.VisibleDiscreteQuadratic
import SandpilePercolationBall.Green.VisibleDiscrete
import SandpilePercolationBall.Green.MixedKernelGradient

/-!
# Two dipoles paired with harmonic functions: the lift estimates

Section 4.3 of the proof ("Seeing one or two changes"), the ingredients of the upper bound
`M(f) ≤ C N` for `f = a₁ b₁ + a₂ b₂`. Write `D_i h = h x_i - h y_i`, `ξ_i = Φ x_i - Φ y_i` for a
coordinate lift `Φ`, `B₁ = ∑ a_i ξ_i` and `s = |x₂ - x₁|`.

* `exists_abs_sub_le_drop`: `(dif)` in the form
  `|D_i h| ≤ C (|ξ_i| / ρ + T₀² / ρ^{2 - 1/16}) N_ρ(h)` for `h` harmonic on `V ∩ B_ρ(x_i)`,
  `ρ ≥ T₀`, at a center with good scales.
* `IsLift.mono_const`: lifts with constant `C` are lifts with any larger constant.
* `IsLift.isCoordinateLift_one`: the lifts of the coordinates by lifts of degree `j ≥ 1` form a
  coordinate lift.
* `abs_sum_mul_bondDiff_liftOf_le`: for the lift `Q = liftOf L 2 P` at `x₁` of a harmonic
  polynomial `P = P₀ + P₁ + P₂` of degree at most two,
  `|∑ a_i D_i Q| ≤ |B₁| ‖P₁‖ + 2 ‖P₂‖ (K₀ + 1) (s ∑ |a_i ξ_i| + T₀² ∑ |a_i|)`,
  `K₀ = 4 C³ + 8 C² + C + 1`. The constant part does not see the dipoles, the linear part lifts
  to `⟪A, Φ⟫` up to a constant (so `∑ a_i D_i = ⟪A, B₁⟫`), and the quadratic part is
  `2 ‖P₂‖` times the lift of `X ↦ ⟪X, H X⟫ / 2` with `H` in the trace-free unit ball
  (`exists_eq_smul_quadraticPoly`), whose drops are estimated in `JetsLift`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### `(dif)` with the drop -/

/-- **`(dif)` with the drop.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`, `C₀`
and `Cg`, with the following property. Let `g` be a normalized Green function with `(dg)` beyond
the thresholds `T`, let `x` be a site of the infinite cluster all of whose scales `s ≥ T₀ ≥ T₁`
are good, and let `Φ` be a coordinate lift. For `h` harmonic on `V ∩ B_ρ(x)`, `ρ ≥ T₀`, and every
site `y` of the infinite cluster at distance at most one from `x`,
`|h x - h y| ≤ C (|Φ x - Φ y| / ρ + T₀² / ρ^{2 - 1/16}) N_ρ(h)`. -/
theorem exists_abs_sub_le_drop {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (x : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T x s) →
      x ∈ infiniteCluster ω → ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ ρ, T₀ ≤ ρ → ∀ h : Site d → ℝ, (∀ w ∈ clusterBall ω x ρ, laplacian ω h w = 0) →
      ∀ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean x) ≤ 1 →
        |h x - h y| ≤
          C * (‖Φ x - Φ y‖ / ρ + T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) * ballSup ω x ρ h := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_abs_sub_sub_inner_le hd ha hθ C₀ Cg
  refine ⟨C, T₁, hC, hT₁, ?_⟩
  intro ω g T hg hG x T₀ hT₀ hgood hx z Φ hΦ ρ hρ h hh y hy hxy
  obtain ⟨A, hA, hdif⟩ := hK ω g T hg hG x T₀ hT₀ hgood hx Φ hΦ.of_center ρ hρ h hh
  obtain ⟨h₁, -⟩ := hdif y hy hxy
  set N := ballSup ω x ρ h
  have hT₀1 : 1 ≤ T₀ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hN : 0 ≤ N := ballSup_nonneg
  have hpow : (T₀ / ρ) ^ ((2 : ℝ) - 1 / 16) ≤ T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16) := by
    rw [Real.div_rpow (by linarith) hρ0.le]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hρ0.le _)
    calc T₀ ^ ((2 : ℝ) - 1 / 16) ≤ T₀ ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT₀1 (by norm_num)
      _ = T₀ ^ 2 := Real.rpow_two T₀
  have h₂ : |⟪Φ x - Φ y, A⟫_ℝ| ≤ ‖Φ x - Φ y‖ * (C * N / ρ) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  have h₃ : |h x - h y| ≤ |h x - h y - ⟪Φ x - Φ y, A⟫_ℝ| + |⟪Φ x - Φ y, A⟫_ℝ| := by
    have := abs_add_le (h x - h y - ⟪Φ x - Φ y, A⟫_ℝ) ⟪Φ x - Φ y, A⟫_ℝ
    rwa [sub_add_cancel] at this
  calc |h x - h y| ≤ C * (T₀ / ρ) ^ ((2 : ℝ) - 1 / 16) * N + ‖Φ x - Φ y‖ * (C * N / ρ) := by
        linarith
    _ ≤ C * (T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) * N + ‖Φ x - Φ y‖ * (C * N / ρ) := by gcongr
    _ = C * (‖Φ x - Φ y‖ / ρ + T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) * N := by ring

/-! ### Lifts -/

namespace IsLift

variable {ω : Config d} {z : Site d} {T₀ C : ℝ} {j : ℕ}
  {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}

/-- **Monotonicity in the constant.** For `T₀ > 0`, lifts with constant `C` are lifts with every
constant `C' ≥ C`. -/
theorem mono_const (hL : IsLift ω z T₀ C j L) (hT₀ : 0 < T₀) {C' : ℝ} (hC : C ≤ C') :
    IsLift ω z T₀ C' j L where
  nonneg := hL.nonneg.trans hC
  zero_eq := hL.zero_eq
  isHomLift k hk := (hL.isHomLift k hk).mono hC le_rfl
  sum_pow_mul_polyNorm_le t ht P :=
    (hL.sum_pow_mul_polyNorm_le t ht P).trans
      (mul_le_mul_of_nonneg_right hC ballSup_nonneg)
  ballSup_le_mul_ballSup t r ht htr P := by
    have ht0 : 0 < t := hT₀.trans_le ht
    have hrt : 0 ≤ (r / t) ^ j := pow_nonneg (div_nonneg (ht0.le.trans htr) ht0.le) j
    exact (hL.ballSup_le_mul_ballSup t r ht htr P).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hrt) ballSup_nonneg)
  exists_ballSup_sub_le s hs h hh := by
    obtain ⟨P, hP₁, hP₂⟩ := hL.exists_ballSup_sub_le s hs h hh
    refine ⟨P, fun r hr hrs => (hP₁ r hr hrs).trans ?_,
      hP₂.trans (mul_le_mul_of_nonneg_right hC ballSup_nonneg)⟩
    have hr0 : 0 < r := hT₀.trans_le hr
    have hrs' : 0 ≤ (r / s) ^ ((j : ℝ) + 1 - 1 / 16) :=
      Real.rpow_nonneg (div_nonneg hr0.le (hr0.le.trans hrs)) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hrs') ballSup_nonneg

/-- The lifts of the coordinates by lifts of degree `j ≥ 1` form a coordinate lift. -/
theorem isCoordinateLift_one (hL : IsLift ω z T₀ C j L) (hj : 1 ≤ j) (hT₀ : 0 < T₀) :
    IsCoordinateLift ω z (coordinateLift (L 1)) := by
  have hL₁ := hL.isHomLift 1 hj
  refine ⟨fun x hx => PiLp.ext fun i => ?_, fun i => ?_⟩
  · rw [laplacian_apply_coord, PiLp.zero_apply]
    exact hL₁.laplacian_eq_zero (coordPoly i) x hx
  · refine isLittleO_of_le_rpow (T₀ := T₀) (A := C * polyNorm (coordPoly i : Space d → ℝ))
      (δ := 1 / 8) (by norm_num) (fun s => ballSup_nonneg) fun s hs => ?_
    refine ballSup_le (mul_nonneg (mul_nonneg hL.nonneg (polyNorm_nonneg _))
      (Real.rpow_nonneg (by linarith) _)) fun x hx => ?_
    have h := hL₁.abs_sub_le (coordPoly i) s hs x hx
    rw [Nat.cast_one] at h
    exact h

/-- **The lift of a polynomial of degree at most two.** If `P₁ = ⟪A, ·⟫` and `P₂ = μ Q_H` for
`Q_H = quadraticPoly H`, then `liftOf L 2 P = P₀ + ⟪A, Φ_L⟫ + μ L₂ Q_H`, where `Φ_L` is the
coordinate lift built from `L`. -/
theorem liftOf_two_apply (hL : IsLift ω z T₀ C j L) (P : harmonicPolys d 2) {A : Space d}
    (hA : homComponentLinearMap d 2 1 P = innerPoly A) {μ : ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} (hμ : homComponentLinearMap d 2 2 P = μ • quadraticPoly H)
    (w : Site d) :
    liftOf L 2 P w = (homComponentLinearMap d 2 0 P : Space d → ℝ) 0 +
      ⟪A, coordinateLift (L 1) w⟫_ℝ + μ * L 2 (quadraticPoly H) w := by
  rw [liftOf_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hL.zero_eq, hA, hμ, map_smul, apply_innerPoly]
  rfl

end IsLift

/-! ### Pairing two dipoles with a lift of degree two -/

/-- `s^{1 - 1/8} ≤ s` for `s ≥ 1`. -/
private theorem rpow_seven_eighths_le {s : ℝ} (hs : 1 ≤ s) : s ^ ((1 : ℝ) - 1 / 8) ≤ s := by
  calc s ^ ((1 : ℝ) - 1 / 8) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
    _ = s := Real.rpow_one s

/-- **Pairing two dipoles with a lift of degree two.** Let `L` lift the harmonic polynomials of
degree at most two at `x₁` and `L'` (degree two), `L''` (degree one) at `x₂`, all beyond
`1 < T₀ ≤ s` with constant `C`, where `|x₂ - x₁| ≤ s`. Let `Φ` be a coordinate lift whose drops
`ξ_i` are those of the coordinate lift built from `L`. For every harmonic polynomial `P` of degree
at most two, with `B₁ = a₁ ξ₁ + a₂ ξ₂` and `K₀ = 4 C³ + 8 C² + C + 1`,
`|∑ a_i D_i (liftOf L 2 P)| ≤ |B₁| ‖P₁‖ + 2 ‖P₂‖ (K₀ + 1) (s ∑ |a_i ξ_i| + T₀² ∑ |a_i|)`. -/
theorem abs_sum_mul_bondDiff_liftOf_le {ω : Config d} {b : Fin 2 → Bond d} (c : Fin 2 → ℝ)
    {T₀ C s : ℝ} {L L' L'' : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hL : IsLift ω (b 0).1 T₀ C 2 L) (hL' : IsLift ω (b 1).1 T₀ C 2 L')
    (hL'' : IsLift ω (b 1).1 T₀ C 1 L'') (hT₀ : 1 < T₀) (hsT : T₀ ≤ s)
    (hs : dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) ≤ s)
    (hx : ∀ i, (b i).1 ∈ infiniteCluster ω)
    (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω (b 1).1 Φ)
    (hΦL : ∀ i, liftDiff Φ (b i) =
      coordinateLift (L 1) (b i).1 - coordinateLift (L 1) ((b i).1 + unitVec (b i).2))
    (P : harmonicPolys d 2) :
    |∑ i, c i * bondDiff (liftOf L 2 P) (b i)| ≤
      ‖∑ i, c i • liftDiff Φ (b i)‖ * polyNorm (homComponent 1 (P : Space d → ℝ)) +
        2 * polyNorm (homComponent 2 (P : Space d → ℝ)) * (4 * C ^ 3 + 8 * C ^ 2 + C + 2) *
          (s * ∑ i, ‖c i • liftDiff Φ (b i)‖ + T₀ ^ 2 * ∑ i, |c i|) := by
  have hC := hL.nonneg
  set K₀ := 4 * C ^ 3 + 8 * C ^ 2 + C + 1 with hK₀
  obtain ⟨A, hA⟩ := exists_eq_innerPoly (homComponentLinearMap d 2 1 P)
  obtain ⟨H, hH, hμ⟩ := exists_eq_smul_quadraticPoly (homComponentLinearMap d 2 2 P)
  rw [coe_homComponentLinearMap] at hμ
  set μ := 2 * polyNorm (homComponent 2 (P : Space d → ℝ)) with hμdef
  have hμ0 : 0 ≤ μ := mul_nonneg zero_le_two (polyNorm_nonneg _)
  have hAn : ‖A‖ ≤ polyNorm (homComponent 1 (P : Space d → ℝ)) := by
    have h := norm_le_polyNorm_innerPoly A
    rwa [← hA, coe_homComponentLinearMap] at h
  set Q := L 2 (quadraticPoly H)
  set ξ : Fin 2 → Space d := fun i => liftDiff Φ (b i)
  -- the decomposition of the pairing
  have hdec : ∀ i, c i * bondDiff (liftOf L 2 P) (b i) =
      c i * ⟪A, ξ i⟫_ℝ + μ * (c i * bondDiff Q (b i)) := by
    intro i
    simp only [bondDiff, hL.liftOf_two_apply P hA hμ, ξ, hΦL i, inner_sub_right]
    ring
  simp only [hdec, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the linear part
  have hlin : |∑ i, c i * ⟪A, ξ i⟫_ℝ| ≤
      ‖∑ i, c i • ξ i‖ * polyNorm (homComponent 1 (P : Space d → ℝ)) := by
    have he : ∑ i, c i * ⟪A, ξ i⟫_ℝ = ⟪A, ∑ i, c i • ξ i⟫_ℝ := by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]
    rw [he, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  -- the quadratic part
  have hx₀ := hx 0
  have hx₁ := hx 1
  have hD₀ : |bondDiff Q (b 0)| ≤ (1 + C) * T₀ ^ 2 :=
    (hL.isHomLift 2 le_rfl).abs_sub_quadraticPoly_le hC hT₀ hx₀ (hy 0)
      (dist_toEuclidean_add_unitVec _ _).le hH
  have hD₁ := abs_sub_sub_inner_quadraticPoly_le (hL.isHomLift 2 le_rfl)
    (hL'.isHomLift 2 le_rfl) hL'' hT₀ hsT hs hx₁ (hy 1)
    (dist_toEuclidean_add_unitVec _ _).le hΦ hH
  have hs1 : 1 ≤ s := by linarith
  have hHv : |⟪Φ (b 1).1 - Φ ((b 1).1 + unitVec (b 1).2),
      H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ| ≤ ‖ξ 1‖ * s := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hH.2.2 _).trans (by rw [← dist_eq_norm]; exact hs)
  have hξ7 : ‖ξ 1‖ * s ^ ((1 : ℝ) - 1 / 8) ≤ ‖ξ 1‖ * s :=
    mul_le_mul_of_nonneg_left (rpow_seven_eighths_le hs1) (norm_nonneg _)
  have hD₁' : |bondDiff Q (b 1)| ≤ (K₀ + 1) * (‖ξ 1‖ * s) + K₀ * T₀ ^ 2 := by
    have h₁ : |bondDiff Q (b 1)| ≤ |⟪Φ (b 1).1 - Φ ((b 1).1 + unitVec (b 1).2),
        H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ| +
        K₀ * (‖Φ (b 1).1 - Φ ((b 1).1 + unitVec (b 1).2)‖ * s ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) := by
      have := abs_sub_abs_le_abs_sub (bondDiff Q (b 1)) ⟪Φ (b 1).1 - Φ ((b 1).1 + unitVec (b 1).2),
        H.toEuclideanLin (toEuclidean (b 1).1 - toEuclidean (b 0).1)⟫_ℝ
      simp only [bondDiff] at this ⊢
      linarith
    have hK0 : 0 ≤ K₀ := by positivity
    have : K₀ * (‖ξ 1‖ * s ^ ((1 : ℝ) - 1 / 8)) ≤ K₀ * (‖ξ 1‖ * s) :=
      mul_le_mul_of_nonneg_left hξ7 hK0
    simp only [ξ, liftDiff] at hHv this ⊢
    linarith
  have hquad : |∑ i, c i * bondDiff Q (b i)| ≤
      (K₀ + 1) * (s * ∑ i, ‖c i • ξ i‖ + T₀ ^ 2 * ∑ i, |c i|) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hT : 0 ≤ T₀ ^ 2 := sq_nonneg _
    have hK0 : 0 ≤ K₀ := by positivity
    have e₀ : |c 0 * bondDiff Q (b 0)| ≤ |c 0| * ((1 + C) * T₀ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hD₀ (abs_nonneg _)
    have e₁ : |c 1 * bondDiff Q (b 1)| ≤ |c 1| * ((K₀ + 1) * (‖ξ 1‖ * s) + K₀ * T₀ ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hD₁' (abs_nonneg _)
    have hCK : 1 + C ≤ K₀ + 1 := by linarith [pow_nonneg hC 3, sq_nonneg C]
    have f₀ : |c 0| * ((1 + C) * T₀ ^ 2) ≤ (K₀ + 1) * (T₀ ^ 2 * |c 0|) := by
      have := mul_le_mul_of_nonneg_right hCK (mul_nonneg hT (abs_nonneg (c 0)))
      linarith
    have f₁ : |c 1| * ((K₀ + 1) * (‖ξ 1‖ * s) + K₀ * T₀ ^ 2) ≤
        (K₀ + 1) * (s * (|c 1| * ‖ξ 1‖) + T₀ ^ 2 * |c 1|) := by
      linarith [mul_nonneg (abs_nonneg (c 1)) hT]
    have f₂ : 0 ≤ (K₀ + 1) * (s * (|c 0| * ‖ξ 0‖)) := by positivity
    have := abs_add_le (c 0 * bondDiff Q (b 0)) (c 1 * bondDiff Q (b 1))
    linarith
  have hfin : |μ * ∑ i, c i * bondDiff Q (b i)| ≤
      μ * ((K₀ + 1) * (s * ∑ i, ‖c i • ξ i‖ + T₀ ^ 2 * ∑ i, |c i|)) := by
    rw [abs_mul, abs_of_nonneg hμ0]
    exact mul_le_mul_of_nonneg_left hquad hμ0
  have := abs_add_le (∑ i, c i * ⟪A, ξ i⟫_ℝ) (μ * ∑ i, c i * bondDiff Q (b i))
  have hK : K₀ + 1 = 4 * C ^ 3 + 8 * C ^ 2 + C + 2 := by rw [hK₀]; ring
  rw [hμdef, ← hK]
  linarith

end SandpileBall
