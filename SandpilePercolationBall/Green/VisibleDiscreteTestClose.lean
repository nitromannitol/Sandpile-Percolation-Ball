import SandpilePercolationBall.Green.VisibleDiscreteTest

/-!
# The test norm of one or two dipoles: close dipoles and the main bound

Continuation of `VisibleDiscreteTest`. For two dipoles at separation `s = |x₂ - x₁|` with
`4 s < r`, the second-order expansion of a harmonic function at `x₁` on the scale `r` bounds the
pairing (`abs_sum_mul_bondDiff_le_of_lt`); with the bound for `r ≤ 4 s` this gives the test norm
bound `exists_testNorm_dipoleCharge_le` and its absorbed form
`exists_testNorm_dipoleCharge_le_jetsNorm`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-- **Two close dipoles.** Let `L` lift the harmonic polynomials of degree at most two at `x₁`,
`L'` (degree two) and `L''` (degree one) at `x₂`, all beyond `1 < T₀` with constant `C`, and let
`(dif)` hold at `x_i` with constant `Cd`. Let `T₀ ≤ s = |x₂ - x₁|` and `4 s < r`, and let `Φ` be a
coordinate lift with the drops of the coordinate lift built from `L`. For `h` harmonic on
`V ∩ B_r(x₁)` with `N_r(h) ≤ 1`, `|∑ a_i D_i h|` is at most
`(C² + 2 C² (K₀ + 1) + 27 Cd C) E` with `K₀ = 4 C³ + 8 C² + C + 1` and
`E = |B₁| / r + s ∑ |a_i ξ_i| / r² + T₀² (1 + s r^{-15/16}) ∑ |a_i| / r²`. -/
theorem abs_sum_mul_bondDiff_le_of_lt {ω : Config d} {b : Fin 2 → Bond d} (c : Fin 2 → ℝ)
    {T₀ C Cd r : ℝ} {L L' L'' : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    (hL : IsLift ω (b 0).1 T₀ C 2 L) (hL' : IsLift ω (b 1).1 T₀ C 2 L')
    (hL'' : IsLift ω (b 1).1 T₀ C 1 L'') (hT₀ : 1 < T₀)
    (hTs : T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
    (hsr : 4 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) < r)
    (hx : ∀ i, (b i).1 ∈ infiniteCluster ω)
    (hy : ∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω)
    {Φ : Site d → Space d} (hΦ : IsCoordinateLift ω (b 1).1 Φ)
    (hΦL : ∀ i, liftDiff Φ (b i) =
      coordinateLift (L 1) (b i).1 - coordinateLift (L 1) ((b i).1 + unitVec (b i).2))
    (hCd : 0 ≤ Cd)
    (hD : ∀ i ρ (u : Site d → ℝ), T₀ ≤ ρ →
      (∀ w ∈ clusterBall ω (b i).1 ρ, laplacian ω u w = 0) →
      |bondDiff u (b i)| ≤
        Cd * (‖liftDiff Φ (b i)‖ / ρ + T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) * ballSup ω (b i).1 ρ u)
    {h : Site d → ℝ} (hh : ∀ w ∈ clusterBall ω (b 0).1 r, laplacian ω h w = 0)
    (hN : ballSup ω (b 0).1 r h ≤ 1) :
    |∑ i, c i * bondDiff h (b i)| ≤
      (C ^ 2 + 2 * C ^ 2 * (4 * C ^ 3 + 8 * C ^ 2 + C + 2) + 27 * Cd * C) *
        (‖∑ i, c i • liftDiff Φ (b i)‖ / r +
          dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * (∑ i, ‖c i • liftDiff Φ (b i)‖) /
            r ^ 2 +
          T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) / r ^ ((15 : ℝ) / 16)) *
            (∑ i, |c i|) / r ^ 2) := by
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) with hsdef
  set K := 4 * C ^ 3 + 8 * C ^ 2 + C + 2
  set S₁ := ∑ i, ‖c i • liftDiff Φ (b i)‖
  set S₀ := ∑ i, |c i|
  set B := ‖∑ i, c i • liftDiff Φ (b i)‖
  have hC := hL.nonneg
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hB0 : 0 ≤ B := norm_nonneg _
  have hs0 : 0 < s := by linarith
  have hr : 0 < r := by linarith
  have hTr : T₀ ≤ r := by linarith
  have hp : 0 < r ^ ((15 : ℝ) / 16) := Real.rpow_pos_of_pos hr _
  have hK : 0 ≤ K := by positivity
  -- `(ad)` of order two at `x₁` on the scale `r`, and norm equivalence
  obtain ⟨P, hP₁, hP₂⟩ := hL.exists_ballSup_sub_le r hTr h hh
  have hnorm := hL.sum_pow_mul_polyNorm_le r hTr P
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hnorm
  set p₁ := polyNorm (homComponent 1 (P : Space d → ℝ))
  set p₂ := polyNorm (homComponent 2 (P : Space d → ℝ))
  have hp₀ : 0 ≤ r ^ 0 * polyNorm (homComponent 0 (P : Space d → ℝ)) :=
    mul_nonneg (pow_nonneg hr.le 0) (polyNorm_nonneg _)
  have hp₁0 : 0 ≤ p₁ := polyNorm_nonneg _
  have hp₂0 : 0 ≤ p₂ := polyNorm_nonneg _
  have hlift1 : C * ballSup ω (b 0).1 r (liftOf L 2 P) ≤ C ^ 2 := by
    calc C * ballSup ω (b 0).1 r (liftOf L 2 P) ≤ C * C :=
          mul_le_mul_of_nonneg_left (hP₂.trans (mul_le_of_le_one_right hC hN)) hC
      _ = C ^ 2 := (sq C).symm
  have hq₁ : 0 ≤ r ^ 1 * p₁ := by positivity
  have hq₂ : 0 ≤ r ^ 2 * p₂ := by positivity
  have hp₁ : p₁ ≤ C ^ 2 / r := by
    rw [le_div_iff₀ hr, show p₁ * r = r ^ 1 * p₁ by ring]
    linarith
  have hp₂ : p₂ ≤ C ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    linarith
  -- the pairing with the lift
  have hlift := abs_sum_mul_bondDiff_liftOf_le c hL hL' hL'' hT₀ hTs le_rfl hx hy hΦ hΦL P
  have hlift' : |∑ i, c i * bondDiff (liftOf L 2 P) (b i)| ≤
      C ^ 2 * (B / r) + 2 * C ^ 2 * K * (s * S₁ / r ^ 2 + T₀ ^ 2 * S₀ / r ^ 2) := by
    refine hlift.trans ?_
    have hBS : 0 ≤ s * S₁ + T₀ ^ 2 * S₀ :=
      add_nonneg (mul_nonneg hs0.le hS₁) (mul_nonneg (sq_nonneg _) hS₀)
    have e₁ : B * p₁ ≤ B * (C ^ 2 / r) := mul_le_mul_of_nonneg_left hp₁ (norm_nonneg _)
    have e₂ : 2 * p₂ * K * (s * S₁ + T₀ ^ 2 * S₀) ≤
        2 * (C ^ 2 / r ^ 2) * K * (s * S₁ + T₀ ^ 2 * S₀) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp₂ zero_le_two) hK) hBS
    have e₃ : B * (C ^ 2 / r) = C ^ 2 * (B / r) := by ring
    have e₄ : 2 * (C ^ 2 / r ^ 2) * K * (s * S₁ + T₀ ^ 2 * S₀) =
        2 * C ^ 2 * K * (s * S₁ / r ^ 2 + T₀ ^ 2 * S₀ / r ^ 2) := by ring
    linarith
  -- the remainder
  set u : Site d → ℝ := h - liftOf L 2 P with hu
  have hharm : ∀ w ∈ clusterBall ω (b 0).1 r, laplacian ω u w = 0 := fun w hw => by
    change laplacian ω (fun z => h z - liftOf L 2 P z) w = 0
    rw [laplacian_sub_apply, hh w hw,
      laplacian_liftOf (fun k hk => hL.isHomLift k hk) P (mem_clusterBall.1 hw).1, sub_zero]
  have hdist : ∀ i, dist (toEuclidean (b i).1) (toEuclidean (b 0).1) ≤ s := by
    intro i
    fin_cases i
    · simp [hs0.le]
    · exact le_rfl
  have hsub : ∀ i, clusterBall ω (b i).1 (2 * s) ⊆ clusterBall ω (b 0).1 (3 * s) := by
    intro i w hw
    obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
    refine mem_clusterBall.2 ⟨hwV, ?_⟩
    linarith [dist_triangle (toEuclidean w) (toEuclidean (b i).1) (toEuclidean (b 0).1), hdist i]
  have hu3 : ballSup ω (b 0).1 (3 * s) u ≤ C * (3 * s / r) ^ ((2 : ℝ) + 1 - 1 / 16) := by
    have h₁ := hP₁ (3 * s) (by linarith) (by linarith)
    rw [show ((2 : ℕ) : ℝ) + 1 - 1 / 16 = (2 : ℝ) + 1 - 1 / 16 by norm_num] at h₁
    refine h₁.trans (mul_le_of_le_one_right ?_ hN)
    exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)
  have erem : ∀ i, |c i * bondDiff u (b i)| ≤
      Cd * C * (5 * (s * ‖c i • liftDiff Φ (b i)‖ / r ^ 2) +
        27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * |c i| / r ^ 2)) := by
    intro i
    have hharm' : ∀ w ∈ clusterBall ω (b i).1 (2 * s), laplacian ω u w = 0 := fun w hw =>
      hharm w (clusterBall_mono _ (by linarith) (hsub i hw))
    have h₁ := hD i (2 * s) u (by linarith) hharm'
    have h₂ : ballSup ω (b i).1 (2 * s) u ≤ ballSup ω (b 0).1 (3 * s) u :=
      ballSup_le ballSup_nonneg fun w hw => abs_le_ballSup (hsub i hw)
    have h₃ := remainder_rpow_bound (T₀ := T₀) hs0 hsr (norm_nonneg (liftDiff Φ (b i)))
    have hA : 0 ≤ ‖liftDiff Φ (b i)‖ / (2 * s) + T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16) := by
      positivity
    have h₄ : |bondDiff u (b i)| ≤ Cd * C * (5 * (‖liftDiff Φ (b i)‖ * s / r ^ 2) +
        27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2)) := by
      calc |bondDiff u (b i)|
          ≤ Cd * (‖liftDiff Φ (b i)‖ / (2 * s) + T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16)) *
              (C * (3 * s / r) ^ ((2 : ℝ) + 1 - 1 / 16)) :=
            h₁.trans (mul_le_mul_of_nonneg_left (h₂.trans hu3) (mul_nonneg hCd hA))
        _ = Cd * C * ((‖liftDiff Φ (b i)‖ / (2 * s) + T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16)) *
              (3 * s / r) ^ ((2 : ℝ) + 1 - 1 / 16)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hCd hC)
    rw [abs_mul, norm_smul, Real.norm_eq_abs]
    calc |c i| * |bondDiff u (b i)|
        ≤ |c i| * (Cd * C * (5 * (‖liftDiff Φ (b i)‖ * s / r ^ 2) +
            27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2))) :=
          mul_le_mul_of_nonneg_left h₄ (abs_nonneg _)
      _ = _ := by ring
  have hrem : |∑ i, c i * bondDiff u (b i)| ≤
      Cd * C * (5 * (s * S₁ / r ^ 2) + 27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * S₀ / r ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => erem i).trans ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]
  -- the combination
  have hsplit : ∑ i, c i * bondDiff h (b i) =
      ∑ i, c i * bondDiff (liftOf L 2 P) (b i) + ∑ i, c i * bondDiff u (b i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hu, bondDiff, Pi.sub_apply]
    ring
  rw [hsplit]
  have htot := (abs_add_le _ _).trans (add_le_add hlift' hrem)
  refine htot.trans ?_
  set e₁ := B / r
  set e₂ := s * S₁ / r ^ 2
  set e₃ := T₀ ^ 2 * S₀ / r ^ 2
  set e₄ := T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * S₀ / r ^ 2
  have hE : T₀ ^ 2 * (1 + s / r ^ ((15 : ℝ) / 16)) * S₀ / r ^ 2 = e₃ + e₄ := by ring
  rw [hE]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have he₁ : 0 ≤ e₁ := div_nonneg hB0 hr.le
  have he₂ : 0 ≤ e₂ := div_nonneg (mul_nonneg hs0.le hS₁) hr2
  have he₃ : 0 ≤ e₃ := div_nonneg (mul_nonneg (sq_nonneg _) hS₀) hr2
  have he₄ : 0 ≤ e₄ :=
    div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hs0.le hp.le)) hS₀) hr2
  have hk₁ : 0 ≤ C ^ 2 := sq_nonneg C
  have hk₂ : 0 ≤ 2 * C ^ 2 * K := by positivity
  have hk₃ : 0 ≤ Cd * C := mul_nonneg hCd hC
  linarith [mul_nonneg hk₁ he₂, mul_nonneg hk₁ he₃, mul_nonneg hk₁ he₄, mul_nonneg hk₂ he₁,
    mul_nonneg hk₂ he₄, mul_nonneg hk₃ he₁, mul_nonneg hk₃ he₂, mul_nonneg hk₃ he₃]

/-! ### The test norm -/

/-- **The test norm of two dipoles.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`,
`C₀` and `Cg`, with the following property. Let `g` be a normalized Green function with `(dg)`
beyond the thresholds `T`, let `b_i = (x_i, k_i)`, `i = 1, 2`, be bonds with both endpoints in the
infinite cluster, all scales `s ≥ T₀ ≥ T₁` being good at `x_i`, let `Φ` be a coordinate lift,
`ξ_i = Φ x_i - Φ y_i`, `B₁ = a₁ ξ₁ + a₂ ξ₂` and `s = |x₂ - x₁| ≥ T₀`. If `r ≥ T₀` and the balls
`B_r(x_i)` lie in `B_R(o)`, then the test norm of `f = a₁ b₁ + a₂ b₂` at scale `R` about `o` is
`M_R(f) ≤ C (|B₁| / r + s ∑ |a_i ξ_i| / r² + T₀² (1 + s r^{-15/16}) ∑ |a_i| / r²)`. -/
theorem exists_testNorm_dipoleCharge_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (R r : ℝ), T₀ ≤ r →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      (∀ i, dist (toEuclidean (b i).1) (toEuclidean o) + r ≤ R) →
      testNorm ω o R (dipoleCharge b c) ≤
        C * (‖∑ i, c i • liftDiff Φ (b i)‖ / r +
          dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * (∑ i, ‖c i • liftDiff Φ (b i)‖) /
            r ^ 2 +
          T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) / r ^ ((15 : ℝ) / 16)) *
            (∑ i, |c i|) / r ^ 2) := by
  obtain ⟨Cd, Td, hCd, hTd, hdif⟩ := exists_abs_sub_le_drop hd ha hθ C₀ Cg
  obtain ⟨C₂, T₂, hC₂, -, hL2⟩ := exists_isLift hd ha hθ C₀ Cg 2
  obtain ⟨C₁, T₃, hC₁, -, hL1⟩ := exists_isLift hd ha hθ C₀ Cg 1
  set CL := max C₁ C₂ with hCL
  have hCL0 : 0 ≤ CL := le_max_of_le_left hC₁
  have hK0 : 0 ≤ 2 * CL ^ 2 * (4 * CL ^ 3 + 8 * CL ^ 2 + CL + 2) := by positivity
  have hk : 0 ≤ 27 * Cd * CL := by positivity
  have hCL2 : 0 ≤ CL ^ 2 := sq_nonneg CL
  refine ⟨4 * Cd + (CL ^ 2 + 2 * CL ^ 2 * (4 * CL ^ 3 + 8 * CL ^ 2 + CL + 2) + 27 * Cd * CL),
    max Td (max T₂ T₃), by positivity, le_max_of_le_left hTd, ?_⟩
  intro ω g T hg hG b c T₀ hT₀ hgood hx hy z Φ hΦ o R r hTr hTs hR
  have hTd' : Td ≤ T₀ := (le_max_left _ _).trans hT₀
  have hT₂' : T₂ ≤ T₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hT₀
  have hT₃' : T₃ ≤ T₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hT₀
  have hT₀2 : 2 ≤ T₀ := hTd.trans hTd'
  have hr : 0 < r := by linarith
  have hE : 0 ≤ ‖∑ i, c i • liftDiff Φ (b i)‖ / r +
      dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * (∑ i, ‖c i • liftDiff Φ (b i)‖) /
        r ^ 2 +
      T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) / r ^ ((15 : ℝ) / 16)) *
        (∑ i, |c i|) / r ^ 2 :=
    add_nonneg (add_nonneg (div_nonneg (norm_nonneg _) hr.le)
      (div_nonneg (mul_nonneg dist_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _))
        (sq_nonneg r)))
      (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (add_nonneg zero_le_one
        (div_nonneg dist_nonneg (Real.rpow_nonneg hr.le _))))
        (Finset.sum_nonneg fun i _ => abs_nonneg _)) (sq_nonneg r))
  -- `(dif)` at the initial sites
  have hD : ∀ i ρ (u : Site d → ℝ), T₀ ≤ ρ →
      (∀ w ∈ clusterBall ω (b i).1 ρ, laplacian ω u w = 0) →
      |bondDiff u (b i)| ≤
        Cd * (‖liftDiff Φ (b i)‖ / ρ + T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) *
          ballSup ω (b i).1 ρ u :=
    fun i ρ u hρ hu => hdif ω g T hg hG (b i).1 T₀ hTd' (hgood i) (hx i) z Φ hΦ ρ hρ u hu _
      (hy i) (dist_toEuclidean_add_unitVec _ _).le
  -- the balls
  have hsub : ∀ i, clusterBall ω (b i).1 r ⊆ clusterBall ω o R := fun i w hw => by
    obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
    exact mem_clusterBall.2 ⟨hwV, by
      linarith [dist_triangle (toEuclidean w) (toEuclidean (b i).1) (toEuclidean o), hR i]⟩
  have hmem₁ : ∀ i, (b i).1 ∈ clusterBall ω o R := fun i =>
    hsub i (mem_clusterBall.2 ⟨hx i, by rw [dist_self]; exact hr⟩)
  have hmem₂ : ∀ i, (b i).1 + unitVec (b i).2 ∈ clusterBall ω o R := fun i =>
    hsub i (mem_clusterBall.2 ⟨hy i, by rw [dist_toEuclidean_add_unitVec]; linarith⟩)
  have : Nonempty (testSet ω o R) := ⟨⟨0, zero_mem_testSet⟩⟩
  refine ciSup_le fun h => ?_
  obtain ⟨hh, hN⟩ := h.2
  have hpair : ∑ x ∈ clusterBall ω o R, dipoleCharge b c x * (h : Site d → ℝ) x =
      ∑ i, c i * bondDiff h (b i) := by
    rw [← sum_mul_dipoleCharge c hmem₁ hmem₂ h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hpair]
  have hhi : ∀ i, ∀ w ∈ clusterBall ω (b i).1 r, laplacian ω (h : Site d → ℝ) w = 0 :=
    fun i w hw => hh w (hsub i hw)
  have hNi : ∀ i, ballSup ω (b i).1 r (h : Site d → ℝ) ≤ 1 := fun i =>
    (ballSup_le ballSup_nonneg fun w hw => abs_le_ballSup (hsub i hw)).trans hN
  rcases le_or_gt r (4 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)) with hfar | hclose
  · refine (abs_sum_mul_bondDiff_le_of_le c hCd hD hTr hr hfar hhi hNi).trans
      (mul_le_mul_of_nonneg_right ?_ hE)
    linarith
  · have hT₀0 : 0 < T₀ := by linarith
    obtain ⟨L, hL⟩ := hL2 ω g T hg hG (b 0).1 T₀ hT₂' (hgood 0)
    obtain ⟨L', hL'⟩ := hL2 ω g T hg hG (b 1).1 T₀ hT₂' (hgood 1)
    obtain ⟨L'', hL''⟩ := hL1 ω g T hg hG (b 1).1 T₀ hT₃' (hgood 1)
    obtain ⟨v, hv⟩ := exists_eq_add_of_isCoordinateLift hd ha hθ C₀ Cg hg hG (hgood 0)
      (hL.isCoordinateLift_one (by norm_num) hT₀0) hΦ
    have hΦL : ∀ i, liftDiff Φ (b i) =
        coordinateLift (L 1) (b i).1 - coordinateLift (L 1) ((b i).1 + unitVec (b i).2) :=
      fun i => by
        rw [liftDiff, hv _ (hx i), hv _ (hy i)]
        abel
    refine (abs_sum_mul_bondDiff_le_of_lt c (hL.mono_const hT₀0 (le_max_right C₁ C₂))
      (hL'.mono_const hT₀0 (le_max_right C₁ C₂)) (hL''.mono_const hT₀0 (le_max_left C₁ C₂))
      (by linarith) hTs hclose hx hy hΦ.of_center hΦL hCd hD (hhi 0) (hNi 0)).trans
      (mul_le_mul_of_nonneg_right ?_ hE)
    linarith

/-- **The test norm of two dipoles, absorbed.** In the setting of
`exists_testNorm_dipoleCharge_le`, if moreover `T₀² (1 + s r^{-15/16}) ≤ s |ξ_i|` for both `i`,
then `M_R(f) ≤ C N` for the size `N = |B₁| / r + s (|a₁ ξ₁| + |a₂ ξ₂|) / r²` of the jets at scale
`r` (`jetsNorm`). -/
theorem exists_testNorm_dipoleCharge_le_jetsNorm {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (b : Fin 2 → Bond d) (c : Fin 2 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ i, ∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b i).1 s) →
      (∀ i, (b i).1 ∈ infiniteCluster ω) →
      (∀ i, (b i).1 + unitVec (b i).2 ∈ infiniteCluster ω) →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (R r : ℝ), T₀ ≤ r →
      T₀ ≤ dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) →
      (∀ i, dist (toEuclidean (b i).1) (toEuclidean o) + r ≤ R) →
      (∀ i, T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) /
          r ^ ((15 : ℝ) / 16)) ≤
        dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * ‖liftDiff Φ (b i)‖) →
      testNorm ω o R (dipoleCharge b c) ≤
        C * jetsNorm r (dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
          (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) := by
  obtain ⟨C, T₁, hC, hT₁, hK⟩ := exists_testNorm_dipoleCharge_le hd ha hθ C₀ Cg
  refine ⟨2 * C, T₁, by positivity, hT₁, ?_⟩
  intro ω g T hg hG b c T₀ hT₀ hgood hx hy z Φ hΦ o R r hTr hTs hR habs
  refine (hK ω g T hg hG b c T₀ hT₀ hgood hx hy z Φ hΦ o R r hTr hTs hR).trans ?_
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
  set τ := T₀ ^ 2 * (1 + s / r ^ ((15 : ℝ) / 16))
  have hr : 0 < r := by linarith [hT₁, hT₀]
  have hr2 : 0 < r ^ 2 := by positivity
  have hτ : τ * (∑ i, |c i|) ≤ s * ∑ i, ‖c i • liftDiff Φ (b i)‖ := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    calc τ * |c i| ≤ s * ‖liftDiff Φ (b i)‖ * |c i| :=
          mul_le_mul_of_nonneg_right (habs i) (abs_nonneg _)
      _ = s * (|c i| * ‖liftDiff Φ (b i)‖) := by ring
  have hτ' : τ * (∑ i, |c i|) / r ^ 2 ≤ s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2 :=
    div_le_div_of_nonneg_right hτ hr2.le
  have hJ : jetsNorm r s (c 0 • liftDiff Φ (b 0)) (c 1 • liftDiff Φ (b 1)) =
      ‖∑ i, c i • liftDiff Φ (b i)‖ / r + s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2 := by
    rw [jetsNorm, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [hJ]
  have h₁ : 0 ≤ ‖∑ i, c i • liftDiff Φ (b i)‖ / r := div_nonneg (norm_nonneg _) hr.le
  have h₂ : 0 ≤ s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2 :=
    div_nonneg (mul_nonneg dist_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)) hr2.le
  have key : ‖∑ i, c i • liftDiff Φ (b i)‖ / r + s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2 +
      τ * (∑ i, |c i|) / r ^ 2 ≤
      2 * (‖∑ i, c i • liftDiff Φ (b i)‖ / r + s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2) := by
    linarith
  calc C * (‖∑ i, c i • liftDiff Φ (b i)‖ / r + s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2 +
        τ * (∑ i, |c i|) / r ^ 2)
      ≤ C * (2 * (‖∑ i, c i • liftDiff Φ (b i)‖ / r +
          s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2)) := mul_le_mul_of_nonneg_left key hC
    _ = 2 * C * (‖∑ i, c i • liftDiff Φ (b i)‖ / r +
          s * (∑ i, ‖c i • liftDiff Φ (b i)‖) / r ^ 2) := by ring

end SandpileBall
