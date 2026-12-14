import SandpilePercolationBall.Green.VisibleDiscreteLift

/-!
# The test norm of one or two dipoles

Section 4.3 of the proof ("Seeing one or two changes"), the upper half of `M(f) ≍ N`. Let
`f = a₁ b₁ + a₂ b₂` be the charge of two dipoles at the bonds `b_i = (x_i, k_i)` with both
endpoints in the infinite cluster `V`, all scales `s ≥ T₀` being good at `x_i`. Let `Φ` be a
coordinate lift, `ξ_i = Φ x_i - Φ y_i`, `B₁ = a₁ ξ₁ + a₂ ξ₂` and `s = |x₂ - x₁| ≥ T₀`. If the balls
`B_r(x_i)`, `r ≥ T₀`, lie in `B_R(o)`, then (`exists_testNorm_dipoleCharge_le`)

  `M_R(f) ≤ C (|B₁| / r + s ∑ |a_i ξ_i| / r² + T₀² (1 + s r^{-15/16}) ∑ |a_i| / r²)`.

When `T₀² (1 + s r^{-15/16}) ≤ s |ξ_i|` (for instance `T₀ ≍ l^μ`, `r ≍ l`, `s ≥ l^α / 2` and
`|ξ_i| ≥ l^{-α/4}` with `μ` small after `α`), the last term is absorbed and `M_R(f) ≤ 2 C N` for the
size `N = |B₁| / r + s ∑ |a_i ξ_i| / r²` of the jets (`exists_testNorm_dipoleCharge_le_jetsNorm`).
These two bounds, and the case `4 s < r` below, are in `VisibleDiscreteTestClose`. For one dipole,
`M_R(a₁ b₁) ≤ C (|a₁ ξ₁| / r + T₀² |a₁| / r^{2 - 1/16})` (`exists_testNorm_dipoleCharge_le_single`).

## Proof

Let `h` be harmonic on `V ∩ B_R(o)` with `N_R(h) ≤ 1`; the pairing is `∑ a_i D_i h`.

* If `r ≤ 4 s`, `(dif)` at each `x_i` on the scale `r` gives
  `|D_i h| ≤ C (|ξ_i| / r + T₀² / r^{2 - 1/16})`, and `1 / r ≤ 4 s / r²`
  (`abs_sum_mul_bondDiff_le_of_le`).
* If `4 s < r`, the approximation property `(ad)` of order two at `x₁` on the scale `r` writes
  `h = liftOf L 2 P + u` with `r ‖P₁‖ + r² ‖P₂‖ ≤ C²` (norm equivalence) and
  `N_{3s}(u) ≤ C (3s / r)^{3 - 1/16}` around `x₁`. The pairing with the lift is
  `abs_sum_mul_bondDiff_liftOf_le`; the remainder is estimated by `(dif)` at `x_i` on the
  scale `2 s`, since `B_{2s}(x_i) ⊆ B_{3s}(x₁)` (`abs_sum_mul_bondDiff_le_of_lt`).
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Scalar inequalities -/

/-- `r^{2 - 1/16} = r^{15/16} r` for `r > 0`. -/
private theorem rpow_thirtyone_sixteenths {r : ℝ} (hr : 0 < r) :
    r ^ ((2 : ℝ) - 1 / 16) = r ^ ((15 : ℝ) / 16) * r := by
  rw [show (2 : ℝ) - 1 / 16 = 15 / 16 + 1 by norm_num, Real.rpow_add_one hr.ne']

/-- For `0 < r ≤ 4 s`: `1 / r ≤ 4 s / r²` and `1 / r^{2 - 1/16} ≤ 4 (s / r^{15/16}) / r²`. -/
private theorem far_bound {s r : ℝ} (hr : 0 < r) (hrs : r ≤ 4 * s) :
    1 / r ≤ 4 * (s / r ^ 2) ∧
      1 / r ^ ((2 : ℝ) - 1 / 16) ≤ 4 * (s / r ^ ((15 : ℝ) / 16) / r ^ 2) := by
  constructor
  · have e : 4 * (s / r ^ 2) = 4 * s / r * (1 / r) := by field_simp
    have h₁ : 1 ≤ 4 * s / r := by rw [le_div_iff₀ hr]; linarith
    rw [e]
    calc 1 / r = 1 * (1 / r) := (one_mul _).symm
      _ ≤ 4 * s / r * (1 / r) := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · have hp : 0 < r ^ ((15 : ℝ) / 16) := Real.rpow_pos_of_pos hr _
    rw [rpow_thirtyone_sixteenths hr, div_le_iff₀ (by positivity)]
    have e : 4 * (s / r ^ ((15 : ℝ) / 16) / r ^ 2) * (r ^ ((15 : ℝ) / 16) * r) = 4 * s / r := by
      field_simp
    rw [e, le_div_iff₀ hr]
    linarith

/-- For `0 < s`, `4 s < r`, `T₀, X ≥ 0`:
`(X / (2s) + T₀² / (2s)^{2 - 1/16}) (3s / r)^{3 - 1/16} ≤
  5 X s / r² + 27 T₀² (s / r^{15/16}) / r²`. -/
theorem remainder_rpow_bound {s r T₀ X : ℝ} (hs : 0 < s) (hsr : 4 * s < r) (hX : 0 ≤ X) :
    (X / (2 * s) + T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16)) *
        (3 * s / r) ^ ((2 : ℝ) + 1 - 1 / 16) ≤
      5 * (X * s / r ^ 2) + 27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2) := by
  have hr : 0 < r := by linarith
  have hp : 0 < r ^ ((15 : ℝ) / 16) := Real.rpow_pos_of_pos hr _
  set u := 3 * s / r with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hr]; linarith
  have h₁ : u ^ ((2 : ℝ) + 1 - 1 / 16) ≤ u ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hu0 hu1 (by norm_num)
  have h₂ : u ^ ((2 : ℝ) + 1 - 1 / 16) = u ^ ((2 : ℝ) - 1 / 16) * u := by
    rw [← Real.rpow_add_one hu0.ne']
    norm_num
  have h₃ : u ^ ((2 : ℝ) - 1 / 16) / (2 * s) ^ ((2 : ℝ) - 1 / 16) =
      (3 / 2) ^ ((2 : ℝ) - 1 / 16) / (r ^ ((15 : ℝ) / 16) * r) := by
    rw [← Real.div_rpow hu0.le (by positivity), show u / (2 * s) = 3 / 2 / r by
      rw [hu]; field_simp, Real.div_rpow (by norm_num) hr.le, rpow_thirtyone_sixteenths hr]
  have h₄ : (3 / 2 : ℝ) ^ ((2 : ℝ) - 1 / 16) ≤ 9 / 4 := by
    calc (3 / 2 : ℝ) ^ ((2 : ℝ) - 1 / 16) ≤ (3 / 2) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 9 / 4 := by rw [Real.rpow_two]; norm_num
  have hT : 0 ≤ T₀ ^ 2 := sq_nonneg _
  have t₁ : X / (2 * s) * u ^ ((2 : ℝ) + 1 - 1 / 16) ≤ 5 * (X * s / r ^ 2) := by
    calc X / (2 * s) * u ^ ((2 : ℝ) + 1 - 1 / 16) ≤ X / (2 * s) * u ^ 2 :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 9 / 2 * (X * s / r ^ 2) := by rw [hu]; field_simp; ring
      _ ≤ 5 * (X * s / r ^ 2) := by
          have : 0 ≤ X * s / r ^ 2 := by positivity
          linarith
  have t₂ : T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16) * u ^ ((2 : ℝ) + 1 - 1 / 16) ≤
      27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2) := by
    calc T₀ ^ 2 / (2 * s) ^ ((2 : ℝ) - 1 / 16) * u ^ ((2 : ℝ) + 1 - 1 / 16)
        = T₀ ^ 2 * u * (u ^ ((2 : ℝ) - 1 / 16) / (2 * s) ^ ((2 : ℝ) - 1 / 16)) := by
          rw [h₂]; ring
      _ = T₀ ^ 2 * u * ((3 / 2) ^ ((2 : ℝ) - 1 / 16) / (r ^ ((15 : ℝ) / 16) * r)) := by rw [h₃]
      _ ≤ T₀ ^ 2 * u * (9 / 4 / (r ^ ((15 : ℝ) / 16) * r)) := by gcongr
      _ = 27 / 4 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2) := by
          rw [hu]; field_simp; ring
      _ ≤ 27 * (T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2) := by
          have : 0 ≤ T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) / r ^ 2 := by positivity
          linarith
  rw [add_mul]
  linarith

/-! ### The two regimes -/

/-- **Two distant dipoles.** If `(dif)` holds at `x_i` with constant `Cd` and `T₀ ≤ r ≤ 4 s`,
`s = |x₂ - x₁|`, then for `h` harmonic on `V ∩ B_r(x_i)` with `N_r(h) ≤ 1` around both `x_i`,
`|∑ a_i D_i h| ≤ 4 Cd (|B₁| / r + s ∑ |a_i ξ_i| / r² + T₀² (1 + s r^{-15/16}) ∑ |a_i| / r²)`. -/
theorem abs_sum_mul_bondDiff_le_of_le {ω : Config d} {b : Fin 2 → Bond d} (c : Fin 2 → ℝ)
    {T₀ Cd r : ℝ} {Φ : Site d → Space d} (hCd : 0 ≤ Cd)
    (hD : ∀ i ρ (u : Site d → ℝ), T₀ ≤ ρ →
      (∀ w ∈ clusterBall ω (b i).1 ρ, laplacian ω u w = 0) →
      |bondDiff u (b i)| ≤
        Cd * (‖liftDiff Φ (b i)‖ / ρ + T₀ ^ 2 / ρ ^ ((2 : ℝ) - 1 / 16)) * ballSup ω (b i).1 ρ u)
    (hTr : T₀ ≤ r) (hr : 0 < r)
    (hrs : r ≤ 4 * dist (toEuclidean (b 1).1) (toEuclidean (b 0).1))
    {h : Site d → ℝ} (hh : ∀ i, ∀ w ∈ clusterBall ω (b i).1 r, laplacian ω h w = 0)
    (hN : ∀ i, ballSup ω (b i).1 r h ≤ 1) :
    |∑ i, c i * bondDiff h (b i)| ≤ 4 * Cd *
      (‖∑ i, c i • liftDiff Φ (b i)‖ / r +
        dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) * (∑ i, ‖c i • liftDiff Φ (b i)‖) /
          r ^ 2 +
        T₀ ^ 2 * (1 + dist (toEuclidean (b 1).1) (toEuclidean (b 0).1) / r ^ ((15 : ℝ) / 16)) *
          (∑ i, |c i|) / r ^ 2) := by
  set s := dist (toEuclidean (b 1).1) (toEuclidean (b 0).1)
  obtain ⟨f₁, f₂⟩ := far_bound hr hrs
  have hq : 0 < r ^ ((2 : ℝ) - 1 / 16) := Real.rpow_pos_of_pos hr _
  have hT : 0 ≤ T₀ ^ 2 := sq_nonneg _
  have e : ∀ i, |c i * bondDiff h (b i)| ≤
      Cd * (‖c i • liftDiff Φ (b i)‖ * (1 / r) +
        T₀ ^ 2 * |c i| * (1 / r ^ ((2 : ℝ) - 1 / 16))) := by
    intro i
    have h₁ := (hD i r h hTr (hh i)).trans
      (mul_le_of_le_one_right (by positivity) (hN i))
    rw [abs_mul, norm_smul, Real.norm_eq_abs]
    calc |c i| * |bondDiff h (b i)|
        ≤ |c i| * (Cd * (‖liftDiff Φ (b i)‖ / r + T₀ ^ 2 / r ^ ((2 : ℝ) - 1 / 16))) :=
          mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
      _ = Cd * (|c i| * ‖liftDiff Φ (b i)‖ * (1 / r) +
            T₀ ^ 2 * |c i| * (1 / r ^ ((2 : ℝ) - 1 / 16))) := by ring
  have e' : ∀ i, |c i * bondDiff h (b i)| ≤ 4 * Cd *
      (s * ‖c i • liftDiff Φ (b i)‖ / r ^ 2 +
        T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * |c i| / r ^ 2) := by
    intro i
    refine (e i).trans ?_
    have g₁ : ‖c i • liftDiff Φ (b i)‖ * (1 / r) ≤ ‖c i • liftDiff Φ (b i)‖ * (4 * (s / r ^ 2)) :=
      mul_le_mul_of_nonneg_left f₁ (norm_nonneg _)
    have g₂ : T₀ ^ 2 * |c i| * (1 / r ^ ((2 : ℝ) - 1 / 16)) ≤
        T₀ ^ 2 * |c i| * (4 * (s / r ^ ((15 : ℝ) / 16) / r ^ 2)) :=
      mul_le_mul_of_nonneg_left f₂ (by positivity)
    calc Cd * (‖c i • liftDiff Φ (b i)‖ * (1 / r) +
          T₀ ^ 2 * |c i| * (1 / r ^ ((2 : ℝ) - 1 / 16)))
        ≤ Cd * (‖c i • liftDiff Φ (b i)‖ * (4 * (s / r ^ 2)) +
          T₀ ^ 2 * |c i| * (4 * (s / r ^ ((15 : ℝ) / 16) / r ^ 2))) := by gcongr
      _ = 4 * Cd * (s * ‖c i • liftDiff Φ (b i)‖ / r ^ 2 +
          T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * |c i| / r ^ 2) := by ring
  have hB : 0 ≤ ‖∑ i, c i • liftDiff Φ (b i)‖ / r := by positivity
  have hS : 0 ≤ T₀ ^ 2 * (∑ i, |c i|) / r ^ 2 := by positivity
  have hsum := (Finset.abs_sum_le_sum_abs (fun i => c i * bondDiff h (b i)) univ).trans
    (Finset.sum_le_sum fun i _ => e' i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : T₀ ^ 2 * (1 + s / r ^ ((15 : ℝ) / 16)) * (∑ i, |c i|) / r ^ 2 =
      T₀ ^ 2 * (∑ i, |c i|) / r ^ 2 +
        T₀ ^ 2 * (s / r ^ ((15 : ℝ) / 16)) * (∑ i, |c i|) / r ^ 2 := by
    ring
  rw [this]
  linarith

/-! ### One dipole -/

/-- **The test norm of one dipole.** There are `C` and `T₁ ≥ 2`, depending only on `d`, `a`, `θ`,
`C₀` and `Cg`, with the following property. Let `g` be a normalized Green function with `(dg)`
beyond the thresholds `T`, let `b = (x₁, k₁)` be a bond with both endpoints in the infinite
cluster, all scales `s ≥ T₀ ≥ T₁` being good at `x₁`, let `Φ` be a coordinate lift and
`ξ₁ = Φ x₁ - Φ y₁`. If `r ≥ T₀` and `B_r(x₁) ⊆ B_R(o)`, then the test norm of `f = a₁ b` is
`M_R(f) ≤ C (|a₁ ξ₁| / r + T₀² |a₁| / r^{2 - 1/16})`. -/
theorem exists_testNorm_dipoleCharge_le_single {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a)
    (hθ : 0 < θ) (C₀ Cg : ℝ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 2 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (b : Fin 1 → Bond d) (c : Fin 1 → ℝ) (T₀ : ℝ), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T (b 0).1 s) →
      (b 0).1 ∈ infiniteCluster ω → (b 0).1 + unitVec (b 0).2 ∈ infiniteCluster ω →
      ∀ (z : Site d) (Φ : Site d → Space d), IsCoordinateLift ω z Φ →
      ∀ (o : Site d) (R r : ℝ), T₀ ≤ r →
      dist (toEuclidean (b 0).1) (toEuclidean o) + r ≤ R →
      testNorm ω o R (dipoleCharge b c) ≤
        C * (‖c 0 • liftDiff Φ (b 0)‖ / r + T₀ ^ 2 * |c 0| / r ^ ((2 : ℝ) - 1 / 16)) := by
  obtain ⟨Cd, Td, hCd, hTd, hdif⟩ := exists_abs_sub_le_drop hd ha hθ C₀ Cg
  refine ⟨Cd, Td, hCd, hTd, ?_⟩
  intro ω g T hg hG b c T₀ hT₀ hgood hx hy z Φ hΦ o R r hTr hR
  have hr : 0 < r := by linarith
  have hsub : clusterBall ω (b 0).1 r ⊆ clusterBall ω o R := fun w hw => by
    obtain ⟨hwV, hwx⟩ := mem_clusterBall.1 hw
    exact mem_clusterBall.2 ⟨hwV, by
      linarith [dist_triangle (toEuclidean w) (toEuclidean (b 0).1) (toEuclidean o)]⟩
  have hmem₁ : ∀ i, (b i).1 ∈ clusterBall ω o R := fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact hsub (mem_clusterBall.2 ⟨hx, by rw [dist_self]; exact hr⟩)
  have hmem₂ : ∀ i, (b i).1 + unitVec (b i).2 ∈ clusterBall ω o R := fun i => by
    rw [Fin.fin_one_eq_zero i]
    exact hsub (mem_clusterBall.2 ⟨hy, by rw [dist_toEuclidean_add_unitVec]; linarith⟩)
  have : Nonempty (testSet ω o R) := ⟨⟨0, zero_mem_testSet⟩⟩
  refine ciSup_le fun h => ?_
  obtain ⟨hh, hN⟩ := h.2
  have hpair : ∑ x ∈ clusterBall ω o R, dipoleCharge b c x * (h : Site d → ℝ) x =
      c 0 * bondDiff h (b 0) := by
    rw [← Fin.sum_univ_one (fun i => c i * bondDiff h (b i)), ← sum_mul_dipoleCharge c hmem₁
      hmem₂ h]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hpair, abs_mul, norm_smul, Real.norm_eq_abs]
  have hN' : ballSup ω (b 0).1 r (h : Site d → ℝ) ≤ 1 :=
    (ballSup_le ballSup_nonneg fun w hw => abs_le_ballSup (hsub hw)).trans hN
  have hD := hdif ω g T hg hG (b 0).1 T₀ hT₀ hgood hx z Φ hΦ r hTr h
    (fun w hw => hh w (hsub hw)) _ hy (dist_toEuclidean_add_unitVec _ _).le
  have hA : 0 ≤ Cd * (‖liftDiff Φ (b 0)‖ / r + T₀ ^ 2 / r ^ ((2 : ℝ) - 1 / 16)) := by
    positivity
  have hD' : |bondDiff h (b 0)| ≤
      Cd * (‖liftDiff Φ (b 0)‖ / r + T₀ ^ 2 / r ^ ((2 : ℝ) - 1 / 16)) :=
    hD.trans (mul_le_of_le_one_right hA hN')
  calc |c 0| * |bondDiff h (b 0)|
      ≤ |c 0| * (Cd * (‖liftDiff Φ (b 0)‖ / r + T₀ ^ 2 / r ^ ((2 : ℝ) - 1 / 16))) :=
        mul_le_mul_of_nonneg_left hD' (abs_nonneg _)
    _ = Cd * (|c 0| * ‖liftDiff Φ (b 0)‖ / r + T₀ ^ 2 * |c 0| / r ^ ((2 : ℝ) - 1 / 16)) := by
        ring

end SandpileBall
