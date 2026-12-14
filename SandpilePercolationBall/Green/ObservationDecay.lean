import SandpilePercolationBall.Green.ObservationDistant

/-!
# Distant observations and condition (a) of the counting lemma

End of Section 4.3 of the proof ("Seeing one or two changes"). In the setting of
`obsNorm_le_distantObsConst`, the observation of the potential `G f` of a neutral charge `f`
carried by `V ∩ B_R(c)`, at an observation ball `V ∩ B_{l/10}(o)` at distance `D = |o - c|`, has
output norm at most `C' D^{2-d} M_R(f) (l/D)^{d+3+1/2}`.

Given a lower bound `c₁ l^{2-d} M_R(f) ≤ own` for the own observation of `G f` (the statement
`(visible)`), the distant observation is at most `(C'/c₁) (l/D)^{2d+3/2} own`, since
`D^{2-d} / l^{2-d} · (l/D)^{d+3+1/2} = (l/D)^{2d+3/2}`.

Measure positions in units `K₀ l`, the source and the observation being at distance `δ ≥ 1` in
these units with `K₀ l δ ≤ 2D`. Then `l/D ≤ 2/(K₀ δ) ≤ 4/(K₀ (1 + δ))`, so
`(l/D)^{a₀} ≤ (4/K₀)^{a₀} (1 + δ)^{-a₀}` with `a₀ = 2d + 3/2 ≥ 1`. For
`K₀ ≥ 4 max(1, C'/(c₁ ε₀))` the distant observation is at most `ε₀ (1 + δ)^{-a₀} own`: this is
condition (a) of the counting lemma, with `a₀ = 2d + 3/2 > 3d/2`.

## Main definitions

* `decaySpacing d a Cg CL c₁ ε₀`: the spacing factor `4 max(1, C'/(c₁ ε₀))`.

## Main statements

* `obsNorm_le_div_mul_rpow`: the distant observation relative to the own observation.
* `obsNorm_le_decay`: condition (a) of the counting lemma with `a₀ = 2d + 3/2`.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Numerical facts -/

/-- `D^p / l^p · (l/D)^q = (l/D)^{q - p}` for `D, l > 0`. -/
lemma rpow_div_rpow_mul_div_rpow {D l : ℝ} (hD : 0 < D) (hl : 0 < l) (p q : ℝ) :
    D ^ p / l ^ p * (l / D) ^ q = (l / D) ^ (q - p) := by
  have h₁ := Real.rpow_pos_of_pos hD p
  have h₂ := Real.rpow_pos_of_pos hl p
  rw [Real.rpow_sub (div_pos hl hD), Real.div_rpow hl.le hD.le p]
  field_simp

/-- If `4 m δ x ≤ 2` with `x ≥ 0`, `m ≥ 1`, `δ ≥ 1` and `a₀ ≥ 1`, then
`x^{a₀} ≤ m⁻¹ (1 + δ)^{-a₀}`. -/
lemma rpow_le_inv_mul_one_add_rpow {x m δ a₀ : ℝ} (hx : 0 ≤ x) (hm : 1 ≤ m) (hδ : 1 ≤ δ)
    (ha₀ : 1 ≤ a₀) (h : 4 * m * δ * x ≤ 2) : x ^ a₀ ≤ m⁻¹ * (1 + δ) ^ (-a₀) := by
  have hm0 : 0 < m := by linarith
  have hb : 0 < m * (1 + δ) := by positivity
  have hx' : x ≤ (m * (1 + δ))⁻¹ := by
    rw [← one_div, le_div_iff₀ hb]
    calc x * (m * (1 + δ)) ≤ x * (m * (2 * δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm0.le) hx
      _ = 4 * m * δ * x / 2 := by ring
      _ ≤ 1 := by linarith
  calc x ^ a₀ ≤ ((m * (1 + δ))⁻¹) ^ a₀ := Real.rpow_le_rpow hx hx' (by linarith)
    _ = m ^ (-a₀) * (1 + δ) ^ (-a₀) := by
        rw [Real.inv_rpow hb.le, ← Real.rpow_neg hb.le, Real.mul_rpow hm0.le (by linarith)]
    _ ≤ m ^ (-1 : ℝ) * (1 + δ) ^ (-a₀) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hm (by linarith))
          (Real.rpow_nonneg (by linarith) _)
    _ = m⁻¹ * (1 + δ) ^ (-a₀) := by rw [Real.rpow_neg_one]

variable {a Cg : ℝ} {ω : Config d} {g : Site d → Site d → ℝ} {T : Site d → ℝ}

/-! ### Condition (a) of the counting lemma -/

/-- **The distant observation relative to the own observation.** Under the hypotheses of
`obsNorm_le_distantObsConst`, if `c₁ l^{2-d} M_R(f) ≤ own` (the own observation is visible), the
distant observation is at most `(C'/c₁) (l/D)^{2d+3/2} own`. -/
theorem obsNorm_le_div_mul_rpow (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    {c o : Site d} {R l T₀ CL : ℝ} {S : Finset (Site d)} (hS : S ⊆ clusterBall ω c R)
    {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0) (hneutral : ∑ y ∈ S, f y = 0)
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω o T₀ CL (d + 3) L)
    (hT₀ : 0 < T₀) (hT₀l : T₀ ≤ l / 10) (hl : 10 ≤ l)
    (hRD : 4 * R ≤ dist (toEuclidean o) (toEuclidean c))
    (hlD : l ≤ 2 * dist (toEuclidean o) (toEuclidean c))
    (hT : ∀ x ∈ clusterBall ω o (dist (toEuclidean o) (toEuclidean c) / 4),
      T x ≤ dist (toEuclidean o) (toEuclidean c) / 4)
    {c₁ own : ℝ} (hc₁ : 0 < c₁) (hvis : c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c R f ≤ own) :
    obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (fun x => ∑ y ∈ S, g x y * f y) ≤
      distantObsConst d a Cg CL / c₁ *
        (l / dist (toEuclidean o) (toEuclidean c)) ^ (2 * (d : ℝ) + 3 / 2) * own := by
  set D := dist (toEuclidean o) (toEuclidean c) with hD
  set M := testNorm ω c R f
  set C' := distantObsConst d a Cg CL
  have hD0 : 0 < D := by linarith
  have hl0 : 0 < l := by linarith
  have hlp : 0 < l ^ (2 - (d : ℝ)) := Real.rpow_pos_of_pos hl0 _
  have hC' : 0 ≤ C' := distantObsConst_nonneg ha Cg hL.nonneg
  have hM : M ≤ own / (c₁ * l ^ (2 - (d : ℝ))) := by
    rw [le_div_iff₀ (mul_pos hc₁ hlp)]
    linarith
  have hkey := rpow_div_rpow_mul_div_rpow hD0 hl0 (2 - (d : ℝ)) ((d : ℝ) + 3 + 1 / 2)
  rw [show (d : ℝ) + 3 + 1 / 2 - (2 - d) = 2 * d + 3 / 2 by ring] at hkey
  calc obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (fun x => ∑ y ∈ S, g x y * f y)
      ≤ C' * D ^ (2 - (d : ℝ)) * M * (l / D) ^ ((d : ℝ) + 3 + 1 / 2) :=
        obsNorm_le_distantObsConst hd ha hg hG hsymm hS hf hneutral hL hT₀ hT₀l hl hRD hlD hT
    _ ≤ C' * D ^ (2 - (d : ℝ)) * (own / (c₁ * l ^ (2 - (d : ℝ)))) *
          (l / D) ^ ((d : ℝ) + 3 + 1 / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM (mul_nonneg hC' (Real.rpow_nonneg hD0.le _)))
          (Real.rpow_nonneg (div_pos hl0 hD0).le _)
    _ = C' / c₁ * (D ^ (2 - (d : ℝ)) / l ^ (2 - (d : ℝ)) *
          (l / D) ^ ((d : ℝ) + 3 + 1 / 2)) * own := by
        field_simp
    _ = C' / c₁ * (l / D) ^ (2 * (d : ℝ) + 3 / 2) * own := by rw [hkey]

/-- The spacing factor `K₀ = 4 max(1, C'/(c₁ ε₀))`, `C' = distantObsConst d a Cg CL`, beyond
which distant observations satisfy condition (a) of the counting lemma with constant `ε₀`. -/
noncomputable def decaySpacing (d : ℕ) (a Cg CL c₁ ε₀ : ℝ) : ℝ :=
  4 * max 1 (distantObsConst d a Cg CL / (c₁ * ε₀))

theorem four_le_decaySpacing (a Cg CL c₁ ε₀ : ℝ) : 4 ≤ decaySpacing d a Cg CL c₁ ε₀ := by
  unfold decaySpacing
  linarith [le_max_left (1 : ℝ) (distantObsConst d a Cg CL / (c₁ * ε₀))]

/-- **Condition (a) of the counting lemma, with `a₀ = 2d + 3/2`.** Under the hypotheses of
`obsNorm_le_distantObsConst` (except `l ≤ 2D`, which now follows), let positions be measured in
units `K₀ l` with `K₀ ≥ decaySpacing d a Cg CL c₁ ε₀`, the source and the observation at
distance `δ ≥ 1` with `K₀ l δ ≤ 2D`. If `c₁ l^{2-d} M_R(f) ≤ own`, the distant observation is
at most `ε₀ (1 + δ)^{-(2d+3/2)} own`. The spacing depends only on `d`, `a`, `Cg`, the lift
constant `CL`, the visibility constant `c₁` and `ε₀`; the hypothesis `4R ≤ D` holds as soon as
moreover `K₀ ≥ 8 R / l`. -/
theorem obsNorm_le_decay (hd : 2 ≤ d) (ha : 0 < a)
    (hg : IsNormalizedGreenFunction d a ω g) (hG : HasGreenAsymptotics d a Cg ω g T)
    (hsymm : ∀ x ∈ infiniteCluster ω, ∀ y ∈ infiniteCluster ω, g x y = g y x)
    {c o : Site d} {R l T₀ CL : ℝ} {S : Finset (Site d)} (hS : S ⊆ clusterBall ω c R)
    {f : Site d → ℝ} (hf : ∀ y, y ∉ S → f y = 0) (hneutral : ∑ y ∈ S, f y = 0)
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω o T₀ CL (d + 3) L)
    (hT₀ : 0 < T₀) (hT₀l : T₀ ≤ l / 10) (hl : 10 ≤ l)
    (hRD : 4 * R ≤ dist (toEuclidean o) (toEuclidean c))
    (hT : ∀ x ∈ clusterBall ω o (dist (toEuclidean o) (toEuclidean c) / 4),
      T x ≤ dist (toEuclidean o) (toEuclidean c) / 4)
    {c₁ ε₀ K₀ δ own : ℝ} (hc₁ : 0 < c₁) (hε₀ : 0 < ε₀)
    (hK₀ : decaySpacing d a Cg CL c₁ ε₀ ≤ K₀) (hδ : 1 ≤ δ)
    (hK₀D : K₀ * l * δ ≤ 2 * dist (toEuclidean o) (toEuclidean c))
    (hvis : c₁ * l ^ (2 - (d : ℝ)) * testNorm ω c R f ≤ own) :
    obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (fun x => ∑ y ∈ S, g x y * f y) ≤
      ε₀ * (1 + δ) ^ (-(2 * (d : ℝ) + 3 / 2)) * own := by
  set D := dist (toEuclidean o) (toEuclidean c) with hD
  set C' := distantObsConst d a Cg CL
  set m := max 1 (C' / (c₁ * ε₀))
  have hl0 : 0 < l := by linarith
  have hm : 1 ≤ m := le_max_left _ _
  have hK4 : 4 * m ≤ K₀ := hK₀
  have hδ0 : 0 ≤ δ := by linarith
  have hlδ : 4 * m * δ * l ≤ K₀ * l * δ := by
    calc 4 * m * δ * l = 4 * m * (l * δ) := by ring
      _ ≤ K₀ * (l * δ) := mul_le_mul_of_nonneg_right hK4 (mul_nonneg hl0.le hδ0)
      _ = K₀ * l * δ := by ring
  have hlD : l ≤ 2 * D := by
    have h₁ : l ≤ 4 * m * δ * l :=
      le_mul_of_one_le_left hl0.le (one_le_mul_of_one_le_of_one_le (by linarith) hδ)
    linarith
  have hD0 : 0 < D := by linarith
  have hC' : 0 ≤ C' := distantObsConst_nonneg ha Cg hL.nonneg
  have hown : 0 ≤ own :=
    (mul_nonneg (mul_nonneg hc₁.le (Real.rpow_nonneg hl0.le _)) testNorm_nonneg).trans hvis
  have hx : 4 * m * δ * (l / D) ≤ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hD0]
    linarith
  have hpow := rpow_le_inv_mul_one_add_rpow (a₀ := 2 * (d : ℝ) + 3 / 2) (div_pos hl0 hD0).le hm
    hδ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith) hx
  have hCm : C' / c₁ * m⁻¹ ≤ ε₀ := by
    have h₁ : C' / (c₁ * ε₀) ≤ m := le_max_right _ _
    rw [div_le_iff₀ (mul_pos hc₁ hε₀)] at h₁
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₁, mul_inv_le_iff₀ (by linarith)]
    linarith
  calc obsNorm l (clusterBall ω o (l / 10)) (harmonicGrowth ω o (d + 3))
        (fun x => ∑ y ∈ S, g x y * f y)
      ≤ C' / c₁ * (l / D) ^ (2 * (d : ℝ) + 3 / 2) * own :=
        obsNorm_le_div_mul_rpow hd ha hg hG hsymm hS hf hneutral hL hT₀ hT₀l hl hRD hlD hT hc₁
          hvis
    _ ≤ C' / c₁ * (m⁻¹ * (1 + δ) ^ (-(2 * (d : ℝ) + 3 / 2))) * own :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (div_nonneg hC' hc₁.le)) hown
    _ = C' / c₁ * m⁻¹ * (1 + δ) ^ (-(2 * (d : ℝ) + 3 / 2)) * own := by ring
    _ ≤ ε₀ * (1 + δ) ^ (-(2 * (d : ℝ) + 3 / 2)) * own :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCm (Real.rpow_nonneg (by linarith) _)) hown

end SandpileBall
