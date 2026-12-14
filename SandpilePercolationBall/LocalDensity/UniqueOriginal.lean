import SandpilePercolationBall.Green.JetsLift
import SandpilePercolationBall.LocalDensity.UniqueOriginalJets

/-!
# Uniqueness of the original after deleting one chosen bond

Section 6 of the proof: after deleting one chosen bond, given the class and the resulting graph,
there cannot be two originals. If there were two, with killed solutions `w` (the reference, with
the smaller `A`) and `w'`, then on the reference cluster

  `L (w' - w) = c₁ b_{e₁} + c₂ b_{e₂} + h`,   `h = h'_out - h_out`,   `|c₂| ≥ D^{-3d} A'`,

with `w' - w` finitely supported (`IsDipoleRelation`), and `|h| ≤ 16 d D^{-J} A'` on the exit
sets of the cube `Q_b`, which have at most `C D^{d - 1} ≤ C D^d` sites. Pair the relation with the
reference linear lift minus its value at `x₁` and with the trace-free quadratic lifts `Q_H`
centred at `x₁`, divided by `D` and `D²` respectively (`IsDipoleRelation.false_of_jets_le`).
The left side gives zero, the dipoles together give at least `c D^{-3d-3} A'` by `(jets)`
(`jets_equiv_of_isLift`), and the exterior terms at most `C D^{d - J} A'`. This is impossible for
`J ≥ 4 d + 4` and `D` large.

The normalized lifts are bounded by the lift approximation on a ball `B_R(x₁)` containing the
support of `h`, with `T₀ ≤ R ≤ K₃ D`: `|Φ - Φ(x₁)| ≤ (1 + 2 C) R` for the coordinate lift `Φ`
(`IsLift.norm_coordinateLift_sub_le_mul`) and `|Q_H| ≤ (1 + C) R² / 2`
(`IsHomLift.abs_quadraticPoly_le_mul_sq`).

## Main results

* `IsLift.norm_coordinateLift_sub_le_mul`, `IsHomLift.abs_quadraticPoly_le_mul_sq`: bounded
  normalized lifts.
* `unique_original_of_deletion`: two dipoles with `|c₂| ≥ D^{-3d} A'` cannot balance an exterior
  term of size `D^{-J} A'`.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-! ### Bounded normalized lifts -/

/-- **Normalized linear lifts are bounded.** If `Φ` is the coordinate lift built from lifts at the
center `z` (`IsLift ω z T₀ C 1 L`), `1 ≤ R`, `T₀ ≤ R` and `x ∈ V ∩ B_R(z)`, then
`|Φ(x) - Φ(z)| ≤ (1 + 2 C) R`. -/
theorem IsLift.norm_coordinateLift_sub_le_mul {ω : Config d} {z x : Site d} {T₀ C R : ℝ}
    {L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω z T₀ C 1 L) (hR : 1 ≤ R)
    (hTR : T₀ ≤ R) (hz : z ∈ infiniteCluster ω) (hx : x ∈ clusterBall ω z R) :
    ‖coordinateLift (L 1) x - coordinateLift (L 1) z‖ ≤ (1 + 2 * C) * R := by
  set u := coordinateLift (L 1) x - coordinateLift (L 1) z with hu
  have hC := hL.nonneg
  have hzB : z ∈ clusterBall ω z R := mem_clusterBall.2 ⟨hz, by rw [dist_self]; linarith⟩
  have hσ : R ^ ((1 : ℝ) - 1 / 8) ≤ R :=
    (Real.rpow_le_rpow_of_exponent_le hR (by norm_num : (1 : ℝ) - 1 / 8 ≤ 1)).trans_eq
      (Real.rpow_one R)
  have e₁ := hL.abs_inner_coordinateLift_sub_le u hTR hx
  have e₂ := hL.abs_inner_coordinateLift_sub_le u hTR hzB
  rw [sub_self, inner_zero_right, sub_zero] at e₂
  have e₃ : |⟪u, toEuclidean x - toEuclidean z⟫_ℝ| ≤ ‖u‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [← dist_eq_norm]; exact (mem_clusterBall.1 hx).2.le) (norm_nonneg _))
  have hCσ : C * ‖u‖ * R ^ ((1 : ℝ) - 1 / 8) ≤ C * ‖u‖ * R :=
    mul_le_mul_of_nonneg_left hσ (by positivity)
  have hsplit : ‖u‖ ^ 2 = (⟪u, coordinateLift (L 1) x⟫_ℝ - ⟪u, toEuclidean x - toEuclidean z⟫_ℝ) +
      ⟪u, toEuclidean x - toEuclidean z⟫_ℝ - ⟪u, coordinateLift (L 1) z⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, hu, inner_sub_right]
    ring
  have key : ‖u‖ ^ 2 ≤ ‖u‖ * ((1 + 2 * C) * R) := by
    rw [hsplit]
    have := le_abs_self (⟪u, coordinateLift (L 1) x⟫_ℝ - ⟪u, toEuclidean x - toEuclidean z⟫_ℝ)
    have := le_abs_self ⟪u, toEuclidean x - toEuclidean z⟫_ℝ
    have := neg_abs_le ⟪u, coordinateLift (L 1) z⟫_ℝ
    have hexp : ‖u‖ * ((1 + 2 * C) * R) = ‖u‖ * R + 2 * (C * ‖u‖ * R) := by ring
    linarith
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0]
    have : (0 : ℝ) ≤ R := by linarith
    positivity
  · rw [sq] at key
    exact le_of_mul_le_mul_left key hpos

/-- **Normalized quadratic lifts are bounded.** If `Q_H` is the lift of `X ↦ ⟪X, H X⟫ / 2`
centred at `z` (`IsHomLift ω z T₀ C (1/8) 2 L₂`), `H` trace-free symmetric of operator norm at
most one, `C ≥ 0`, `1 ≤ R`, `T₀ ≤ R` and `x ∈ V ∩ B_R(z)`, then `|Q_H(x)| ≤ (1 + C) R² / 2`. -/
theorem IsHomLift.abs_quadraticPoly_le_mul_sq {ω : Config d} {z x : Site d} {T₀ C R : ℝ}
    {L₂ : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ)} (hQ : IsHomLift ω z T₀ C (1 / 8) 2 L₂)
    (hC : 0 ≤ C) (hR : 1 ≤ R) (hTR : T₀ ≤ R) (hx : x ∈ clusterBall ω z R)
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H ∈ traceFreeUnitBall d) :
    |L₂ (quadraticPoly H) x| ≤ (1 + C) / 2 * R ^ 2 := by
  have e₁ := hQ.abs_sub_le (quadraticPoly H) R hTR x hx
  have hxz : ‖toEuclidean x - toEuclidean z‖ ≤ R := by
    rw [← dist_eq_norm]
    exact (mem_clusterBall.1 hx).2.le
  have hP : |(quadraticPoly H : Space d → ℝ) (toEuclidean x - toEuclidean z)| ≤ R ^ 2 / 2 :=
    (abs_quadraticPoly_le hH _).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) hxz 2) zero_le_two)
  have hpow : R ^ (((2 : ℕ) : ℝ) - 1 / 8) ≤ R ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hR (by norm_num)
  have hCP : C * polyNorm (quadraticPoly H : Space d → ℝ) * R ^ (((2 : ℕ) : ℝ) - 1 / 8) ≤
      C * (1 / 2) * R ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left (polyNorm_quadraticPoly_le hH) hC) hpow
      (Real.rpow_nonneg (by linarith) _) (by positivity)
  have := abs_sub_abs_le_abs_sub (L₂ (quadraticPoly H) x)
    ((quadraticPoly H : Space d → ℝ) (toEuclidean x - toEuclidean z))
  linarith


/-- The two endpoints of a bond are at Euclidean distance at most one. -/
private theorem dist_toEuclidean_add_unitVec_le (x : Site d) (i : Fin d) :
    dist (toEuclidean (x + unitVec i)) (toEuclidean x) ≤ 1 := by
  have h : toEuclidean (unitVec i) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [toEuclidean_apply, unitVec, PiLp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [dist_eq_norm, toEuclidean_add, add_sub_cancel_left, h]
  simp

/-! ### Uniqueness of the original -/

/-- **Uniqueness of the original after deleting one chosen bond.** Let `d ≥ 2` and
`L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`, with `v` vanishing off a set `A` of sites of the
infinite cluster `V`, and the endpoints `x_i, y_i = x_i + e` of the bonds `e_i` in `V`. At `x₁`
let `IsLift ω x₁ T₀ C 1 L` with coordinate lift `Φ`, and let `Q_H` be the lifts of
`X ↦ ⟪X, H X⟫ / 2` centred at `x₁` (`IsHomLift ω x₁ T₀ C (1/8) 2 L₂`); at `x₂` let
`IsLift ω x₂ T₀ C 1 L'` and `IsHomLift ω x₂ T₀ C (1/8) 2 L₂'`, with `T₀ > 1`. Let
`ξ_i = Φ(x_i) - Φ(y_i)`, `s = |x₂ - x₁|` with `T₀ ≤ s ≤ K D`, and with `K₀ = 4 C³ + 8 C² + C + 1`
suppose `12 K₀ T₀² ≤ s |ξ₁|` and `12 K₀ (|ξ₂| s^{1 - 1/8} + T₀²) ≤ s |ξ₂|`. Suppose that `h` is
carried in `B` by a set `E ⊆ V ∩ B_R(x₁)` of at most `C_E D^d` sites, `T₀ ≤ R ≤ K₃ D`, with
`|h| ≤ κ D^{-J} A'` on `E`, `κ ≥ 0`, `A' > 0`. If `|c₂| ≥ D^{-3d} A'`, `|ξ₂| ≥ D^{-β₀}` with
`β₀ ≤ 1`, `D ≥ 1`, `J ≥ 4 d + 4` and `(13 + 2 K) ((1 + 2 C) K₃ + (1 + C) K₃² / 2) C_E κ < D`, this
is impossible. -/
theorem unique_original_of_deletion (hd : 2 ≤ d) {ω : Config d} {A B E : Finset (Site d)}
    {v h : Site d → ℝ} {e₁ e₂ : Bond d} {c₁ c₂ : ℝ}
    (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂)
    (hAV : (A : Set (Site d)) ⊆ infiniteCluster ω) (hx₁ : e₁.1 ∈ infiniteCluster ω)
    (hy₁ : e₁.1 + unitVec e₁.2 ∈ infiniteCluster ω) (hx₂ : e₂.1 ∈ infiniteCluster ω)
    (hy₂ : e₂.1 + unitVec e₂.2 ∈ infiniteCluster ω) {T₀ C : ℝ}
    {L L' : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)}
    {L₂ L₂' : homHarmonicPolys d 2 →ₗ[ℝ] (Site d → ℝ)} (hL : IsLift ω e₁.1 T₀ C 1 L)
    (hQ₁ : IsHomLift ω e₁.1 T₀ C (1 / 8) 2 L₂) (hL' : IsLift ω e₂.1 T₀ C 1 L')
    (hQ₂ : IsHomLift ω e₂.1 T₀ C (1 / 8) 2 L₂') (hT₀ : 1 < T₀) {ξ₁ ξ₂ : Space d}
    (hξ₁ : coordinateLift (L 1) e₁.1 - coordinateLift (L 1) (e₁.1 + unitVec e₁.2) = ξ₁)
    (hξ₂ : coordinateLift (L 1) e₂.1 - coordinateLift (L 1) (e₂.1 + unitVec e₂.2) = ξ₂)
    {D s K : ℝ} (hs : dist (toEuclidean e₂.1) (toEuclidean e₁.1) = s) (hsT : T₀ ≤ s)
    (hsD : s ≤ K * D) (hξ₁s : 12 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * T₀ ^ 2 ≤ s * ‖ξ₁‖)
    (hξ₂s : 12 * (4 * C ^ 3 + 8 * C ^ 2 + C + 1) * (‖ξ₂‖ * s ^ ((1 : ℝ) - 1 / 8) + T₀ ^ 2) ≤
      s * ‖ξ₂‖)
    (hEB : ∀ x ∈ B, h x ≠ 0 → x ∈ E) {R K₃ : ℝ} (hER : E ⊆ clusterBall ω e₁.1 R)
    (hTR : T₀ ≤ R) (hRD : R ≤ K₃ * D) {A' κ C_E β₀ : ℝ} {J : ℕ} (hA' : 0 < A') (hκ : 0 ≤ κ)
    (hh : ∀ x ∈ E, |h x| ≤ κ * (D ^ J)⁻¹ * A') (hcard : (E.card : ℝ) ≤ C_E * D ^ d)
    (hc₂ : (D ^ (3 * d))⁻¹ * A' ≤ |c₂|) (hβ₀ : β₀ ≤ 1) (hξ₂D : D ^ (-β₀) ≤ ‖ξ₂‖)
    (hD : 1 ≤ D) (hJ : 4 * d + 4 ≤ J)
    (hlarge : (13 + 2 * K) * ((1 + 2 * C) * K₃ + (1 + C) / 2 * K₃ ^ 2) * C_E * κ < D) :
    False := by
  subst hξ₁ hξ₂
  have hC := hL.nonneg
  have hD0 : 0 < D := by linarith
  have hR1 : 1 ≤ R := by linarith
  have hK₃ : 0 ≤ K₃ := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) hD0
  have hK : 0 ≤ K := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) hD0
  have hΦ : IsCoordinateLift ω e₁.1 (coordinateLift (L 1)) := hL.isCoordinateLift (by linarith)
  have hjets := (jets_equiv_of_isLift hd hQ₁ hQ₂ hL' hT₀ hs hsT hD0 hsD hx₁ hy₁ hx₂ hy₂
    (dist_toEuclidean_add_unitVec_le _ _) (dist_toEuclidean_add_unitVec_le _ _)
    (a₁ := c₁) (a₂ := c₂) hΦ.of_center hξ₁s hξ₂s).1
  have hξD :
      D⁻¹ ≤ s * ‖coordinateLift (L 1) e₂.1 - coordinateLift (L 1) (e₂.1 + unitVec e₂.2)‖ := by
    have h₁ : D⁻¹ ≤ D ^ (-β₀) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)
    exact h₁.trans (hξ₂D.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith)))
  refine hrel.false_of_jets_le (fun x hx => hΦ.laplacian_eq_zero x (hAV hx)) rfl rfl
    (Q := fun H => L₂ (quadraticPoly H)) (fun H _ x hx => hQ₁.laplacian_eq_zero _ x (hAV hx))
    hD (by linarith) hK hjets hEB (K₁ := (1 + 2 * C) * K₃) (by positivity) (fun x hx => ?_)
    (K₂ := (1 + C) / 2 * K₃ ^ 2) (by positivity) (fun H hH x hx => ?_) hA' hκ hh hcard hc₂ hξD
    hJ hlarge
  · refine (hL.norm_coordinateLift_sub_le_mul hR1 hTR hx₁ (hER hx)).trans ?_
    exact (mul_le_mul_of_nonneg_left hRD (by positivity)).trans_eq (by ring)
  · refine (hQ₁.abs_quadraticPoly_le_mul_sq hC hR1 hTR (hER hx) hH).trans ?_
    have hR2 : R ^ 2 ≤ (K₃ * D) ^ 2 := pow_le_pow_left₀ (by linarith) hRD 2
    exact (mul_le_mul_of_nonneg_left hR2 (by positivity)).trans_eq (by ring)

end SandpileBall
