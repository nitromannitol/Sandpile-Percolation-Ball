import SandpilePercolationBall.LinearAlgebra.Jets
import SandpilePercolationBall.LocalDensity.UniqueOriginalPairing

/-!
# Two dipoles cannot balance a small exterior term

Section 6 of the proof, the step "given the class and resulting graph there cannot be two
originals", in abstract form. Suppose that

  `L v = c₁ b_{e₁} + c₂ b_{e₂} + h`

on a finite set containing the support of `v`, its exit set and the endpoints of the bonds
(`IsDipoleRelation`). Write `x_i` for the initial site of `e_i`, `D_e φ = φ(x) - φ(x + eᵢ)` for
`e = (x, i)`, and `m = ∑ |h|`. Let `Φ : ℤ^d → ℝ^d` and `Q_H : ℤ^d → ℝ` (`H` trace-free symmetric of
operator norm at most one) be harmonic on the support of `v`, `ξ_i = D_{e_i} Φ`,
`B₁ = c₁ ξ₁ + c₂ ξ₂` and `B₂(H) = c₁ D_{e₁} Q_H + c₂ D_{e₂} Q_H`. Pairing the relation with
`⟪u, Φ - Φ(x₁)⟫` and with `Q_H` gives (`IsDipoleRelation.norm_pairing_le`,
`IsDipoleRelation.abs_pairing_le`)

  `|B₁| ≤ K₁ D m`,   `‖B₂‖ ≤ K₂ D² m`,

when `|Φ - Φ(x₁)| ≤ K₁ D` and `|Q_H| ≤ K₂ D²` on the support of `h` (bounded normalized lifts).
The lower bound of `(jets)` with `l = D` and `s = |x₂ - x₁| ≤ K D` gives
`s |c₂ ξ₂| / D² ≤ (13 + 2 K) (|B₁| / D + ‖B₂‖ / D²)`, hence

  `s |c₂ ξ₂| ≤ (13 + 2 K) (K₁ + K₂) D² m`.

If `|h| ≤ κ D^{-J} A'` on a set `E` of at most `C_E D^d` sites carrying `h`, then
`m ≤ C_E κ D^{d - J} A'`, while `s |c₂ ξ₂| ≥ D^{-3d - 1} A'` when `|c₂| ≥ D^{-3d} A'` and
`s |ξ₂| ≥ D^{-1}` (for instance `s ≥ 1` and `|ξ₂| ≥ D^{-β₀}` with `β₀ ≤ 1`). For `J ≥ 4 d + 4`
(e.g. `J = 100 (d + 1)`) and `D > (13 + 2 K) (K₁ + K₂) C_E κ` this is a contradiction.

## Main results

* `IsDipoleRelation.mul_norm_smul_le_of_jets_le`: the core inequality
  `s |c₂ ξ₂| ≤ (13 + 2 K) (K₁ + K₂) l² ∑ |h|`, from the lower bound of `(jets)`.
* `IsDipoleRelation.false_of_jets_le`: the contradiction from the lower bound of `(jets)`.
* `IsDipoleRelation.false_of_jets`: the same with the hypotheses of `jets_equiv`.
-/

open InnerProductSpace Finset

namespace SandpileBall

variable {d : ℕ}

/-! ### Two numerical inequalities -/

/-- If `(b / l + s (n₁ + n₂) / l²) / (13 + 2 K) ≤ b / l + N / l²` with `b ≤ K₁ l m` and
`N ≤ K₂ l² m`, then `s n₂ ≤ (13 + 2 K) (K₁ + K₂) l² m`. -/
private theorem mul_le_of_jets_le {l s K K₁ K₂ m b n₁ n₂ N : ℝ} (hl : 0 < l) (hK : 0 ≤ K)
    (hs : 0 ≤ s) (hb₀ : 0 ≤ b) (hn₁ : 0 ≤ n₁)
    (hjets : (b / l + s * (n₁ + n₂) / l ^ 2) / (13 + 2 * K) ≤ b / l + N / l ^ 2)
    (hb : b ≤ K₁ * l * m) (hN : N ≤ K₂ * l ^ 2 * m) :
    s * n₂ ≤ (13 + 2 * K) * (K₁ + K₂) * l ^ 2 * m := by
  have hl2 : 0 < l ^ 2 := by positivity
  have hc : 0 < 13 + 2 * K := by linarith
  have h₁ : b / l ≤ K₁ * m := by
    rw [div_le_iff₀ hl]
    linarith [show K₁ * m * l = K₁ * l * m by ring]
  have h₂ : N / l ^ 2 ≤ K₂ * m := by
    rw [div_le_iff₀ hl2]
    linarith [show K₂ * m * l ^ 2 = K₂ * l ^ 2 * m by ring]
  rw [div_le_iff₀ hc] at hjets
  have h₃ : (b / l + N / l ^ 2) * (13 + 2 * K) ≤ (K₁ * m + K₂ * m) * (13 + 2 * K) :=
    mul_le_mul_of_nonneg_right (by linarith) hc.le
  have h₄ : s * n₂ / l ^ 2 ≤ s * (n₁ + n₂) / l ^ 2 :=
    div_le_div_of_nonneg_right (by rw [mul_add]; linarith [mul_nonneg hs hn₁]) hl2.le
  have h₅ : 0 ≤ b / l := div_nonneg hb₀ hl.le
  have h₆ : s * n₂ / l ^ 2 ≤ (13 + 2 * K) * (K₁ + K₂) * m := by linarith
  rw [div_le_iff₀ hl2] at h₆
  linarith [show (13 + 2 * K) * (K₁ + K₂) * m * l ^ 2 = (13 + 2 * K) * (K₁ + K₂) * l ^ 2 * m by
    ring]

/-- For `1 ≤ D`, `G < D`, `J ≥ 4 d + 4` and `A' > 0`,
`G D² D^d D^{-J} A' < D^{-3d} A' D^{-1}`. -/
private theorem mul_pow_lt_of_lt {D G A' : ℝ} {J : ℕ} (hD : 1 ≤ D) (hG : G < D)
    (hJ : 4 * d + 4 ≤ J) (hA' : 0 < A') :
    G * (D ^ 2 * (D ^ d * ((D ^ J)⁻¹ * A'))) < (D ^ (3 * d))⁻¹ * A' * D⁻¹ := by
  have hD0 : 0 < D := by linarith
  have key : G * D ^ (4 * d + 3) < D ^ J :=
    calc G * D ^ (4 * d + 3) < D * D ^ (4 * d + 3) := mul_lt_mul_of_pos_right hG (pow_pos hD0 _)
      _ = D ^ (4 * d + 4) := by ring
      _ ≤ D ^ J := pow_le_pow_right₀ hD hJ
  set F := (D ^ J)⁻¹ * (D ^ (3 * d))⁻¹ * D⁻¹ * A' with hF
  have hF0 : 0 < F := by positivity
  have e₁ : G * (D ^ 2 * (D ^ d * ((D ^ J)⁻¹ * A'))) = G * D ^ (4 * d + 3) * F := by
    rw [hF]
    field_simp
    ring
  have e₂ : (D ^ (3 * d))⁻¹ * A' * D⁻¹ = D ^ J * F := by
    rw [hF]
    field_simp
  rw [e₁, e₂]
  exact mul_lt_mul_of_pos_right key hF0

/-! ### The contradiction -/

namespace IsDipoleRelation

variable {ω : Config d} {A B E : Finset (Site d)} {v h : Site d → ℝ} {e₁ e₂ : Bond d}
  {c₁ c₂ : ℝ}

/-- **The core inequality.** Let `L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`, with `v` vanishing
off `A`. Let `Φ : ℤ^d → ℝ^d` and `Q_H : ℤ^d → ℝ` (`H` trace-free symmetric of operator norm at
most one) be harmonic at the sites of `A`, `ξ_i = D_{e_i} Φ`, and suppose that with
`B₁ = c₁ ξ₁ + c₂ ξ₂` and `B₂(H) = c₁ D_{e₁} Q_H + c₂ D_{e₂} Q_H`,
`(|B₁| / l + s (|c₁ ξ₁| + |c₂ ξ₂|) / l²) / (13 + 2 K) ≤ |B₁| / l + ‖B₂‖ / l²`.
If `|Φ - Φ(x₁)| ≤ K₁ l` and `|Q_H| ≤ K₂ l²` at the sites of `B` where `h ≠ 0`, where `x₁` is the
initial site of `e₁`, and `l > 0`, `s ≥ 0`, `K, K₁ ≥ 0`, then
`s |c₂ ξ₂| ≤ (13 + 2 K) (K₁ + K₂) l² ∑_{x ∈ B} |h(x)|`. -/
theorem mul_norm_smul_le_of_jets_le (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂)
    {Φ : Site d → Space d} (hΦ : ∀ x ∈ A, laplacian ω Φ x = 0) {ξ₁ ξ₂ : Space d}
    (hξ₁ : Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2) = ξ₁) (hξ₂ : Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2) = ξ₂)
    {Q : Matrix (Fin d) (Fin d) ℝ → Site d → ℝ}
    (hQ : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ A, laplacian ω (Q H) x = 0) {l s K : ℝ}
    (hl : 0 < l) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hjets : (‖c₁ • ξ₁ + c₂ • ξ₂‖ / l + s * (‖c₁ • ξ₁‖ + ‖c₂ • ξ₂‖) / l ^ 2) / (13 + 2 * K) ≤
      ‖c₁ • ξ₁ + c₂ • ξ₂‖ / l +
        traceFreeDualNorm d (fun H => c₁ * bondDiff (Q H) e₁ + c₂ * bondDiff (Q H) e₂) / l ^ 2)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hΦB : ∀ x ∈ B, h x ≠ 0 → ‖Φ x - Φ e₁.1‖ ≤ K₁ * l)
    (hQB : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ B, h x ≠ 0 → |Q H x| ≤ K₂ * l ^ 2) :
    s * ‖c₂ • ξ₂‖ ≤ (13 + 2 * K) * (K₁ + K₂) * l ^ 2 * ∑ x ∈ B, |h x| := by
  have hB₁ : ‖c₁ • ξ₁ + c₂ • ξ₂‖ ≤ K₁ * l * ∑ x ∈ B, |h x| := by
    rw [← hξ₁, ← hξ₂]
    exact hrel.norm_pairing_le hΦ (by positivity) hΦB
  have hB₂ : traceFreeDualNorm d (fun H => c₁ * bondDiff (Q H) e₁ + c₂ * bondDiff (Q H) e₂) ≤
      K₂ * l ^ 2 * ∑ x ∈ B, |h x| :=
    traceFreeDualNorm_le fun H hH => hrel.abs_pairing_le (hQ H hH) (hQB H hH)
  exact mul_le_of_jets_le hl hK hs (norm_nonneg _) (norm_nonneg _) hjets hB₁ hB₂

/-- **No two originals, from the lower bound of `(jets)`.** Let
`L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`, with `v` vanishing off `A`. Let `Φ : ℤ^d → ℝ^d` and
`Q_H : ℤ^d → ℝ` (`H` trace-free symmetric of operator norm at most one) be harmonic at the sites
of `A`, `ξ_i = D_{e_i} Φ`, and suppose that with `B₁ = c₁ ξ₁ + c₂ ξ₂` and
`B₂(H) = c₁ D_{e₁} Q_H + c₂ D_{e₂} Q_H`,
`(|B₁| / D + s (|c₁ ξ₁| + |c₂ ξ₂|) / D²) / (13 + 2 K) ≤ |B₁| / D + ‖B₂‖ / D²`.
Suppose that `h` is carried in `B` by a set `E` of at most `C_E D^d` sites, on which
`|h| ≤ κ D^{-J} A'`, `|Φ - Φ(x₁)| ≤ K₁ D` and `|Q_H| ≤ K₂ D²`, where `x₁` is the initial site of
`e₁`. If `1 ≤ D`, `s ≥ 0`, `K, K₁, K₂, κ ≥ 0`, `A' > 0`, `|c₂| ≥ D^{-3d} A'`, `s |ξ₂| ≥ D^{-1}`,
`J ≥ 4 d + 4` and `(13 + 2 K) (K₁ + K₂) C_E κ < D`, this is impossible. -/
theorem false_of_jets_le (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂)
    {Φ : Site d → Space d} (hΦ : ∀ x ∈ A, laplacian ω Φ x = 0) {ξ₁ ξ₂ : Space d}
    (hξ₁ : Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2) = ξ₁) (hξ₂ : Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2) = ξ₂)
    {Q : Matrix (Fin d) (Fin d) ℝ → Site d → ℝ}
    (hQ : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ A, laplacian ω (Q H) x = 0) {D s K : ℝ}
    (hD : 1 ≤ D) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hjets : (‖c₁ • ξ₁ + c₂ • ξ₂‖ / D + s * (‖c₁ • ξ₁‖ + ‖c₂ • ξ₂‖) / D ^ 2) / (13 + 2 * K) ≤
      ‖c₁ • ξ₁ + c₂ • ξ₂‖ / D +
        traceFreeDualNorm d (fun H => c₁ * bondDiff (Q H) e₁ + c₂ * bondDiff (Q H) e₂) / D ^ 2)
    (hEB : ∀ x ∈ B, h x ≠ 0 → x ∈ E) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁)
    (hΦE : ∀ x ∈ E, ‖Φ x - Φ e₁.1‖ ≤ K₁ * D) (hK₂ : 0 ≤ K₂)
    (hQE : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ E, |Q H x| ≤ K₂ * D ^ 2) {A' κ C_E : ℝ} {J : ℕ}
    (hA' : 0 < A') (hκ : 0 ≤ κ) (hh : ∀ x ∈ E, |h x| ≤ κ * (D ^ J)⁻¹ * A')
    (hcard : (E.card : ℝ) ≤ C_E * D ^ d) (hc₂ : (D ^ (3 * d))⁻¹ * A' ≤ |c₂|)
    (hξ₂D : D⁻¹ ≤ s * ‖ξ₂‖) (hJ : 4 * d + 4 ≤ J)
    (hlarge : (13 + 2 * K) * (K₁ + K₂) * C_E * κ < D) : False := by
  have hD0 : 0 < D := by linarith
  have hε : 0 ≤ κ * (D ^ J)⁻¹ * A' := by positivity
  have hmE : ∑ x ∈ B, |h x| ≤ C_E * D ^ d * (κ * (D ^ J)⁻¹ * A') :=
    (sum_abs_le_card_mul_of_ne_zero hEB hh).trans (mul_le_mul_of_nonneg_right hcard hε)
  have hmain := hrel.mul_norm_smul_le_of_jets_le hΦ hξ₁ hξ₂ hQ hD0 hs hK hjets hK₁
    (fun x hx hx0 => hΦE x (hEB x hx hx0)) fun H hH x hx hx0 => hQE H hH x (hEB x hx hx0)
  have hlow : (D ^ (3 * d))⁻¹ * A' * D⁻¹ ≤ s * ‖c₂ • ξ₂‖ := by
    rw [norm_smul, Real.norm_eq_abs, show s * (|c₂| * ‖ξ₂‖) = |c₂| * (s * ‖ξ₂‖) by ring]
    exact mul_le_mul hc₂ hξ₂D (by positivity) (abs_nonneg _)
  have hΓ : 0 ≤ (13 + 2 * K) * (K₁ + K₂) * D ^ 2 := by positivity
  have hup : (13 + 2 * K) * (K₁ + K₂) * D ^ 2 * ∑ x ∈ B, |h x| ≤
      (13 + 2 * K) * (K₁ + K₂) * C_E * κ * (D ^ 2 * (D ^ d * ((D ^ J)⁻¹ * A'))) := by
    refine (mul_le_mul_of_nonneg_left hmE hΓ).trans (le_of_eq ?_)
    ring
  have := mul_pow_lt_of_lt hD hlarge hJ hA'
  linarith

/-- **No two originals, abstract form.** Let `L v = c₁ b_{e₁} + c₂ b_{e₂} + h` on `B`, with `v`
vanishing off `A`, and let `Φ : ℤ^d → ℝ^d` and `Q_H : ℤ^d → ℝ` (`H` trace-free symmetric of
operator norm at most one) be harmonic at the sites of `A`, `ξ_i = D_{e_i} Φ`. Suppose the jet
hypotheses of `(jets)`: `|Δ| = s ≤ K D`, `η ≤ 1/12`, and for every such `H`,
`|D_{e₁} Q_H| ≤ η s |ξ₁|` and `|D_{e₂} Q_H - ⟪ξ₂, H Δ⟫| ≤ η s |ξ₂|`. Suppose that `h` is carried
in `B` by a set `E` of at most `C_E D^d` sites, on which `|h| ≤ κ D^{-J} A'`,
`|Φ - Φ(x₁)| ≤ K₁ D` and `|Q_H| ≤ K₂ D²`, where `x₁` is the initial site of `e₁`. If `d ≥ 2`,
`1 ≤ D`, `K₁, K₂, κ ≥ 0`, `A' > 0`, `|c₂| ≥ D^{-3d} A'`, `s |ξ₂| ≥ D^{-1}`, `J ≥ 4 d + 4` and
`(13 + 2 K) (K₁ + K₂) C_E κ < D`, this is impossible. -/
theorem false_of_jets (hd : 2 ≤ d) (hrel : IsDipoleRelation ω A B v h e₁ e₂ c₁ c₂)
    {Φ : Site d → Space d} (hΦ : ∀ x ∈ A, laplacian ω Φ x = 0) {ξ₁ ξ₂ : Space d}
    (hξ₁ : Φ e₁.1 - Φ (e₁.1 + unitVec e₁.2) = ξ₁) (hξ₂ : Φ e₂.1 - Φ (e₂.1 + unitVec e₂.2) = ξ₂)
    {Q : Matrix (Fin d) (Fin d) ℝ → Site d → ℝ}
    (hQ : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ A, laplacian ω (Q H) x = 0) {D s K η : ℝ}
    {Δ : Space d} (hD : 1 ≤ D) (hΔ : ‖Δ‖ = s) (hsD : s ≤ K * D) (hη : η ≤ 1 / 12)
    (hD₁ : ∀ H ∈ traceFreeUnitBall d, |bondDiff (Q H) e₁| ≤ η * s * ‖ξ₁‖)
    (hD₂ : ∀ H ∈ traceFreeUnitBall d,
      |bondDiff (Q H) e₂ - ⟪ξ₂, H.toEuclideanLin Δ⟫_ℝ| ≤ η * s * ‖ξ₂‖)
    (hEB : ∀ x ∈ B, h x ≠ 0 → x ∈ E) {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁)
    (hΦE : ∀ x ∈ E, ‖Φ x - Φ e₁.1‖ ≤ K₁ * D) (hK₂ : 0 ≤ K₂)
    (hQE : ∀ H ∈ traceFreeUnitBall d, ∀ x ∈ E, |Q H x| ≤ K₂ * D ^ 2) {A' κ C_E : ℝ} {J : ℕ}
    (hA' : 0 < A') (hκ : 0 ≤ κ) (hh : ∀ x ∈ E, |h x| ≤ κ * (D ^ J)⁻¹ * A')
    (hcard : (E.card : ℝ) ≤ C_E * D ^ d) (hc₂ : (D ^ (3 * d))⁻¹ * A' ≤ |c₂|)
    (hξ₂D : D⁻¹ ≤ s * ‖ξ₂‖) (hJ : 4 * d + 4 ≤ J)
    (hlarge : (13 + 2 * K) * (K₁ + K₂) * C_E * κ < D) : False := by
  have hD0 : 0 < D := by linarith
  have hs : 0 ≤ s := hΔ ▸ norm_nonneg Δ
  have hK : 0 ≤ K := le_of_mul_le_mul_right (by rw [zero_mul]; linarith) hD0
  exact hrel.false_of_jets_le hΦ hξ₁ hξ₂ hQ hD hs hK
    (jets_equiv hd hD0 hΔ hsD hη (D₁ := fun H => bondDiff (Q H) e₁)
      (D₂ := fun H => bondDiff (Q H) e₂) hD₁ hD₂).1
    hEB hK₁ hΦE hK₂ hQE hA' hκ hh hcard hc₂ hξ₂D hJ hlarge

end IsDipoleRelation

end SandpileBall
