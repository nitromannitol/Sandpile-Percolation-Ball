import SandpilePercolationBall.Lifts.LiftDoubling
import SandpilePercolationBall.Lifts.LiftTaylor
import SandpilePercolationBall.Lifts.LiftIteration

/-!
# Approximation by lifts: the estimate `(ad)`

Section 2.1 of the proof, paragraph "Lifts". Let `L k` lift the homogeneous harmonic polynomials
of degree `k ≤ j` at the center `z` beyond the scale `T₀`, with exponent `δ = 1/8`
(`IsHomLift`), at a center all of whose scales `s ≥ T₀` are good (`IsGoodScale`). Then every
function `h` harmonic on `V ∩ B_s(z)`, `s ≥ T₀`, is approximated by a lift: there is a harmonic
polynomial `P` of degree at most `j` with
`N_r(h - liftOf L j P) ≤ K (r / s)^{j + 1 - ν} N_s(h)` for `T₀ ≤ r ≤ s`, with `ν = δ / 2 = 1/16`
(`exists_ballSup_sub_liftOf_le`).

The proof combines three ingredients.
* The Taylor step (`exists_ballSup_sub_liftOf_le_taylor`): on `B_{ζ s}` the function `h` is within
  `A (ζ^{j+1} + s^{-δ}) N_s(h)` of the lift of the Taylor polynomial of its continuum
  approximation, which has `N_s ≤ A N_s(h)`.
* Doubling for lifts (`exists_ballSup_liftOf_le_mul_ballSup`), with constant `C_d`.
* The iteration over the scales `ζ^n s` (`exists_ballSup_sub_le_of_step`).

We fix `ζ` small, so that `A ζ^{1/16} ≤ 1/2` and `C_d ζ^{1/16} ≤ 1/2`, and then the threshold `T₁`
large, so that `A s^{-δ} ≤ ζ^{j + 1 - ν} / 2` for `s ≥ T₁`; then the Taylor step improves by the
factor `ζ^{j + 1 - ν}` from `B_s` to `B_{ζ s}`.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- A small ratio `ζ ≤ 1/8` with `A ζ^{1/16} ≤ 1/2` and `C ζ^{1/16} ≤ 1/2`. -/
private lemma exists_ratio {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∃ ζ : ℝ, 0 < ζ ∧ ζ ≤ 1 / 8 ∧ A * ζ ^ (1 / 16 : ℝ) ≤ 1 / 2 ∧
      C * ζ ^ (1 / 16 : ℝ) ≤ 1 / 2 := by
  set B : ℝ := 2 * (1 + A + C) with hB
  have hB2 : 2 ≤ B := by rw [hB]; linarith
  have hB0 : 0 < B := by linarith
  have hBi : B⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hB0 (by norm_num)]
    linarith
  have hBi0 : 0 ≤ B⁻¹ := inv_nonneg.2 hB0.le
  refine ⟨B⁻¹ ^ 16, by positivity, ?_, ?_, ?_⟩
  · calc B⁻¹ ^ 16 ≤ (1 / 2) ^ 16 := pow_le_pow_left₀ hBi0 hBi 16
      _ ≤ 1 / 8 := by norm_num
  all_goals
    have hroot : (B⁻¹ ^ 16) ^ (1 / 16 : ℝ) = B⁻¹ := by
      rw [show (1 / 16 : ℝ) = ((16 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast hBi0 (by norm_num)
    rw [hroot, ← div_eq_mul_inv, div_le_iff₀ hB0, hB]
    linarith

/-- `E s^{-1/8} ≤ 1` once `s ≥ (E + 1)^8`. -/
private lemma mul_rpow_neg_eighth_le_one {E s : ℝ} (hE : 0 ≤ E) (hs : (E + 1) ^ 8 ≤ s) :
    E * s ^ (-(1 / 8 : ℝ)) ≤ 1 := by
  have hE1 : 0 < E + 1 := by linarith
  have hs0 : 0 < s := (pow_pos hE1 8).trans_le hs
  have h₁ : E + 1 ≤ s ^ (1 / 8 : ℝ) := by
    calc E + 1 = ((E + 1) ^ 8) ^ (1 / 8 : ℝ) := by
          rw [show (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact (Real.pow_rpow_inv_natCast hE1.le (by norm_num)).symm
      _ ≤ s ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hs (by norm_num)
  have h₂ : 0 < s ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hs0 _
  rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv, div_le_one h₂]
  linarith

/-- `ζ^{j+1} = ζ^{j + 1 - 1/16} ζ^{1/16}`. -/
private lemma pow_succ_eq_rpow_mul {ζ : ℝ} (hζ : 0 < ζ) (j : ℕ) :
    ζ ^ (j + 1) = ζ ^ ((j : ℝ) + 1 - 1 / 16) * ζ ^ (1 / 16 : ℝ) := by
  rw [← Real.rpow_add hζ, ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

/-- **Approximation by lifts `(ad)`.** There are `K` and `T₁`, depending only on `d`, `a`, `θ`,
`C₀`, `Cg`, `j` and the lift constant `C_L`, with the following property. Let `g` be the
normalized Green function with `(dg)` beyond the thresholds `T`, let every scale `s ≥ T₀` be good
at the center `z`, with `T₀ ≥ T₁`, and let `L k` lift the homogeneous harmonic polynomials of
degree `k ≤ j` with constant `C_L` and exponent `1/8` beyond `T₀`. Then for every `s ≥ T₀` and
every `h` harmonic on `V ∩ B_s(z)` there is a harmonic polynomial `P` of degree at most `j` with
`N_r(h - liftOf L j P) ≤ K (r / s)^{j + 1 - 1/16} N_s(h)` for `T₀ ≤ r ≤ s`, and
`N_s(liftOf L j P) ≤ K N_s(h)`. -/
theorem exists_ballSup_sub_liftOf_le {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ)
    (C₀ Cg : ℝ) (j : ℕ) {CL : ℝ} (hCL : 0 ≤ CL) :
    ∃ K T₁ : ℝ, 0 ≤ K ∧ 1 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (T₀ : ℝ) (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      (∀ k ≤ j, IsHomLift ω z T₀ CL (1 / 8) k (L k)) →
      ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
        ∃ P : harmonicPolys d j,
          (∀ r, T₀ ≤ r → r ≤ s →
            ballSup ω z r (h - liftOf L j P) ≤
              K * (r / s) ^ ((j : ℝ) + 1 - 1 / 16) * ballSup ω z s h) ∧
          ballSup ω z s (liftOf L j P) ≤ K * ballSup ω z s h := by
  obtain ⟨Cd, Sd, hCd0, hSd1, hCd⟩ :=
    exists_ballSup_liftOf_le_mul_ballSup (d := d) hθ C₀ j hCL (δ := 1 / 8) (by norm_num)
  obtain ⟨CT, hCT0, hCT⟩ := exists_ballSup_sub_liftOf_le_taylor hd ha Cg j
  set A : ℝ := CT * (1 + CL) with hA
  have hA0 : 0 ≤ A := mul_nonneg hCT0 (by linarith)
  obtain ⟨ζ, hζ0, hζ8, hAζ, hCdζ⟩ := exists_ratio hA0 hCd0
  set κ : ℝ := (j : ℝ) + 1 - 1 / 16 with hκ
  have hκ0 : 0 ≤ κ := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [hκ]
    linarith
  have hζκ : 0 < ζ ^ κ := Real.rpow_pos_of_pos hζ0 κ
  set E : ℝ := 2 * A / ζ ^ κ with hE
  have hE0 : 0 ≤ E := by positivity
  refine ⟨max (ζ ^ (-κ) * (1 + 3 * A)) (2 * A), max (max 40 Sd) ((E + 1) ^ 8),
    le_max_of_le_right (by linarith), le_max_of_le_left (le_max_of_le_left (by norm_num)),
    ?_⟩
  intro ω g T hg hG z T₀ L hT₁ hgood hL s hs h hh
  have h40 : 40 ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₁
  have hSd : Sd ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₁
  have hET : (E + 1) ^ 8 ≤ T₀ := le_trans (le_max_right _ _) hT₁
  -- the Taylor step with the improvement factor `ζ^κ`
  have hstep : ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ,
      (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ Q ∈ LinearMap.range (liftOf L j), ballSup ω z (ζ * s) (h - Q) ≤
        ζ ^ κ * ballSup ω z s h ∧ ballSup ω z s Q ≤ A * ballSup ω z s h := by
    intro s hs h hh
    obtain ⟨P, hP₁, hP₂⟩ := hCT ω g T hg hG z T₀ CL (1 / 8) L hL hCL (by norm_num)
      (by norm_num) s (h40.trans hs) hs (hgood s hs).2 h hh
    refine ⟨liftOf L j P, LinearMap.mem_range_self _ P, ?_, hP₂⟩
    refine (hP₁ ζ hζ0 hζ8).trans (mul_le_mul_of_nonneg_right ?_ ballSup_nonneg)
    have h₁ : A * ζ ^ (j + 1) ≤ ζ ^ κ / 2 := by
      rw [pow_succ_eq_rpow_mul hζ0 j, ← hκ]
      calc A * (ζ ^ κ * ζ ^ (1 / 16 : ℝ)) = ζ ^ κ * (A * ζ ^ (1 / 16 : ℝ)) := by ring
        _ ≤ ζ ^ κ * (1 / 2) := mul_le_mul_of_nonneg_left hAζ hζκ.le
        _ = ζ ^ κ / 2 := by ring
    have h₂ : A * s ^ (-(1 / 8 : ℝ)) ≤ ζ ^ κ / 2 := by
      have h₃ := mul_rpow_neg_eighth_le_one hE0 (hET.trans hs)
      have h₄ : A = E * ζ ^ κ / 2 := by
        rw [hE]
        field_simp
      rw [h₄]
      have h₅ : 0 ≤ ζ ^ κ / 2 := by positivity
      calc E * ζ ^ κ / 2 * s ^ (-(1 / 8 : ℝ)) = (E * s ^ (-(1 / 8 : ℝ))) * (ζ ^ κ / 2) := by ring
        _ ≤ 1 * (ζ ^ κ / 2) := mul_le_mul_of_nonneg_right h₃ h₅
        _ = ζ ^ κ / 2 := one_mul _
    calc A * (ζ ^ (j + 1) + s ^ (-(1 / 8 : ℝ))) = A * ζ ^ (j + 1) + A * s ^ (-(1 / 8 : ℝ)) := by
          ring
      _ ≤ ζ ^ κ / 2 + ζ ^ κ / 2 := add_le_add h₁ h₂
      _ = ζ ^ κ := by ring
  have hsmall : Cd * ζ ^ (κ - j) ≤ 1 / 2 := by
    have h₁ : κ - j = 15 / 16 := by rw [hκ]; ring
    rw [h₁]
    have h₂ : ζ ^ (15 / 16 : ℝ) ≤ ζ ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hζ0 (by linarith) (by norm_num)
    exact (mul_le_mul_of_nonneg_left h₂ hCd0).trans hCdζ
  have hdbl : ∀ Q ∈ LinearMap.range (liftOf L j), ∀ t r, T₀ ≤ t → t ≤ r →
      ballSup ω z r Q ≤ Cd * (r / t) ^ j * ballSup ω z t Q := by
    rintro Q ⟨P, rfl⟩ t r ht htr
    exact hCd ω z T₀ L hL t r ht (hSd.trans ht) htr (hgood t ht).1 P
  have hS : ∀ Q ∈ LinearMap.range (liftOf L j), ∀ x ∈ infiniteCluster ω,
      laplacian ω Q x = 0 := by
    rintro Q ⟨P, rfl⟩ x hx
    exact laplacian_liftOf hL P hx
  obtain ⟨Q, ⟨P, rfl⟩, hQ₁, hQ₂⟩ := exists_ballSup_sub_le_of_step (LinearMap.range (liftOf L j))
    hS (by linarith) hζ0 (by linarith) hκ0 hA0 hCd0 hsmall hdbl hstep s hs h hh
  refine ⟨P, fun r hr hrs => (hQ₁ r hr hrs).trans ?_, hQ₂.trans ?_⟩
  · have h₁ : 0 ≤ (r / s) ^ κ := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) κ
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) h₁)
      ballSup_nonneg
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) ballSup_nonneg

end SandpileBall
