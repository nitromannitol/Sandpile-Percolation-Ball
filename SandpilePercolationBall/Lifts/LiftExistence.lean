import SandpilePercolationBall.Lifts.LiftConstruction

/-!
# Existence of lifts

Section 2.1 of the proof, paragraph "Lifts": fix a center `z` with threshold `T₀` such that every
scale `s ≥ T₀` is good (`IsGoodScale`). For each fixed degree `j`, once `T₀` exceeds a
deterministic threshold `T₁` depending on `j` and the constants, there are lifts of the harmonic
polynomials of degree at most `j` with the properties used downstream, bundled in `IsLift`:

* the constant `C` is nonnegative (`IsLift.nonneg`), and the lifts of the constants are the
  constants (`IsLift.zero_eq`);
* each homogeneous harmonic polynomial `P` of degree `k ≤ j` is lifted to a function harmonic on
  the infinite cluster `V` with `N_s(L_k P - P(· - z)) ≤ C ‖P‖ s^{k - δ}` for `s ≥ T₀`, where
  `δ = 1/8` (`IsLift.isHomLift`);
* norm equivalence: `∑_{k ≤ j} t^k ‖P_k‖ ≤ C N_t(liftOf L j P)` for `t ≥ T₀`
  (`IsLift.sum_pow_mul_polyNorm_le`);
* doubling: `N_r(liftOf L j P) ≤ C (r / t)^j N_t(liftOf L j P)` for `T₀ ≤ t ≤ r`
  (`IsLift.ballSup_le_mul_ballSup`);
* the approximation property `(ad)`: every `h` harmonic on `V ∩ B_s(z)`, `s ≥ T₀`, has a lift
  `liftOf L j P` with `N_r(h - liftOf L j P) ≤ C (r / s)^{j + 1 - ν} N_s(h)` for `T₀ ≤ r ≤ s`,
  where `ν = δ / 2 = 1/16` (`IsLift.exists_ballSup_sub_le`).

The lifts are constructed by induction on the degree (`exists_isHomLift_family`): the constants
lift to themselves, and `exists_isHomLift_succ` lifts the next degree. The remaining properties
follow from `exists_sum_pow_mul_polyNorm_le_ballSup_liftOf`,
`exists_ballSup_liftOf_le_mul_ballSup` and `exists_ballSup_sub_liftOf_le`.

## Main definitions

* `IsLift ω z T₀ C j L`: the properties above.

## Main results

* `exists_isLift`: existence of lifts through every fixed degree.
-/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- `L` lifts the harmonic polynomials of degree at most `j` at the center `z` beyond the scale
`T₀`, with constant `C`: the constants lift to themselves, the homogeneous polynomials of degree
`k ≤ j` lift with error `C ‖P‖ s^{k - 1/8}`, the lifts satisfy norm equivalence and doubling, and
the lifts approximate every function harmonic on a ball of the infinite cluster in the sense of
`(ad)`, with exponent `j + 1 - 1/16`. -/
structure IsLift (ω : Config d) (z : Site d) (T₀ C : ℝ) (j : ℕ)
    (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)) : Prop where
  nonneg : 0 ≤ C
  zero_eq : L 0 = constLift d
  isHomLift : ∀ k ≤ j, IsHomLift ω z T₀ C (1 / 8) k (L k)
  sum_pow_mul_polyNorm_le : ∀ t, T₀ ≤ t → ∀ P : harmonicPolys d j,
    ∑ k ∈ Finset.range (j + 1), t ^ k * polyNorm (homComponent k (P : Space d → ℝ)) ≤
      C * ballSup ω z t (liftOf L j P)
  ballSup_le_mul_ballSup : ∀ t r, T₀ ≤ t → t ≤ r → ∀ P : harmonicPolys d j,
    ballSup ω z r (liftOf L j P) ≤ C * (r / t) ^ j * ballSup ω z t (liftOf L j P)
  exists_ballSup_sub_le : ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ,
    (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) → ∃ P : harmonicPolys d j,
      (∀ r, T₀ ≤ r → r ≤ s → ballSup ω z r (h - liftOf L j P) ≤
        C * (r / s) ^ ((j : ℝ) + 1 - 1 / 16) * ballSup ω z s h) ∧
      ballSup ω z s (liftOf L j P) ≤ C * ballSup ω z s h

/-- **Lifts through degree `j`, by induction on `j`.** There are `C` and `T₁`, depending only on
`d`, `a`, `θ`, `C₀`, `Cg` and `j`, such that at a center all of whose scales `s ≥ T₀ ≥ T₁` are
good, the homogeneous harmonic polynomials of every degree `k ≤ j` have lifts with constant `C`
and exponent `1/8` beyond `T₀`, the constants lifting to themselves. -/
theorem exists_isHomLift_family {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (j : ℕ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      ∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ),
        L 0 = constLift d ∧ ∀ k ≤ j, IsHomLift ω z T₀ C (1 / 8) k (L k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, le_rfl, le_rfl, fun ω g T _ _ z T₀ _ _ => ?_⟩
    refine ⟨Function.update 0 0 (constLift d), Function.update_self _ _ _, fun k hk => ?_⟩
    obtain rfl : k = 0 := Nat.le_zero.1 hk
    rw [Function.update_self]
    exact isHomLift_constLift ω z T₀ 0 (1 / 8) le_rfl
  | succ j ih =>
    obtain ⟨C, T₁, hC0, hT₁, hC⟩ := ih
    obtain ⟨C', T₁', hC'0, hT₁', hC'⟩ := exists_isHomLift_succ hd ha hθ C₀ Cg j hC0
    refine ⟨max C C', max T₁ T₁', le_max_of_le_left hC0, le_max_of_le_left hT₁, ?_⟩
    intro ω g T hg hG z T₀ hT₀ hgood
    have hT₀₁ : T₁ ≤ T₀ := le_trans (le_max_left _ _) hT₀
    have hT₀₂ : T₁' ≤ T₀ := le_trans (le_max_right _ _) hT₀
    obtain ⟨L, hL0, hL⟩ := hC ω g T hg hG z T₀ hT₀₁ hgood
    obtain ⟨L', hL'⟩ := hC' ω g T hg hG z T₀ L hT₀₂ hgood hL
    refine ⟨Function.update L (j + 1) L', ?_, fun k hk => ?_⟩
    · rw [Function.update_of_ne (by omega)]
      exact hL0
    · rcases eq_or_ne k (j + 1) with rfl | hkj
      · rw [Function.update_self]
        exact hL'.mono (le_max_right _ _) le_rfl
      · rw [Function.update_of_ne hkj]
        exact (hL k (by omega)).mono (le_max_left _ _) le_rfl

/-- **Existence of lifts.** For every degree `j` there are `C` and `T₁`, depending only on `d`,
`a`, `θ`, `C₀`, `Cg` and `j`, with the following property. Let `g` be the normalized Green
function with `(dg)` beyond the thresholds `T`, and let every scale `s ≥ T₀` be good at the center
`z`, with `T₀ ≥ T₁`. Then there are lifts `L` of the harmonic polynomials of degree at most `j`
with `IsLift ω z T₀ C j L`: exact lifts of the constants, lift errors `C ‖P‖ s^{k - 1/8}`, norm
equivalence, doubling and the approximation property `(ad)` with exponent `j + 1 - 1/16`. -/
theorem exists_isLift {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ) (j : ℕ) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (T₀ : ℝ), T₁ ≤ T₀ → (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      ∃ L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ), IsLift ω z T₀ C j L := by
  obtain ⟨CL, TL, hCL0, hTL, hCL⟩ := exists_isHomLift_family hd ha hθ C₀ Cg j
  obtain ⟨Cc, Sc, hCc0, hSc, hCc⟩ :=
    exists_sum_pow_mul_polyNorm_le_ballSup_liftOf (d := d) hθ C₀ j hCL0 (δ := 1 / 8)
      (by norm_num)
  obtain ⟨Cd, Sd, hCd0, hSd, hCd⟩ :=
    exists_ballSup_liftOf_le_mul_ballSup (d := d) hθ C₀ j hCL0 (δ := 1 / 8) (by norm_num)
  obtain ⟨K, Tad, hK0, hTad, hK⟩ := exists_ballSup_sub_liftOf_le hd ha hθ C₀ Cg j hCL0
  refine ⟨max (max CL Cc) (max Cd K), max (max TL Sc) (max Sd Tad),
    le_max_of_le_left (le_max_of_le_left hCL0), le_max_of_le_left (le_max_of_le_left hTL), ?_⟩
  intro ω g T hg hG z T₀ hT₀ hgood
  have h₁ : TL ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT₀
  have h₂ : Sc ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT₀
  have h₃ : Sd ≤ T₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT₀
  have h₄ : Tad ≤ T₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT₀
  have hC₁ : CL ≤ max (max CL Cc) (max Cd K) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC₂ : Cc ≤ max (max CL Cc) (max Cd K) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC₃ : Cd ≤ max (max CL Cc) (max Cd K) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC₄ : K ≤ max (max CL Cc) (max Cd K) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨L, hL0, hL⟩ := hCL ω g T hg hG z T₀ h₁ hgood
  refine ⟨L, ⟨hCL0.trans hC₁, hL0, fun k hk => (hL k hk).mono hC₁ le_rfl, ?_, ?_, ?_⟩⟩
  · intro t ht P
    exact (hCc ω z T₀ L hL t ht (h₂.trans ht) (hgood t ht).1 P).trans
      (mul_le_mul_of_nonneg_right hC₂ ballSup_nonneg)
  · intro t r ht htr P
    have h₅ : 0 ≤ (r / t) ^ j :=
      pow_nonneg (div_nonneg (by linarith) (by linarith)) j
    exact (hCd ω z T₀ L hL t r ht (h₃.trans ht) htr (hgood t ht).1 P).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₃ h₅) ballSup_nonneg)
  · intro s hs h hh
    obtain ⟨P, hP₁, hP₂⟩ := hK ω g T hg hG z T₀ L h₄ hgood hL s hs h hh
    refine ⟨P, fun r hr hrs => (hP₁ r hr hrs).trans ?_,
      hP₂.trans (mul_le_mul_of_nonneg_right hC₄ ballSup_nonneg)⟩
    have h₅ : 0 ≤ (r / s) ^ ((j : ℝ) + 1 - 1 / 16) :=
      Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₄ h₅) ballSup_nonneg

end SandpileBall
