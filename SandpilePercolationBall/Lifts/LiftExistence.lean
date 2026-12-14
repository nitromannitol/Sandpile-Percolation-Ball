import SandpilePercolationBall.Lifts.LiftConstruction

/-!
# Existence of lifts

A lift of a harmonic polynomial `P` is a function harmonic on the infinite cluster `V` which is
close to `P(· - z)`, as the function `P̃_z` of (2.6). Let `IsGoodScale` hold at `z` at all scales
`s ≥ T₀`. For each degree `j`, once `T₀` is large, there are lifts of the harmonic polynomials of
degree at most `j` with forms of (2.6), (2.7) and (2.8) in the maximum norm on `V ∩ B_s(z)`, and
with the doubling property (`IsLift`, `exists_isLift`). The paper takes them from Theorem 2 of
Armstrong and Dario. Here they are constructed by induction on the degree. -/

open InnerProductSpace

namespace SandpileBall

variable {d : ℕ}

/-- `L` lifts the harmonic polynomials of degree at most `j` at `z` beyond the scale `T₀`: the
constants lift to themselves, a homogeneous polynomial `P` of degree `k ≤ j` lifts with error
`C ‖P‖ s^{k - 1/8}`, and the lifts satisfy norm equivalence, doubling and a form of (2.7) with
exponent `j + 1 - 1/16`. -/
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

/-- **Lifts through degree `j`, by induction on `j`.** There are `C` and `T₁` such that, if
`IsGoodScale` holds at `z` at all scales `s ≥ T₀ ≥ T₁`, the homogeneous harmonic polynomials of
every degree `k ≤ j` have lifts with constant `C` and exponent `1/8` beyond `T₀`, the constants
lifting to themselves. -/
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

/-- **Existence of lifts.** For every degree `j` there are `C` and `T₁` such that, if `IsGoodScale`
holds at `z` at all scales `s ≥ T₀ ≥ T₁`, there are lifts `L` with `IsLift ω z T₀ C j L`. -/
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
