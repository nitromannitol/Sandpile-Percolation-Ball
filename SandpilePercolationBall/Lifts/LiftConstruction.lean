import SandpilePercolationBall.Lifts.LiftApproximation
import SandpilePercolationBall.Lifts.LiftDyadic
import SandpilePercolationBall.Lifts.ApproximationLocalLift

/-!
# Lifts of the next degree

Section 2.1 of the proof, paragraph "Lifts", inductive step: given lifts of the homogeneous
harmonic polynomials of every degree `k ≤ j` at the center `z` beyond the scale `T₀`, we lift
those of degree `j + 1` (`exists_isHomLift_succ`).

Let `P` be homogeneous harmonic of degree `j + 1`. The local lifts `H_s = localLift … P z s`
(continuum to discrete, `exists_localLift_approximation`) are harmonic on `V ∩ B_{2s}(z)` and
within `C B s^{-1/8}` of `P((· - z) / s)` on `V ∩ B_s(z)`, where `B = 4^{j+1} ‖P‖` bounds `|P|` on
the ball of radius `4`. By homogeneity `G_s = s^{j+1} H_s` is within `C 4^{j+1} ‖P‖ s^{j+1-1/8}`
of `P(· - z)`. The lifts through degree `j` satisfy doubling and `(ad)` with exponent
`j + 1 - 1/16`, so the dyadic corrections of `exists_harmonic_ballSup_sub_le_of_local` turn the
`G_s` into a function harmonic on `V` within `C' ‖P‖ r^{j+1-1/8}` of `P(· - z)` on `V ∩ B_r(z)`
for every `r ≥ T₀`. Lifting a basis (`exists_isHomLift_of_forall_exists`) makes the lift linear.
-/

open InnerProductSpace Metric Laplacian

namespace SandpileBall

variable {d : ℕ}

/-- `s^{j+1} s^{-1/8} = s^{j + 1 - 1/8}` for `s > 0`. -/
private lemma pow_mul_rpow_neg_eighth {s : ℝ} (hs : 0 < s) (j : ℕ) :
    s ^ (j + 1) * s ^ (-(1 / 8 : ℝ)) = s ^ ((j : ℝ) + 1 - 1 / 8) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1
  push_cast
  ring

/-- **Lifts of the next degree.** There are `C` and `T₁`, depending only on `d`, `a`, `θ`, `C₀`,
`Cg`, `j` and the lift constant `C_L`, with the following property. Let `g` be the normalized
Green function with `(dg)` beyond the thresholds `T`, let every scale `s ≥ T₀` be good at the
center `z`, with `T₀ ≥ T₁`, and let `L k` lift the homogeneous harmonic polynomials of degree
`k ≤ j` with constant `C_L` and exponent `1/8` beyond `T₀`. Then the homogeneous harmonic
polynomials of degree `j + 1` have a lift with constant `C` and exponent `1/8` beyond `T₀`. -/
theorem exists_isHomLift_succ {a θ : ℝ} (hd : 2 ≤ d) (ha : 0 < a) (hθ : 0 < θ) (C₀ Cg : ℝ)
    (j : ℕ) {CL : ℝ} (hCL : 0 ≤ CL) :
    ∃ C T₁ : ℝ, 0 ≤ C ∧ 1 ≤ T₁ ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a Cg ω g T →
      ∀ (z : Site d) (T₀ : ℝ) (L : ∀ k, homHarmonicPolys d k →ₗ[ℝ] (Site d → ℝ)), T₁ ≤ T₀ →
      (∀ s ≥ T₀, IsGoodScale ω θ C₀ T z s) →
      (∀ k ≤ j, IsHomLift ω z T₀ CL (1 / 8) k (L k)) →
      ∃ L' : homHarmonicPolys d (j + 1) →ₗ[ℝ] (Site d → ℝ),
        IsHomLift ω z T₀ C (1 / 8) (j + 1) L' := by
  obtain ⟨K, Tad, hK0, hTad1, hK⟩ := exists_ballSup_sub_liftOf_le hd ha hθ C₀ Cg j hCL
  obtain ⟨Cd, Sd, hCd0, hSd1, hCd⟩ :=
    exists_ballSup_liftOf_le_mul_ballSup (d := d) hθ C₀ j hCL (δ := 1 / 8) (by norm_num)
  obtain ⟨Cloc, hCloc0, hCloc⟩ := exists_localLift_approximation hd ha hθ C₀ Cg
  obtain ⟨Cdy, hCdy0, hCdy⟩ := exists_harmonic_ballSup_sub_le_of_local (d := d) j
    (ν := 1 / 16) (δ := 1 / 8) (by norm_num) (by norm_num) hCd0 hK0
  obtain ⟨Cb, hCb0, hCb⟩ := exists_isHomLift_of_forall_exists d (j + 1)
  refine ⟨Cb * (Cdy * (Cloc * 4 ^ (j + 1))), max Tad Sd, by positivity,
    le_max_of_le_left hTad1, ?_⟩
  intro ω g T hg hG z T₀ L hT₁ hgood hL
  have hTad : Tad ≤ T₀ := le_trans (le_max_left _ _) hT₁
  have hSd : Sd ≤ T₀ := le_trans (le_max_right _ _) hT₁
  have hT₀1 : 1 ≤ T₀ := hTad1.trans hTad
  -- the lifts through degree `j`: harmonic, doubling and `(ad)`
  have hS : ∀ Q ∈ LinearMap.range (liftOf L j), ∀ x ∈ infiniteCluster ω,
      laplacian ω Q x = 0 := by
    rintro Q ⟨P, rfl⟩ x hx
    exact laplacian_liftOf hL P hx
  have hdbl : ∀ Q ∈ LinearMap.range (liftOf L j), ∀ t r, T₀ ≤ t → t ≤ r →
      ballSup ω z r Q ≤ Cd * (r / t) ^ j * ballSup ω z t Q := by
    rintro Q ⟨P, rfl⟩ t r ht htr
    exact hCd ω z T₀ L hL t r ht (hSd.trans ht) htr (hgood t ht).1 P
  have had : ∀ s, T₀ ≤ s → ∀ h : Site d → ℝ, (∀ x ∈ clusterBall ω z s, laplacian ω h x = 0) →
      ∃ Q ∈ LinearMap.range (liftOf L j), ∀ r, T₀ ≤ r → r ≤ s →
        ballSup ω z r (h - Q) ≤ K * (r / s) ^ ((j : ℝ) + 1 - 1 / 16) * ballSup ω z s h := by
    intro s hs h hh
    obtain ⟨P, hP, -⟩ := hK ω g T hg hG z T₀ L hTad hgood hL s hs h hh
    exact ⟨liftOf L j P, LinearMap.mem_range_self _ P, hP⟩
  refine hCb ω z T₀ (Cdy * (Cloc * 4 ^ (j + 1))) (1 / 8) (by positivity) fun P hP => ?_
  -- the lift of a single homogeneous polynomial of degree `j + 1`
  have hPc : ContDiff ℝ 2 P := contDiff_of_mem_homHarmonicPolys hP
  have hΔ : ∀ X, Δ P X = 0 := fun X => HarmonicOnNhd.laplacian_eq_zero hP.1 (Set.mem_univ X)
  have hPB : ∀ X ∈ closedBall (0 : Space d) 4, |P X| ≤ polyNorm P * 4 ^ (j + 1) := by
    intro X hX
    refine (abs_le_polyNorm_mul_pow hP X).trans
      (mul_le_mul_of_nonneg_left ?_ (polyNorm_nonneg P))
    exact pow_le_pow_left₀ (norm_nonneg X) (mem_closedBall_zero_iff.1 hX) (j + 1)
  have hA0 : 0 ≤ Cloc * (polyNorm P * 4 ^ (j + 1)) :=
    mul_nonneg hCloc0 (mul_nonneg (polyNorm_nonneg P) (by positivity))
  set p : Site d → ℝ := fun x => P (toEuclidean x - toEuclidean z) with hp
  set G : ℝ → Site d → ℝ := fun s => s ^ (j + 1) • localLift d a θ ω g P z s with hGdef
  have hGh : ∀ s, T₀ ≤ s → ∀ x ∈ clusterBall ω z (2 * s), laplacian ω (G s) x = 0 := by
    intro s hs x hx
    have h₁ := (hCloc ω g T hg hG P (polyNorm P * 4 ^ (j + 1)) hPc hΔ hPB z s
      (hT₀1.trans hs) (hgood s hs)).1 x hx
    change laplacian ω (fun y => s ^ (j + 1) • localLift d a θ ω g P z s y) x = 0
    rw [laplacian_smul_apply, h₁, smul_zero]
  have hGe : ∀ s, T₀ ≤ s → ballSup ω z s (G s - p) ≤
      Cloc * (polyNorm P * 4 ^ (j + 1)) * s ^ ((j : ℝ) + 1 - 1 / 8) := by
    intro s hs
    have hs0 : 0 < s := by linarith
    have h₁ := (hCloc ω g T hg hG P (polyNorm P * 4 ^ (j + 1)) hPc hΔ hPB z s
      (hT₀1.trans hs) (hgood s hs)).2
    refine ballSup_le (mul_nonneg hA0 (Real.rpow_nonneg hs0.le _)) fun x hx => ?_
    set v := toEuclidean x - toEuclidean z
    have hhom : P v = s ^ (j + 1) * P (s⁻¹ • v) := by
      rw [← hP.2 s (s⁻¹ • v), smul_inv_smul₀ hs0.ne']
    have h₂ : (G s - p) x = s ^ (j + 1) * (localLift d a θ ω g P z s x - P (s⁻¹ • v)) := by
      simp only [Pi.sub_apply, hGdef, hp, Pi.smul_apply, smul_eq_mul]
      rw [hhom]
      ring
    rw [h₂, abs_mul, abs_of_pos (pow_pos hs0 _), ← pow_mul_rpow_neg_eighth hs0 j]
    calc s ^ (j + 1) * |localLift d a θ ω g P z s x - P (s⁻¹ • v)|
        ≤ s ^ (j + 1) * (Cloc * (polyNorm P * 4 ^ (j + 1)) * s ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (h₁ x hx) (by positivity)
      _ = Cloc * (polyNorm P * 4 ^ (j + 1)) * (s ^ (j + 1) * s ^ (-(1 / 8 : ℝ))) := by ring
  obtain ⟨F, hFh, hFe⟩ := hCdy ω z T₀ (Cloc * (polyNorm P * 4 ^ (j + 1)))
    (LinearMap.range (liftOf L j)) p G hT₀1 hA0 hS hdbl had hGh hGe
  refine ⟨F, hFh, fun s hs x hx => ?_⟩
  have h₁ : |F x - P (toEuclidean x - toEuclidean z)| ≤ ballSup ω z s (F - p) :=
    abs_le_ballSup (h := F - p) hx
  refine h₁.trans ((hFe s hs).trans (le_of_eq ?_))
  push_cast
  ring

end SandpileBall
