/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit 0ebcccc085791f708fb2f575132d75fe68f1f28d,
   file `RandomSandpile/Periodic/Confinement.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.GreenAsymptotics
import RandomSandpile.Periodic.GreenRepresentation
import RandomSandpile.Periodic.HeightLimit
import RandomSandpile.Periodic.Liouville
import RandomSandpile.Periodic.Statement


open SandpileBall

/-!
# Confinement of the sandpile (Proposition 5.1)

For a connected, balanced `ℤ^d`-periodic directed multigraph `G` with zero drift, `d ≥ 2`, and
harmonic offsets `c`, let `B = G.bMatrix c`, `b = (det B)^{-1/2}`, and let `a_R` (`scaleShift`)
equal `0` for `d ≥ 3` and `b log R / (2π)` for `d = 2`, so that
`R^{d-2} Φ(Z) + a_R = Φ(Z / R)` for `Z ≠ 0`.

This file proves the scale-`l` Green kernel bounds and Proposition 5.1 of the note on periodic
digraphs: the odometer `u_n` and final heights `η_n` of `n δ_o` vanish outside a ball of radius
`C n^{1/d}`.

## Main results

* `scaleShift`, `ellipticFundamentalSolution_inv_smul`: scaling identity
  `R^{d-2} Φ(Z) + a_R = Φ(Z / R)` for `Z ≠ 0` and `R > 0`.
* `PeriodicGraph.exists_green_add_scaleShift_le`: for `l ≥ 1` and `‖k(y)‖ ≥ l / 2`,
  `G(y, o) + a_l ≤ C / l^{d-2}` (Section 5, proof of Proposition 5.1).
* `PeriodicGraph.exists_neg_le_green_add_scaleShift_of_norm_sub_le`,
  `PeriodicGraph.exists_neg_le_green_add_scaleShift`: lower bound
  `G(y, z) + a_l ≥ -C / l^{d-2}` for `‖k(y) - k(z)‖ ≤ M l` (Section 5, proof of Proposition 5.1).
* `PeriodicGraph.eq_source_or_exists_arrow_of_heights_pos`: every vertex with positive final height
  is either the source or an out-neighbor of a toppled vertex.
* `PeriodicGraph.exists_confinement`, `PeriodicGraph.exists_confinement_family`: Proposition 5.1,
  the confinement clause of `PeriodicSandpileStatement`.
-/

namespace RandomSandpile

open Real Set Filter Topology Metric
open scoped Matrix

variable {d : ℕ}

/-! ### Scaling of the elliptic fundamental solution `Φ` -/

/-- The additive shift `a_R` of Section 5: `0` for `d ≥ 3` and `(det B)^{-1/2} log R / (2π)` for
`d = 2`, so that `R^{d-2} Φ(Z) + a_R = Φ(Z / R)` for `Z ≠ 0`. -/
noncomputable def scaleShift {B : Matrix (Fin d) (Fin d) ℝ} (_hB : B.PosDef) (R : ℝ) : ℝ :=
  if d = 2 then (√(B.det))⁻¹ * Real.log R / (2 * Real.pi) else 0

theorem scaleShift_of_eq_two {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (hd : d = 2) (R : ℝ) :
    scaleShift hB R = (√(B.det))⁻¹ * Real.log R / (2 * Real.pi) := by
  simp [scaleShift, hd]

theorem scaleShift_of_ne_two {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (hd : d ≠ 2) (R : ℝ) :
    scaleShift hB R = 0 := by
  simp [scaleShift, hd]

theorem scaleShift_nonneg {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ scaleShift hB R := by
  unfold scaleShift
  split_ifs
  · have hdet : 0 < √(B.det) := Real.sqrt_pos.2 hB.det_pos
    have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
    positivity
  · exact le_rfl

/-- Scaling of `Φ = ellipticFundamentalSolution hB` (Section 5): for `d ≥ 2`, `R > 0`, and
`Z ≠ 0`, `R ^ (d - 2) * Φ Z + a_R = Φ (R⁻¹ • Z)`. -/
theorem ellipticFundamentalSolution_inv_smul (hd : 2 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {R : ℝ} (hR : 0 < R) {Z : Space d} (hZ : Z ≠ 0) :
    R ^ (d - 2) * ellipticFundamentalSolution hB Z + scaleShift hB R =
      ellipticFundamentalSolution hB (R⁻¹ • Z) := by
  set s : ℝ := ‖(ellipticSqrtEquiv hB).symm Z‖
  have hs : 0 < s := by
    refine norm_pos_iff.2 fun h0 => hZ ?_
    have := congrArg (ellipticSqrtEquiv hB) h0
    simpa using this
  have hnorm : ‖(ellipticSqrtEquiv hB).symm (R⁻¹ • Z)‖ = s / R := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), div_eq_inv_mul]
  unfold ellipticFundamentalSolution scaleShift fundamentalSolution
  rw [hnorm]
  split_ifs with hd2
  · subst hd2
    simp only [Nat.sub_self, pow_zero, one_mul, mul_one]
    rw [Real.log_div hs.ne' hR.ne']
    ring
  · simp only [add_zero, mul_one]
    rw [Real.div_rpow hs.le hR.le]
    have hexp : (2 : ℝ) - (d : ℝ) = -((d - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hd]
      ring
    have hRpow : R ^ ((2 : ℝ) - (d : ℝ)) = (R ^ (d - 2))⁻¹ := by
      rw [hexp, Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [hRpow, div_inv_eq_mul]
    ring

/-- Scaling of `Φ` in dimension `d = 2`: `Φ(Z / R) = Φ(Z) + (det B)^{-1/2} log R / (2π)`. -/
theorem ellipticFundamentalSolution_inv_smul_two {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.PosDef)
    {R : ℝ} (hR : 0 < R) {Z : Space 2} (hZ : Z ≠ 0) :
    ellipticFundamentalSolution hB (R⁻¹ • Z) =
      ellipticFundamentalSolution hB Z + (√(B.det))⁻¹ * Real.log R / (2 * Real.pi) := by
  have h := ellipticFundamentalSolution_inv_smul (d := 2) le_rfl hB hR hZ
  simpa [scaleShift] using h.symm

/-- Scaling of `Φ` in dimension `d ≥ 3`: `Φ(Z / R) = R^{d-2} Φ(Z)`. -/
theorem ellipticFundamentalSolution_inv_smul_three_le (hd : 3 ≤ d) {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosDef) {R : ℝ} (hR : 0 < R) {Z : Space d} (hZ : Z ≠ 0) :
    ellipticFundamentalSolution hB (R⁻¹ • Z) =
      R ^ (d - 2) * ellipticFundamentalSolution hB Z := by
  have h := ellipticFundamentalSolution_inv_smul (by omega) hB hR hZ
  rw [scaleShift_of_ne_two hB (by omega), add_zero] at h
  exact h.symm

/-- Any nonzero lattice site has Euclidean norm at least `1`. -/
theorem one_le_norm_toEuclidean_of_ne_zero {k : Site d} (hk : k ≠ 0) :
    1 ≤ ‖toEuclidean k‖ := by
  have hne : ∃ j : Fin d, k j ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  obtain ⟨j, hj⟩ := hne
  have h1 : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  exact h1.trans (by simpa [toEuclidean_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (toEuclidean k) j)

namespace PeriodicGraph

variable {F A : Type*} [Fintype A] (G : PeriodicGraph d F A)

/-! ### Kernel bounds at scale `l` (Section 5, proof of Proposition 5.1) -/

/-- Upper bound for the shifted Green kernel at scale `l` (proof of Proposition 5.1):
for `d ≥ 2`, there is `C ≥ 0` such that whenever `l ≥ 1` and `‖toEuclidean y.1‖ ≥ l / 2`,
`G(y, (0, i₀)) + a_l ≤ C / l^{d-2}`. -/
theorem exists_green_add_scaleShift_le [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) :
    ∃ C ≥ 0, ∀ (l : ℝ), 1 ≤ l → ∀ (y : Site d × F) (i₀ : F),
      l / 2 ≤ ‖toEuclidean y.1‖ →
      G.green hd hc c y (0, i₀) + scaleShift (G.bMatrix_posDef hc c) l ≤ C / l ^ (d - 2) := by
  let hB := G.bMatrix_posDef hc c
  let Φ : Space d → ℝ := ellipticFundamentalSolution hB
  let b : ℝ := (√(G.bMatrix c).det)⁻¹
  have hb_pos : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
  obtain ⟨C_G, hC_G_nn, hG⟩ :=
    G.exists_abs_green_sub_ellipticFundamentalSolution_le hd hc hb hd_drift hh
  let T : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).toContinuousLinearMap
  let M₁ : ℝ := ‖T‖ + 1
  have hM₁_ge : 1 ≤ M₁ := by
    have := norm_nonneg T
    linarith
  have hM₁_pos : 0 < M₁ := by linarith
  have hs_lower : ∀ (l : ℝ) (y : Site d × F), l / 2 ≤ ‖toEuclidean y.1‖ →
      l / (2 * M₁) ≤ ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ := by
    intro l y hy
    have hT : ‖toEuclidean y.1‖ ≤ M₁ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ := by
      have h1 : ‖toEuclidean y.1‖ =
          ‖T ((ellipticSqrtEquiv hB).symm (toEuclidean y.1))‖ := by
        change ‖toEuclidean y.1‖ =
          ‖ellipticSqrtEquiv hB ((ellipticSqrtEquiv hB).symm (toEuclidean y.1))‖
        rw [LinearEquiv.apply_symm_apply]
      calc ‖toEuclidean y.1‖
          = ‖T ((ellipticSqrtEquiv hB).symm (toEuclidean y.1))‖ := h1
        _ ≤ ‖T‖ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ := T.le_opNorm _
        _ ≤ M₁ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * M₁)]
    linarith
  have herr : ∀ (l : ℝ), 1 ≤ l → ∀ (y : Site d × F) (i₀ : F), l / 2 ≤ ‖toEuclidean y.1‖ →
      G.green hd hc c y (0, i₀) ≤ Φ (toEuclidean y.1) + (C_G * 2 ^ (d - 1)) / l ^ (d - 2) := by
    intro l hl y i₀ hy
    have hl_pos : 0 < l := by linarith
    have hy_norm_pos : 0 < ‖toEuclidean y.1‖ := by linarith
    have hy0 : y.1 ≠ (0, i₀).1 := by
      intro h0
      simp only [h0, toEuclidean_zero, norm_zero] at hy_norm_pos
      exact lt_irrefl 0 hy_norm_pos
    have habs := hG y (0, i₀) hy0
    simp only [sub_zero] at habs
    have hle1 : G.green hd hc c y (0, i₀) ≤ Φ (toEuclidean y.1) + C_G / ‖toEuclidean y.1‖ ^ (d - 1) :=
      by linarith [(abs_sub_le_iff.1 habs).1]
    have hpow1 : (l / 2) ^ (d - 1) ≤ ‖toEuclidean y.1‖ ^ (d - 1) :=
      pow_le_pow_left₀ (by positivity) hy (d - 1)
    have hpow2 : l ^ (d - 2) ≤ l ^ (d - 1) :=
      pow_le_pow_right₀ hl (by omega)
    have hdiv1 : C_G / ‖toEuclidean y.1‖ ^ (d - 1) ≤ C_G / (l / 2) ^ (d - 1) :=
      div_le_div_of_nonneg_left hC_G_nn (pow_pos (by positivity) _) hpow1
    have hdiv2 : C_G / (l / 2) ^ (d - 1) = (C_G * 2 ^ (d - 1)) / l ^ (d - 1) := by
      rw [div_pow]
      field_simp
    have hdiv3 : (C_G * 2 ^ (d - 1)) / l ^ (d - 1) ≤ (C_G * 2 ^ (d - 1)) / l ^ (d - 2) :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hl_pos _) hpow2
    linarith
  by_cases hd2 : d = 2
  · let C_main : ℝ := b * Real.log (2 * M₁) / (2 * Real.pi)
    have hlog_nn : 0 ≤ Real.log (2 * M₁) := Real.log_nonneg (by linarith)
    have hC_main_nn : 0 ≤ C_main := by positivity
    refine ⟨C_main + C_G * 2 ^ (d - 1), by positivity, fun l hl y i₀ hy => ?_⟩
    have hl_pos : 0 < l := by linarith
    have hy_norm_pos : 0 < ‖toEuclidean y.1‖ := by linarith
    have hy_euc_ne : toEuclidean y.1 ≠ 0 := norm_pos_iff.1 hy_norm_pos
    have hscale := ellipticFundamentalSolution_inv_smul hd hB hl_pos hy_euc_ne
    have hpow0 : l ^ (d - 2) = 1 := by simp [hd2]
    rw [hpow0, one_mul] at hscale
    have hΦ_bound : Φ (toEuclidean y.1) + scaleShift hB l ≤ C_main := by
      rw [hscale]
      have hnorm : ‖(ellipticSqrtEquiv hB).symm (l⁻¹ • toEuclidean y.1)‖ =
          ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ / l := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl_pos), div_eq_inv_mul]
      have hs' : (2 * M₁)⁻¹ ≤ ‖(ellipticSqrtEquiv hB).symm (l⁻¹ • toEuclidean y.1)‖ := by
        rw [hnorm, le_div_iff₀ hl_pos]
        have h := hs_lower l y hy
        rwa [div_eq_mul_inv, mul_comm] at h
      have hlog : -Real.log ‖(ellipticSqrtEquiv hB).symm (l⁻¹ • toEuclidean y.1)‖ ≤
          Real.log (2 * M₁) := by
        have h1 := Real.log_le_log (inv_pos.2 (by positivity : (0 : ℝ) < 2 * M₁)) hs'
        rw [Real.log_inv] at h1
        linarith
      change b * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm (l⁻¹ • toEuclidean y.1)‖ ≤
        C_main
      simp only [fundamentalSolution, hd2, ↓reduceIte, mul_one, C_main]
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog (by positivity : (0 : ℝ) ≤ 2 * Real.pi)) hb_pos.le
    have h1 := herr l hl y i₀ hy
    rw [hpow0, div_one] at h1 ⊢
    linarith
  · have hd3 : 3 ≤ d := by omega
    have hdenom_pos : 0 < (d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (by omega)
      have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith
      have hω : 0 < unitBallVolume d := unitBallVolume_pos d
      positivity
    let C_main : ℝ := b * (2 * M₁) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d)
    have hC_main_nn : 0 ≤ C_main := by positivity
    refine ⟨C_main + C_G * 2 ^ (d - 1), by positivity, fun l hl y i₀ hy => ?_⟩
    have hl_pos : 0 < l := by linarith
    have hs_ge : l / (2 * M₁) ≤ ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ := hs_lower l y hy
    have hs_pos : 0 < ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ :=
      lt_of_lt_of_le (by positivity) hs_ge
    have hΦ_bound : Φ (toEuclidean y.1) ≤ C_main / l ^ (d - 2) := by
      change b * fundamentalSolution d 1 ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ ≤
        C_main / l ^ (d - 2)
      simp only [fundamentalSolution, hd2, ↓reduceIte, mul_one, C_main]
      have hexp : (2 : ℝ) - (d : ℝ) = -((d - 2 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hd]
        ring
      rw [hexp, Real.rpow_neg hs_pos.le, Real.rpow_natCast]
      have hpow_ge : (l / (2 * M₁)) ^ (d - 2) ≤
          ‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ ^ (d - 2) :=
        pow_le_pow_left₀ (by positivity) hs_ge (d - 2)
      have hinv : (‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ ^ (d - 2))⁻¹ ≤
          (2 * M₁) ^ (d - 2) / l ^ (d - 2) := by
        have h1 := inv_anti₀ (pow_pos (by positivity) _) hpow_ge
        rwa [div_pow, inv_div] at h1
      have hdiv : (‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ ^ (d - 2))⁻¹ /
            ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d) ≤
          ((2 * M₁) ^ (d - 2) / l ^ (d - 2)) /
            ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d) :=
        div_le_div_of_nonneg_right hinv hdenom_pos.le
      calc b * ((‖(ellipticSqrtEquiv hB).symm (toEuclidean y.1)‖ ^ (d - 2))⁻¹ /
              ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d))
          ≤ b * (((2 * M₁) ^ (d - 2) / l ^ (d - 2)) /
              ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d)) :=
            mul_le_mul_of_nonneg_left hdiv hb_pos.le
        _ = b * (2 * M₁) ^ (d - 2) / ((d : ℝ) * ((d : ℝ) - 2) * unitBallVolume d) /
              l ^ (d - 2) := by ring
    have h1 := herr l hl y i₀ hy
    rw [scaleShift_of_ne_two hB hd2, add_zero, add_div]
    linarith

/-- Lower bound for the shifted Green kernel at scale `l` (proof of Proposition 5.1):
for `d ≥ 2` and `M > 0`, there is `C ≥ 0` such that whenever `l ≥ 1` and
`‖toEuclidean (y.1 - z.1)‖ ≤ M * l`, `-(C / l^{d-2}) ≤ G(y, z) + a_l`. -/
theorem exists_neg_le_green_add_scaleShift_of_norm_sub_le [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) {M : ℝ} (hM : 0 < M) :
    ∃ C ≥ 0, ∀ (l : ℝ), 1 ≤ l → ∀ y z : Site d × F,
      ‖toEuclidean (y.1 - z.1)‖ ≤ M * l →
      -(C / l ^ (d - 2)) ≤ G.green hd hc c y z + scaleShift (G.bMatrix_posDef hc c) l := by
  let hB := G.bMatrix_posDef hc c
  by_cases hd2 : d = 2
  · let Φ : Space d → ℝ := ellipticFundamentalSolution hB
    let b : ℝ := (√(G.bMatrix c).det)⁻¹
    have hb_pos : 0 < b := inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
    obtain ⟨C_G, hC_G_nn, hG⟩ :=
      G.exists_abs_green_sub_ellipticFundamentalSolution_le hd hc hb hd_drift hh
    let M₀ : ℝ := ∑ i : F, ∑ j : F, |G.greenKernel hd hc c i j 0|
    have hM₀_nn : 0 ≤ M₀ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    let Tinv : Space d →L[ℝ] Space d := (ellipticSqrtCLE hB).symm.toContinuousLinearMap
    let M₂ : ℝ := ‖Tinv‖ + 1
    have hM₂_pos : 0 < M₂ := by
      have := norm_nonneg Tinv
      linarith
    let K_log : ℝ := max 0 (Real.log (M₂ * M))
    have hK_nn : 0 ≤ K_log := le_max_left _ _
    let C : ℝ := max M₀ (b * K_log / (2 * Real.pi) + C_G)
    have hC_nn : 0 ≤ C := hM₀_nn.trans (le_max_left _ _)
    refine ⟨C, hC_nn, fun l hl y z hyz_le => ?_⟩
    have hl_pos : 0 < l := by linarith
    have hpow0 : l ^ (d - 2) = 1 := by simp [hd2]
    rw [hpow0, div_one]
    by_cases hyz : y.1 = z.1
    · have hgreen_eq : G.green hd hc c y z = G.greenKernel hd hc c y.2 z.2 0 := by
        simp [green, hyz]
      have habs_le : |G.greenKernel hd hc c y.2 z.2 0| ≤ M₀ := by
        have h1 : |G.greenKernel hd hc c y.2 z.2 0| ≤
            ∑ j : F, |G.greenKernel hd hc c y.2 j 0| :=
          Finset.single_le_sum (f := fun j => |G.greenKernel hd hc c y.2 j 0|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ z.2)
        have h2 : ∑ j : F, |G.greenKernel hd hc c y.2 j 0| ≤ M₀ :=
          Finset.single_le_sum (f := fun i => ∑ j : F, |G.greenKernel hd hc c i j 0|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ y.2)
        exact h1.trans h2
      have hneg_le : -M₀ ≤ G.green hd hc c y z := by
        rw [hgreen_eq]
        linarith [neg_abs_le (G.greenKernel hd hc c y.2 z.2 0)]
      have ha_nn : 0 ≤ scaleShift hB l := scaleShift_nonneg hB hl
      have hM₀_le_C : M₀ ≤ C := le_max_left _ _
      linarith
    · have hk_ne : y.1 - z.1 ≠ 0 := sub_ne_zero.2 hyz
      have hk_ge_one : 1 ≤ ‖toEuclidean (y.1 - z.1)‖ := one_le_norm_toEuclidean_of_ne_zero hk_ne
      have hk_euc_ne : toEuclidean (y.1 - z.1) ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le zero_lt_one hk_ge_one)
      have habs := hG y z hyz
      have hG_ge : Φ (toEuclidean (y.1 - z.1)) - C_G ≤ G.green hd hc c y z := by
        have h1 : Φ (toEuclidean (y.1 - z.1)) - C_G / ‖toEuclidean (y.1 - z.1)‖ ^ (d - 1) ≤
            G.green hd hc c y z := by
          linarith [(abs_sub_le_iff.1 habs).2]
        have hpow1 : ‖toEuclidean (y.1 - z.1)‖ ^ (d - 1) = ‖toEuclidean (y.1 - z.1)‖ := by
          simp [hd2]
        have hdiv : C_G / ‖toEuclidean (y.1 - z.1)‖ ^ (d - 1) ≤ C_G := by
          rw [hpow1]
          exact div_le_self hC_G_nn hk_ge_one
        linarith
      have hscale := ellipticFundamentalSolution_inv_smul hd hB hl_pos hk_euc_ne
      rw [hpow0, one_mul] at hscale
      have hΦ_ge : -(b * K_log / (2 * Real.pi)) ≤ Φ (toEuclidean (y.1 - z.1)) + scaleShift hB l := by
        rw [hscale]
        set s' : ℝ := ‖(ellipticSqrtEquiv hB).symm (l⁻¹ • toEuclidean (y.1 - z.1))‖
        have hs'_pos : 0 < s' := by
          refine norm_pos_iff.2 fun h0 => hk_euc_ne ?_
          have h1 := congrArg (ellipticSqrtEquiv hB) h0
          simp only [LinearEquiv.apply_symm_apply, map_zero, smul_eq_zero, inv_eq_zero] at h1
          exact h1.resolve_left hl_pos.ne'
        have hs'_le : s' ≤ M₂ * M := by
          have hnorm : s' = l⁻¹ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean (y.1 - z.1))‖ := by
            simp only [s', map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl_pos)]
          have hTinv : ‖(ellipticSqrtEquiv hB).symm (toEuclidean (y.1 - z.1))‖ ≤
              M₂ * ‖toEuclidean (y.1 - z.1)‖ := by
            calc ‖(ellipticSqrtEquiv hB).symm (toEuclidean (y.1 - z.1))‖
                = ‖Tinv (toEuclidean (y.1 - z.1))‖ := rfl
              _ ≤ ‖Tinv‖ * ‖toEuclidean (y.1 - z.1)‖ := Tinv.le_opNorm _
              _ ≤ M₂ * ‖toEuclidean (y.1 - z.1)‖ :=
                  mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
          calc s' = l⁻¹ * ‖(ellipticSqrtEquiv hB).symm (toEuclidean (y.1 - z.1))‖ := hnorm
            _ ≤ l⁻¹ * (M₂ * ‖toEuclidean (y.1 - z.1)‖) :=
                mul_le_mul_of_nonneg_left hTinv (inv_pos.2 hl_pos).le
            _ ≤ l⁻¹ * (M₂ * (M * l)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hyz_le hM₂_pos.le) (inv_pos.2 hl_pos).le
            _ = M₂ * M := by field_simp
        have hlog : Real.log s' ≤ K_log :=
          (Real.log_le_log hs'_pos hs'_le).trans (le_max_right _ _)
        change -(b * K_log / (2 * Real.pi)) ≤ b * fundamentalSolution d 1 s'
        simp only [fundamentalSolution, hd2, ↓reduceIte, mul_one]
        have hneg_log : -K_log ≤ -Real.log s' := by linarith
        have hdiv := div_le_div_of_nonneg_right hneg_log (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        have hmul := mul_le_mul_of_nonneg_left hdiv hb_pos.le
        calc -(b * K_log / (2 * Real.pi)) = b * (-K_log / (2 * Real.pi)) := by ring
          _ ≤ b * (-Real.log s' / (2 * Real.pi)) := hmul
      have hC_ge : b * K_log / (2 * Real.pi) + C_G ≤ C := le_max_right _ _
      linarith
  · refine ⟨0, le_rfl, fun l _ y z _ => ?_⟩
    rw [scaleShift_of_ne_two hB hd2, add_zero, zero_div, neg_zero]
    exact G.green_nonneg (by omega) hc hb hd_drift hh y z

/-- Lower bound for the shifted Green kernel at scale `l` (proof of Proposition 5.1):
for `d ≥ 2` and `C₀ : ℝ`, there is `C ≥ 0` such that whenever `l ≥ max 1 C₀`,
`‖toEuclidean y.1‖ ≤ l`, and `‖toEuclidean z.1‖ ≤ l + C₀`,
`-(C / l^{d-2}) ≤ G(y, z) + a_l`. -/
theorem exists_neg_le_green_add_scaleShift [Fintype F] [Nonempty F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    {c : F → Fin d → ℝ} (hh : G.IsHarmonicOffset c) (C₀ : ℝ) :
    ∃ C ≥ 0, ∀ (l : ℝ), max 1 C₀ ≤ l → ∀ y z : Site d × F,
      ‖toEuclidean y.1‖ ≤ l → ‖toEuclidean z.1‖ ≤ l + C₀ →
      -(C / l ^ (d - 2)) ≤ G.green hd hc c y z + scaleShift (G.bMatrix_posDef hc c) l := by
  obtain ⟨C, hC_nn, hC⟩ :=
    G.exists_neg_le_green_add_scaleShift_of_norm_sub_le hd hc hb hd_drift hh (M := 3) (by norm_num)
  refine ⟨C, hC_nn, fun l hl y z hy hz => hC l ((le_max_left 1 C₀).trans hl) y z ?_⟩
  have hC₀_le : C₀ ≤ l := (le_max_right 1 C₀).trans hl
  rw [toEuclidean_sub]
  calc ‖toEuclidean y.1 - toEuclidean z.1‖
      ≤ ‖toEuclidean y.1‖ + ‖toEuclidean z.1‖ := norm_sub_le _ _
    _ ≤ l + (l + C₀) := add_le_add hy hz
    _ ≤ 3 * l := by linarith

/-! ### Confinement (Proposition 5.1) -/

/-- Every vertex holding a positive height in `G.heights o n u` is either the source `o` or an
out-neighbor of a vertex that toppled (`0 < u w`) (proof of Proposition 5.1). -/
theorem eq_source_or_exists_arrow_of_heights_pos [DecidableEq F]
    {o : Site d × F} {n : ℕ} {u : Site d × F → ℕ} {z : Site d × F}
    (hz : 0 < G.heights o n u z) :
    z = o ∨ ∃ w : Site d × F, 0 < u w ∧ G.Arrow w z := by
  by_cases hzo : z = o
  · exact Or.inl hzo
  · right
    by_contra hnone
    have hlap : G.laplacian (fun w => (u w : ℤ)) z ≤ 0 := by
      unfold laplacian
      refine Finset.sum_nonpos fun a ha => ?_
      have hsrc : G.Arrow (z.1 - G.shift a, G.src a) z :=
        ⟨a, rfl, (Finset.mem_filter.1 ha).2, (sub_add_cancel _ _).symm⟩
      have hu0 : u (z.1 - G.shift a, G.src a) = 0 := by
        by_contra hne
        exact hnone ⟨(z.1 - G.shift a, G.src a), Nat.pos_of_ne_zero hne, hsrc⟩
      simp only [hu0, Nat.cast_zero, zero_sub]
      linarith [Int.natCast_nonneg (u z)]
    have hpm : pointMass o n z = 0 := by simp [pointMass, hzo]
    have hdef : G.heights o n u z = pointMass o n z + G.laplacian (fun w => (u w : ℤ)) z := rfl
    linarith

/-- **Proposition 5.1 (confinement).** For a connected, balanced `ℤ^d`-periodic directed multigraph
with zero drift and `d ≥ 2`, there is `C` such that for every `n ≥ 1`, every odometer `u` of
`n δ_{(0, i₀)}`, and every vertex `x` with `C * rootScale d n < ‖toEuclidean x.1‖`, both
`u x = 0` and `G.heights (0, i₀) n u x = 0`. -/
theorem exists_confinement [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    (i₀ : F) :
    ∃ C : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ {u : Site d × F → ℕ}, G.IsOdometer (0, i₀) n u →
      ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
        u x = 0 ∧ G.heights (0, i₀) n u x = 0 := by
  have : Nonempty F := ⟨i₀⟩
  obtain ⟨cQ, -, hh⟩ := G.exists_harmonicOffset hc hb hd_drift i₀
  let c : F → Fin d → ℝ := fun i j => (cQ i j : ℝ)
  let hB := G.bMatrix_posDef hc c
  -- Bound on the difference between harmonic coordinates and cell coordinates.
  let M_c : ℝ := ∑ i : F, ‖WithLp.toLp 2 (c i)‖
  have hM_c_nn : 0 ≤ M_c := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM_c : ∀ i : F, ‖WithLp.toLp 2 (c i)‖ ≤ M_c := fun i =>
    Finset.single_le_sum (f := fun j => ‖WithLp.toLp 2 (c j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hcell_le_harm : ∀ x y : Site d × F,
      ‖toEuclidean y.1 - toEuclidean x.1‖ ≤ ‖harmonicPoint c y - harmonicPoint c x‖ + 2 * M_c := by
    intro x y
    have hdiff : toEuclidean y.1 - toEuclidean x.1 =
        (harmonicPoint c y - harmonicPoint c x) - WithLp.toLp 2 (c y.2) + WithLp.toLp 2 (c x.2) := by
      ext j
      simp only [SandpileBall.toEuclidean, harmonicPoint, harmonicMap, PiLp.sub_apply,
        PiLp.add_apply]
      ring
    have htri1 := norm_add_le
      ((harmonicPoint c y - harmonicPoint c x) - WithLp.toLp 2 (c y.2)) (WithLp.toLp 2 (c x.2))
    have htri2 := norm_sub_le (harmonicPoint c y - harmonicPoint c x) (WithLp.toLp 2 (c y.2))
    rw [hdiff]
    linarith [hM_c y.2, hM_c x.2]
  have hharm_ge_cell : ∀ x : Site d × F,
      ‖toEuclidean x.1‖ - 2 * M_c ≤ ‖harmonicPoint c x - harmonicPoint c (0, i₀)‖ := by
    intro x
    have h := hcell_le_harm (0, i₀) x
    simp only [toEuclidean_zero, sub_zero] at h
    linarith
  -- Bound on the Euclidean displacement of a single arrow.
  let M_s : ℝ := ∑ a : A, ‖toEuclidean (G.shift a)‖
  have hM_s_nn : 0 ≤ M_s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM_s_arrow : ∀ {w z : Site d × F}, G.Arrow w z →
      ‖toEuclidean z.1‖ ≤ ‖toEuclidean w.1‖ + M_s := by
    intro w z ⟨a, _, _, hshift⟩
    have hle : ‖toEuclidean (G.shift a)‖ ≤ M_s :=
      Finset.single_le_sum (f := fun b => ‖toEuclidean (G.shift b)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    rw [hshift, toEuclidean_add]
    linarith [norm_add_le (toEuclidean w.1) (toEuclidean (G.shift a))]
  -- Quadratic growth (Lemma 3.3) and scale-`l` Green kernel bounds.
  obtain ⟨κ, J, hκ_pos, hJ_pos, hgrowth⟩ :=
    G.exists_quadratic_growth hc hb hd_drift (by omega) hh
  obtain ⟨C_up, hC_up_nn, hG_up⟩ :=
    G.exists_green_add_scaleShift_le hd hc hb hd_drift hh
  obtain ⟨C_lo, hC_lo_nn, hG_lo⟩ :=
    G.exists_neg_le_green_add_scaleShift hd hc hb hd_drift hh M_s
  let L₀ : ℝ := max (max 1 M_s) (4 * (J + 2 * M_c) + 1)
  have hL₀_ge_max : max 1 M_s ≤ L₀ := le_max_left _ _
  have hL₀_ge1 : 1 ≤ L₀ := (le_max_left 1 M_s).trans hL₀_ge_max
  let C₁ : ℝ := (16 * (C_up + C_lo) / κ) ^ ((1 : ℝ) / d)
  have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) _
  let C : ℝ := max L₀ C₁ + M_s
  have hC_ge1 : 1 ≤ C := by
    have : L₀ ≤ max L₀ C₁ := le_max_left _ _
    linarith
  refine ⟨C, fun n hn u hu => ?_⟩
  have hR_ge : 1 ≤ rootScale d n := one_le_rootScale hn
  have hR_pos : 0 < rootScale d n := lt_of_lt_of_le zero_lt_one hR_ge
  let T : Finset (Site d × F) := hu.finite_support.toFinset
  by_cases hT : T.Nonempty
  · obtain ⟨x₀, hx₀T, hx₀_max⟩ := T.exists_max_image (fun w => ‖toEuclidean w.1‖) hT
    set l : ℝ := ‖toEuclidean x₀.1‖
    have hl_nn : 0 ≤ l := norm_nonneg _
    have hx₀_pos : 0 < u x₀ := Nat.pos_of_ne_zero (hu.finite_support.mem_toFinset.1 hx₀T)
    have hu_le_l : ∀ w : Site d × F, 0 < u w → ‖toEuclidean w.1‖ ≤ l := fun w hw =>
      hx₀_max w (hu.finite_support.mem_toFinset.2 hw.ne')
    have hη_le : ∀ z : Site d × F, G.heights (0, i₀) n u z ≠ 0 →
        ‖toEuclidean z.1‖ ≤ l + M_s := by
      intro z hz
      have hz_pos : 0 < G.heights (0, i₀) n u z :=
        lt_of_le_of_ne (hu.heights_nonneg hb z) (Ne.symm hz)
      rcases G.eq_source_or_exists_arrow_of_heights_pos hz_pos with rfl | ⟨w, hwu, hwz⟩
      · simp only [toEuclidean_zero, norm_zero]
        linarith
      · linarith [hM_s_arrow hwz, hu_le_l w hwu]
    -- Main bound: `l ≤ max L₀ C₁ * rootScale d n`.
    have hl_bound : l ≤ max L₀ C₁ * rootScale d n := by
      by_cases hl_big : L₀ ≤ l
      · have hmax_le : max 1 M_s ≤ l := hL₀_ge_max.trans hl_big
        have hl_ge1 : 1 ≤ l := (le_max_left 1 M_s).trans hmax_le
        have hl_pos : 0 < l := by linarith
        have hJ_bound : 4 * (J + 2 * M_c) + 1 ≤ l := (le_max_right _ _).trans hl_big
        have hxo_dist : l / 4 + J < ‖harmonicPoint c x₀ - harmonicPoint c (0, i₀)‖ := by
          linarith [hharm_ge_cell x₀]
        obtain ⟨y, _, hy_dist, hy_u⟩ :=
          hgrowth hu hx₀_pos (by linarith : 0 < l / 4) hxo_dist
        have huy_ge : κ / 16 * l ^ 2 ≤ (u y : ℝ) := by
          have hx₀_nn : (0 : ℝ) ≤ (u x₀ : ℝ) := Nat.cast_nonneg _
          nlinarith
        have huy_pos : 0 < u y := by
          have : (0 : ℝ) < (u y : ℝ) := lt_of_lt_of_le (by positivity) huy_ge
          exact Nat.cast_pos.1 this
        have hy_le_l : ‖toEuclidean y.1‖ ≤ l := hu_le_l y huy_pos
        have hy_ge_half : l / 2 ≤ ‖toEuclidean y.1‖ := by
          have h1 := hcell_le_harm x₀ y
          have htri : ‖toEuclidean x₀.1‖ ≤
              ‖toEuclidean x₀.1 - toEuclidean y.1‖ + ‖toEuclidean y.1‖ := by
            simpa [sub_add_cancel] using
              norm_add_le (toEuclidean x₀.1 - toEuclidean y.1) (toEuclidean y.1)
          rw [norm_sub_rev] at htri
          linarith
        -- Apply the shifted Green representation (4.3) at `y` with shift `a_l`.
        obtain ⟨S₀, -, -, hS₀_zero, -⟩ := hu.exists_support_finset_heights hb
        let S : Finset (Site d × F) := S₀.filter fun z => G.heights (0, i₀) n u z ≠ 0
        have hS : ∀ z, G.heights (0, i₀) n u z ≠ 0 → z ∈ S := fun z hz => by
          refine Finset.mem_filter.2 ⟨?_, hz⟩
          by_contra hzS₀
          exact hz (hS₀_zero z hzS₀)
        have hrep := hu.eq_green_add_const_sub_sum_heights hd hc hb hd_drift hh hS y
          (scaleShift hB l)
        have htop : (n : ℝ) * (G.green hd hc c y (0, i₀) + scaleShift hB l) ≤
            (n : ℝ) * (C_up / l ^ (d - 2)) :=
          mul_le_mul_of_nonneg_left (hG_up l hl_ge1 y i₀ hy_ge_half) (Nat.cast_nonneg n)
        have hsum_ge : -(C_lo / l ^ (d - 2)) * (n : ℝ) ≤
            ∑ z ∈ S, (G.green hd hc c y z + scaleShift hB l) *
              (G.heights (0, i₀) n u z : ℝ) := by
          calc -(C_lo / l ^ (d - 2)) * (n : ℝ)
              = -(C_lo / l ^ (d - 2)) * ∑ z ∈ S, (G.heights (0, i₀) n u z : ℝ) := by
                rw [hu.sum_heights_cast_eq hb hS]
            _ = ∑ z ∈ S, -(C_lo / l ^ (d - 2)) * (G.heights (0, i₀) n u z : ℝ) :=
                Finset.mul_sum _ _ _
            _ ≤ ∑ z ∈ S, (G.green hd hc c y z + scaleShift hB l) *
                  (G.heights (0, i₀) n u z : ℝ) := by
                refine Finset.sum_le_sum fun z hz => ?_
                have hz_ne : G.heights (0, i₀) n u z ≠ 0 := (Finset.mem_filter.1 hz).2
                have hz_nn : (0 : ℝ) ≤ (G.heights (0, i₀) n u z : ℝ) :=
                  Int.cast_nonneg (hu.heights_nonneg hb z)
                exact mul_le_mul_of_nonneg_right
                  (hG_lo l hmax_le y z hy_le_l (hη_le z hz_ne)) hz_nn
        have huy_le : (u y : ℝ) ≤ ((C_up + C_lo) * (n : ℝ)) / l ^ (d - 2) := by
          rw [hrep]
          have hcomb : (n : ℝ) * (C_up / l ^ (d - 2)) - -(C_lo / l ^ (d - 2)) * (n : ℝ) =
              ((C_up + C_lo) * (n : ℝ)) / l ^ (d - 2) := by ring
          linarith
        have hpow_d : l ^ 2 * l ^ (d - 2) = l ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hd]
        have hmul_pow : κ / 16 * l ^ d ≤ (C_up + C_lo) * (n : ℝ) := by
          have h1 : κ / 16 * l ^ 2 ≤ ((C_up + C_lo) * (n : ℝ)) / l ^ (d - 2) :=
            huy_ge.trans huy_le
          have h2 := (le_div_iff₀ (pow_pos hl_pos (d - 2))).1 h1
          calc κ / 16 * l ^ d = κ / 16 * (l ^ 2 * l ^ (d - 2)) := by rw [hpow_d]
            _ = κ / 16 * l ^ 2 * l ^ (d - 2) := by ring
            _ ≤ (C_up + C_lo) * (n : ℝ) := h2
        have hld : l ^ d ≤ (16 * (C_up + C_lo) / κ) * (n : ℝ) := by
          have h1 : κ * l ^ d ≤ 16 * (C_up + C_lo) * (n : ℝ) := by linarith
          have h2 : l ^ d ≤ (16 * (C_up + C_lo) * (n : ℝ)) / κ :=
            (le_div_iff₀ hκ_pos).2 (by linarith)
          simpa [mul_div_right_comm] using h2
        have hl_rpow : (l ^ d) ^ ((1 : ℝ) / d) = l := by
          rw [← Real.rpow_natCast l d, ← Real.rpow_mul hl_nn,
            mul_one_div_cancel (Nat.cast_ne_zero.2 (by omega)), Real.rpow_one]
        have hl_le_C₁ : l ≤ C₁ * rootScale d n := by
          calc l = (l ^ d) ^ ((1 : ℝ) / d) := hl_rpow.symm
            _ ≤ ((16 * (C_up + C_lo) / κ) * (n : ℝ)) ^ ((1 : ℝ) / d) :=
                Real.rpow_le_rpow (pow_nonneg hl_nn d) hld (by positivity)
            _ = C₁ * rootScale d n :=
                Real.mul_rpow (by positivity) (Nat.cast_nonneg n)
        exact hl_le_C₁.trans (mul_le_mul_of_nonneg_right (le_max_right L₀ C₁) hR_pos.le)
      · have hl_lt : l ≤ L₀ := le_of_not_ge hl_big
        have h1 : L₀ ≤ max L₀ C₁ := le_max_left L₀ C₁
        have h2 : max L₀ C₁ ≤ max L₀ C₁ * rootScale d n :=
          le_mul_of_one_le_right (by linarith) hR_ge
        linarith
    intro x hx
    constructor
    · by_contra hux
      have h1 : ‖toEuclidean x.1‖ ≤ l := hu_le_l x (Nat.pos_of_ne_zero hux)
      have h2 : max L₀ C₁ * rootScale d n ≤ C * rootScale d n :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hR_pos.le
      linarith
    · by_contra hηx
      have h1 : ‖toEuclidean x.1‖ ≤ l + M_s := hη_le x hηx
      have h2 : M_s ≤ M_s * rootScale d n := le_mul_of_one_le_right hM_s_nn hR_ge
      have h3 : max L₀ C₁ * rootScale d n + M_s * rootScale d n = C * rootScale d n := by
        dsimp only [C]
        ring
      linarith
  · -- No vertex toppled: `u = 0` everywhere, and `η` is supported at `(0, i₀)`.
    have hu_zero : ∀ w : Site d × F, u w = 0 := fun w => by
      by_contra hne
      exact hT ⟨w, hu.finite_support.mem_toFinset.2 hne⟩
    intro x hx
    refine ⟨hu_zero x, ?_⟩
    have hx_pos : 0 < ‖toEuclidean x.1‖ := by
      have : 1 ≤ C * rootScale d n := one_le_mul_of_one_le_of_one_le hC_ge1 hR_ge
      linarith
    have hxo : x ≠ (0, i₀) := by
      intro h0
      rw [h0] at hx_pos
      simp at hx_pos
    simp [heights, pointMass, hxo, laplacian, hu_zero]

/-- **Proposition 5.1**, stated in the exact form of the confinement clause of
`PeriodicSandpileStatement`. -/
theorem exists_confinement_family [Fintype F] [DecidableEq F]
    (hd : 2 ≤ d) (hc : G.IsConnected) (hb : G.IsBalanced) (hd_drift : G.HasZeroDrift)
    (i₀ : F) (u : ℕ → Site d × F → ℕ) (hu : ∀ n, G.IsOdometer (0, i₀) n (u n)) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Site d × F, C * rootScale d n < ‖toEuclidean x.1‖ →
      u n x = 0 ∧ G.heights (0, i₀) n (u n) x = 0 := by
  obtain ⟨C, hC⟩ := G.exists_confinement hd hc hb hd_drift i₀
  exact ⟨C, fun n hn x hx => hC n hn (hu n) x hx⟩

end PeriodicGraph

end RandomSandpile
