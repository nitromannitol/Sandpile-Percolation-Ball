import SandpilePercolationBall.Percolation.PerimConcreteClosed
import SandpilePercolationBall.Percolation.PerimConcreteEdge
import SandpilePercolationBall.Percolation.PerimConcreteNumeric
import SandpilePercolationBall.Percolation.RegularTileProb
import SandpilePercolationBall.LocalDensity.StationaryThresholdTail
import SandpilePercolationBall.LocalDensity.RowRep
import SandpilePercolationBall.LocalDensity.MassMomentProof

/-!
# The perimeter bound and Proposition `row`

Let `d ≥ 2`, `p < 1`, `κ > 0`, and assume the good-cube and Green function estimates of Dario
and Gu and the density tail. With the Green thresholds `M(y)` of `exists_greenThreshold`, take
the tile parameters with conductivity `a = θκ`, `B = 2` and `μ = 1 / expL d`, so that the
failures of the tile tests form a sparse failure family (`exists_isSparseFailureFamily_tileTest`)
and almost every configuration is a good environment (`ae_mem_envSet`).

For a base `k` large enough, the concrete switching setup with tile side `l = k^{expL d}`, class
modulus `m = k^{expM d}`, local cubes of size `n = k^{16 d}`, pieces of displacement `t = k^2`,
threshold `thr = t / (2 (2t + 3)^d)` and spacing `K₀ = ⌈K_s⌉ + 16` satisfies all the
requirements of `exists_perim_bound_of_visibleSetup` with `κ₁ = 1/5`, `K₁ = 10`, `η = 1/128`,
`α = expM d / expL d`: compatibility with the observations (`visibleSetup`), separated letters
(`lettersSeparated`), closed letters in the infinite cluster (`exists_closedLetterInCluster`),
adaptedness to the tile tests with `Z = 9` (`isAdapted`), good letters at far regular boundary
bonds with proximity `10` and `⌊l / (t + 1)⌋ - 2` letters (`exists_edgeLetters`), and the count
`(4 c_P Λ_T)^{D} (L p / (1 - p) e) < ⌊M₀ / L⌋` (`eventually_hm`). This gives (perim) at the root
`0` (`perim_tendsto`), and with (massmoment) (`massMomentInput`) Proposition `row`
(`exists_rowProperty`).
-/

namespace SandpileBall

namespace PerimConcrete

open Filter Topology MeasureTheory

variable {d : ℕ}

private lemma expL_inv_eq (hd : 1 ≤ d) :
    (expL d : ℝ)⁻¹ = 1 / (32 * d * (4 * d + 1)) := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  simp only [expL, expM]
  push_cast
  field_simp
  ring

private lemma alpha_div_four_eq (hd : 1 ≤ d) :
    (expM d : ℝ) / expL d / 4 = 1 / (32 * d) := by
  have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  simp only [expL, expM]
  push_cast
  field_simp
  ring

/-- The exponents `μ = 1 / expL d` and `α = expM d / expL d` satisfy `μ ≤ α / 4`. -/
theorem mu_le_alpha (hd : 1 ≤ d) : (expL d : ℝ)⁻¹ ≤ (expM d : ℝ) / expL d / 4 := by
  have h : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [expL_inv_eq hd, alpha_div_four_eq hd]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- The exponents satisfy `μ + η + α / 4 < 1 / 32` with `η = 1 / 128`. -/
theorem mu_add_lt (hd : 2 ≤ d) :
    (expL d : ℝ)⁻¹ + 1 / 128 + (expM d : ℝ) / expL d / 4 < 1 / 32 := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [expL_inv_eq (by omega), alpha_div_four_eq (by omega)]
  have h₁ : 1 / (32 * (d : ℝ) * (4 * d + 1)) ≤ 1 / 576 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h₂ : 1 / (32 * (d : ℝ)) ≤ 1 / 64 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith

/-- **The perimeter bound (perim).** Given the good-cube and Green function estimates of Dario
and Gu, the density tail, `p < 1` and `κ > 0`, there are a tile side `l ≥ 1` and a constant `C`
such that for all `C₁, C₂ ≥ C` and `C_* ≥ 0` the perimeter event at the root `0` has
probability tending to one. -/
theorem perim_tendsto (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ l : ℕ, 0 < l ∧ ∃ C : ℝ, ∀ C₁ C₂ : ℝ, C ≤ C₁ → C ≤ C₂ → ∀ Cstar : ℝ, 0 ≤ Cstar →
      Tendsto (fun n => percolation d p {ω | PerimAt ω l 0 n C₁ C₂ Cstar}) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hθ : 0 < percolationProbability d p := percolationProbability_pos hd1 hgood
  have hp₀ : 0 < (p : ℝ) := pos_of_percolationProbability_pos hθ
  have ha : 0 < homogenizedConductivity d p κ := mul_pos hθ hκ
  obtain ⟨Cg, cM, M, hCg, hcM, hMtail, hae⟩ := exists_greenThreshold hd hgreen
  let P : TileParams d := ⟨homogenizedConductivity d p κ, Cg, M, percolationProbability d p,
    densityConstant d 10, 2, (expL d : ℝ)⁻¹⟩
  have hL0 : (0 : ℝ) < expL d := by
    rw [← inv_pos, expL_inv_eq hd1]
    positivity
  have hμ0 : 0 < P.μ := inv_pos.2 hL0
  have hμB : 2 * P.μ ≤ P.B := by
    change 2 * (expL d : ℝ)⁻¹ ≤ ((2 : ℕ) : ℝ)
    have : (expL d : ℝ)⁻¹ ≤ 1 := by
      rw [expL_inv_eq hd1, div_le_one (by positivity)]
      nlinarith
    push_cast
    linarith
  obtain ⟨Cf, cf, hfail⟩ := exists_isSparseFailureFamily_tileTest hd hgood hp₁ hdens (P := P)
    (by norm_num) hμ0 rfl le_rfl hCg hcM hMtail hae
  have hgreenSet : ∀ᵐ ω ∂(percolation d p), ω ∈ envSet P p :=
    ae_mem_envSet hd hp₁ hκ hgood hdens hgreen rfl hae
  obtain ⟨Ks, hKs⟩ := exists_perim_bound_of_visibleSetup (a := P.a) (θ := P.θ) hd ha hθ P.C₀
    (tileGreenConstant d P.Cg) (7 * d)
  have hα0 : 0 < (expM d : ℝ) / expL d := by
    have := alpha_div_four_eq hd1
    have : 0 < (expM d : ℝ) / expL d / 4 := by rw [this]; positivity
    linarith
  obtain ⟨T₁, l₀, hmain⟩ := hKs (1 / 5) 10 P.μ (1 / 128) ((expM d : ℝ) / expL d) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hμ0.le (mu_le_alpha hd1) hα0 (mu_add_lt hd)
  obtain ⟨Kx, Tx, hKx, hclosed⟩ := exists_closedLetterInCluster hd P ha hθ
  obtain ⟨KΦ, TΦ, -, hedge⟩ := exists_edgeLetters hd P ha hθ
  set K₀ : ℕ := ⌈Ks⌉₊ with hK₀
  set Cm : ℝ := ((4 * plaquetteConst d * perimΛT d : ℕ) : ℝ) ^ perimD d (K₀ + 16) *
    ((p : ℝ) / (1 - p) * Real.exp 1) with hCm
  have e10 : ∀ T : ℝ, ∀ᶠ k : ℕ in atTop, T ≤ 10 * (k : ℝ) := fun T =>
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (T / 10)).mono fun k hk => by linarith
  have hl₀ : ∀ᶠ k : ℕ in atTop, l₀ ≤ (side d k : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_side hd1)).eventually_ge_atTop l₀
  have hev : ∀ᶠ k : ℕ in atTop, 0 < k ∧ 400 ≤ side d k ∧ 16 * d ≤ side d k ∧
      500 * (k : ℝ) ^ 2 ≤ side d k ∧ T₁ ≤ 10 * (k : ℝ) ∧ Tx ≤ 10 * (k : ℝ) ∧
      TΦ ≤ 10 * (k : ℝ) ∧ l₀ ≤ (side d k : ℝ) ∧ 40 * (k : ℝ) ≤ nOf d k ∧
      nOf d k + 1 < modulus d k ∧
      d * (((k : ℝ) ^ (4 * d + 1))⁻¹ + 2 * (Kx * (10 * k) * ((k : ℝ) ^ (2 * d))⁻¹)) ≤
        thrOf d k ∧ 10 * KΦ * k ≤ (k : ℝ) ^ 2 / 8 ∧ perimSparseLength hfail ≤ side d k ∧
      Cm * ((d * modulus d k ^ d : ℕ) : ℝ) <
        (((⌊(side d k : ℝ) / ((k : ℝ) ^ 2 + 1)⌋₊ - 2) / (d * modulus d k ^ d) : ℕ) : ℝ) := by
    filter_upwards [eventually_gt_atTop 0, (tendsto_side hd1).eventually_ge_atTop 400,
      (tendsto_side hd1).eventually_ge_atTop (16 * d), eventually_sq_le_side hd1 500, e10 T₁,
      e10 Tx, e10 TΦ, hl₀, eventually_le_nOf hd1 40, eventually_nOf_add_one_lt hd1,
      eventually_thr_le hd1 Kx, eventually_mul_le_sq (10 * KΦ),
      (tendsto_side hd1).eventually_ge_atTop (perimSparseLength hfail), eventually_hm hd1 Cm]
      with k h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩
  obtain ⟨k, hk, hl400, hl16, hsq, hT₁, hTx, hTΦ, hlk, hn40, hnm, hthrk, hKΦk, hls, hm⟩ :=
    hev.exists
  have hμk : (side d k : ℝ) ^ P.μ = k := rpow_mu_side hd1 k
  have hN : 2 * (8 * d * side d k) ≤ side d k ^ P.B := by
    change _ ≤ side d k ^ 2
    nlinarith
  have hsq' : (10 * (side d k : ℝ) ^ P.μ) ^ 2 ≤ 1 / 5 * side d k := by
    rw [hμk]
    linarith
  have hthr_c : d * ((side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) +
      2 * (Kx * (10 * (side d k : ℝ) ^ P.μ) * ((nOf d k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)))) ≤
      thrOf d k := by
    rw [rpow_neg_alpha_side hd1, hμk, rpow_neg_nOf]
    exact hthrk
  have hthr_v : (side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) ≤ thrOf d k := by
    have hX : 0 ≤ (side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hY : 0 ≤ 2 * (Kx * (10 * (side d k : ℝ) ^ P.μ) * ((nOf d k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
      mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hKx (mul_nonneg (by norm_num)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    calc (side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4))
        ≤ (side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) +
          2 * (Kx * (10 * (side d k : ℝ) ^ P.μ) * ((nOf d k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ))) :=
          le_add_of_nonneg_right hY
      _ ≤ d * ((side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) +
          2 * (Kx * (10 * (side d k : ℝ) ^ P.μ) * ((nOf d k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)))) :=
          le_mul_of_one_le_left (add_nonneg hX hY) hdR
      _ ≤ thrOf d k := hthr_c
  have hnl : nOf d k ≤ side d k := by
    have := Nat.le_of_dvd (side_pos hk) (modulus_dvd_side hd1 k)
    omega
  have hbsz : 2 ≤ (2 * ⌈(side d k : ℝ) / 10⌉₊ + 1) ^ d := by
    have h1 : 1 ≤ ⌈(side d k : ℝ) / 10⌉₊ :=
      Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
    calc 2 ≤ 2 * ⌈(side d k : ℝ) / 10⌉₊ + 1 := by omega
      _ ≤ (2 * ⌈(side d k : ℝ) / 10⌉₊ + 1) ^ d := Nat.le_self_pow (by omega) _
  let V := visibleSetup hd P p k K₀ hk (thrOf d k) ((expM d : ℝ) / expL d) hl400 le_rfl
    hμ0.le hμB hCg.le hN hsq' hthr_v
  have hm' : ((4 * plaquetteConst d * perimΛT d : ℕ) : ℝ) ^
      perimD d (setup P p k K₀ hk (thrOf d k)).K₀ * ((setup P p k K₀ hk (thrOf d k)).L *
        (p / (1 - p)) * Real.exp 1) <
      (((⌊(side d k : ℝ) / ((k : ℝ) ^ 2 + 1)⌋₊ - 2) / (setup P p k K₀ hk (thrOf d k)).L : ℕ) :
        ℝ) := by
    change ((4 * plaquetteConst d * perimΛT d : ℕ) : ℝ) ^ perimD d (K₀ + 16) *
      ((Fintype.card (ClassIdx d (modulus d k)) : ℝ) * (p / (1 - p)) * Real.exp 1) <
      (((⌊(side d k : ℝ) / ((k : ℝ) ^ 2 + 1)⌋₊ - 2) / Fintype.card (ClassIdx d (modulus d k)) :
        ℕ) : ℝ)
    rw [card_classIdx]
    calc _ = Cm * ((d * modulus d k ^ d : ℕ) : ℝ) := by rw [hCm]; ring
      _ < _ := hm
  obtain ⟨C, hC⟩ := hmain (setup P p k K₀ hk (thrOf d k)) V rfl
    (by change T₁ ≤ 10 * (side d k : ℝ) ^ P.μ; rw [hμk]; exact hT₁)
    (by
      change Ks ≤ ((K₀ + 16 : ℕ) : ℝ)
      push_cast
      linarith [Nat.le_ceil Ks])
    hlk (lettersSeparated hd1 (le_of_eq (rpow_alpha_side hd1 k)))
    (hclosed p k K₀ hk (thrOf d k) _ (nOf d k) hl400 le_rfl hμ0.le hμB hCg.le hN
      (by rw [hμk]; exact hTx) (by rw [hμk]; linarith) hnm hthr_c)
    (p := p) 0 hp₀ hp₁ hbsz hfail hls hgreenSet (isAdapted hd1) (by norm_num)
    (hedge p k K₀ hk (thrOf d k) ((k : ℝ) ^ 2) (nOf d k) hl400 le_rfl hμ0.le hμB hCg.le hN
      (by rw [hμk]; exact hTΦ) (by rw [hμk]; exact hn40) hnl (by positivity)
      (by rw [hμk]; linarith) (thrOf_pos hk) le_rfl) hm'
  exact ⟨side d k, side_pos hk, C, hC⟩

end PerimConcrete

variable {d : ℕ}

/-- **Proposition `row`** from the good-cube and Green function estimates of Dario and Gu and the
density tail: for `d ≥ 2`, `p < 1` and `κ > 0` there are integers `A, K` and events `E m` for
which Proposition `row` holds. -/
theorem exists_rowProperty (hd : 2 ≤ d) {p : unitInterval} (hp₁ : (p : ℝ) < 1) {κ : ℝ}
    (hκ : 0 < κ) (hgood : GoodCubeEstimate d p) (hdens : DensityTail d p)
    (hgreen : GreenFunctionEstimate d p κ) :
    ∃ (A K : ℕ) (E : ℕ → Set (Config d)), RowProperty d p A K E := by
  obtain ⟨l, hl, C, hC⟩ := PerimConcrete.perim_tendsto hd hp₁ hκ hgood hdens hgreen
  exact rowProperty_of_massMoment_perim hd hl (C₁ := max C 1) (C₂ := max C 1) (Cstar := 2)
    (by positivity) (by positivity) le_rfl
    (hC _ _ (le_max_left _ _) (le_max_left _ _) 2 (by norm_num))
    (massMomentInput hd hp₁ hκ hgood hdens hgreen)

end SandpileBall
