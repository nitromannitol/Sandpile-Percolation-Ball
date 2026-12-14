import SandpilePercolationBall.Continuum.CellLemmaSingleAux
import SandpilePercolationBall.Continuum.CellLemmaGrid

/-!
# The cell estimates for one function

Let `J = cube b L` be a closed cube of `ℝ^d`, `d ≥ 2`, tiled up to a boundary strip by the
`⌊L k⌋ᵈ` closed cells of side `1/k`, with centres `X_C = cellCenter b k C`, and let
`h = 1/(K k)` with `K ≥ 1`. To a function `v` attach the slopes
`s_C = D v_h(X_C)` (`cellSlope`), where `v_h` is the mollification of `v` at scale `h`.

`cell_estimates_single`: for every `ε > 0` there are `η > 0` and `k₀` such that every `v` of
class `C³` with `|a Δ v| ≤ M`, `|v| ≤ η` on the `r₀`-neighbourhood `T` of `J` and
`∫_T |a Δ v| ≤ η` satisfies, for every `k ≥ k₀`:

1. all but at most `ε kᵈ` cells `C` are accurate: on `B̄_{2h}(X_C)`, `v` is within `ε h²` of an
   affine function with slope `s_C`;
2. in every direction `j`, `∑_{(C, C + e_j)} ‖s_C - s_{C + e_j}‖₁ ≤ ε k^{d-1}`;
3. all slopes are small: `|s_C l| ≤ ε`.

The thresholds `η` and `k₀` depend on `d, a, M, b, L, K, r₀, ε` only.

## Proof

By `exists_integral_norm_hessian_le`, `‖Dv‖ ≤ ε` near `J` and `∫ ‖D²v‖` is as small as needed on
a neighbourhood of `J`. Write `Q_C = ∫_{B_{4/k}(X_C)} ‖D²v‖` and
`P_C = ∫_{B_{4h}(X_C)} |a Δ v|`. These balls overlap at most `N = 9ᵈ` times
(`card_filter_dist_cellCenter_lt_le`), so `∑ Q_C ≤ N ∫ ‖D²v‖` and `∑ P_C ≤ N η`. A cell with
`Q_C ≤ ε hᵈ / (8 C)` and `P_C ≤ τ₂ M |B_{4h}|` is accurate (`isNearAffine_mollifiedSlope`), and by
Chebyshev's inequality the other cells are at most `ε kᵈ`. For successive cells,
`‖s_C - s_{C'}‖₁ ≤ d (C / hᵈ) Q_C / k` (`sum_abs_mollifiedSlope_sub_le`), and summing over the
pairs gives the second bound.
-/

open MeasureTheory Set Filter Topology Metric Laplacian

namespace SandpileBall

variable {d : ℕ} {a M : ℝ}

/-- The slope attached to the cell `i` of side `1/k`: the coordinates of the gradient, at the
centre of the cell, of the mollification of `v` at scale `h = 1/(K k)`. -/
noncomputable def cellSlope (v : Space d → ℝ) (b : Fin d → ℝ) (K : ℝ) (k : ℕ) {n : ℕ}
    (i : Fin d → Fin n) : Fin d → ℝ :=
  mollifiedSlope v (1 / (K * k)) (cellCenter b k i)

/-! ### Scalar inequalities -/

private lemma scalar_hessian_count {ε cm N K k h S τH : ℝ} {d : ℕ} (hε : 0 < ε) (hcm : 0 < cm)
    (hN : 0 < N) (hK : 0 < K) (hkh : k * h = 1 / K) (hh : 0 < h) (hd : 1 ≤ (d : ℝ))
    (hτH : τH = ε * min ε 1 / (16 * d * cm * N * K ^ d)) (hS : S ≤ N * τH) :
    S / (ε * h ^ d / (8 * cm)) ≤ ε / 2 * k ^ d := by
  have hkd : k ^ d * h ^ d = 1 / K ^ d := by rw [← mul_pow, hkh, one_div_pow]
  rw [div_le_iff₀ (by positivity)]
  have hτ : N * τH ≤ ε * ε / (16 * cm * K ^ d) := by
    rw [hτH, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hm : min ε 1 ≤ ε := min_le_left _ _
    have hm0 : 0 ≤ min ε 1 := le_min hε.le zero_le_one
    calc N * (ε * min ε 1) * (16 * cm * K ^ d) ≤ N * (ε * ε) * (16 * cm * K ^ d) * d := by
          have : N * (ε * min ε 1) * (16 * cm * K ^ d) ≤ N * (ε * ε) * (16 * cm * K ^ d) := by
            gcongr
          calc _ ≤ N * (ε * ε) * (16 * cm * K ^ d) := this
            _ = N * (ε * ε) * (16 * cm * K ^ d) * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
      _ = ε * ε * (16 * d * cm * N * K ^ d) := by ring
  calc S ≤ ε * ε / (16 * cm * K ^ d) := hS.trans hτ
    _ = ε / 2 * k ^ d * (ε * h ^ d / (8 * cm)) := by
        rw [show ε / 2 * k ^ d * (ε * h ^ d / (8 * cm)) = ε * ε / (16 * cm) * (k ^ d * h ^ d) by
          ring, hkd]
        field_simp

private lemma scalar_mass_count {ε τ₂ M V N K k h S η : ℝ} {d : ℕ} (hε : 0 < ε) (hτ₂ : 0 < τ₂)
    (hM : 0 < M) (hV : 0 < V) (hN : 0 < N) (hK : 0 < K) (hkh : k * h = 1 / K)
    (hh : 0 < h) (hη : η ≤ ε * τ₂ * M * V * 4 ^ d / (2 * N * K ^ d)) (hS : S ≤ N * η) :
    S / (τ₂ * M * (V * (4 * h) ^ d)) ≤ ε / 2 * k ^ d := by
  have hkd : k ^ d * h ^ d = 1 / K ^ d := by rw [← mul_pow, hkh, one_div_pow]
  rw [div_le_iff₀ (by positivity)]
  calc S ≤ N * η := hS
    _ ≤ N * (ε * τ₂ * M * V * 4 ^ d / (2 * N * K ^ d)) := by gcongr
    _ = ε / 2 * τ₂ * M * V * 4 ^ d * (1 / K ^ d) := by field_simp
    _ = ε / 2 * k ^ d * (τ₂ * M * (V * (4 * h) ^ d)) := by rw [← hkd, mul_pow]; ring

private lemma scalar_pair_sum {ε cm N K k h S τH : ℝ} {d : ℕ} (hε : 0 < ε) (hcm : 0 < cm)
    (hN : 0 < N) (hK : 0 < K) (hk : 0 < k) (hkh : k * h = 1 / K) (hh : 0 < h) (hd : 1 ≤ d)
    (hτH : τH = ε * min ε 1 / (16 * d * cm * N * K ^ d)) (hS : S ≤ N * τH) :
    d * (cm / h ^ d * S * (1 / k)) ≤ ε * k ^ (d - 1) := by
  have hkd : k ^ d * h ^ d = 1 / K ^ d := by rw [← mul_pow, hkh, one_div_pow]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hkpow : k ^ d = k ^ (d - 1) * k := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have hm : min ε 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 ≤ min ε 1 := le_min hε.le zero_le_one
  have e1 : d * (cm / h ^ d * S * (1 / k)) = d * cm * K ^ d * k ^ (d - 1) * S := by
    have hinv : 1 / h ^ d = K ^ d * k ^ d := by
      field_simp
      rw [mul_comm] at hkd
      field_simp at hkd
      linarith
    calc d * (cm / h ^ d * S * (1 / k)) = d * cm * (1 / h ^ d) * S / k := by ring
      _ = d * cm * (K ^ d * (k ^ (d - 1) * k)) * S / k := by rw [hinv, hkpow]
      _ = d * cm * K ^ d * k ^ (d - 1) * S := by field_simp
  rw [e1]
  calc d * cm * K ^ d * k ^ (d - 1) * S ≤ d * cm * K ^ d * k ^ (d - 1) * (N * τH) := by gcongr
    _ = k ^ (d - 1) * (ε * min ε 1) / 16 := by rw [hτH]; field_simp
    _ ≤ k ^ (d - 1) * (ε * 1) / 16 := by gcongr
    _ ≤ ε * k ^ (d - 1) := by
        have : 0 ≤ k ^ (d - 1) * ε := by positivity
        linarith

/-! ### The theorem -/

private lemma exists_smallChargeModulus_lt (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ τ, smallChargeModulus d τ < c ∧ τ ∈ Ioc (0 : ℝ) 1 := by
  have h1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), smallChargeModulus d τ < c :=
    (tendsto_smallChargeModulus hd).eventually (gt_mem_nhds hc)
  have h2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  exact (h1.and h2).exists

private lemma volume_real_ball_eq (X : Space d) {r : ℝ} (hr : 0 < r) :
    volume.real (ball X r) = volume.real (ball (0 : Space d) 1) * r ^ d := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume X hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin, measureReal_def, mul_comm]

open Classical in
/-- **Cell estimates for one function.** For every `ε > 0` there are `η > 0` and `k₀` such that
every `v` of class `C³` with `|a Δ v| ≤ M`, `|v| ≤ η` on the `r₀`-neighbourhood `T` of the cube
`J = cube b L` and `∫_T |a Δ v| ≤ η` satisfies, for every `k ≥ k₀`, with `h = 1/(K k)` and the
slopes `s_C = cellSlope v b K k C`:
1. at most `ε kᵈ` cells `C` fail to have `v` within `ε h²` of an affine function with slope `s_C`
   on `B̄_{2h}(X_C)`;
2. in every direction `j`, `∑_{(C, C')} ∑ₗ |s_C l - s_{C'} l| ≤ ε k^{d-1}` over successive cells;
3. `|s_C l| ≤ ε` for every cell `C` and coordinate `l`. -/
theorem cell_estimates_single (hd : 2 ≤ d) (ha : 0 < a) (hM : 0 < M) (b : Fin d → ℝ) {L : ℝ}
    (hL : 0 ≤ L) {K : ℝ} (hK : 1 ≤ K) {r₀ : ℝ} (hr₀ : 0 < r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ k₀ : ℕ, ∀ v : Space d → ℝ, ContDiff ℝ 3 v →
      (∀ X ∈ thickening r₀ (cube b L), |a * Δ v X| ≤ M) →
      (∫ X in thickening r₀ (cube b L), |a * Δ v X| ≤ η) →
      (∀ X ∈ thickening r₀ (cube b L), |v X| ≤ η) →
      ∀ k : ℕ, k₀ ≤ k →
        ((Finset.univ.filter fun i : Fin d → Fin (cellCount L k) =>
            ¬ IsNearAffine v (cellCenter b k i) (2 / (K * k)) (ε / (K * k) ^ 2)
              (cellSlope v b K k i)).card : ℝ) ≤ ε * k ^ d ∧
        (∀ j : Fin d, ∑ p ∈ succPairs (cellCount L k) j,
            ∑ l, |cellSlope v b K k p.1 l - cellSlope v b K k p.2 l| ≤ ε * k ^ (d - 1)) ∧
        ∀ (i : Fin d → Fin (cellCount L k)) (l : Fin d), |cellSlope v b K k i l| ≤ ε := by
  set J := cube b L
  have hJ : IsCompact J := isCompact_cube b L
  have hK0 : 0 < K := by linarith
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  set Nn : ℕ := (2 * ⌈(4 : ℝ)⌉₊ + 1) ^ d
  set N : ℝ := (Nn : ℝ)
  have hN : 0 < N := by positivity
  set cm := mollifierMax d
  have hcm : 0 < cm := mollifierMax_pos d
  set τH := ε * min ε 1 / (16 * d * cm * N * K ^ d)
  have hτH : 0 < τH := by
    have : 0 < min ε 1 := lt_min hε one_pos
    positivity
  set τ := min ε τH
  have hτ : 0 < τ := lt_min hε hτH
  -- the Newtonian threshold
  obtain ⟨τ₂, hτ₂ω, hτ₂I⟩ := exists_smallChargeModulus_lt hd (by positivity :
    0 < ε * a / (128 * M))
  obtain ⟨hτ₂, hτ₂₁⟩ := hτ₂I
  set V := volume.real (ball (0 : Space d) 1)
  have hV : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨η₂, hη₂, hS2⟩ := exists_integral_norm_hessian_le hd ha hM.le hJ hr₀ hτ
  set η := min η₂ (ε * τ₂ * M * V * 4 ^ d / (2 * N * K ^ d))
  have hη : 0 < η := lt_min hη₂ (by positivity)
  refine ⟨η, hη, ⌈16 / r₀⌉₊ + 1, fun v hv hMv hIv hηv k hk => ?_⟩
  -- the scale
  have hk0 : 0 < k := lt_of_lt_of_le (Nat.succ_pos _) hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have h4k : 4 / (k : ℝ) < r₀ / 4 := by
    have h1 : 16 / r₀ < k := by
      have := Nat.le_ceil (16 / r₀)
      have h2 : ((⌈16 / r₀⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h2
      linarith
    rw [div_lt_iff₀ hr₀] at h1
    rw [div_lt_div_iff₀ hkR (by norm_num)]
    linarith
  set h := 1 / (K * k) with hhdef
  have hh : 0 < h := by positivity
  have hkh : (k : ℝ) * h = 1 / K := by
    rw [hhdef]
    field_simp
  have hhk : h ≤ 1 / k := by
    rw [hhdef]
    exact one_div_le_one_div_of_le hkR (by nlinarith)
  -- smallness of the gradient and of the Hessian
  obtain ⟨hgrad, hhess⟩ := hS2 v hv hMv (hIv.trans (min_le_left _ _))
    fun X hX => (hηv X hX).trans (min_le_left _ _)
  set T := thickening r₀ J
  set K₁ := cthickening (r₀ / 4) J
  have hK₁T : K₁ ⊆ T := cthickening_subset_thickening' hr₀ (by linarith) J
  have hK₁T2 : K₁ ⊆ thickening (r₀ / 2) J :=
    cthickening_subset_thickening' (by positivity) (by linarith) J
  set X : (Fin d → Fin (cellCount L k)) → Space d := fun i => cellCenter b k i
  have hXJ : ∀ i, X i ∈ J := fun i => cellCenter_mem_cube b hL hk0 i
  have hballK₁ : ∀ i, ∀ ρ ≤ 4 / (k : ℝ), ball (X i) ρ ⊆ K₁ := fun i ρ hρ =>
    (ball_subset_thickening (hXJ i) ρ).trans ((thickening_subset_cthickening _ _).trans
      (cthickening_mono (by linarith) _))
  have hcballK₁ : ∀ i, closedBall (X i) h ⊆ K₁ := fun i =>
    (closedBall_subset_cthickening (hXJ i) h).trans (cthickening_mono (by
      have : (1 : ℝ) / k ≤ 4 / k := div_le_div_of_nonneg_right (by norm_num) hkR.le
      linarith) _)
  have hmult : ∀ ρ ≤ 4 / (k : ℝ), ∀ Y : Space d,
      (Finset.univ.filter fun i => Y ∈ ball (X i) ρ).card ≤ Nn := fun ρ hρ Y =>
    (Finset.card_le_card fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_ball] at hi ⊢
      exact hi.trans_le hρ).trans (card_filter_dist_cellCenter_lt_le b hk0 Y (by norm_num))
  -- the per-cell quantities
  set Q : (Fin d → Fin (cellCount L k)) → ℝ :=
    fun i => ∫ Z in ball (X i) (4 / k), ‖fderiv ℝ (fderiv ℝ v) Z‖
  set P : (Fin d → Fin (cellCount L k)) → ℝ := fun i => ∫ Z in ball (X i) (4 * h), |a * Δ v Z|
  have hQ0 : ∀ i, 0 ≤ Q i := fun i => setIntegral_nonneg measurableSet_ball fun _ _ =>
    by positivity
  have hP0 : ∀ i, 0 ≤ P i := fun i => setIntegral_nonneg measurableSet_ball fun _ _ =>
    abs_nonneg _
  have hD2c : Continuous fun Z => ‖fderiv ℝ (fderiv ℝ v) Z‖ :=
    ((hv.fderiv_right (m := 2) (by norm_num)).continuous_fderiv (by norm_num)).norm
  have hΔc : Continuous fun Z => |a * Δ v Z| :=
    (continuous_const.mul (continuous_laplacian (hv.of_le (by norm_num)))).abs
  have hSQ : ∑ i, Q i ≤ N * τH := by
    refine (sum_setIntegral_le_mul_setIntegral Finset.univ (fun i _ => measurableSet_ball)
      (fun i _ => hballK₁ i _ le_rfl) (hmult _ le_rfl) (fun _ => by positivity)
      (hD2c.continuousOn.integrableOn_compact hJ.cthickening)).trans ?_
    exact mul_le_mul_of_nonneg_left (hhess.trans (min_le_right _ _)) hN.le
  have h4h : 4 * h ≤ 4 / (k : ℝ) := by
    calc 4 * h ≤ 4 * (1 / k) := by gcongr
      _ = 4 / k := by ring
  have hSP : ∑ i, P i ≤ N * η := by
    refine (sum_setIntegral_le_mul_setIntegral Finset.univ (fun i _ => measurableSet_ball)
      (fun i _ => (hballK₁ i _ h4h).trans hK₁T) (hmult _ h4h) (fun _ => abs_nonneg _)
      ((hΔc.continuousOn.integrableOn_compact hJ.cthickening).mono_set
        (thickening_subset_cthickening _ _))).trans ?_
    exact mul_le_mul_of_nonneg_left hIv hN.le
  refine ⟨?_, ?_, ?_⟩
  · -- (1) the inaccurate cells
    set Vh := V * (4 * h) ^ d
    have hVh : ∀ i, volume.real (ball (X i) (4 * h)) = Vh := fun i =>
      volume_real_ball_eq _ (by positivity)
    set A := Finset.univ.filter fun i => ε * h ^ d / (8 * cm) < Q i
    set B := Finset.univ.filter fun i => τ₂ * M * Vh < P i
    have hbad : (Finset.univ.filter fun i : Fin d → Fin (cellCount L k) =>
        ¬ IsNearAffine v (cellCenter b k i) (2 / (K * k)) (ε / (K * k) ^ 2)
          (cellSlope v b K k i)) ⊆ A ∪ B := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_contra hAB
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
        not_lt, A, B] at hAB
      apply hi
      have h2h : 2 / (K * k) = 2 * h := by rw [hhdef]; ring
      have ht : ε / (K * k) ^ 2 = ε * h ^ 2 := by rw [hhdef]; ring
      rw [h2h]
      refine isNearAffine_mollifiedSlope hd ha (hv.of_le (by norm_num)) hh hτ₂ hτ₂₁
        (r := 4 / k) (by linarith) (fun Z hZ => hMv Z (hK₁T (hballK₁ i _ h4h hZ)))
        (by rw [hVh i]; exact hAB.2) ?_ ?_
      · rw [ht]
        have hω : smallChargeModulus d τ₂ ≤ ε * a / (128 * M) := hτ₂ω.le
        calc 4 / a * M * (4 * h) ^ 2 * smallChargeModulus d τ₂
            ≤ 4 / a * M * (4 * h) ^ 2 * (ε * a / (128 * M)) := by gcongr
          _ = ε * h ^ 2 / 2 := by field_simp; ring
      · rw [ht]
        calc mollifierMax d / h ^ d * Q i * (2 * h) ^ 2
            ≤ cm / h ^ d * (ε * h ^ d / (8 * cm)) * (2 * h) ^ 2 := by gcongr; exact hAB.1
          _ = ε * h ^ 2 / 2 := by field_simp; ring
    have hA : (A.card : ℝ) ≤ ε / 2 * k ^ d :=
      (card_filter_lt_le_sum_div _ (fun i _ => hQ0 i) (by positivity)).trans
        (scalar_hessian_count hε hcm hN hK0 hkh hh hdR rfl hSQ)
    have hB : (B.card : ℝ) ≤ ε / 2 * k ^ d :=
      (card_filter_lt_le_sum_div _ (fun i _ => hP0 i) (by positivity)).trans
        (scalar_mass_count hε hτ₂ hM hV hN hK0 hkh hh (min_le_right _ _) hSP)
    calc _ ≤ ((A ∪ B).card : ℝ) := by exact_mod_cast Finset.card_le_card hbad
      _ ≤ (A.card : ℝ) + B.card := by exact_mod_cast Finset.card_union_le A B
      _ ≤ ε / 2 * k ^ d + ε / 2 * k ^ d := add_le_add hA hB
      _ = ε * k ^ d := by ring
  · -- (2) successive cells
    intro j
    have hpair : ∀ p ∈ succPairs (cellCount L k) j,
        ∑ l, |cellSlope v b K k p.1 l - cellSlope v b K k p.2 l| ≤
          d * (cm / h ^ d * Q p.1 * (1 / k)) := by
      intro p hp
      have hdist := dist_cellCenter_of_mem_succPairs b hk0 hp
      have := sum_abs_mollifiedSlope_sub_le (hv.of_le (by norm_num)) hh (r := 4 / k)
        (X₀ := X p.1) (X₁ := X p.2) (by
          simp only [X]
          rw [hdist]
          have : (1 : ℝ) / k + 1 / k < 4 / k := by
            rw [← add_div]
            exact (div_lt_div_iff_of_pos_right hkR).2 (by norm_num)
          linarith)
      simp only [X] at this
      rwa [hdist] at this
    calc ∑ p ∈ succPairs (cellCount L k) j,
          ∑ l, |cellSlope v b K k p.1 l - cellSlope v b K k p.2 l|
        ≤ ∑ p ∈ succPairs (cellCount L k) j, d * (cm / h ^ d * Q p.1 * (1 / k)) :=
          Finset.sum_le_sum hpair
      _ ≤ ∑ i, d * (cm / h ^ d * Q i * (1 / k)) :=
          sum_succPairs_fst_le j (fun i => d * (cm / h ^ d * Q i * (1 / k))) fun i => by
            have := hQ0 i
            positivity
      _ = d * (cm / h ^ d * (∑ i, Q i) * (1 / k)) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ ε * k ^ (d - 1) :=
          scalar_pair_sum hε hcm hN hK0 hkR hkh hh hd1 rfl hSQ
  · -- (3) the size of the slopes
    intro i l
    exact (abs_mollifiedSlope_le (hv.of_le (by norm_num)) hh
      (fun Y hY => hgrad Y (hK₁T2 (hcballK₁ i hY))) l).trans (min_le_left _ _)

end SandpileBall
