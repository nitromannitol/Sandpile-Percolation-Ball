import SandpilePercolationBall.Percolation.RegularTileCompare

/-!
# Regular tiles: the Green function asymptotics of the actual configuration

Let `ω` be regular at the center `c` from the scale `l`, and let `g` be a normalized Green function
of `ω` satisfying `(dg)` beyond some thresholds `T` (any thresholds; almost surely there are
finite ones). Then `g` satisfies `(dg)`, with an adjusted constant `C' = C_g (1 + 4 (3√d)^{d-3/2})`,
beyond the thresholds equal to `l^μ` at the poles of the cube `Q_{l^B}(c)` and to `T` elsewhere.

## Proof

Write `s_k = 2^k l` and `r_k = 2 s_k^B`. For every level `k` take a good completion `ω'_k` of the
tile test at scale `s_k`, with the bonds of `ω` in `bondsNear c (4 s_k^B)` and the infinite
cluster of `ω` on `Q_{r_k}(c)`, and a normalized Green function `g'_k` of `ω'_k`. Fix a pole `y`
of the infinite cluster `V` of `ω` in `Q_{l^B}(c)`. By `abs_sub_le_of_completions`,
`|g - g'_j| ≤ 4 C_g (s_j^B)^{3/2 - d}` on `V ∩ Q_{r_j}(c)` for every `j`. For `x ∈ V`, take the
least `j` with `x ∈ Q_{r_j}(c)`. Then `s_j^μ ≤ |x - y| ≤ 3 √d s_j^B` (for `j = 0` the lower bound
is the hypothesis `|x - y| ≥ l^μ`), so `(dg)` for `g'_j` at `(x, y)` and the comparison give the
bound.

## Main definitions

* `tileGreenConstant d C_g`: the adjusted constant.
* `regularTileThreshold P l c T`: the thresholds `l^μ` on `Q_{l^B}(c)` and `T` elsewhere.

## Main statements

* `IsRegularTile.hasGreenAsymptotics`: `(dg)` on a regular tile.
-/

namespace SandpileBall

variable {d : ℕ}

/-- The constant of `(dg)` on regular tiles: `C_g (1 + 4 (3 √d)^{d - 3/2})`. -/
noncomputable def tileGreenConstant (d : ℕ) (Cg : ℝ) : ℝ :=
  Cg * (1 + 4 * (3 * Real.sqrt d) ^ ((d : ℝ) - 3 / 2))

lemma le_tileGreenConstant {Cg : ℝ} (hCg : 0 ≤ Cg) : Cg ≤ tileGreenConstant d Cg := by
  have : 0 ≤ (3 * Real.sqrt d) ^ ((d : ℝ) - 3 / 2) := Real.rpow_nonneg (by positivity) _
  exact le_mul_of_one_le_right hCg (by linarith)

open Classical in
/-- The thresholds of `(dg)` on a regular tile of side `l` and center `c`: `l^μ` at the poles of
the cube `Q_{l^B}(c)`, and `T` elsewhere. -/
noncomputable def regularTileThreshold (P : TileParams d) (l : ℕ) (c : Site d)
    (T : Site d → ℝ) (y : Site d) : ℝ :=
  if y ∈ latticeCube c (l ^ P.B) then (l : ℝ) ^ P.μ else T y

lemma regularTileThreshold_of_mem {P : TileParams d} {l : ℕ} {c y : Site d} {T : Site d → ℝ}
    (hy : y ∈ latticeCube c (l ^ P.B)) : regularTileThreshold P l c T y = (l : ℝ) ^ P.μ := by
  simp only [regularTileThreshold, hy, ↓reduceIte]

lemma regularTileThreshold_of_notMem {P : TileParams d} {l : ℕ} {c y : Site d}
    {T : Site d → ℝ} (hy : y ∉ latticeCube c (l ^ P.B)) : regularTileThreshold P l c T y = T y := by
  simp only [regularTileThreshold, hy, ↓reduceIte]

/-- Scalar core of the final estimate: from `|u - v| ≤ 4 C R^{ex}`, `|v - γ| ≤ C ρ^{ex}` and
`0 < ρ ≤ K R` with `ex = 3/2 - d` and `K = 3 √d`, `|u - γ| ≤ C (1 + 4 K^{d - 3/2}) ρ^{ex}`. -/
private lemma abs_sub_le_tileGreenConstant (hd : 2 ≤ d) {Cg u v γ R ρ : ℝ} (hCg : 0 ≤ Cg)
    (hρ : 0 < ρ) (hρR : ρ ≤ 3 * Real.sqrt d * R)
    (huv : |u - v| ≤ 4 * Cg * R ^ (2 - (d : ℝ) - 1 / 2))
    (hvγ : |v - γ| ≤ Cg * ρ ^ (2 - (d : ℝ) - 1 / 2)) :
    |u - γ| ≤ tileGreenConstant d Cg * ρ ^ (2 - (d : ℝ) - 1 / 2) := by
  set ex : ℝ := 2 - (d : ℝ) - 1 / 2 with hex
  set K : ℝ := 3 * Real.sqrt d with hKdef
  have hK : 0 < K := by
    have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  have hex₀ : ex ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hratio : ρ / K ≤ R := by rw [div_le_iff₀ hK]; linarith
  have h₁ : R ^ ex ≤ (ρ / K) ^ ex := Real.rpow_le_rpow_of_nonpos (div_pos hρ hK) hratio hex₀
  have hKK : K ^ ((d : ℝ) - 3 / 2) * K ^ ex = 1 := by
    rw [← Real.rpow_add hK, show (d : ℝ) - 3 / 2 + ex = 0 by rw [hex]; ring, Real.rpow_zero]
  have hKpos : 0 < K ^ ex := Real.rpow_pos_of_pos hK _
  have h₂ : (ρ / K) ^ ex = K ^ ((d : ℝ) - 3 / 2) * ρ ^ ex := by
    rw [Real.div_rpow hρ.le hK.le, div_eq_iff hKpos.ne']
    linear_combination (-(ρ ^ ex)) * hKK
  have h₃ := abs_sub_le u v γ
  have h₄ : 4 * Cg * R ^ ex ≤ 4 * Cg * (K ^ ((d : ℝ) - 3 / 2) * ρ ^ ex) :=
    mul_le_mul_of_nonneg_left (h₁.trans_eq h₂) (by linarith)
  have h₅ : tileGreenConstant d Cg * ρ ^ ex =
      Cg * ρ ^ ex + 4 * Cg * (K ^ ((d : ℝ) - 3 / 2) * ρ ^ ex) := by
    rw [tileGreenConstant, ← hKdef]
    ring
  rw [h₅]
  linarith

/-- **`(dg)` on a regular tile.** Let `d ≥ 2`, `l, B ≥ 2`, `0 ≤ μ`, `2 μ ≤ B` and `C_g ≥ 0`. Let
`ω` be regular at the center `c` from the scale `l`, and let `g` be a normalized Green function of
`ω` satisfying `(dg)` with constant `C_g` beyond some thresholds `T`. Then `g` satisfies `(dg)`
with the constant `C_g (1 + 4 (3 √d)^{d - 3/2})` beyond the thresholds equal to `l^μ` at the
poles of the cube `Q_{l^B}(c)` and to `T` elsewhere. -/
theorem IsRegularTile.hasGreenAsymptotics (hd : 2 ≤ d) {P : TileParams d} {l : ℕ} {c : Site d}
    {ω : Config d} (hreg : IsRegularTile P l c ω) (hl : 2 ≤ l) (hB : 2 ≤ P.B) (hμ : 0 ≤ P.μ)
    (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d P.a ω g) {T : Site d → ℝ}
    (hT : HasGreenAsymptotics d P.a P.Cg ω g T) :
    HasGreenAsymptotics d P.a (tileGreenConstant d P.Cg) ω g (regularTileThreshold P l c T) := by
  intro y hyV x hxV hxy hTxy
  set ρ := dist (toEuclidean x) (toEuclidean y) with hρ
  by_cases hy : y ∉ latticeCube c (l ^ P.B)
  · rw [regularTileThreshold_of_notMem hy] at hTxy
    exact (hT y hyV x hxV hxy hTxy).trans (mul_le_mul_of_nonneg_right (le_tileGreenConstant hCg)
      (Real.rpow_nonneg dist_nonneg _))
  rw [not_not] at hy
  rw [regularTileThreshold_of_mem hy] at hTxy
  have hl₀ : 0 < l := by omega
  have hB₀ : 0 < P.B := by omega
  -- The completions and their Green functions.
  choose ω' hω'G hω'b hω'V using fun k => hreg.exists_goodCompletion hl₀ hB₀ k
  choose g' hg' using fun k => (hω'G k).1
  have hs : ∀ k, 2 ≤ 2 ^ k * l := fun k => hl.trans (Nat.le_mul_of_pos_left l (Nat.two_pow_pos k))
  have hcmp := abs_sub_le_of_completions (s := fun k => 2 ^ k * l) (N := l ^ P.B)
    (M := fun k y => P.M y (ω' k)) hd hs (fun k => (two_mul_two_pow_mul k l).symm)
    (by simp) hB hμ hμB hCg hg hT hω'b hω'V hg' (fun k => (hω'G k).2.1 (g' k) (hg' k))
    (fun k y hy => ((hω'G k).2.2.2 y hy).1) hy hyV
  -- The least level whose cube contains `x`.
  classical
  have hexj : ∃ j, x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B) := by
    obtain ⟨j, hj⟩ := exists_mem_latticeCube_pow x c (B := P.B) (s := fun k => 2 ^ k * l)
      (le_self_of_succ_eq_two_mul hs fun k => (two_mul_two_pow_mul k l).symm) hB₀
    exact ⟨j, latticeCube_mono (by omega) hj⟩
  set j := Nat.find hexj with hj
  have hxj : x ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B) := Nat.find_spec hexj
  have hlj : l ^ P.B ≤ (2 ^ j * l) ^ P.B :=
    Nat.pow_le_pow_left (Nat.le_mul_of_pos_left l (Nat.two_pow_pos j)) _
  have hS2 : (2 : ℝ) ≤ ((2 ^ j * l : ℕ) : ℝ) := by exact_mod_cast hs j
  have hρj : ((2 ^ j * l : ℕ) : ℝ) ^ P.μ ≤ ρ := by
    rcases Nat.eq_zero_or_eq_succ_pred j with h0 | hsucc
    · rw [h0, pow_zero, one_mul]
      exact hTxy
    · have hmin := Nat.find_min hexj (m := j - 1) (by omega)
      have h₁ := le_dist_of_notMem_latticeCube (Nat.pow_le_pow_left
        (Nat.le_mul_of_pos_left l (Nat.two_pow_pos (j - 1))) P.B) hy hmin
      have h₂ : ((2 ^ j * l : ℕ) : ℝ) = 2 * ((2 ^ (j - 1) * l : ℕ) : ℝ) := by
        rw [hsucc, ← two_mul_two_pow_mul]
        push_cast
        ring
      rw [h₂]
      refine (two_mul_rpow_le_pow (by exact_mod_cast hs (j - 1)) hμ hμB).trans ?_
      rw [← Nat.cast_pow]
      exact h₁
  have hρ₀ : 0 < ρ := (Real.rpow_pos_of_pos (by linarith) _).trans_le hρj
  have hup := dist_le_of_mem_latticeCube hlj hy hxj
  rw [Nat.cast_pow] at hup
  -- `(dg)` for the completion at the level `j`.
  have hyj : y ∈ latticeCube c (2 * (2 ^ j * l) ^ P.B) := latticeCube_mono (by omega) hy
  have hMj := ((hω'G j).2.2.2 y hyj).1
  have hdg := (hω'G j).2.1 (g' j) (hg' j) y ((hω'V j y hyj).2 hyV) x ((hω'V j x hxj).2 hxV) hxy
    (max_le (hMj.trans hρj) ((Real.one_le_rpow (by linarith) hμ).trans hρj))
  exact abs_sub_le_tileGreenConstant hd hCg hρ₀ hup (hcmp j hxj hxV) hdg

end SandpileBall
