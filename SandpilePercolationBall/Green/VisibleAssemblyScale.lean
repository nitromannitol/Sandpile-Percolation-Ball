import SandpilePercolationBall.Percolation.RegularTileScale

/-!
# Regular tiles: `(dg)` and good scales at all large scales

A regular tile of side `l` passes the tile tests at all the scales `2^j l`, so it is also regular
as a tile of side `l_j = 2^j l`. Using for each pole the least `j` such that the pole lies in the
cube `Q_{l_j^B}(c)`, and the threshold `l_j^μ` there, `(dg)` holds beyond these thresholds on the
whole space (`IsRegularTile.hasGreenAsymptotics_all`). The thresholds are at most `l_j^μ` on
`Q_{l_j^B}(c)`. Hence for every center `z ∈ Q_N(c)` with `2 N ≤ l^B` and every scale `s ≥ 10 l^μ`,
with no upper bound on `s`, there is a level `j` with `10 l_j^μ ≤ s` and `N + 10 s ≤ l_j^B`, and
the scale `s` is good at `z` (`IsRegularTile.isGoodScale_of_le`).

## Main definitions

* `regularTileThresholdAll P l c T`: the thresholds `l_j^μ` on `Q_{l_j^B}(c)` for the least `j`,
  and `T` elsewhere.

## Main statements

* `IsRegularTile.two_pow_mul_side`: a regular tile of side `l` is regular of side `2^j l`.
* `IsRegularTile.hasGreenAsymptotics_all`: `(dg)` beyond the thresholds `regularTileThresholdAll`.
* `IsRegularTile.isGoodScale_of_le`: good scales at all scales `s ≥ 10 l^μ`.
-/

namespace SandpileBall

variable {d : ℕ}

/-- A regular tile of side `l` is regular as a tile of side `2^j l`, for every `j`. -/
theorem IsRegularTile.two_pow_mul_side {P : TileParams d} {l : ℕ} {c : Site d} {ω : Config d}
    (hreg : IsRegularTile P l c ω) (j : ℕ) : IsRegularTile P (2 ^ j * l) c ω := by
  intro i
  have h : 2 ^ i * (2 ^ j * l) = 2 ^ (i + j) * l := by rw [pow_add, mul_assoc]
  rw [h]
  exact hreg (i + j)

open Classical in
/-- The thresholds `l_j^μ`, `l_j = 2^j l`, at the poles of the cube `Q_{l_j^B}(c)` for the least
such `j`, and `T` at the other poles. -/
noncomputable def regularTileThresholdAll (P : TileParams d) (l : ℕ) (c : Site d)
    (T : Site d → ℝ) (y : Site d) : ℝ :=
  if h : ∃ j : ℕ, y ∈ latticeCube c ((2 ^ j * l) ^ P.B) then
    ((2 ^ Nat.find h * l : ℕ) : ℝ) ^ P.μ else T y

/-- On the cube `Q_{l_j^B}(c)` the thresholds are at most `l_j^μ`. -/
private lemma regularTileThresholdAll_le {P : TileParams d} {l : ℕ} {c y : Site d}
    {T : Site d → ℝ} (hμ : 0 ≤ P.μ) {j : ℕ} (hy : y ∈ latticeCube c ((2 ^ j * l) ^ P.B)) :
    regularTileThresholdAll P l c T y ≤ ((2 ^ j * l : ℕ) : ℝ) ^ P.μ := by
  classical
  have h : ∃ j : ℕ, y ∈ latticeCube c ((2 ^ j * l) ^ P.B) := ⟨j, hy⟩
  simp only [regularTileThresholdAll, h, ↓reduceDIte]
  have hle : 2 ^ Nat.find h * l ≤ 2 ^ j * l :=
    Nat.mul_le_mul_right l (Nat.pow_le_pow_right two_pos (Nat.find_min' h hy))
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hμ

/-- **`(dg)` at all scales on a regular tile.** Let `d ≥ 2`, `l, B ≥ 2`, `0 ≤ μ`, `2 μ ≤ B` and
`C_g ≥ 0`. If `ω` is regular at the center `c` from the scale `l` and `g` is a normalized Green
function of `ω` satisfying `(dg)` with constant `C_g` beyond some thresholds `T`, then `g`
satisfies `(dg)` with the constant `C_g (1 + 4 (3 √d)^{d - 3/2})` beyond the thresholds
`regularTileThresholdAll`. -/
theorem IsRegularTile.hasGreenAsymptotics_all (hd : 2 ≤ d) {P : TileParams d} {l : ℕ}
    {c : Site d} {ω : Config d} (hreg : IsRegularTile P l c ω) (hl : 2 ≤ l) (hB : 2 ≤ P.B)
    (hμ : 0 ≤ P.μ) (hμB : 2 * P.μ ≤ P.B) (hCg : 0 ≤ P.Cg) {g : Site d → Site d → ℝ}
    (hg : IsNormalizedGreenFunction d P.a ω g) {T : Site d → ℝ}
    (hT : HasGreenAsymptotics d P.a P.Cg ω g T) :
    HasGreenAsymptotics d P.a (tileGreenConstant d P.Cg) ω g (regularTileThresholdAll P l c T) := by
  classical
  intro y hyV x hxV hxy hTy
  by_cases h : ∃ j : ℕ, y ∈ latticeCube c ((2 ^ j * l) ^ P.B)
  · have heq : regularTileThresholdAll P l c T y =
        regularTileThreshold P (2 ^ Nat.find h * l) c T y := by
      rw [regularTileThreshold_of_mem (Nat.find_spec h)]
      simp only [regularTileThresholdAll, h, ↓reduceDIte]
    rw [heq] at hTy
    have hl' : 2 ≤ 2 ^ Nat.find h * l :=
      hl.trans (Nat.le_mul_of_pos_left l (Nat.two_pow_pos _))
    exact (hreg.two_pow_mul_side (Nat.find h)).hasGreenAsymptotics hd hl' hB hμ hμB hCg hg hT
      y hyV x hxV hxy hTy
  · have hy₀ : y ∉ latticeCube c (l ^ P.B) := fun hy =>
      h ⟨0, by simpa only [pow_zero, one_mul] using hy⟩
    have heq : regularTileThresholdAll P l c T y = regularTileThreshold P l c T y := by
      rw [regularTileThreshold_of_notMem hy₀]
      simp only [regularTileThresholdAll, h, ↓reduceDIte]
    rw [heq] at hTy
    exact hreg.hasGreenAsymptotics hd hl hB hμ hμB hCg hg hT y hyV x hxV hxy hTy

/-- A site within distance `10 s` of a center `z` of `Q_N(c)` lies in `Q_M(c)` when
`N + 10 s ≤ M`. -/
private lemma mem_latticeCube_of_dist_le {c z y : Site d} {N M : ℕ} (hz : z ∈ latticeCube c N)
    {s : ℝ} (hNM : (N : ℝ) + 10 * s ≤ (M : ℝ))
    (hy : dist (toEuclidean y) (toEuclidean z) ≤ 10 * s) : y ∈ latticeCube c M := by
  intro i
  have h₁ := abs_sub_apply_le_dist y z i
  have h₂ : |((z i - c i : ℤ) : ℝ)| ≤ N := by exact_mod_cast hz i
  have h₃ := abs_sub_le (y i : ℝ) (z i) (c i)
  push_cast at h₂
  have h₄ : |(y i : ℝ) - c i| ≤ (M : ℝ) := by linarith
  exact_mod_cast h₄

/-- The scale arithmetic: for `2 N ≤ l^B` and `s ≥ 10 l^μ` there is a level `j` with
`10 l_j^μ ≤ s` and `N + 10 s ≤ l_j^B`, where `l_j = 2^j l`. -/
private lemma exists_level (l B N : ℕ) (μ s : ℝ) (hl : 400 ≤ l) (hB : 2 ≤ B)
    (hμB : 2 * μ ≤ B) (hN : 2 * N ≤ l ^ B) (hs : 10 * (l : ℝ) ^ μ ≤ s) :
    ∃ j : ℕ, 10 * ((2 ^ j * l : ℕ) : ℝ) ^ μ ≤ s ∧ (N : ℝ) + 10 * s ≤ ((2 ^ j * l : ℕ) : ℝ) ^ B := by
  by_cases h0 : (N : ℝ) + 10 * s ≤ (l : ℝ) ^ B
  · exact ⟨0, by simpa only [pow_zero, one_mul] using hs,
      by simpa only [pow_zero, one_mul] using h0⟩
  push Not at h0
  have hex : ∃ j : ℕ, (N : ℝ) + 10 * s ≤ ((2 ^ j * l : ℕ) : ℝ) ^ B := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) + 10 * s)
    refine ⟨n, ?_⟩
    have h₁ : n < 2 ^ n := Nat.lt_two_pow_self
    have h₂ : (n : ℝ) ≤ ((2 ^ n * l : ℕ) : ℝ) := by
      have : n ≤ 2 ^ n * l := (h₁.le).trans (Nat.le_mul_of_pos_right _ (by omega))
      exact_mod_cast this
    have h₃ : ((2 ^ n * l : ℕ) : ℝ) ≤ ((2 ^ n * l : ℕ) : ℝ) ^ B :=
      le_self_pow₀ (by exact_mod_cast Nat.mul_pos (Nat.two_pow_pos n) (by omega)) (by omega)
    linarith
  have hj₀ : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp only [pow_zero, one_mul] at this
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (m := k) (by omega)
  rw [hk] at hspec
  refine ⟨k + 1, ?_, hspec⟩
  push Not at hmin
  set x : ℝ := ((2 ^ (k + 1) * l : ℕ) : ℝ) with hx
  set y : ℝ := ((2 ^ k * l : ℕ) : ℝ) with hy
  have hxy : x = 2 * y := by rw [hx, hy]; push_cast; ring
  have hx1 : 1 ≤ x := by
    have : 1 ≤ 2 ^ (k + 1) * l := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    have h' : (1 : ℝ) ≤ ((2 ^ (k + 1) * l : ℕ) : ℝ) := by exact_mod_cast this
    exact h'
  have hlB : 2 * (N : ℝ) ≤ (l : ℝ) ^ B := by exact_mod_cast hN
  have hNs : (N : ℝ) < 10 * s := by linarith
  have hxB : x ^ B ≤ 2 ^ B * (20 * s) := by
    rw [hxy, mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h400 : (2 : ℝ) ^ B * 40000 ≤ (l : ℝ) ^ B := by
    have h₁ : (400 : ℝ) ^ B ≤ (l : ℝ) ^ B :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hl) B
    have h₂ : (200 : ℝ) ^ 2 ≤ 200 ^ B := pow_le_pow_right₀ (by norm_num) hB
    have h₃ : (400 : ℝ) ^ B = 2 ^ B * 200 ^ B := by rw [← mul_pow]; norm_num
    have h₄ : (0 : ℝ) < 2 ^ B := by positivity
    have h₅ : (2 : ℝ) ^ B * 40000 ≤ 2 ^ B * 200 ^ B :=
      mul_le_mul_of_nonneg_left (by linarith) h₄.le
    linarith
  have hs2 : 2000 * (2 : ℝ) ^ B ≤ s := by linarith
  -- compare squares
  have hsq : (x ^ μ) ^ 2 ≤ x ^ B := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_natCast x B]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hxμ : 0 ≤ x ^ μ := Real.rpow_nonneg (by linarith) _
  have hs0 : 0 ≤ s := by
    have : (0 : ℝ) < 2 ^ B := by positivity
    linarith
  by_contra hcon
  push Not at hcon
  have h₁ : s ^ 2 < (10 * x ^ μ) ^ 2 := pow_lt_pow_left₀ hcon hs0 (by norm_num)
  have h₂ : (10 * x ^ μ) ^ 2 ≤ 2000 * 2 ^ B * s := by
    rw [mul_pow]
    have h₃ := mul_le_mul_of_nonneg_left (hsq.trans hxB) (by norm_num : (0 : ℝ) ≤ 10 ^ 2)
    linarith
  have h₄ := mul_le_mul_of_nonneg_right hs2 hs0
  have h₅ : s ^ 2 = s * s := sq s
  linarith

/-- **Good scales at all large scales on a regular tile.** Let `ω` be regular at the center `c`
from the scale `l ≥ 400`, with `B ≥ 2`, `0 ≤ μ` and `2 μ ≤ B`. For every center `z` in a cube
`Q_N(c)` with `2 N ≤ l^B` and every scale `s ≥ 10 l^μ` (with no upper bound), the scale `s` is
good at `z` for the thresholds `regularTileThresholdAll P l c T`. -/
theorem IsRegularTile.isGoodScale_of_le {P : TileParams d} {l : ℕ} {c : Site d}
    {ω : Config d} (hreg : IsRegularTile P l c ω) (hl : 400 ≤ l) (hB : 2 ≤ P.B) (hμ : 0 ≤ P.μ)
    (hμB : 2 * P.μ ≤ P.B) (T : Site d → ℝ) {N : ℕ} (hN : 2 * N ≤ l ^ P.B) {z : Site d}
    (hz : z ∈ latticeCube c N) {s : ℝ} (hs : 10 * (l : ℝ) ^ P.μ ≤ s) :
    IsGoodScale ω P.θ P.C₀ (regularTileThresholdAll P l c T) z s := by
  obtain ⟨j, hj₁, hj₂⟩ := exists_level l P.B N P.μ s hl hB hμB hN hs
  have hlj : 0 < 2 ^ j * l := Nat.mul_pos (Nat.two_pow_pos j) (by omega)
  have hgood := (hreg.two_pow_mul_side j).isGoodScale hlj (by omega) T hz hj₁ hj₂
  refine ⟨hgood.1, fun y _ hy => ?_⟩
  have hmem : y ∈ latticeCube c ((2 ^ j * l) ^ P.B) :=
    mem_latticeCube_of_dist_le hz (by rw [Nat.cast_pow]; exact hj₂) hy
  have := regularTileThresholdAll_le (T := T) hμ hmem
  linarith

end SandpileBall
