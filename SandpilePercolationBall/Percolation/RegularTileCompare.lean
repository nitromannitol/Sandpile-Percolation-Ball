import SandpilePercolationBall.Percolation.RegularTileHarmonic

/-!
# Regular tiles: comparison of Green functions with those of the completions

Let `s_k ≥ 2` be scales with `s_{k+1} = 2 s_k`, and for every level `k` let `ω'_k` be a
configuration with the bonds of `ω` in `bondsNear c (4 s_k^B)` and the infinite cluster of `ω` on
the cube `Q_{2 s_k^B}(c)`, with a normalized Green function `g'_k` satisfying `(dg)` beyond
thresholds at most `s_k^μ` on `Q_{2 s_k^B}(c)`. Let `g` be a normalized Green function of `ω` with
`(dg)` beyond some thresholds `T`, and fix a pole `y` of the infinite cluster `V` of `ω` in a cube
`Q_N(c)` with `N ≤ s_0^B`. Write `ex = 3/2 - d`.

* On `V ∩ Q_{2 s_k^B}(c)` the Laplacians of `ω`, `ω'_k` and `ω'_{k+1}` agree, so `g(·, y)`,
  `g'_k(·, y)` and `g'_{k+1}(·, y)` all have Laplacian `δ_y` there.
* The open neighbours outside `Q_{2 s_k^B}(c)` of `V ∩ Q_{2 s_k^B}(c)` are at distance at least
  `s_k^B` from `y`. There `g'_k` and `g'_{k+1}` are within `C_g (s_k^B)^{ex}` of `Γ`, since their
  Green thresholds at `y` are at most `s_{k+1}^μ ≤ s_k^B`; so is `g` once `T(y) ≤ s_k^B`.
* By the maximum principle `|g'_{k+1} - g'_k| ≤ e_k = 2 C_g (s_k^B)^{ex}` on `V ∩ Q_{2 s_k^B}(c)`,
  and `|g - g'_k| ≤ e_k` there for `k` large. Since `e_{k+1} ≤ e_k / 2`, telescoping gives
  `|g - g'_j| ≤ 2 e_j` on `V ∩ Q_{2 s_j^B}(c)` for every `j`.

Only differences of normalized Green functions enter, so the argument also works for `d = 2`.

## Main statements

* `le_dist_of_notMem_latticeCube`, `dist_le_of_mem_latticeCube`: distances between cubes.
* `abs_sub_le_of_completions`: the comparison with the completions.
-/

namespace SandpileBall

variable {d : ℕ}

/-! ### Distances between cubes -/

/-- A site outside the cube of size `2 R` is at distance at least `R` from every site of the
concentric cube of size `N ≤ R`. -/
lemma le_dist_of_notMem_latticeCube {c w y : Site d} {N R : ℕ} (hNR : N ≤ R)
    (hy : y ∈ latticeCube c N) (hw : w ∉ latticeCube c (2 * R)) :
    (R : ℝ) ≤ dist (toEuclidean w) (toEuclidean y) := by
  simp only [latticeCube, Set.mem_ofPred_eq, not_forall, not_le] at hw
  obtain ⟨i, hi⟩ := hw
  have h₁ := abs_sub_abs_le_abs_sub (w i - c i) (y i - c i)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := hy i
  have h₃ : (N : ℤ) ≤ R := by exact_mod_cast hNR
  push_cast at hi
  have h₄ : (R : ℤ) ≤ |w i - y i| := by linarith
  have h₅ : (R : ℝ) ≤ |(w i : ℝ) - y i| := by exact_mod_cast h₄
  exact h₅.trans (abs_sub_apply_le_dist w y i)

/-- A site of the cube of size `2 R` is at distance at most `3 √d R` from every site of the
concentric cube of size `N ≤ R`. -/
lemma dist_le_of_mem_latticeCube {c x y : Site d} {N R : ℕ} (hNR : N ≤ R)
    (hy : y ∈ latticeCube c N) (hx : x ∈ latticeCube c (2 * R)) :
    dist (toEuclidean x) (toEuclidean y) ≤ 3 * Real.sqrt d * R := by
  have hxy : x ∈ latticeCube y (3 * R) := fun i => by
    have h₁ := abs_sub_le (x i) (c i) (y i)
    have h₂ := hx i
    have h₃ := hy i
    rw [abs_sub_comm (c i)] at h₁
    have h₄ : (N : ℤ) ≤ R := by exact_mod_cast hNR
    push_cast at h₂ ⊢
    linarith
  refine (dist_toEuclidean_le_of_mem_latticeCube hxy).trans_eq ?_
  push_cast
  ring

/-- Scales `s_k ≥ 2` with `s_{k+1} = 2 s_k` satisfy `k ≤ s_k`. -/
lemma le_self_of_succ_eq_two_mul {s : ℕ → ℕ} (hs : ∀ k, 2 ≤ s k)
    (hsucc : ∀ k, s (k + 1) = 2 * s k) (k : ℕ) : k ≤ s k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [hsucc]; linarith [hs k]

/-- Every site lies in the cube of size `s_j^B` for some `j`, when `k ≤ s_k` and `B > 0`. -/
lemma exists_mem_latticeCube_pow (x c : Site d) {s : ℕ → ℕ} (hs : ∀ k, k ≤ s k) {B : ℕ}
    (hB : 0 < B) : ∃ j, x ∈ latticeCube c (s j ^ B) := by
  set N := (∑ k, |x k - c k|).toNat
  refine ⟨N, fun i => ?_⟩
  have h₁ : |x i - c i| ≤ ∑ k, |x k - c k| :=
    Finset.single_le_sum (fun k _ => abs_nonneg (x k - c k)) (Finset.mem_univ i)
  have h₂ := Int.self_le_toNat (∑ k, |x k - c k|)
  have h₃ : N ≤ s N ^ B := (hs N).trans (Nat.le_self_pow hB.ne' _)
  have h₄ : (N : ℤ) ≤ ((s N ^ B : ℕ) : ℤ) := by exact_mod_cast h₃
  linarith

/-! ### Comparison with the completions -/

/-- **Comparison with the completions.** Let `B ≥ 2`, `0 ≤ μ`, `2 μ ≤ B`, `C_g ≥ 0`, and let
`s_k ≥ 2` be scales with `s_{k+1} = 2 s_k`. Let `g` be a normalized Green function of `ω` with
`(dg)` (constant `C_g`) beyond some thresholds `T`. For every `k` let `ω'_k` have the bonds of `ω`
in `bondsNear c (4 s_k^B)` and the infinite cluster of `ω` on the cube `Q_{2 s_k^B}(c)`, and let
`g'_k` be a normalized Green function of `ω'_k` with `(dg)` (constant `C_g`) beyond the thresholds
`max (M_k(y), 1)`, where `M_k ≤ s_k^μ` on `Q_{2 s_k^B}(c)`. Then for every pole `y` of the infinite
cluster in the cube `Q_N(c)`, `N ≤ s_0^B`, every level `j` and every site `x` of the infinite
cluster in `Q_{2 s_j^B}(c)`, `|g(x, y) - g'_j(x, y)| ≤ 4 C_g (s_j^B)^{3/2 - d}`. -/
theorem abs_sub_le_of_completions (hd : 2 ≤ d) {a Cg μ : ℝ} {B N : ℕ} {s : ℕ → ℕ}
    (hs : ∀ k, 2 ≤ s k) (hsucc : ∀ k, s (k + 1) = 2 * s k) (hN : N ≤ s 0 ^ B) (hB : 2 ≤ B)
    (hμ : 0 ≤ μ) (hμB : 2 * μ ≤ B) (hCg : 0 ≤ Cg) {ω : Config d} {c : Site d}
    {g : Site d → Site d → ℝ} {T : Site d → ℝ} (hg : IsNormalizedGreenFunction d a ω g)
    (hT : HasGreenAsymptotics d a Cg ω g T) {ω' : ℕ → Config d}
    {g' : ℕ → Site d → Site d → ℝ} {M : ℕ → Site d → ℝ}
    (hb : ∀ k, ∀ b ∈ bondsNear c ((4 * s k ^ B : ℕ) : ℝ), ω' k b = ω b)
    (hV : ∀ k, ∀ x ∈ latticeCube c (2 * s k ^ B),
      (x ∈ infiniteCluster (ω' k) ↔ x ∈ infiniteCluster ω))
    (hg' : ∀ k, IsNormalizedGreenFunction d a (ω' k) (g' k))
    (hT' : ∀ k, HasGreenAsymptotics d a Cg (ω' k) (g' k) fun y => max (M k y) 1)
    (hM : ∀ k, ∀ y ∈ latticeCube c (2 * s k ^ B), M k y ≤ (s k : ℝ) ^ μ)
    {y : Site d} (hy : y ∈ latticeCube c N) (hyV : y ∈ infiniteCluster ω) (j : ℕ)
    {x : Site d} (hx : x ∈ latticeCube c (2 * s j ^ B)) (hxV : x ∈ infiniteCluster ω) :
    |g x y - g' j x y| ≤ 4 * Cg * ((s j : ℝ) ^ B) ^ (2 - (d : ℝ) - 1 / 2) := by
  set ex : ℝ := 2 - (d : ℝ) - 1 / 2 with hex
  have hex₀ : ex ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set e : ℕ → ℝ := fun k => 2 * Cg * ((s k : ℝ) ^ B) ^ ex with he
  -- Facts on the scales.
  have hmono : Monotone s := monotone_nat_of_le_succ fun k => by rw [hsucc]; omega
  have hS2 : ∀ k, (2 : ℝ) ≤ s k := fun k => by exact_mod_cast hs k
  have hSB : ∀ k, 0 < (s k : ℝ) ^ B := fun k => pow_pos (by linarith [hS2 k]) B
  have hSB1 : ∀ k, 1 ≤ (s k : ℝ) ^ B := fun k => one_le_pow₀ (by linarith [hS2 k])
  have hsB1 : ∀ k, 1 ≤ s k ^ B := fun k => Nat.one_le_pow _ _ (by linarith [hs k])
  have hNk : ∀ k, N ≤ s k ^ B := fun k => hN.trans (Nat.pow_le_pow_left (hmono (Nat.zero_le k)) B)
  have hcube : ∀ k m, k ≤ m → latticeCube c (2 * s k ^ B) ⊆ latticeCube c (2 * s m ^ B) :=
    fun k m hkm => latticeCube_mono (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hmono hkm) B))
  have hyk : ∀ k, y ∈ latticeCube c (2 * s k ^ B) := fun k =>
    latticeCube_mono (by have := hNk k; omega) hy
  have hyV' : ∀ k, y ∈ infiniteCluster (ω' k) := fun k => (hV k y (hyk k)).2 hyV
  -- The bonds near the cube of level `k` are those of `ω'_m` for every `m ≥ k`.
  have hbk : ∀ k m, k ≤ m → ∀ b ∈ bondsNear c ((2 * s k ^ B + 1 : ℕ) : ℝ), ω' m b = ω b := by
    intro k m hkm b hbn
    have h₁ := Nat.pow_le_pow_left (hmono hkm) B
    have h₂ := hsB1 k
    exact hb m b (bondsNear_mono (by exact_mod_cast (by omega : 2 * s k ^ B + 1 ≤ 4 * s m ^ B))
      hbn)
  -- The Laplacians at the sites of the cube of level `k`.
  have hlap : ∀ k m, k ≤ m → ∀ z ∈ latticeCube c (2 * s k ^ B), z ∈ infiniteCluster ω →
      laplacian ω (fun w => g' m w y) z = if z = y then 1 else 0 := by
    intro k m hkm z hz hzV
    rw [← laplacian_eq_of_forall_bondsNear hz (hbk k m hkm)]
    exact (hg' m y (hyV' m)).1 z ((hV m z (hcube k m hkm hz)).2 hzV)
  -- `(dg)` at the exit sites of the cube of level `k`.
  have hexit : ∀ k, ∀ z ∈ latticeCube c (2 * s k ^ B), ∀ w, w ∉ latticeCube c (2 * s k ^ B) →
      (s k : ℝ) ^ B ≤ dist (toEuclidean w) (toEuclidean y) ∧ w ≠ y := by
    intro k z _ w hw
    have h₁ := le_dist_of_notMem_latticeCube (hNk k) hy hw
    rw [Nat.cast_pow] at h₁
    refine ⟨h₁, ?_⟩
    rintro rfl
    rw [dist_self] at h₁
    linarith [hSB k]
  have hdg' : ∀ k m, k ≤ m → m ≤ k + 1 → ∀ z ∈ latticeCube c (2 * s k ^ B),
      z ∈ infiniteCluster ω → ∀ w, OpenAdj ω z w → w ∉ latticeCube c (2 * s k ^ B) →
      |g' m w y - fundamentalSolution d a (dist (toEuclidean w) (toEuclidean y))| ≤
        Cg * ((s k : ℝ) ^ B) ^ ex := by
    intro k m hkm hmk z hz hzV w hzw hw
    obtain ⟨hdist, hwy⟩ := hexit k z hz w hw
    have hwV : w ∈ infiniteCluster (ω' m) :=
      mem_infiniteCluster_of_openAdj ((hV m z (hcube k m hkm hz)).2 hzV)
        (openAdj_of_forall_bondsNear hz (hbk k m hkm) hzw)
    have hMm : M m y ≤ (s k : ℝ) ^ B := by
      refine (hM m y (hyk m)).trans ?_
      rcases Nat.lt_or_ge m (k + 1) with h | h
      · obtain rfl : m = k := by omega
        exact rpow_le_pow_of_two_le (hS2 m) hμ hμB
      · obtain rfl : m = k + 1 := by omega
        rw [hsucc, Nat.cast_mul, Nat.cast_two]
        exact two_mul_rpow_le_pow (hS2 k) hμ hμB
    refine (hT' m y (hyV' m) w hwV hwy
      (max_le (hMm.trans hdist) ((hSB1 k).trans hdist))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hSB k) hdist hex₀) hCg
  -- The maximum principle on the cubes.
  have hE : ∀ k, ∀ z ∈ latticeCube c (2 * s k ^ B), z ∈ infiniteCluster ω →
      |g' (k + 1) z y - g' k z y| ≤ e k := by
    intro k z hz hzV
    refine abs_le_of_laplacian_eq_zero_latticeCube (h := fun w => g' (k + 1) w y - g' k w y)
      (fun z hz hzV => ?_) (fun z hz hzV w hzw hw => ?_) hz hzV
    · rw [laplacian_sub_apply, hlap k (k + 1) (by omega) z hz hzV, hlap k k le_rfl z hz hzV,
        sub_self]
    · have h₁ := hdg' k (k + 1) (by omega) le_rfl z hz hzV w hzw hw
      have h₂ := hdg' k k le_rfl (by omega) z hz hzV w hzw hw
      have h₃ := abs_sub_le (g' (k + 1) w y)
        (fundamentalSolution d a (dist (toEuclidean w) (toEuclidean y))) (g' k w y)
      rw [abs_sub_comm (fundamentalSolution d a _)] at h₃
      simp only [he]
      linarith
  have hD : ∀ k, T y ≤ (s k : ℝ) ^ B → ∀ z ∈ latticeCube c (2 * s k ^ B),
      z ∈ infiniteCluster ω → |g z y - g' k z y| ≤ e k := by
    intro k hTk z hz hzV
    refine abs_le_of_laplacian_eq_zero_latticeCube (h := fun w => g w y - g' k w y)
      (fun z hz hzV => ?_) (fun z hz hzV w hzw hw => ?_) hz hzV
    · rw [laplacian_sub_apply, (hg y hyV).1 z hzV, hlap k k le_rfl z hz hzV, sub_self]
    · obtain ⟨hdist, hwy⟩ := hexit k z hz w hw
      have h₁ := (hT y hyV w (mem_infiniteCluster_of_openAdj hzV hzw) hwy
        (hTk.trans hdist)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hSB k) hdist hex₀) hCg)
      have h₂ := hdg' k k le_rfl (by omega) z hz hzV w hzw hw
      have h₃ := abs_sub_le (g w y)
        (fundamentalSolution d a (dist (toEuclidean w) (toEuclidean y))) (g' k w y)
      rw [abs_sub_comm (fundamentalSolution d a _)] at h₃
      simp only [he]
      linarith
  -- Telescoping.
  have he₀ : ∀ k, 0 ≤ e k := fun k => by
    simp only [he]
    exact mul_nonneg (by linarith) (Real.rpow_nonneg (hSB k).le _)
  have he₂ : ∀ k, 2 * e (k + 1) ≤ e k := fun k => by
    have h₁ := rpow_two_pow_mul_le_half hd hB (hSB k)
    have h₂ : ((s (k + 1) : ℕ) : ℝ) ^ B = (2 : ℝ) ^ B * (s k : ℝ) ^ B := by
      rw [hsucc, Nat.cast_mul, Nat.cast_two, mul_pow]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : (0 : ℝ) ≤ 4 * Cg)
    simp only [he, h₂]
    linarith
  have hsk := le_self_of_succ_eq_two_mul hs hsucc
  obtain ⟨n, hn⟩ : ∃ n, T y ≤ (s (j + n) : ℝ) ^ B := by
    refine ⟨⌈T y⌉₊, (Nat.le_ceil _).trans ?_⟩
    have h₁ : ⌈T y⌉₊ ≤ s (j + ⌈T y⌉₊) ^ B :=
      ((hsk _).trans' (by omega)).trans (Nat.le_self_pow (by omega) _)
    exact_mod_cast h₁
  have hxk : ∀ k, j ≤ k → x ∈ latticeCube c (2 * s k ^ B) := fun k hk => hcube j k hk hx
  have key := abs_le_two_mul_of_telescope (D := fun k => g x y - g' k x y)
    (E := fun k => g' (k + 1) x y - g' k x y) (j := j) (fun k _ => by ring)
    (fun k hk => hE k x (hxk k hk) hxV) he₀ he₂ (n := n) (hD (j + n) hn x (hxk _ (by omega)) hxV)
  simp only [he] at key
  linarith

end SandpileBall
