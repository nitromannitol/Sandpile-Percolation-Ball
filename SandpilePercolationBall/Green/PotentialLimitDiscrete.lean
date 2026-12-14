import SandpilePercolationBall.Green.PotentialLimitKernel
import SandpilePercolationBall.Green.PotentialLimitLattice

/-!
# Green sums of bounded charges at one scale

Let `g` be the normalized Green function of the infinite cluster `V` with the bound `(dg)` beyond
the thresholds `T`, and let `g_l = shiftedGreen d a l g` be the Green function at scale `l`. For
a charge `f` bounded by `M`, carried by sites `y ∈ V` with `|y - z| ≤ K₀ l` and `T(y) ≤ t`, and an
observation site `x ∈ V`, we compare the scaled Green sum `l^{-2} ∑_y g_l(x, y) f(y)` with the
Riemann sum `l^{-d} ∑_y f(y) Γ_ε((x - y) / l)` of the kernel `Γ_ε(Z) = Γ(max(|Z|, ε))` truncated
at scaled radius `ε` (`truncatedFundamentalSolution`).

By the scaling identity `l^{-2} (Γ(r) + 1_{d=2} log l / (2π a)) = l^{-d} Γ(r / l)`, the
difference at a site `y` at distance `r = |x - y|` is bounded as follows.

* `r ≥ ε l` (far): `l^{-2} |g(x, y) - Γ(r)| ≤ l^{-2} |C| (ε l)^{3/2-d}` by `(dg)`. Summed over the
  `O(l^d)` sites of the charge this is `O(l^{-1/2})`.
* `t < r < ε l` (middle): `l^{-d} |Γ(r/l)| + l^{-2} |C| r^{3/2-d} ≤ (A + |C|) l^{-3/2} r^{3/2-d}`,
  plus `l^{-d} |Γ(ε)|`. By the dyadic shell bound the sum is `O(ε^{3/2})`.
* `r ≤ t` (near the pole): `l^{-2} (|g(x, y)| + |log l| / (2π a)) ≤ l^{-2} (C' (1 + t)^d + ...)`
  by the bound on `g` in the threshold ball (`exists_abs_le_of_hasGreenAsymptotics`), at no more
  than `(2t + 3)^d` sites.

## Main statements

* `exists_abs_sum_shiftedGreen_sub_le`: the resulting estimate, with constants depending only on
  `d`, `a` and the constant `C` of `(dg)`.
* `abs_inv_pow_mul_finsum_sub_le`: the total variation bound `l^{-d} ∑ |f| ≤ M (2K₀ + 3)^d`, in
  the form used to compare two Riemann sums of the same charge.
-/

open Filter Topology Real

namespace SandpileBall

variable {d : ℕ} {a : ℝ}

/-! ### Scalar estimates -/

/-- `l^{-d} (r / l)^{3/2-d} = l^{-3/2} r^{3/2-d}`. -/
private lemma inv_pow_mul_rpow_eq {L r : ℝ} (hL : 0 < L) (hr : 0 ≤ r) :
    L⁻¹ ^ d * (L⁻¹ * r) ^ ((3 / 2 : ℝ) - d) = L⁻¹ ^ (3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d) := by
  rw [mul_rpow (inv_nonneg.2 hL.le) hr, ← mul_assoc, ← rpow_natCast,
    ← rpow_add (inv_pos.2 hL), add_sub_cancel]

/-- `l^{-2} ≤ l^{-3/2}` for `l ≥ 1`. -/
private lemma inv_pow_two_le_rpow {L : ℝ} (hL : 1 ≤ L) : L⁻¹ ^ 2 ≤ L⁻¹ ^ (3 / 2 : ℝ) := by
  have h := rpow_le_rpow_of_exponent_ge (inv_pos.2 (zero_lt_one.trans_le hL))
    (inv_le_one_of_one_le₀ hL) (by norm_num : (3 / 2 : ℝ) ≤ 2)
  rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast] at h

/-- The error at one site, split into the far, middle and near ranges. Here `G = g(x, y)`,
`r = |x - y|`, and `sh` is the shift `1_{d=2} log l / (2π a)`. -/
private lemma abs_sub_le_of_ranges {L t ε r G C A B₀ : ℝ} (hL : 1 ≤ L) (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (ht : 1 ≤ t) (htε : t ≤ ε * L) (hr : 0 ≤ r) (hA₀ : 0 ≤ A)
    (hA : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → |fundamentalSolution d a ρ| ≤ A * ρ ^ ((3 / 2 : ℝ) - d))
    (hd : 2 ≤ d)
    (hfar : t < r → |G - fundamentalSolution d a r| ≤ C * r ^ ((3 / 2 : ℝ) - d))
    (hnear : r ≤ t → |G| ≤ B₀) :
    |L⁻¹ ^ 2 * (G + if d = 2 then log L / (2 * π * a) else 0) -
        L⁻¹ ^ d * fundamentalSolution d a (max (L⁻¹ * r) ε)| ≤
      L⁻¹ ^ 2 * |C| * (ε * L) ^ ((3 / 2 : ℝ) - d) +
      (if 1 ≤ r ∧ r ≤ ε * L then
        (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * r ^ ((3 / 2 : ℝ) - d) else 0) +
      (if r ≤ ε * L then L⁻¹ ^ d * |fundamentalSolution d a ε| else 0) +
      (if r ≤ t then
        L⁻¹ ^ 2 * (B₀ + |if d = 2 then log L / (2 * π * a) else 0|) else 0) := by
  set sh : ℝ := if d = 2 then log L / (2 * π * a) else 0 with hsh
  set β : ℝ := (3 / 2 : ℝ) - d with hβ
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hLi : 0 < L⁻¹ := inv_pos.2 hL₀
  have hβ₀ : β ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb₁ : 0 ≤ L⁻¹ ^ 2 * |C| * (ε * L) ^ β := by positivity
  have hb₂ : 0 ≤ if 1 ≤ r ∧ r ≤ ε * L then (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * r ^ β else 0 := by
    split_ifs <;> positivity
  have hb₃ : 0 ≤ if r ≤ ε * L then L⁻¹ ^ d * |fundamentalSolution d a ε| else 0 := by
    split_ifs <;> positivity
  have hscale : 0 < r → L⁻¹ ^ 2 * (fundamentalSolution d a r + sh) =
      L⁻¹ ^ d * fundamentalSolution d a (L⁻¹ * r) := fun hr₀ =>
    (inv_pow_mul_fundamentalSolution_inv_mul hL₀ hr₀).symm
  rcases le_or_gt r t with hrt | hrt
  · -- near the pole
    have hB₀ : 0 ≤ B₀ := (abs_nonneg _).trans (hnear hrt)
    have hmax : max (L⁻¹ * r) ε = ε := max_eq_right ((inv_mul_le_iff₀ hL₀).2 (by linarith))
    simp only [hmax, hrt.trans htε, hrt, ↓reduceIte] at hb₂ ⊢
    have h₁ : |L⁻¹ ^ 2 * (G + sh)| ≤ L⁻¹ ^ 2 * (B₀ + |sh|) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by linarith [hnear hrt]))
        (by positivity)
    have h₂ : |L⁻¹ ^ d * fundamentalSolution d a ε| = L⁻¹ ^ d * |fundamentalSolution d a ε| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ d)]
    have h₃ := abs_sub (L⁻¹ ^ 2 * (G + sh)) (L⁻¹ ^ d * fundamentalSolution d a ε)
    linarith
  have hr₀ : 0 < r := by linarith
  have hfar' : L⁻¹ ^ 2 * |G - fundamentalSolution d a r| ≤ L⁻¹ ^ 2 * (|C| * r ^ β) :=
    mul_le_mul_of_nonneg_left ((hfar hrt).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity))) (by positivity)
  have hsplit : L⁻¹ ^ 2 * (G + sh) = L⁻¹ ^ d * fundamentalSolution d a (L⁻¹ * r) +
      L⁻¹ ^ 2 * (G - fundamentalSolution d a r) := by
    rw [← hscale hr₀]
    ring
  have habs₂ : |L⁻¹ ^ 2 * (G - fundamentalSolution d a r)| =
      L⁻¹ ^ 2 * |G - fundamentalSolution d a r| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ 2)]
  have hb₄ : 0 ≤ if r ≤ t then L⁻¹ ^ 2 * (B₀ + |sh|) else 0 := by
    simp only [not_le.2 hrt, ↓reduceIte, le_refl]
  rcases le_or_gt r (ε * L) with hrε | hrε
  · -- the middle range
    have hρ₁ : L⁻¹ * r ≤ ε := (inv_mul_le_iff₀ hL₀).2 (by linarith)
    have hmax : max (L⁻¹ * r) ε = ε := max_eq_right hρ₁
    have h1r : 1 ≤ r := by linarith
    simp only [hmax, h1r, hrε, and_self, ↓reduceIte]
    simp only [not_le.2 hrt, ↓reduceIte] at hb₄ ⊢
    have hΓ : |L⁻¹ ^ d * fundamentalSolution d a (L⁻¹ * r)| ≤
        A * (L⁻¹ ^ (3 / 2 : ℝ) * r ^ β) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ d), ← inv_pow_mul_rpow_eq hL₀ hr,
        mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA _ (by positivity) (hρ₁.trans hε₁)) (by positivity)
    have hC : L⁻¹ ^ 2 * (|C| * r ^ β) ≤ |C| * (L⁻¹ ^ (3 / 2 : ℝ) * r ^ β) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (inv_pow_two_le_rpow hL)
        (by positivity)) (abs_nonneg C)
    have h₂ : |L⁻¹ ^ d * fundamentalSolution d a ε| = L⁻¹ ^ d * |fundamentalSolution d a ε| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ d)]
    rw [hsplit]
    have h₃ := abs_sub (L⁻¹ ^ d * fundamentalSolution d a (L⁻¹ * r) +
      L⁻¹ ^ 2 * (G - fundamentalSolution d a r)) (L⁻¹ ^ d * fundamentalSolution d a ε)
    have h₄ := abs_add_le (L⁻¹ ^ d * fundamentalSolution d a (L⁻¹ * r))
      (L⁻¹ ^ 2 * (G - fundamentalSolution d a r))
    have h₅ : (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * r ^ β =
        A * (L⁻¹ ^ (3 / 2 : ℝ) * r ^ β) + |C| * (L⁻¹ ^ (3 / 2 : ℝ) * r ^ β) := by ring
    linarith
  · -- the far range
    have hρ : ε ≤ L⁻¹ * r := ((lt_inv_mul_iff₀ hL₀).2 (by linarith)).le
    rw [max_eq_left hρ, ← hscale hr₀,
      show L⁻¹ ^ 2 * (G + sh) - L⁻¹ ^ 2 * (fundamentalSolution d a r + sh) =
        L⁻¹ ^ 2 * (G - fundamentalSolution d a r) by ring, habs₂]
    have hpow : r ^ β ≤ (ε * L) ^ β := rpow_le_rpow_of_nonpos (by positivity) hrε.le hβ₀
    have h₁ : L⁻¹ ^ 2 * (|C| * r ^ β) ≤ L⁻¹ ^ 2 * |C| * (ε * L) ^ β := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    linarith

/-- `(2εl + 3)^d l^{-d} |Γ(ε)| ≤ 3^d A ε^{3/2}` when `3 ≤ ε l` and `|Γ(ε)| ≤ A ε^{3/2-d}`. -/
private lemma pow_mul_inv_pow_mul_le {L ε A Γε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hεL : 3 ≤ ε * L) (hΓ : |Γε| ≤ A * ε ^ ((3 / 2 : ℝ) - d)) :
    (2 * (ε * L) + 3) ^ d * (L⁻¹ ^ d * |Γε|) ≤ 3 ^ d * A * ε ^ (3 / 2 : ℝ) := by
  have h₁ : (2 * (ε * L) + 3) ^ d * L⁻¹ ^ d ≤ (3 * ε) ^ d := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [add_mul, mul_assoc, mul_assoc, mul_inv_cancel₀ hL.ne', mul_one]
    have : 3 * L⁻¹ ≤ ε := by
      rw [← div_eq_mul_inv, div_le_iff₀ hL]
      linarith
    linarith
  have h₂ : (3 * ε) ^ d * (A * ε ^ ((3 / 2 : ℝ) - d)) = 3 ^ d * A * ε ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← rpow_natCast ε d, mul_assoc, mul_left_comm (ε ^ (d : ℝ)), ← rpow_add hε,
      add_sub_cancel]
    ring
  calc (2 * (ε * L) + 3) ^ d * (L⁻¹ ^ d * |Γε|) = (2 * (ε * L) + 3) ^ d * L⁻¹ ^ d * |Γε| := by
        ring
    _ ≤ (3 * ε) ^ d * (A * ε ^ ((3 / 2 : ℝ) - d)) :=
        mul_le_mul h₁ hΓ (abs_nonneg _) (by positivity)
    _ = 3 ^ d * A * ε ^ (3 / 2 : ℝ) := h₂

/-- `l^{-3/2} (ε l)^{3/2} = ε^{3/2}`. -/
private lemma inv_rpow_mul_rpow_eq {L ε : ℝ} (hL : 0 < L) (hε : 0 ≤ ε) :
    L⁻¹ ^ (3 / 2 : ℝ) * (ε * L) ^ (3 / 2 : ℝ) = ε ^ (3 / 2 : ℝ) := by
  rw [← mul_rpow (inv_nonneg.2 hL.le) (by positivity), mul_comm ε L, ← mul_assoc,
    inv_mul_cancel₀ hL.ne', one_mul]

/-! ### Finite sums over the charge -/

/-- The number of sites within distance `K₀ l` of a site, divided by `l^d`, is at most
`(2K₀ + 3)^d` for `l ≥ 1`. -/
lemma inv_pow_mul_card_le {L K₀ : ℝ} (hL : 1 ≤ L) (hK₀ : 0 ≤ K₀) (z : Site d)
    {s : Finset (Site d)} (hs : ∀ y ∈ s, dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L) :
    L⁻¹ ^ d * s.card ≤ (2 * K₀ + 3) ^ d := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hcard := card_le_of_forall_dist_le z (by positivity : 0 ≤ K₀ * L)
    (s := s) fun y hy => (dist_comm _ _).trans_le (hs y hy)
  calc L⁻¹ ^ d * s.card ≤ L⁻¹ ^ d * (2 * (K₀ * L) + 3) ^ d :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (2 * K₀ + 3 * L⁻¹) ^ d := by
        rw [← mul_pow]
        congr 1
        field_simp
    _ ≤ (2 * K₀ + 3) ^ d := by
        refine pow_le_pow_left₀ (by positivity) ?_ d
        have := inv_le_one_of_one_le₀ hL
        linarith

/-- **Total variation of a scaled charge.** If `|f| ≤ M` and `f` is carried by sites within
distance `K₀ l` of `z`, with `l ≥ 1`, and `|u₁ - u₂| ≤ δ` on the support of `f`, then
`|l^{-d} ∑ f u₁ - l^{-d} ∑ f u₂| ≤ M (2K₀ + 3)^d δ`. -/
theorem abs_inv_pow_mul_finsum_sub_le {L K₀ M δ : ℝ} (hL : 1 ≤ L) (hK₀ : 0 ≤ K₀) (hδ : 0 ≤ δ)
    {z : Site d} {f u₁ u₂ : Site d → ℝ} (hfM : ∀ y, |f y| ≤ M)
    (hf : ∀ y, f y ≠ 0 → dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L)
    (hu : ∀ y, f y ≠ 0 → |u₁ y - u₂ y| ≤ δ) :
    |L⁻¹ ^ d * ∑ᶠ y, f y * u₁ y - L⁻¹ ^ d * ∑ᶠ y, f y * u₂ y| ≤ M * (2 * K₀ + 3) ^ d * δ := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  set S := (finite_setOf_dist_le z (K₀ * L)).toFinset
  have hS : ∀ y, f y ≠ 0 → y ∈ S := fun y hy => (Set.Finite.mem_toFinset _).2 (hf y hy)
  have hsupp : ∀ u : Site d → ℝ, Function.support (fun y => f y * u y) ⊆ (S : Set (Site d)) :=
    fun u y hy => hS y (left_ne_zero_of_mul hy)
  rw [finsum_eq_sum_of_support_subset _ (hsupp u₁), finsum_eq_sum_of_support_subset _ (hsupp u₂),
    ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < L⁻¹ ^ d)]
  have hterm : ∀ y ∈ S, |f y * u₁ y - f y * u₂ y| ≤ M * δ := by
    intro y _
    by_cases hy : f y = 0
    · simp only [hy, zero_mul, sub_self, abs_zero]
      positivity
    · rw [← mul_sub, abs_mul]
      exact mul_le_mul (hfM y) (hu y hy) (abs_nonneg _) hM
  have hcard := inv_pow_mul_card_le hL hK₀ z (s := S) fun y hy =>
    (finite_setOf_dist_le z (K₀ * L)).mem_toFinset.1 hy
  calc L⁻¹ ^ d * |∑ y ∈ S, (f y * u₁ y - f y * u₂ y)|
      ≤ L⁻¹ ^ d * (S.card * (M * δ)) := by
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
          (by positivity)
        simpa using Finset.sum_le_sum hterm
    _ = (L⁻¹ ^ d * S.card) * (M * δ) := by ring
    _ ≤ (2 * K₀ + 3) ^ d * (M * δ) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * (2 * K₀ + 3) ^ d * δ := by ring

/-! ### The single-scale estimate -/

/-- **Green sums of bounded charges at one scale.** In dimension `d ≥ 2` with `a > 0`, there are
constants `C', B ≥ 0` depending only on `d`, `a` and `C` such that the following holds. Let `g` be
the normalized Green function of the infinite cluster `V` satisfying `(dg)` with constant `C`
beyond the thresholds `T`. Let `l ≥ 1`, `0 < ε ≤ 1` and `1 ≤ t ≤ ε l` with `3 ≤ ε l`, and let
`f` be bounded by `M` and carried by sites `y ∈ V` with `|y - z| ≤ K₀ l` and `T(y) ≤ t`. Then
for every `x ∈ V`, with `Γ_ε` the kernel truncated at radius `ε`,
`|l^{-2} ∑_y g_l(x, y) f(y) - l^{-d} ∑_y f(y) Γ_ε((x - y) / l)|` is at most
`M ((2K₀ l + 3)^d l^{-2} |C| (ε l)^{3/2-d} + B ε^{3/2} +
(2t + 3)^d l^{-2} (C' (1 + t)^d + 1_{d=2} |log l| / (2π a)))`. -/
theorem exists_abs_sum_shiftedGreen_sub_le (hd : 2 ≤ d) (ha : 0 < a) (C : ℝ) :
    ∃ C' B : ℝ, 0 ≤ C' ∧ 0 ≤ B ∧ ∀ (ω : Config d) (g : Site d → Site d → ℝ) (T : Site d → ℝ),
      IsNormalizedGreenFunction d a ω g → HasGreenAsymptotics d a C ω g T →
      ∀ (L t ε M K₀ : ℝ) (z x : Site d) (f : Site d → ℝ), 1 ≤ L → 0 < ε → ε ≤ 1 → 1 ≤ t →
      t ≤ ε * L → 3 ≤ ε * L → 0 ≤ K₀ → (∀ y, |f y| ≤ M) →
      (∀ y, f y ≠ 0 → y ∈ infiniteCluster ω ∧
        dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L ∧ T y ≤ t) →
      x ∈ infiniteCluster ω →
      |L⁻¹ ^ 2 * ∑ᶠ y, shiftedGreen d a L g x y * f y -
          L⁻¹ ^ d * ∑ᶠ y, f y * truncatedFundamentalSolution d a ε
            (L⁻¹ • (toEuclidean x - toEuclidean y))| ≤
        M * ((2 * K₀ * L + 3) ^ d * (L⁻¹ ^ 2 * |C| * (ε * L) ^ ((3 / 2 : ℝ) - d)) +
          B * ε ^ (3 / 2 : ℝ) +
          (2 * t + 3) ^ d * (L⁻¹ ^ 2 * (C' * (1 + t) ^ d +
            |if d = 2 then log L / (2 * π * a) else 0|))) := by
  obtain ⟨C', hC', hnear⟩ := exists_abs_le_of_hasGreenAsymptotics hd ha C
  obtain ⟨A, hA₀, hA⟩ := exists_abs_fundamentalSolution_le_rpow hd ha
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨Aκ, hAκ₀, hAκ⟩ := exists_sum_dist_rpow_le (d := d) (κ := 3 / 2) (by norm_num)
    (by linarith)
  refine ⟨C', (A + |C|) * Aκ + 3 ^ d * A, hC'.le, by positivity, ?_⟩
  intro ω g T hg hasym L t ε M K₀ z x f hL hε hε₁ ht htε hεL hK₀ hfM hf hx
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0)
  set sh : ℝ := if d = 2 then log L / (2 * π * a) else 0 with hsh
  set β : ℝ := (3 / 2 : ℝ) - d with hβ
  set r : Site d → ℝ := fun y => dist (toEuclidean x) (toEuclidean y) with hr
  set S := (finite_setOf_dist_le z (K₀ * L)).toFinset
  have hS : ∀ y, f y ≠ 0 → y ∈ S := fun y hy => (Set.Finite.mem_toFinset _).2 (hf y hy).2.1
  -- the bounds `b₁, …, b₄` of `abs_sub_le_of_ranges`
  set b₁ : ℝ := L⁻¹ ^ 2 * |C| * (ε * L) ^ β
  set b₂ : Site d → ℝ := fun y => if 1 ≤ r y ∧ r y ≤ ε * L then
    (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * r y ^ β else 0
  set b₃ : Site d → ℝ := fun y => if r y ≤ ε * L then
    L⁻¹ ^ d * |fundamentalSolution d a ε| else 0
  set b₄ : Site d → ℝ := fun y => if r y ≤ t then L⁻¹ ^ 2 * (C' * (1 + t) ^ d + |sh|) else 0
  have hb : ∀ y, 0 ≤ b₁ + b₂ y + b₃ y + b₄ y := by
    intro y
    have h₂ : 0 ≤ b₂ y := by
      simp only [b₂]
      split_ifs <;> positivity
    have h₃ : 0 ≤ b₃ y := by
      simp only [b₃]
      split_ifs <;> positivity
    have h₄ : 0 ≤ b₄ y := by
      simp only [b₄]
      split_ifs <;> positivity
    have h₁ : 0 ≤ b₁ := by positivity
    linarith
  -- the bound at one site
  have hsite : ∀ y, |f y * (L⁻¹ ^ 2 * shiftedGreen d a L g x y - L⁻¹ ^ d *
      truncatedFundamentalSolution d a ε (L⁻¹ • (toEuclidean x - toEuclidean y)))| ≤
      M * (b₁ + b₂ y + b₃ y + b₄ y) := by
    intro y
    by_cases hfy : f y = 0
    · rw [hfy, zero_mul, abs_zero]
      exact mul_nonneg hM (hb y)
    obtain ⟨hyV, -, hTy⟩ := hf y hfy
    rw [abs_mul]
    refine mul_le_mul (hfM y) ?_ (abs_nonneg _) hM
    have hnorm : ‖L⁻¹ • (toEuclidean x - toEuclidean y)‖ = L⁻¹ * r y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL₀), ← dist_eq_norm]
    have hasym' : HasGreenAsymptotics d a C ω g fun y => max (T y) t :=
      fun y hy x hx hxy hT => hasym y hy x hx hxy ((le_max_left _ _).trans hT)
    refine abs_sub_le_of_ranges (G := g x y) hL hε hε₁ ht htε dist_nonneg hA₀ hA hd
      (fun hrt => ?_) (fun hrt => ?_) |>.trans_eq' ?_
    · have hxy : x ≠ y := by
        rintro rfl
        simp only [dist_self] at hrt
        linarith
      have h := hasym y hyV x hx hxy (hTy.trans hrt.le)
      rwa [show (2 : ℝ) - d - 1 / 2 = 3 / 2 - d by ring] at h
    · have h := hnear ω g _ hg hasym' y hyV x hx (hrt.trans (le_max_right _ _))
      rwa [max_eq_right hTy] at h
    · rw [truncatedFundamentalSolution, hnorm]
      rfl
  -- summing over the charge
  have hsupp₁ : Function.support (fun y => shiftedGreen d a L g x y * f y) ⊆ (S : Set _) :=
    fun y hy => hS y (right_ne_zero_of_mul hy)
  have hsupp₂ : Function.support (fun y => f y * truncatedFundamentalSolution d a ε
      (L⁻¹ • (toEuclidean x - toEuclidean y))) ⊆ (S : Set _) :=
    fun y hy => hS y (left_ne_zero_of_mul hy)
  rw [finsum_eq_sum_of_support_subset _ hsupp₁, finsum_eq_sum_of_support_subset _ hsupp₂,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hS' : ∀ y ∈ S, dist (toEuclidean y) (toEuclidean z) ≤ K₀ * L := fun y hy =>
    (finite_setOf_dist_le z (K₀ * L)).mem_toFinset.1 hy
  -- the four sums
  have hcard₁ : (S.card : ℝ) ≤ (2 * K₀ * L + 3) ^ d := by
    have := card_le_of_forall_dist_le z (by positivity : 0 ≤ K₀ * L) (s := S)
      fun y hy => (dist_comm _ _).trans_le (hS' y hy)
    rwa [← mul_assoc] at this
  have hsum₂ : ∑ y ∈ S, b₂ y ≤ (A + |C|) * Aκ * ε ^ (3 / 2 : ℝ) := by
    simp only [b₂]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have h := hAκ x (ε * L) (by linarith) (S.filter fun y => 1 ≤ r y ∧ r y ≤ ε * L)
      fun y hy => (Finset.mem_filter.1 hy).2
    calc (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * ∑ y ∈ S with 1 ≤ r y ∧ r y ≤ ε * L, r y ^ β
        ≤ (A + |C|) * L⁻¹ ^ (3 / 2 : ℝ) * (Aκ * (ε * L) ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = (A + |C|) * Aκ * (L⁻¹ ^ (3 / 2 : ℝ) * (ε * L) ^ (3 / 2 : ℝ)) := by ring
      _ = (A + |C|) * Aκ * ε ^ (3 / 2 : ℝ) := by rw [inv_rpow_mul_rpow_eq hL₀ hε.le]
  have hsum₃ : ∑ y ∈ S, b₃ y ≤ 3 ^ d * A * ε ^ (3 / 2 : ℝ) := by
    simp only [b₃]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := card_le_of_forall_dist_le x (by positivity : 0 ≤ ε * L)
      (s := S.filter fun y => r y ≤ ε * L) fun y hy => (Finset.mem_filter.1 hy).2
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    exact pow_mul_inv_pow_mul_le hL₀ hε hεL (hA ε hε hε₁)
  have hsum₄ : ∑ y ∈ S, b₄ y ≤ (2 * t + 3) ^ d * (L⁻¹ ^ 2 * (C' * (1 + t) ^ d + |sh|)) := by
    simp only [b₄]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc := card_le_of_forall_dist_le x (by positivity : 0 ≤ t)
      (s := S.filter fun y => r y ≤ t) fun y hy => (Finset.mem_filter.1 hy).2
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  have hb₁ : 0 ≤ b₁ := by positivity
  calc |∑ y ∈ S, (L⁻¹ ^ 2 * (shiftedGreen d a L g x y * f y) -
        L⁻¹ ^ d * (f y * truncatedFundamentalSolution d a ε
          (L⁻¹ • (toEuclidean x - toEuclidean y))))|
      = |∑ y ∈ S, f y * (L⁻¹ ^ 2 * shiftedGreen d a L g x y - L⁻¹ ^ d *
          truncatedFundamentalSolution d a ε (L⁻¹ • (toEuclidean x - toEuclidean y)))| := by
        congr 1
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ ∑ y ∈ S, M * (b₁ + b₂ y + b₃ y + b₄ y) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => hsite y)
    _ = M * (S.card * b₁ + ∑ y ∈ S, b₂ y + ∑ y ∈ S, b₃ y + ∑ y ∈ S, b₄ y) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
          Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * ((2 * K₀ * L + 3) ^ d * b₁ + ((A + |C|) * Aκ + 3 ^ d * A) * ε ^ (3 / 2 : ℝ) +
          (2 * t + 3) ^ d * (L⁻¹ ^ 2 * (C' * (1 + t) ^ d + |sh|))) := by
        refine mul_le_mul_of_nonneg_left ?_ hM
        have h₁ := mul_le_mul_of_nonneg_right hcard₁ hb₁
        have h₅ : ((A + |C|) * Aκ + 3 ^ d * A) * ε ^ (3 / 2 : ℝ) =
            (A + |C|) * Aκ * ε ^ (3 / 2 : ℝ) + 3 ^ d * A * ε ^ (3 / 2 : ℝ) := by ring
        linarith

end SandpileBall
