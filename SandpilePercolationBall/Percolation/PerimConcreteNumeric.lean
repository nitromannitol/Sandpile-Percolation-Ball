import Mathlib.Algebra.Order.Floor.Semifield
import SandpilePercolationBall.Percolation.PerimConcreteSetup

/-!
# The scales of the concrete setup

With the base `k`, the tile side is `l = k^{expL d}`, the class modulus is `m = k^{expM d}`, the
local cubes have size `n = k^{16 d}`, the pieces of paths have displacement `t = k^2`, and the
drop bound is `thr = t / (2 (2t + 3)^d)`. With `μ = 1 / expL d` and `α = expM d / expL d` we have
`l^μ = k`, `l^α = m`, `l^{-α/4} = k^{-(4d+1)}` and `n^{-1/8} = k^{-2d}`. As `k → ∞`:

* `thr ≥ d (l^{-α/4} + 2 K (10 k) n^{-1/8})` for every constant `K`, since
  `thr ≥ k^{2-2d} / (2 · 5^d)` while the right side is `O(k^{1-2d})`;
* the number `⌊l / (t + 1)⌋ - 2` of steps of large drop, divided by the number `d m^d` of
  classes, exceeds `C d m^d` for every constant `C`, since `l / t ≈ k^{8 d expM d - 2}` and
  `(d m^d)^2 ≈ k^{2 d expM d}`.
-/

namespace SandpileBall

namespace PerimConcrete

open Filter

variable {d : ℕ}

/-- The drop threshold `t / (2 (2t + 3)^d)` for `t = k^2`. -/
noncomputable def thrOf (d k : ℕ) : ℝ := (k : ℝ) ^ 2 / (2 * (2 * (k : ℝ) ^ 2 + 3) ^ d)

/-- The size `k^{16 d}` of the local cubes. -/
def nOf (d k : ℕ) : ℕ := k ^ (16 * d)

theorem card_classIdx (d m : ℕ) : Fintype.card (ClassIdx d m) = d * m ^ d := by
  simp [ClassIdx, Fintype.card_prod]

private lemma expL_pos (hd : 1 ≤ d) : 0 < expL d := by
  unfold expL expM
  positivity

private lemma side_cast (k : ℕ) : (side d k : ℝ) = (k : ℝ) ^ expL d := by
  simp [side]

theorem rpow_mu_side (hd : 1 ≤ d) (k : ℕ) : (side d k : ℝ) ^ ((expL d : ℝ)⁻¹) = k := by
  rw [side_cast]
  exact Real.pow_rpow_inv_natCast (Nat.cast_nonneg k) (expL_pos hd).ne'

theorem rpow_alpha_side (hd : 1 ≤ d) (k : ℕ) :
    (side d k : ℝ) ^ ((expM d : ℝ) / expL d) = modulus d k := by
  have h : (expM d : ℝ) / expL d = (expL d : ℝ)⁻¹ * (expM d : ℕ) := by
    rw [div_eq_inv_mul]
  rw [h, Real.rpow_mul (by positivity), rpow_mu_side hd, Real.rpow_natCast]
  simp [modulus]

theorem rpow_neg_alpha_side (hd : 1 ≤ d) (k : ℕ) :
    (side d k : ℝ) ^ (-((expM d : ℝ) / expL d / 4)) = ((k : ℝ) ^ (4 * d + 1))⁻¹ := by
  have hL : (expL d : ℝ) ≠ 0 := by exact_mod_cast (expL_pos hd).ne'
  have h : (-((expM d : ℝ) / expL d / 4)) = -((expL d : ℝ)⁻¹ * ((4 * d + 1 : ℕ) : ℝ)) := by
    simp only [expM]
    push_cast
    field_simp
  rw [h, Real.rpow_neg (by positivity), Real.rpow_mul (by positivity), rpow_mu_side hd,
    Real.rpow_natCast]

theorem rpow_neg_nOf (k : ℕ) : ((nOf d k : ℕ) : ℝ) ^ (-(1 / 8 : ℝ)) = ((k : ℝ) ^ (2 * d))⁻¹ := by
  have h : ((nOf d k : ℕ) : ℝ) = ((k : ℝ) ^ (2 * d)) ^ 8 := by
    simp only [nOf]
    push_cast
    rw [← pow_mul]
    ring_nf
  have h8 : (1 / 8 : ℝ) = ((8 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [h, Real.rpow_neg (by positivity), h8, Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]

theorem thrOf_pos {k : ℕ} (hk : 0 < k) : 0 < thrOf d k := by
  unfold thrOf
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

private lemma one_le_expL (hd : 1 ≤ d) : 1 ≤ expL d := expL_pos hd

theorem le_side (hd : 1 ≤ d) (k : ℕ) : k ≤ side d k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ expL d := Nat.pow_le_pow_right hk (one_le_expL hd)

theorem tendsto_side (hd : 1 ≤ d) : Tendsto (side d) atTop atTop :=
  tendsto_atTop_mono (le_side hd) tendsto_id

theorem eventually_nOf_add_one_lt (hd : 1 ≤ d) :
    ∀ᶠ k : ℕ in atTop, nOf d k + 1 < modulus d k := by
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hd' : 0 < d := hd
  have h1 : 1 ≤ k ^ (16 * d) := Nat.one_le_pow _ _ (by omega)
  have h2 : 16 ≤ k ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ k ^ 4 := Nat.pow_le_pow_left hk 4
  have h3 : modulus d k = k ^ (16 * d) * k ^ 4 := by
    rw [modulus, ← pow_add]
    congr 1
    unfold expM
    omega
  rw [h3, nOf]
  nlinarith

theorem eventually_le_nOf (hd : 1 ≤ d) (C : ℝ) : ∀ᶠ k : ℕ in atTop, C * k ≤ nOf d k := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈C⌉₊)] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hC : C ≤ k := (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have h2 : (k : ℝ) ^ 2 ≤ nOf d k := by
    have : k ^ 2 ≤ nOf d k := Nat.pow_le_pow_right hk1 (by omega)
    exact_mod_cast this
  calc C * k ≤ k * k := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (k : ℝ) ^ 2 := (sq _).symm
    _ ≤ nOf d k := h2

theorem eventually_mul_le_sq (C : ℝ) : ∀ᶠ k : ℕ in atTop, C * k ≤ (k : ℝ) ^ 2 / 8 := by
  filter_upwards [eventually_ge_atTop ⌈8 * C⌉₊] with k hk
  have hC : 8 * C ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  have : C * k * 8 ≤ (k : ℝ) ^ 2 := by
    calc C * k * 8 = (8 * C) * k := by ring
      _ ≤ k * k := mul_le_mul_of_nonneg_right hC (by positivity)
      _ = (k : ℝ) ^ 2 := (sq _).symm
  linarith

theorem eventually_sq_le_side (hd : 1 ≤ d) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * (k : ℝ) ^ 2 ≤ side d k := by
  filter_upwards [eventually_ge_atTop (max 1 ⌈C⌉₊)] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hC : C ≤ k := (Nat.le_ceil C).trans (by exact_mod_cast le_trans (le_max_right _ _) hk)
  have h3 : (k : ℝ) ^ 3 ≤ side d k := by
    have : k ^ 3 ≤ side d k := Nat.pow_le_pow_right hk1 (by unfold expL expM; nlinarith)
    exact_mod_cast this
  calc C * (k : ℝ) ^ 2 ≤ k * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (k : ℝ) ^ 3 := by ring
    _ ≤ side d k := h3

private lemma thrOf_ge (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 * ((k : ℝ) ^ (2 * d))⁻¹ / (2 * 5 ^ d) ≤ thrOf d k := by
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (2 * (k : ℝ) ^ 2 + 3) ^ d ≤ 5 ^ d * (k : ℝ) ^ (2 * d) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have hpos : 0 < (2 * (k : ℝ) ^ 2 + 3) ^ d := by positivity
  unfold thrOf
  rw [← div_div, inv_eq_one_div, mul_one_div, div_div, div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- The drop bound `thr` dominates the errors from the local cubes. -/
theorem eventually_thr_le (hd : 1 ≤ d) (K : ℝ) :
    ∀ᶠ k : ℕ in atTop, d * (((k : ℝ) ^ (4 * d + 1))⁻¹ +
      2 * (K * (10 * k) * ((k : ℝ) ^ (2 * d))⁻¹)) ≤ thrOf d k := by
  filter_upwards [eventually_ge_atTop (⌈2 * 5 ^ d * d * (1 + 20 * |K|)⌉₊ + 1)] with k hk
  have hk1 : 1 ≤ k := by omega
  have hx : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hN : 2 * 5 ^ d * d * (1 + 20 * |K|) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈2 * 5 ^ d * d * (1 + 20 * |K|)⌉₊ ≤ k))
  have hB : 0 < ((k : ℝ) ^ (2 * d))⁻¹ := by positivity
  have hA : ((k : ℝ) ^ (4 * d + 1))⁻¹ ≤ ((k : ℝ) ^ (2 * d))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hx (by omega))
  have hthr := thrOf_ge (d := d) k hk1
  set B := ((k : ℝ) ^ (2 * d))⁻¹ with hBdef
  set x : ℝ := (k : ℝ) with hxdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK : K ≤ |K| := le_abs_self K
  have hinner : ((x ^ (4 * d + 1))⁻¹ + 2 * (K * (10 * x) * B)) ≤ (1 + 20 * |K|) * x * B := by
    have h1 : K * (10 * x) * B ≤ |K| * (10 * x) * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by positivity)) hB.le
    have h2 : B ≤ x * B := le_mul_of_one_le_left hB.le hx
    nlinarith [abs_nonneg K]
  have h5 : (0 : ℝ) < 2 * 5 ^ d := by positivity
  have h6 : d * ((1 + 20 * |K|) * x * B) ≤ x ^ 2 * B / (2 * 5 ^ d) := by
    rw [le_div_iff₀ h5]
    have : 2 * 5 ^ d * d * (1 + 20 * |K|) * x ≤ x * x :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    calc d * ((1 + 20 * |K|) * x * B) * (2 * 5 ^ d)
        = (2 * 5 ^ d * d * (1 + 20 * |K|) * x) * B := by ring
      _ ≤ (x * x) * B := mul_le_mul_of_nonneg_right this hB.le
      _ = x ^ 2 * B := by ring
  exact (mul_le_mul_of_nonneg_left hinner hd0).trans (h6.trans hthr)

private lemma nat_core (a b R s : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hR : 2 * (s + 2) ≤ R) :
    (s * a + 2) * (b + 1) ≤ a * b * R := by
  have h1 : a * b * (2 * (s + 2)) ≤ a * b * R := Nat.mul_le_mul_left _ hR
  have h2 : a ≤ a * b := Nat.le_mul_of_pos_right _ hb
  have h3 : 1 ≤ a * b := le_trans ha h2
  have h4 : s * a ≤ s * (a * b) := Nat.mul_le_mul_left _ h2
  have h5 : b ≤ a * b := Nat.le_mul_of_pos_left _ ha
  nlinarith

private lemma hm_core (hd : 1 ≤ d) (c k : ℕ) (hk : 2 * (c * d ^ 2 + 2) ≤ k) (hk1 : 1 ≤ k) :
    (c * (d * modulus d k ^ d) ^ 2 + 2) * (k ^ 2 + 1) ≤ side d k := by
  have hM : 20 ≤ expM d := by unfold expM; omega
  have hE : expL d = 2 * expM d * d + 2 + (expL d - (2 * expM d * d + 2)) := by
    have : 2 * expM d * d + 2 ≤ expL d := by unfold expL; nlinarith
    omega
  have hE1 : 1 ≤ expL d - (2 * expM d * d + 2) := by
    have : 2 * expM d * d + 3 ≤ expL d := by unfold expL; nlinarith
    omega
  set E := expL d - (2 * expM d * d + 2) with hEdef
  have hsq : (d * modulus d k ^ d) ^ 2 = d ^ 2 * k ^ (2 * expM d * d) := by
    rw [modulus, mul_pow, ← pow_mul, ← pow_mul]
    ring_nf
  have hside : side d k = k ^ (2 * expM d * d) * k ^ 2 * k ^ E := by
    rw [side, hE, pow_add, pow_add]
  have hkE : k ≤ k ^ E := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ E := Nat.pow_le_pow_right hk1 hE1
  rw [hsq, hside]
  have := nat_core (k ^ (2 * expM d * d)) (k ^ 2) (k ^ E) (c * d ^ 2)
    (Nat.one_le_pow _ _ hk1) (Nat.one_le_pow _ _ hk1) (hk.trans hkE)
  calc _ = (c * d ^ 2 * k ^ (2 * expM d * d) + 2) * (k ^ 2 + 1) := by ring
    _ ≤ _ := this

/-- The number of steps of large drop per class eventually exceeds `C d m^d`. -/
theorem eventually_hm (hd : 1 ≤ d) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, C * ((d * modulus d k ^ d : ℕ) : ℝ) <
      (((⌊(side d k : ℝ) / ((k : ℝ) ^ 2 + 1)⌋₊ - 2) / (d * modulus d k ^ d) : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (max 1 (2 * (⌈C⌉₊ + 1) * d ^ 2 + 4))] with k hk
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hk2 : 2 * ((⌈C⌉₊ + 1) * d ^ 2 + 2) ≤ k := by
    have := le_trans (le_max_right _ _) hk
    nlinarith
  have hLpos : 0 < d * modulus d k ^ d := Nat.mul_pos hd (Nat.pow_pos (modulus_pos hk1))
  have hfl : ⌊(side d k : ℝ) / ((k : ℝ) ^ 2 + 1)⌋₊ = side d k / (k ^ 2 + 1) := by
    have := Nat.floor_div_eq_div (K := ℝ) (side d k) (k ^ 2 + 1)
    push_cast at this
    exact this
  rw [hfl]
  have hnat : (⌈C⌉₊ + 1) * (d * modulus d k ^ d) ≤
      (side d k / (k ^ 2 + 1) - 2) / (d * modulus d k ^ d) := by
    rw [Nat.le_div_iff_mul_le hLpos]
    have h1 := hm_core hd (⌈C⌉₊ + 1) k hk2 hk1
    have h2 : (⌈C⌉₊ + 1) * (d * modulus d k ^ d) * (d * modulus d k ^ d) + 2 ≤
        side d k / (k ^ 2 + 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc _ = ((⌈C⌉₊ + 1) * (d * modulus d k ^ d) ^ 2 + 2) * (k ^ 2 + 1) := by ring
        _ ≤ _ := h1
    omega
  have hL : (0 : ℝ) < ((d * modulus d k ^ d : ℕ) : ℝ) := by exact_mod_cast hLpos
  have hc : C < ((⌈C⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil C]
  calc C * ((d * modulus d k ^ d : ℕ) : ℝ)
      < ((⌈C⌉₊ + 1 : ℕ) : ℝ) * ((d * modulus d k ^ d : ℕ) : ℝ) :=
        mul_lt_mul_of_pos_right hc hL
    _ ≤ _ := by exact_mod_cast hnat

end PerimConcrete

end SandpileBall
