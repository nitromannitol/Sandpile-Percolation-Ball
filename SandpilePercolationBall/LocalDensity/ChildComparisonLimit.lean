import SandpilePercolationBall.LocalDensity.ChildComparisonError
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# The error of the child comparison vanishes

With the child radius `m = ⌊l / (K k)⌋` the ratio `l / m` stays bounded by `2 K k`, and `1 / m → 0`.
Hence, if the interpolation error `e₁(l) → 0`, the lift error satisfies `e₄(l) / l² → 0` and the
anchor distance satisfies `ρ(l) / l → 0`, then the error `ε_{l,k}` of the child comparison tends
to zero as `l → ∞`.

## Main results

* `tendsto_childError`: `childError c D A (e₁ l) (e₄ l) (ρ l) l (l / (K k)) → 0` as `l → ∞`.
-/

open Filter Topology

namespace SandpileBall

/-- A function bounded in norm eventually, times one tending to `0`, tends to `0`. -/
private lemma tendsto_mul_zero_of_bounded {f g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ᶠ l in atTop, ‖g l‖ ≤ B) (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun l => g l * f l) atTop (𝓝 0) := by
  have h : Tendsto (fun l => B * ‖f l‖) atTop (𝓝 (B * 0)) :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hf).const_mul B
  rw [mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [hg] with l hl
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

/-- The ratio `l / ⌊l / N⌋` is eventually at most `2 N`. -/
private lemma div_div_le {N : ℕ} (hN : 0 < N) :
    ∀ᶠ l : ℕ in atTop, ‖(l : ℝ) / ((l / N : ℕ) : ℝ)‖ ≤ 2 * N := by
  filter_upwards [eventually_ge_atTop N] with l hl
  have hm : 1 ≤ l / N := (Nat.le_div_iff_mul_le hN).2 (by simpa using hl)
  have hlt : l < N * (l / N + 1) := Nat.lt_mul_div_succ _ hN
  have hlt' : (l : ℝ) < N * ((l / N : ℕ) + 1) := by exact_mod_cast hlt
  have hm' : (1 : ℝ) ≤ ((l / N : ℕ) : ℝ) := by exact_mod_cast hm
  have hpos : (0 : ℝ) < ((l / N : ℕ) : ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hpos]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc (l : ℝ) ≤ N * ((l / N : ℕ) + 1) := hlt'.le
    _ ≤ N * (2 * ((l / N : ℕ) : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hN0
      linarith
    _ = 2 * N * ((l / N : ℕ) : ℝ) := by ring

/-- **The error of the child comparison vanishes as `l → ∞`.** At fixed `K k > 0`, with the child
radius `m = ⌊l / (K k)⌋` and fixed constants `c, D, A`, if the interpolation error `e₁(l) → 0`,
the lift error satisfies `e₄(l) / l² → 0` and the anchor distance satisfies `ρ(l) / l → 0`, then
the error of the child comparison tends to zero. -/
theorem tendsto_childError {K k : ℕ} (hKk : 0 < K * k) (c D A : ℝ) {e₁ e₄ ρ : ℕ → ℝ}
    (he₁ : Tendsto e₁ atTop (𝓝 0))
    (he₄ : Tendsto (fun l : ℕ => e₄ l / (l : ℝ) ^ 2) atTop (𝓝 0))
    (hρ : Tendsto (fun l : ℕ => ρ l / (l : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun l : ℕ => childError c D A (e₁ l) (e₄ l) (ρ l) l (l / (K * k))) atTop (𝓝 0) := by
  set N : ℕ := K * k with hNdef
  -- the child radius, its inverse and the ratio `u = l / m`
  set m : ℕ → ℝ := fun l => ((l / N : ℕ) : ℝ) with hm
  set u : ℕ → ℝ := fun l => (l : ℝ) / m l with hu
  set w : ℕ → ℝ := fun l => 1 / m l with hw
  have hmtop : Tendsto m atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hKk.ne')
  have hwt : Tendsto w atTop (𝓝 0) := tendsto_const_nhds.div_atTop hmtop
  have hub : ∀ᶠ l in atTop, ‖u l‖ ≤ 2 * N := div_div_le hKk
  have hu2 : ∀ᶠ l in atTop, ‖u l ^ 2‖ ≤ (2 * N) ^ 2 := by
    filter_upwards [hub] with l hl
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h1 : Tendsto (fun l => u l ^ 2 * e₁ l) atTop (𝓝 0) :=
    tendsto_mul_zero_of_bounded hu2 he₁
  have h2 : Tendsto (fun l => u l ^ 2 * (e₄ l / (l : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_mul_zero_of_bounded hu2 he₄
  have h3 : Tendsto (fun l => u l * (ρ l / (l : ℝ))) atTop (𝓝 0) :=
    tendsto_mul_zero_of_bounded hub hρ
  have key : Tendsto (fun l => 2 * c * ((1 + w l) ^ 2 - 1) +
      (2 * (u l ^ 2 * e₁ l) + 2 * (u l ^ 2 * (e₄ l / (l : ℝ) ^ 2)) +
        D * ((u l * (ρ l / (l : ℝ)) + A * w l) ^ 2 +
          (1 + A) * (2 * w l + (1 + A) * w l ^ 2)) +
        w l ^ 2)) atTop
      (𝓝 (2 * c * ((1 + 0) ^ 2 - 1) +
        (2 * 0 + 2 * 0 +
          D * ((0 + A * 0) ^ 2 + (1 + A) * (2 * 0 + (1 + A) * 0 ^ 2)) + 0 ^ 2))) := by
    refine Tendsto.add (((tendsto_const_nhds.add hwt).pow 2 |>.sub_const 1).const_mul _) ?_
    refine Tendsto.add (Tendsto.add (Tendsto.add (h1.const_mul 2) (h2.const_mul 2)) ?_)
      (hwt.pow 2)
    refine Tendsto.const_mul D (Tendsto.add (((h3.add (hwt.const_mul A))).pow 2) ?_)
    exact Tendsto.const_mul _ (Tendsto.add (hwt.const_mul 2) (hwt.pow 2 |>.const_mul _))
  have hlim : 2 * c * ((1 + 0) ^ 2 - 1) +
      (2 * 0 + 2 * 0 +
        D * ((0 + A * 0) ^ 2 + (1 + A) * (2 * 0 + (1 + A) * 0 ^ 2)) + 0 ^ 2) = 0 := by ring
  rw [hlim] at key
  refine key.congr' ?_
  filter_upwards [eventually_ge_atTop N] with l hl
  have hl1 : 1 ≤ l / N := (Nat.le_div_iff_mul_le hKk).2 (by simpa using hl)
  have hm1 : (1 : ℝ) ≤ m l := by
    change (1 : ℝ) ≤ ((l / N : ℕ) : ℝ)
    exact_mod_cast hl1
  have hm0 : m l ≠ 0 := by linarith
  have hl0 : (l : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hKk.trans_le hl
    linarith
  simp only [childError, hu, hw]
  change _ = 2 * c * ((1 + 1 / m l) ^ 2 - 1) +
    (2 * (l : ℝ) ^ 2 * e₁ l + 2 * e₄ l +
      D * ((ρ l + A) ^ 2 + (1 + A) * (2 * m l + 1 + A)) + 1) / m l ^ 2
  field_simp
  ring

end SandpileBall
