import SandpilePercolationBall.Sandpile.HarmonicMeasureBall

/-!
# The positive part of a direction under the harmonic measure of a ball

Let `x` be a site of the infinite cluster, `s ≥ 1`, and let `ν = harmonicMeasure ω D x` be the
harmonic measure of the ball `D = clusterBall ω x s` seen from its centre. It is a probability on
the exit set of `D`, which lies in the shell `s ≤ |y - x| < s + 1`. For a unit vector `v`, the
function `Z(y) = ⟪v, y - x⟫` is the first coordinate of the exit position in the direction `v`.

If `Z` and `Z² - |y - x|² / d` are approximated on the exit set, up to errors `ε s` and `ε s²`,
by functions harmonic on `D` (a *linear lift* and a *quadratic lift* in the direction `v`), the
mean value property computes the first two moments of `Z` under `ν` up to these errors:
`∑ ν Z ≥ -ε s` and `∑ ν Z² ≥ s² / d - 2 ε s²`, using `|y - x| ≥ s` on the exit set. Since
`|Z| < s + 1` there, the first absolute moment is at least `(s² / d - 2 ε s²) / (s + 1)`, and
`Z₊ = (|Z| + Z) / 2` gives the lower bound
`∑ ν Z₊ ≥ (1 / (4 d) - ε) s`.
No smallness of `ε` is needed for this inequality; it is informative for `ε < 1 / (4 d)`.

## Main results

* `sum_mul_sq_div_add_sum_mul_le`: for weights `ν ≥ 0` and `|Z| ≤ R`,
  `(∑ ν Z²) / R + ∑ ν Z ≤ 2 ∑ ν Z₊`.
* `le_sum_harmonicMeasure_mul_max_inner`: the lower bound `(1 / (4 d) - ε) s` for the harmonic
  mean of `⟪v, y - x⟫₊` on the exit set of `clusterBall ω x s`.
* `div_le_sum_harmonicMeasure_mul_max_inner`: the bound `s / (8 d)` when `ε ≤ 1 / (8 d)`.
-/

namespace SandpileBall

open Finset
open scoped InnerProductSpace

variable {d : ℕ} {ω : Config d}

/-- **The positive part from two moments.** Let `ν ≥ 0` be weights on a finite set `E` and let
`|Z| ≤ R` on `E`, with `R > 0`. Then `(∑ ν Z²) / R + ∑ ν Z ≤ 2 ∑ ν Z₊`: pointwise
`Z² / R ≤ |Z|` and `|Z| + Z = 2 Z₊`. -/
theorem sum_mul_sq_div_add_sum_mul_le {ι : Type*} {E : Finset ι} {ν Z : ι → ℝ} {R : ℝ}
    (hR : 0 < R) (hν : ∀ y ∈ E, 0 ≤ ν y) (hZ : ∀ y ∈ E, |Z y| ≤ R) :
    (∑ y ∈ E, ν y * Z y ^ 2) / R + ∑ y ∈ E, ν y * Z y ≤ 2 * ∑ y ∈ E, ν y * max (Z y) 0 := by
  rw [sum_div, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun y hy => ?_
  have h₁ : Z y ^ 2 / R ≤ |Z y| := by
    rw [div_le_iff₀ hR, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_left (hZ y hy) (abs_nonneg _)
  have h₂ : |Z y| + Z y = 2 * max (Z y) 0 := by
    rcases le_total (Z y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]
      ring
    · rw [abs_of_nonneg h, max_eq_left h]
      ring
  have h₃ := mul_le_mul_of_nonneg_left h₁ (hν y hy)
  calc ν y * Z y ^ 2 / R + ν y * Z y = ν y * (Z y ^ 2 / R) + ν y * Z y := by ring
    _ ≤ ν y * |Z y| + ν y * Z y := by linarith
    _ = 2 * (ν y * max (Z y) 0) := by rw [← mul_add, h₂]; ring

/-- Scalar step of the moment bound: from `m₁ ≥ -ε s`, `m₂ ≥ s² (c - 2ε)` and
`m₂ / (s + 1) + m₁ ≤ 2 P` with `P ≥ 0`, `c ≥ 0` and `s ≥ 1`, deduce `P ≥ (c / 4 - ε) s`. -/
private theorem le_of_moments {s c ε m₁ m₂ P : ℝ} (hs : 1 ≤ s) (hc : 0 ≤ c) (hP : 0 ≤ P)
    (hm₁ : -(ε * s) ≤ m₁) (hm₂ : s ^ 2 * (c - 2 * ε) ≤ m₂)
    (hkey : m₂ / (s + 1) + m₁ ≤ 2 * P) : (c / 4 - ε) * s ≤ P := by
  rcases le_or_gt 0 (c - 2 * ε) with ha | ha
  · have h₁ : s * (c - 2 * ε) / 2 ≤ m₂ / (s + 1) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ s) ha) (sub_nonneg.2 hs)
      linarith
    linarith
  · have hε : 0 < ε := by linarith
    have : (c / 4 - ε) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith

/-- **The positive part of a direction under the harmonic measure of a ball.** Let `x` be a site
of the infinite cluster, `s ≥ 1`, `D = clusterBall ω x s`, and `v` a unit vector. Let `ℓ` and `Q`
be harmonic on `D`, with `|ℓ y - ℓ x - ⟪v, y - x⟫| ≤ ε s` on the exit set of `D` (a linear lift
in the direction `v`), `|Q x| ≤ ε s²` and `|Q y - (⟪v, y - x⟫² - |y - x|² / d)| ≤ ε s²` on the
exit set (a quadratic lift). Then the harmonic mean from `x` of `⟪v, y - x⟫₊` over the exit set
is at least `(1 / (4 d) - ε) s`. Positions are taken in `ℝ^d` through `toEuclidean`. -/
theorem le_sum_harmonicMeasure_mul_max_inner {x : Site d} {s ε : ℝ} {v : Space d}
    {ℓ Q : Site d → ℝ} (hx : x ∈ infiniteCluster ω) (hs : 1 ≤ s) (hv : ‖v‖ = 1)
    (hℓ : ∀ z ∈ clusterBall ω x s, laplacian ω ℓ z = 0)
    (hℓE : ∀ y ∈ exitSet ω (clusterBall ω x s),
      |ℓ y - ℓ x - ⟪v, toEuclidean y - toEuclidean x⟫_ℝ| ≤ ε * s)
    (hQ : ∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) (hQx : |Q x| ≤ ε * s ^ 2)
    (hQE : ∀ y ∈ exitSet ω (clusterBall ω x s),
      |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
        ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2) :
    (1 / (4 * d) - ε) * s ≤ ∑ y ∈ exitSet ω (clusterBall ω x s),
      harmonicMeasure ω (clusterBall ω x s) x y * max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 := by
  set D := clusterBall ω x s with hD
  set E := exitSet ω D with hE
  set ν : Site d → ℝ := fun y => harmonicMeasure ω D x y with hν
  set Z : Site d → ℝ := fun y => ⟪v, toEuclidean y - toEuclidean x⟫_ℝ with hZ
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset x s
  have hxD : x ∈ D := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hν₀ : ∀ y ∈ E, 0 ≤ ν y := fun y _ => harmonicMeasure_nonneg hDV x y
  have hν₁ : ∑ y ∈ E, ν y = 1 := sum_harmonicMeasure hDV hxD
  have hdist : ∀ y ∈ E, s ≤ ‖toEuclidean y - toEuclidean x‖ ∧
      ‖toEuclidean y - toEuclidean x‖ < s + 1 := fun y hy => by
    rw [← dist_eq_norm]
    exact ⟨le_dist_of_mem_exitSet_clusterBall hy, dist_lt_of_mem_exitSet_clusterBall hy⟩
  -- The first moment, by the mean value property of the linear lift.
  have hm₁ : -(ε * s) ≤ ∑ y ∈ E, ν y * Z y := by
    have hmean : ℓ x = ∑ y ∈ E, ν y * ℓ y := eq_sum_harmonicMeasure_of_harmonic hDV hℓ hxD
    have h₁ : ∑ y ∈ E, ν y * (ℓ y - ℓ x - ε * s) ≤ ∑ y ∈ E, ν y * Z y :=
      sum_le_sum fun y hy =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 (hℓE y hy)).2]) (hν₀ y hy)
    have h₂ : ∑ y ∈ E, ν y * (ℓ y - ℓ x - ε * s) = -(ε * s) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν₁, ← hmean]
      ring
    linarith
  -- The second moment, by the mean value property of the quadratic lift.
  have hm₂ : s ^ 2 * (1 / d - 2 * ε) ≤ ∑ y ∈ E, ν y * Z y ^ 2 := by
    have hmean : Q x = ∑ y ∈ E, ν y * Q y := eq_sum_harmonicMeasure_of_harmonic hDV hQ hxD
    have h₁ : ∑ y ∈ E, ν y * (Q y - ε * s ^ 2 + s ^ 2 / d) ≤ ∑ y ∈ E, ν y * Z y ^ 2 :=
      sum_le_sum fun y hy => by
        refine mul_le_mul_of_nonneg_left ?_ (hν₀ y hy)
        have h₃ : s ^ 2 / d ≤ ‖toEuclidean y - toEuclidean x‖ ^ 2 / d :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (hdist y hy).1 2)
            (Nat.cast_nonneg d)
        linarith [(abs_le.1 (hQE y hy)).2]
    have h₂ : ∑ y ∈ E, ν y * (Q y - ε * s ^ 2 + s ^ 2 / d) = Q x - ε * s ^ 2 + s ^ 2 / d := by
      simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hν₁, ← hmean]
      ring
    have h₃ : s ^ 2 * (1 / d - 2 * ε) = -(ε * s ^ 2) - ε * s ^ 2 + s ^ 2 / d := by ring
    linarith [(abs_le.1 hQx).1]
  -- The bound `|Z| < s + 1` on the exit set.
  have hZR : ∀ y ∈ E, |Z y| ≤ s + 1 := fun y hy =>
    calc |Z y| ≤ ‖v‖ * ‖toEuclidean y - toEuclidean x‖ := abs_real_inner_le_norm _ _
      _ ≤ s + 1 := by rw [hv, one_mul]; exact (hdist y hy).2.le
  have hkey := sum_mul_sq_div_add_sum_mul_le (by linarith : (0 : ℝ) < s + 1) hν₀ hZR
  have hP : 0 ≤ ∑ y ∈ E, ν y * max (Z y) 0 :=
    sum_nonneg fun y hy => mul_nonneg (hν₀ y hy) (le_max_right _ _)
  have h := le_of_moments hs (by positivity : (0 : ℝ) ≤ 1 / d) hP hm₁ hm₂ hkey
  have hc : (1 : ℝ) / (4 * d) = 1 / d / 4 := by ring
  rw [hc]
  exact h

/-- **The positive part of a direction under the harmonic measure of a ball**, with an explicit
constant: under the hypotheses of `le_sum_harmonicMeasure_mul_max_inner` and `ε ≤ 1 / (8 d)`,
the harmonic mean from `x` of `⟪v, y - x⟫₊` over the exit set of `clusterBall ω x s` is at least
`s / (8 d)`. -/
theorem div_le_sum_harmonicMeasure_mul_max_inner {x : Site d} {s ε : ℝ} {v : Space d}
    {ℓ Q : Site d → ℝ} (hx : x ∈ infiniteCluster ω) (hs : 1 ≤ s) (hv : ‖v‖ = 1)
    (hε : ε ≤ 1 / (8 * d))
    (hℓ : ∀ z ∈ clusterBall ω x s, laplacian ω ℓ z = 0)
    (hℓE : ∀ y ∈ exitSet ω (clusterBall ω x s),
      |ℓ y - ℓ x - ⟪v, toEuclidean y - toEuclidean x⟫_ℝ| ≤ ε * s)
    (hQ : ∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) (hQx : |Q x| ≤ ε * s ^ 2)
    (hQE : ∀ y ∈ exitSet ω (clusterBall ω x s),
      |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
        ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2) :
    s / (8 * d) ≤ ∑ y ∈ exitSet ω (clusterBall ω x s),
      harmonicMeasure ω (clusterBall ω x s) x y * max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 := by
  refine le_trans ?_ (le_sum_harmonicMeasure_mul_max_inner hx hs hv hℓ hℓE hQ hQx hQE)
  have h₁ : (1 : ℝ) / (4 * d) - 1 / (8 * d) = 1 / (8 * d) := by ring
  have h₂ : s / (8 * d) = 1 / (8 * d) * s := by ring
  rw [h₂, ← h₁]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

end SandpileBall
