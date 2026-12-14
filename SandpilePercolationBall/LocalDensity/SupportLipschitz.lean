import SandpilePercolationBall.LocalDensity.SupportLipschitzMoment

/-!
# Support inequalities and the Lipschitz bound for supporting slopes

Let `g : Site d → ℝ` be a function on the lattice and `Φ : Site d → ℝ^d` a coordinate lift (in
the application, the harmonic coordinates of the infinite cluster). A site `x` *supports* `g`
with slope `b ∈ ℝ^d` on a set `A` when it maximizes `g - ⟪b, Φ⟫` over `A`. Equivalently, the
*support gap*
`G_x(y) = g x + ⟪b, Φ y - Φ x⟫ - g y`
is nonnegative on `A`; it vanishes at `y = x`. If `Φ` is harmonic at `z`, then
`L G_x(z) = -L g(z)`. For two supports `(x, b)` and `(x', b')` the support gaps are related by
`G_x(y) = G'_{x'}(y) + G_x(x') + ⟪b - b', Φ y - Φ x'⟫`,
so that `G_x(y) ≥ ⟪b - b', Φ y - Φ x'⟫₊` wherever both support inequalities hold.

## The Lipschitz bound

Let `D = clusterBall ω x s` with `s ≥ 1`, and let `ν` be its harmonic measure seen from `x`.
Since `G_x(x) = 0` and `|L G_x| ≤ M` on `D`, the harmonic mean of `G_x` is at most
`M τ_D(x)`, where `τ_D` is the torsion function of `D`. On the other hand, with
`v = (b - b') / |b - b'|`, the lower bound above and the approximation
`|Φ y - Φ x - (y - x)| ≤ ε s` on the exit set give
`G_x(y) ≥ |b - b'| (⟪v, y - x⟫₊ - ε s - |Φ x - Φ x'|)`,
and the harmonic mean of `⟪v, y - x⟫₊` is at least `(1 / (4 d) - ε) s` when a quadratic lift in
the direction `v` is available (`le_sum_harmonicMeasure_mul_max_inner`). Hence
`|b - b'| ((1 / (4 d) - 2 ε) s - |Φ x - Φ x'|) ≤ M τ_D(x)`,
and `|b - b'| ≤ 8 d M C s` once `τ_D(x) ≤ C s²`, `ε ≤ 1 / (24 d)` and
`|Φ x - Φ x'| ≤ s / (24 d)`.

## Main definitions

* `supportGap g Φ b x`: the support gap `y ↦ g x + ⟪b, Φ y - Φ x⟫ - g y`.

## Main results

* `laplacian_inner_apply`, `sum_harmonicMeasure_mul_inner`: the Laplacian commutes with a fixed
  inner product, and a harmonic lift satisfies the mean value identity in every direction.
* `isMaxOn_iff_forall_supportGap_nonneg`, `supportGap_self`, `supportGap_eq_add`,
  `max_inner_le_supportGap`: the support inequality and the decomposition of support gaps.
* `laplacian_supportGap`, `abs_laplacian_supportGap`: the Laplacian of a support gap.
* `sum_harmonicMeasure_mul_supportGap_le`: the harmonic mean of a support gap is at most
  `M τ_D(x)`.
* `norm_sub_mul_le_torsion`: the Lipschitz bound with explicit error terms.
* `norm_sub_le_of_isMaxOn`, `norm_sub_le_of_isMaxOn_of_dist_le`: the Lipschitz bound
  `|b - b'| ≤ 8 d M C s` for two maximizers.
-/

namespace SandpileBall

open Finset
open scoped InnerProductSpace

variable {d : ℕ} {ω : Config d}

/-! ### Harmonic lifts -/

section Lift

/-- The Laplacian commutes with the inner product against a fixed vector. -/
theorem laplacian_inner_apply (ω : Config d) (b : Space d) (Φ : Site d → Space d) (z : Site d) :
    laplacian ω (fun y => ⟪b, Φ y⟫_ℝ) z = ⟪b, laplacian ω Φ z⟫_ℝ := by
  unfold laplacian
  rw [inner_sum]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [inner_add_right, inner_sub_right, inner_zero_right]

/-- **Mean value identity for a harmonic lift.** Let `D` be a finite set of sites of the infinite
cluster and `Φ : Site d → ℝ^d` harmonic on `D`. For every vector `b` and every `x ∈ D`, the
harmonic mean of `⟪b, Φ⟫` over the exit set of `D` is `⟪b, Φ x⟫`. -/
theorem sum_harmonicMeasure_mul_inner {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) {Φ : Site d → Space d}
    (hΦ : ∀ z ∈ D, laplacian ω Φ z = 0) (b : Space d) {x : Site d} (hx : x ∈ D) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * ⟪b, Φ y⟫_ℝ = ⟪b, Φ x⟫_ℝ :=
  (eq_sum_harmonicMeasure_of_harmonic hD (h := fun y => ⟪b, Φ y⟫_ℝ)
    (fun z hz => by rw [laplacian_inner_apply, hΦ z hz, inner_zero_right]) hx).symm

end Lift

/-! ### Support gaps -/

section SupportGap

variable {g : Site d → ℝ} {Φ : Site d → Space d} {b b' : Space d} {x x' y : Site d}

/-- The *support gap* at `x` with slope `b`: `y ↦ g x + ⟪b, Φ y - Φ x⟫ - g y`, the amount by
which the function `g` lies below its supporting function `g x + ⟪b, Φ · - Φ x⟫`. -/
noncomputable def supportGap (g : Site d → ℝ) (Φ : Site d → Space d) (b : Space d) (x : Site d) :
    Site d → ℝ :=
  fun y => g x + ⟪b, Φ y - Φ x⟫_ℝ - g y

/-- The value of the support gap at a site. -/
theorem supportGap_apply (g : Site d → ℝ) (Φ : Site d → Space d) (b : Space d) (x y : Site d) :
    supportGap g Φ b x y = g x + ⟪b, Φ y - Φ x⟫_ℝ - g y :=
  rfl

/-- The support gap vanishes at the support point. -/
@[simp]
theorem supportGap_self (g : Site d → ℝ) (Φ : Site d → Space d) (b : Space d) (x : Site d) :
    supportGap g Φ b x x = 0 := by
  simp [supportGap]

/-- **The support inequality.** A site `x` maximizes `g - ⟪b, Φ⟫` over a set `A` if and only if
the support gap at `x` with slope `b` is nonnegative on `A`. -/
theorem isMaxOn_iff_forall_supportGap_nonneg {A : Set (Site d)} :
    IsMaxOn (fun y => g y - ⟪b, Φ y⟫_ℝ) A x ↔ ∀ y ∈ A, 0 ≤ supportGap g Φ b x y := by
  rw [isMaxOn_iff]
  refine forall₂_congr fun y _ => ?_
  rw [supportGap_apply, inner_sub_right]
  constructor <;> intro h <;> linarith

/-- **The support inequality.** If `x` maximizes `g - ⟪b, Φ⟫` over `A`, the support gap at `x`
with slope `b` is nonnegative on `A`. -/
theorem supportGap_nonneg_of_isMaxOn {A : Set (Site d)}
    (h : IsMaxOn (fun y => g y - ⟪b, Φ y⟫_ℝ) A x) (hy : y ∈ A) : 0 ≤ supportGap g Φ b x y :=
  isMaxOn_iff_forall_supportGap_nonneg.1 h y hy

/-- **Decomposition of a support gap** along a second support `(x', b')`:
`G_x(y) = G'_{x'}(y) + G_x(x') + ⟪b - b', Φ y - Φ x'⟫`. -/
theorem supportGap_eq_add (g : Site d → ℝ) (Φ : Site d → Space d) (b b' : Space d)
    (x x' y : Site d) :
    supportGap g Φ b x y =
      supportGap g Φ b' x' y + supportGap g Φ b x x' + ⟪b - b', Φ y - Φ x'⟫_ℝ := by
  simp only [supportGap_apply, inner_sub_left, inner_sub_right]
  ring

/-- **Lower bound by a second support.** If `G_x(y) ≥ 0`, `G'_{x'}(y) ≥ 0` and `G_x(x') ≥ 0`,
then `G_x(y) ≥ ⟪b - b', Φ y - Φ x'⟫₊`. -/
theorem max_inner_le_supportGap (hy : 0 ≤ supportGap g Φ b x y)
    (hy' : 0 ≤ supportGap g Φ b' x' y) (hx' : 0 ≤ supportGap g Φ b x x') :
    max ⟪b - b', Φ y - Φ x'⟫_ℝ 0 ≤ supportGap g Φ b x y := by
  rw [supportGap_eq_add g Φ b b' x x' y] at hy ⊢
  refine max_le ?_ hy
  linarith

/-- The Laplacian of a support gap: `L G_x = ⟪b, L Φ⟫ - L g`. -/
theorem laplacian_supportGap (ω : Config d) (g : Site d → ℝ) (Φ : Site d → Space d)
    (b : Space d) (x z : Site d) :
    laplacian ω (supportGap g Φ b x) z = ⟪b, laplacian ω Φ z⟫_ℝ - laplacian ω g z := by
  have h : supportGap g Φ b x =
      fun y => (fun y => (g x - ⟪b, Φ x⟫_ℝ) + ⟪b, Φ y⟫_ℝ) y - g y := by
    funext y
    rw [supportGap_apply, inner_sub_right]
    ring
  rw [h, laplacian_sub_apply, laplacian_add_apply, laplacian_const, laplacian_inner_apply,
    zero_add]

/-- Where the lift `Φ` is harmonic, the Laplacian of a support gap has the same absolute value
as the Laplacian of `g`. -/
theorem abs_laplacian_supportGap {z : Site d} (hΦ : laplacian ω Φ z = 0) :
    |laplacian ω (supportGap g Φ b x) z| = |laplacian ω g z| := by
  rw [laplacian_supportGap, hΦ, inner_zero_right, zero_sub, abs_neg]

/-- **Upper bound for the harmonic mean of a support gap.** Let `D` be a finite set of sites of
the infinite cluster containing `x`. If `Φ` is harmonic on `D` and `|L g| ≤ M` there, then the
harmonic mean from `x` of the support gap at `x` is at most `M τ_D(x)`. -/
theorem sum_harmonicMeasure_mul_supportGap_le {D : Finset (Site d)}
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hx : x ∈ D)
    (hΦ : ∀ z ∈ D, laplacian ω Φ z = 0) {M : ℝ} (hg : ∀ z ∈ D, |laplacian ω g z| ≤ M) :
    ∑ y ∈ exitSet ω D, harmonicMeasure ω D x y * supportGap g Φ b x y ≤ M * torsion ω D x := by
  have h := sum_harmonicMeasure_mul_le hD (G := supportGap g Φ b x)
    (fun z hz => by rw [abs_laplacian_supportGap (hΦ z hz)]; exact hg z hz) hx
  rwa [supportGap_self, zero_add] at h

end SupportGap

/-! ### The Lipschitz bound -/

section Lipschitz

variable {g : Site d → ℝ} {Φ : Site d → Space d} {b b' : Space d} {x x' : Site d}
  {s ε M : ℝ}

/-- Pointwise lower bound for a support gap on the exit set: with `v = (b - b') / |b - b'|`,
`G_x(y) ≥ |b - b'| (⟪v, y - x⟫₊ - ε s - |Φ x - Φ x'|)` wherever both support inequalities hold
and `|Φ y - Φ x - (y - x)| ≤ ε s`. -/
private theorem norm_mul_sub_le_supportGap {y : Site d} {v : Space d}
    (hv : v = ‖b - b'‖⁻¹ • (b - b')) (hy : 0 ≤ supportGap g Φ b x y)
    (hy' : 0 ≤ supportGap g Φ b' x' y) (hx' : 0 ≤ supportGap g Φ b x x')
    (hlin : ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s) :
    ‖b - b'‖ * max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖)
      ≤ supportGap g Φ b x y := by
  set w := b - b' with hw
  have hmax := max_inner_le_supportGap hy hy' hx'
  rw [← hw] at hmax
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have hεs : 0 ≤ ε * s := (norm_nonneg _).trans hlin
  rcases eq_or_ne w 0 with h0 | h0
  · rw [h0, norm_zero, zero_mul, zero_mul, sub_zero]
    exact hy
  have hwv : ∀ u : Space d, ⟪w, u⟫_ℝ = ‖w‖ * ⟪v, u⟫_ℝ := fun u => by
    rw [hv, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_mul]
  have hv1 : ‖v‖ = 1 := by rw [hv]; exact norm_smul_inv_norm h0
  -- `⟪v, Φ y - Φ x'⟫ ≥ ⟪v, y - x⟫ - ε s - |Φ x - Φ x'|`.
  have hsplit : Φ y - Φ x' =
      (toEuclidean y - toEuclidean x) + (Φ y - Φ x - (toEuclidean y - toEuclidean x)) +
        (Φ x - Φ x') := by abel
  have h₁ : -(ε * s) ≤ ⟪v, Φ y - Φ x - (toEuclidean y - toEuclidean x)⟫_ℝ := by
    have := abs_real_inner_le_norm v (Φ y - Φ x - (toEuclidean y - toEuclidean x))
    rw [hv1, one_mul] at this
    linarith [(abs_le.1 this).1]
  have h₂ : -‖Φ x - Φ x'‖ ≤ ⟪v, Φ x - Φ x'⟫_ℝ := by
    have := abs_real_inner_le_norm v (Φ x - Φ x')
    rw [hv1, one_mul] at this
    exact (abs_le.1 this).1
  have h₃ : ⟪v, toEuclidean y - toEuclidean x⟫_ℝ - (ε * s + ‖Φ x - Φ x'‖) ≤
      ⟪v, Φ y - Φ x'⟫_ℝ := by
    rw [hsplit, inner_add_right, inner_add_right]
    linarith
  have h₄ : ‖w‖ * (⟪v, toEuclidean y - toEuclidean x⟫_ℝ - (ε * s + ‖Φ x - Φ x'‖)) ≤
      supportGap g Φ b x y := by
    calc ‖w‖ * (⟪v, toEuclidean y - toEuclidean x⟫_ℝ - (ε * s + ‖Φ x - Φ x'‖))
        ≤ ‖w‖ * ⟪v, Φ y - Φ x'⟫_ℝ := mul_le_mul_of_nonneg_left h₃ hn
      _ = ⟪w, Φ y - Φ x'⟫_ℝ := (hwv _).symm
      _ ≤ max ⟪w, Φ y - Φ x'⟫_ℝ 0 := le_max_left _ _
      _ ≤ supportGap g Φ b x y := hmax
  rcases le_total ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 with hZ | hZ
  · rw [max_eq_right hZ, mul_zero, zero_sub]
    have : 0 ≤ ‖w‖ * (ε * s + ‖Φ x - Φ x'‖) := mul_nonneg hn (by positivity)
    linarith
  · rw [max_eq_left hZ, ← mul_sub]
    exact h₄

/-- **The Lipschitz bound for supporting slopes, with error terms.** Let `x` be a site of the
infinite cluster, `s ≥ 1` and `D = clusterBall ω x s`. Let `(x, b)` and `(x', b')` be two
supports: the support gaps `G_x` (slope `b`) and `G'_{x'}` (slope `b'`) are nonnegative on the
exit set of `D`, and `G_x(x') ≥ 0`. Suppose that on `D` the lift `Φ` is harmonic and
`|L g| ≤ M`, that `|Φ y - Φ x - (y - x)| ≤ ε s` on the exit set, and that for every unit vector
`v` there is a quadratic lift: a function `Q` harmonic on `D` with `|Q x| ≤ ε s²` and
`|Q y - (⟪v, y - x⟫² - |y - x|² / d)| ≤ ε s²` on the exit set. Then
`|b - b'| ((1 / (4 d) - 2 ε) s - |Φ x - Φ x'|) ≤ M τ_D(x)`. -/
theorem norm_sub_mul_le_torsion (hx : x ∈ infiniteCluster ω) (hs : 1 ≤ s)
    (hG : ∀ y ∈ exitSet ω (clusterBall ω x s), 0 ≤ supportGap g Φ b x y)
    (hG' : ∀ y ∈ exitSet ω (clusterBall ω x s), 0 ≤ supportGap g Φ b' x' y)
    (hGx' : 0 ≤ supportGap g Φ b x x')
    (hΦ : ∀ z ∈ clusterBall ω x s, laplacian ω Φ z = 0)
    (hg : ∀ z ∈ clusterBall ω x s, |laplacian ω g z| ≤ M)
    (hlin : ∀ y ∈ exitSet ω (clusterBall ω x s),
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s)
    (hquad : ∀ v : Space d, ‖v‖ = 1 → ∃ Q : Site d → ℝ,
      (∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) ∧ |Q x| ≤ ε * s ^ 2 ∧
      ∀ y ∈ exitSet ω (clusterBall ω x s),
        |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
          ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2) :
    ‖b - b'‖ * ((1 / (4 * d) - 2 * ε) * s - ‖Φ x - Φ x'‖) ≤
      M * torsion ω (clusterBall ω x s) x := by
  set D := clusterBall ω x s with hD
  set E := exitSet ω D with hE
  have hDV : (D : Set (Site d)) ⊆ infiniteCluster ω := coe_clusterBall_subset x s
  have hxD : x ∈ D := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hν₀ : ∀ y ∈ E, 0 ≤ harmonicMeasure ω D x y := fun y _ => harmonicMeasure_nonneg hDV x y
  have hν₁ : ∑ y ∈ E, harmonicMeasure ω D x y = 1 := sum_harmonicMeasure hDV hxD
  have hupper := sum_harmonicMeasure_mul_supportGap_le (b := b) hDV hxD hΦ hg
  rcases eq_or_ne (b - b') 0 with h0 | h0
  · rw [h0, norm_zero, zero_mul]
    exact mul_nonneg ((abs_nonneg _).trans (hg x hxD)) (torsion_nonneg hDV x)
  set v : Space d := ‖b - b'‖⁻¹ • (b - b') with hv
  have hv1 : ‖v‖ = 1 := norm_smul_inv_norm h0
  obtain ⟨Q, hQ, hQx, hQE⟩ := hquad v hv1
  -- The linear lift in the direction `v`.
  have hℓ : ∀ z ∈ D, laplacian ω (fun y => ⟪v, Φ y⟫_ℝ) z = 0 := fun z hz => by
    rw [laplacian_inner_apply, hΦ z hz, inner_zero_right]
  have hℓE : ∀ y ∈ E, |⟪v, Φ y⟫_ℝ - ⟪v, Φ x⟫_ℝ - ⟪v, toEuclidean y - toEuclidean x⟫_ℝ| ≤
      ε * s := fun y hy => by
    rw [← inner_sub_right, ← inner_sub_right]
    calc |⟪v, Φ y - Φ x - (toEuclidean y - toEuclidean x)⟫_ℝ|
        ≤ ‖v‖ * ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * s := by rw [hv1, one_mul]; exact hlin y hy
  have hmoment := le_sum_harmonicMeasure_mul_max_inner hx hs hv1 hℓ hℓE hQ hQx hQE
  -- The lower bound for the harmonic mean of the support gap.
  have hlower : ‖b - b'‖ * ∑ y ∈ E, harmonicMeasure ω D x y *
        max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖) ≤
      ∑ y ∈ E, harmonicMeasure ω D x y * supportGap g Φ b x y := by
    have h₁ : ∑ y ∈ E, harmonicMeasure ω D x y * (‖b - b'‖ *
        max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖)) ≤
        ∑ y ∈ E, harmonicMeasure ω D x y * supportGap g Φ b x y :=
      sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
        (norm_mul_sub_le_supportGap hv (hG y hy) (hG' y hy) hGx' (hlin y hy)) (hν₀ y hy)
    have h₂ : ∑ y ∈ E, harmonicMeasure ω D x y * (‖b - b'‖ *
        max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖)) =
        ‖b - b'‖ * ∑ y ∈ E, harmonicMeasure ω D x y *
          max ⟪v, toEuclidean y - toEuclidean x⟫_ℝ 0 - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hν₁, one_mul, mul_sum]
      congr 1
      exact sum_congr rfl fun y _ => by ring
    linarith
  have h₃ := mul_le_mul_of_nonneg_left hmoment (norm_nonneg (b - b'))
  have h₄ : ‖b - b'‖ * ((1 / (4 * d) - 2 * ε) * s - ‖Φ x - Φ x'‖) =
      ‖b - b'‖ * ((1 / (4 * d) - ε) * s) - ‖b - b'‖ * (ε * s + ‖Φ x - Φ x'‖) := by ring
  linarith

/-- **The Lipschitz bound for supporting slopes.** Let `x` be a site of the infinite cluster,
`s ≥ 1`, `D = clusterBall ω x s`, and let `x` and `x'` maximize `g - ⟪b, Φ⟫` and `g - ⟪b', Φ⟫`
over a set `A` containing `x'` and the exit set of `D`. Suppose that on `D` the lift `Φ` is
harmonic and `|L g| ≤ M`, that the torsion function satisfies `τ_D(x) ≤ C s²`, that
`|Φ y - Φ x - (y - x)| ≤ ε s` on the exit set, and that for every unit vector `v` there is a
function `Q` harmonic on `D` with `|Q x| ≤ ε s²` and `|Q y - (⟪v, y - x⟫² - |y - x|² / d)| ≤ ε s²`
on the exit set. If `ε ≤ 1 / (24 d)` and `|Φ x - Φ x'| ≤ s / (24 d)`, then
`|b - b'| ≤ 8 d M C s`. -/
theorem norm_sub_le_of_isMaxOn {A : Set (Site d)} {C : ℝ} (hx : x ∈ infiniteCluster ω)
    (hs : 1 ≤ s) (hmax : IsMaxOn (fun y => g y - ⟪b, Φ y⟫_ℝ) A x)
    (hmax' : IsMaxOn (fun y => g y - ⟪b', Φ y⟫_ℝ) A x')
    (hEA : (exitSet ω (clusterBall ω x s) : Set (Site d)) ⊆ A) (hx'A : x' ∈ A)
    (hΦ : ∀ z ∈ clusterBall ω x s, laplacian ω Φ z = 0)
    (hg : ∀ z ∈ clusterBall ω x s, |laplacian ω g z| ≤ M)
    (hτ : torsion ω (clusterBall ω x s) x ≤ C * s ^ 2)
    (hlin : ∀ y ∈ exitSet ω (clusterBall ω x s),
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s)
    (hquad : ∀ v : Space d, ‖v‖ = 1 → ∃ Q : Site d → ℝ,
      (∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) ∧ |Q x| ≤ ε * s ^ 2 ∧
      ∀ y ∈ exitSet ω (clusterBall ω x s),
        |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
          ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2)
    (hε : ε ≤ 1 / (24 * d)) (hΦx : ‖Φ x - Φ x'‖ ≤ s / (24 * d)) :
    ‖b - b'‖ ≤ 8 * d * M * C * s := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim b b', sub_self, norm_zero, Nat.cast_zero, mul_zero, zero_mul,
      zero_mul, zero_mul]
  have hD : ((clusterBall ω x s : Finset (Site d)) : Set (Site d)) ⊆ infiniteCluster ω :=
    coe_clusterBall_subset x s
  have hxD : x ∈ clusterBall ω x s := mem_clusterBall.2 ⟨hx, by rw [dist_self]; linarith⟩
  have hM : 0 ≤ M := (abs_nonneg _).trans (hg x hxD)
  have hcore := norm_sub_mul_le_torsion hx hs
    (fun y hy => supportGap_nonneg_of_isMaxOn hmax (hEA hy))
    (fun y hy => supportGap_nonneg_of_isMaxOn hmax' (hEA hy))
    (supportGap_nonneg_of_isMaxOn hmax hx'A) hΦ hg hlin hquad
  -- Scalar algebra.
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hs0 : 0 < s := by linarith
  have hn : 0 ≤ ‖b - b'‖ := norm_nonneg _
  have h₁ : s / (8 * d) ≤ (1 / (4 * d) - 2 * ε) * s - ‖Φ x - Φ x'‖ := by
    have he : (1 / (4 * d) - 2 * (1 / (24 * d))) * s - s / (24 * d) = s / (8 * d) := by
      field_simp
      ring
    have h₂ : (1 / (4 * d) - 2 * (1 / (24 * d))) * s ≤ (1 / (4 * d) - 2 * ε) * s :=
      mul_le_mul_of_nonneg_right (by linarith) hs0.le
    linarith
  have h₂ : ‖b - b'‖ * (s / (8 * d)) ≤ M * (C * s ^ 2) :=
    (mul_le_mul_of_nonneg_left h₁ hn).trans
      (hcore.trans (mul_le_mul_of_nonneg_left hτ hM))
  have h₃ : ‖b - b'‖ * s ≤ 8 * d * M * C * s * s := by
    have he : ‖b - b'‖ * s = 8 * d * (‖b - b'‖ * (s / (8 * d))) := by
      field_simp
    have he' : 8 * d * M * C * s * s = 8 * d * (M * (C * s ^ 2)) := by ring
    rw [he, he']
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  exact le_of_mul_le_mul_right h₃ hs0

/-- **The Lipschitz bound for supporting slopes**, with the smallness of `|Φ x - Φ x'|` derived
from the distance `|x - x'|` and the linear approximation `|Φ x' - Φ x - (x' - x)| ≤ ε s` at
`x'`: under the hypotheses of `norm_sub_le_of_isMaxOn`, if `ε ≤ 1 / (48 d)` and
`|x - x'| ≤ s / (48 d)`, then `|b - b'| ≤ 8 d M C s`. -/
theorem norm_sub_le_of_isMaxOn_of_dist_le {A : Set (Site d)} {C : ℝ}
    (hx : x ∈ infiniteCluster ω) (hs : 1 ≤ s) (hmax : IsMaxOn (fun y => g y - ⟪b, Φ y⟫_ℝ) A x)
    (hmax' : IsMaxOn (fun y => g y - ⟪b', Φ y⟫_ℝ) A x')
    (hEA : (exitSet ω (clusterBall ω x s) : Set (Site d)) ⊆ A) (hx'A : x' ∈ A)
    (hΦ : ∀ z ∈ clusterBall ω x s, laplacian ω Φ z = 0)
    (hg : ∀ z ∈ clusterBall ω x s, |laplacian ω g z| ≤ M)
    (hτ : torsion ω (clusterBall ω x s) x ≤ C * s ^ 2)
    (hlin : ∀ y ∈ exitSet ω (clusterBall ω x s),
      ‖Φ y - Φ x - (toEuclidean y - toEuclidean x)‖ ≤ ε * s)
    (hlin' : ‖Φ x' - Φ x - (toEuclidean x' - toEuclidean x)‖ ≤ ε * s)
    (hquad : ∀ v : Space d, ‖v‖ = 1 → ∃ Q : Site d → ℝ,
      (∀ z ∈ clusterBall ω x s, laplacian ω Q z = 0) ∧ |Q x| ≤ ε * s ^ 2 ∧
      ∀ y ∈ exitSet ω (clusterBall ω x s),
        |Q y - (⟪v, toEuclidean y - toEuclidean x⟫_ℝ ^ 2 -
          ‖toEuclidean y - toEuclidean x‖ ^ 2 / d)| ≤ ε * s ^ 2)
    (hε : ε ≤ 1 / (48 * d)) (hxx' : dist (toEuclidean x) (toEuclidean x') ≤ s / (48 * d)) :
    ‖b - b'‖ ≤ 8 * d * M * C * s := by
  have hs0 : 0 ≤ s := by linarith
  have hε' : ε ≤ 1 / (24 * d) := hε.trans (by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
      gcongr
      norm_num)
  refine norm_sub_le_of_isMaxOn hx hs hmax hmax' hEA hx'A hΦ hg hτ hlin hquad hε' ?_
  have hsplit : Φ x - Φ x' =
      -((Φ x' - Φ x - (toEuclidean x' - toEuclidean x)) + (toEuclidean x' - toEuclidean x)) := by
    abel
  have hεs : ε * s ≤ s / (48 * d) := by
    calc ε * s ≤ 1 / (48 * d) * s := mul_le_mul_of_nonneg_right hε hs0
      _ = s / (48 * d) := by ring
  have hdist : ‖toEuclidean x' - toEuclidean x‖ ≤ s / (48 * d) := by
    rw [← dist_eq_norm, dist_comm]
    exact hxx'
  have he : s / (48 * d) + s / (48 * d) = s / (24 * d) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
      field_simp
      ring
  rw [hsplit, norm_neg]
  calc ‖(Φ x' - Φ x - (toEuclidean x' - toEuclidean x)) + (toEuclidean x' - toEuclidean x)‖
      ≤ ‖Φ x' - Φ x - (toEuclidean x' - toEuclidean x)‖ + ‖toEuclidean x' - toEuclidean x‖ :=
        norm_add_le _ _
    _ ≤ s / (24 * d) := by linarith

end Lipschitz

end SandpileBall
