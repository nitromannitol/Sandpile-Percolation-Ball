import SandpilePercolationBall.LocalDensity.ChildComparisonCell
import SandpilePercolationBall.LocalDensity.ChildComparisonLimit
import SandpilePercolationBall.Lifts.ForcingLimitScale

/-!
# Quantitative bounds for the median claim

* **The child error at fixed `k`** (`eventually_childError_le`). With the child radius
  `m = ⌊l / (K k)⌋`, the ratio `l / m` is eventually at most `2 K k`. If the interpolation error
  is `e₁`, the lift error is `ε₄ l²` and the anchor distance is `δ l`, then bounding
  `(δ l + A)² ≤ 2 δ² l² + 2 A²` splits the child error into
  `2 (l / m)² (e₁ + ε₄ + D δ²) ≤ 8 (K k)² (e₁ + ε₄ + D δ²)` and a remainder with vanishing errors,
  which tends to zero (`tendsto_childError`).
* **Counts against a geometric decay** (`eventually_count_mul_exp_lt`). If `ε + c L ≤ a / 2`, then
  for `k ≥ 1` the product `e^{ε k} (L k)^{e₁} (C k + 5)^{e₂} e^{c L k} e^{-a k}` is at most
  `L^{e₁} (C + 5)^{e₂} k^{e₁ + e₂} e^{-a k / 2}`, which tends to zero.
* **The child centres** (`childCentre_injective`, `norm_childCentre_le`). The `j`-th coordinates
  of the child centres of a row differ by multiples of `⌊l / k⌋`, so they are distinct once
  `⌊l / k⌋ > 0`; and the centre `z_t` is within `d + n` of `l X_t`, with `|X_t| ≤ R₀`.
* **Cluster sites near every point at linear scale**
  (`HasDensityInput.eventually_exists_mem_infiniteCluster_dist_le`). Apply the density of the
  rescaled cluster sites `x / l` in the ball of radius `R` to the point `z / l`.

## Main statements

* `eventually_childError_le`
* `eventually_count_mul_exp_lt`
* `childCentre_injective`, `norm_childCentre_le`
* `HasDensityInput.eventually_exists_mem_infiniteCluster_dist_le`
-/

open Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The child error at fixed `k` -/

/-- For `N ≤ l`, the quotient `m = ⌊l / N⌋` satisfies `1 ≤ m` and `l ≤ 2 N m`. -/
private lemma le_two_mul_mul_natDiv {N : ℕ} (hN : 0 < N) {l : ℕ} (hl : N ≤ l) :
    (l : ℝ) ≤ 2 * N * ((l / N : ℕ) : ℝ) ∧ (1 : ℝ) ≤ ((l / N : ℕ) : ℝ) := by
  have hm : 1 ≤ l / N := (Nat.le_div_iff_mul_le hN).2 (by simpa using hl)
  have hlt : (l : ℝ) < N * ((l / N : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ l hN
  have hm' : (1 : ℝ) ≤ ((l / N : ℕ) : ℝ) := by exact_mod_cast hm
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  refine ⟨?_, hm'⟩
  linarith [mul_nonneg hN0 (sub_nonneg.2 hm')]

/-- **The child error for fixed `k`.** With interpolation error `e₁`, lift error `ε₄ l²` and
anchor distance `δ l`, the child error at the radii `l` and `m = ⌊l / (K k)⌋` is eventually at
most `8 (K k)² (e₁ + ε₄ + D δ²) + τ`. -/
theorem eventually_childError_le {K k : ℕ} (hKk : 0 < K * k) {c D A : ℝ} (hD : 0 ≤ D)
    {e₁ ε₄ δ : ℝ} (he₁ : 0 ≤ e₁) (hε₄ : 0 ≤ ε₄) {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ l : ℕ in atTop, childError c D A e₁ (ε₄ * (l : ℝ) ^ 2) (δ * l) l (l / (K * k)) ≤
      8 * ((K * k : ℕ) : ℝ) ^ 2 * (e₁ + ε₄ + D * δ ^ 2) + τ := by
  have hlim := tendsto_childError hKk c D A (e₁ := fun _ => 0) (e₄ := fun _ => 0)
    (ρ := fun _ => A) tendsto_const_nhds (by simp) (tendsto_const_div_atTop_nhds_zero_nat A)
  filter_upwards [(tendsto_order.1 hlim).2 τ hτ, eventually_ge_atTop (K * k)] with l hl hlN
  set N : ℕ := K * k with hN
  have hl' : childError c D A 0 0 A l (l / N) < τ := hl
  obtain ⟨hlm, hm1⟩ := le_two_mul_mul_natDiv hKk hlN
  set m : ℝ := ((l / N : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by linarith
  have hS : 0 ≤ e₁ + ε₄ + D * δ ^ 2 := by positivity
  have e : childError c D A e₁ (ε₄ * (l : ℝ) ^ 2) (δ * l) l (l / N) =
      childError c D A 0 0 A l (l / N) +
        (2 * (l : ℝ) ^ 2 * e₁ + 2 * (ε₄ * (l : ℝ) ^ 2) +
          D * ((δ * l + A) ^ 2 - (A + A) ^ 2)) / m ^ 2 := by
    simp only [childError, ← hm]
    ring
  have h₁ : D * ((δ * l + A) ^ 2 - (A + A) ^ 2) ≤ D * (2 * δ ^ 2 * (l : ℝ) ^ 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ * l - A), sq_nonneg A]) hD
  have h₂ : (l : ℝ) ^ 2 ≤ (2 * N * m) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlm 2
  have h₃ : (2 * (l : ℝ) ^ 2 * e₁ + 2 * (ε₄ * (l : ℝ) ^ 2) +
      D * ((δ * l + A) ^ 2 - (A + A) ^ 2)) / m ^ 2 ≤
        8 * (N : ℝ) ^ 2 * (e₁ + ε₄ + D * δ ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h₄ := mul_le_mul_of_nonneg_right h₂ hS
    nlinarith
  rw [e]
  linarith

/-! ### Subexponential counts against a geometric decay -/

/-- **Subexponential counts against a geometric decay.** If `a > 0` and `ε + c L ≤ a / 2`, then
for every `q > 0`, eventually `e^{ε k} (L k)^{e₁} (C k + 5)^{e₂} e^{c L k} e^{-a k} < q`. -/
theorem eventually_count_mul_exp_lt {L c ε a C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (ha : 0 < a)
    (h : ε + c * L ≤ a / 2) (e₁ e₂ : ℕ) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ k : ℕ in atTop, Real.exp (ε * k) * (L * k) ^ e₁ * (C * k + 5) ^ e₂ *
      Real.exp (c * (L * k)) * Real.exp (-(a * k)) < q := by
  set M : ℝ := L ^ e₁ * (C + 5) ^ e₂ / (a / 2) ^ (e₁ + e₂) with hM
  have hlim : Tendsto (fun k : ℕ => M * ((a / 2 * k) ^ (e₁ + e₂) * Real.exp (-(a / 2 * k))))
      atTop (𝓝 0) := by
    have h₀ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (e₁ + e₂)).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos ha))).const_mul M
    rw [mul_zero] at h₀
    exact h₀
  filter_upwards [(tendsto_order.1 hlim).2 q hq, eventually_ge_atTop 1] with k hk hk1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hexp : ε * k + c * (L * k) + -(a * k) ≤ -(a / 2 * k) := by
    have := mul_le_mul_of_nonneg_right h (by linarith : (0 : ℝ) ≤ k)
    linarith
  have hCk : C * k + 5 ≤ (C + 5) * k := by linarith
  refine lt_of_le_of_lt ?_ hk
  calc Real.exp (ε * k) * (L * k) ^ e₁ * (C * k + 5) ^ e₂ * Real.exp (c * (L * k)) *
        Real.exp (-(a * k))
      = (L * k) ^ e₁ * (C * k + 5) ^ e₂ * Real.exp (ε * k + c * (L * k) + -(a * k)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ ≤ (L * k) ^ e₁ * ((C + 5) * k) ^ e₂ * Real.exp (-(a / 2 * k)) := by gcongr
    _ = M * ((a / 2 * k) ^ (e₁ + e₂) * Real.exp (-(a / 2 * k))) := by
        have ha' : a ≠ 0 := ha.ne'
        simp only [hM, mul_pow, pow_add, div_pow]
        field_simp

/-! ### The child centres -/

/-- Distinct positions on a row have distinct child centres once `l ≥ k`. -/
theorem childCentre_injective {b : Fin d → ℝ} {k : ℕ} {j : Fin d} {n : ℕ}
    {row : {l : Fin d // l ≠ j} → Fin n} {l : ℕ} (hl : 0 < l / k) :
    Function.Injective (childCentre b k j row l) := by
  intro t t' h
  have h' := congr_fun h j
  simp only [childCentre, ↓reduceIte, add_right_inj, Nat.cast_inj] at h'
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right hl h')

/-- The child centres stay within `R₀ l + d + n` of the origin when the cube lies in the ball of
radius `R₀`. -/
theorem norm_childCentre_le {b : Fin d → ℝ} {L : ℝ} (hL : 0 ≤ L) {k : ℕ} (hk : 0 < k)
    {j : Fin d} {row : {l : Fin d // l ≠ j} → Fin (cellCount L k)} {l : ℕ} {R₀ : ℝ}
    (hR : ∀ X ∈ cube b L, ‖X‖ ≤ R₀) (t : Fin (cellCount L k)) :
    ‖toEuclidean (childCentre b k j row l t)‖ ≤ R₀ * l + (d + cellCount L k) := by
  have ha := dist_childCentre_le (b := b) (row := row) (l := l) hk t
  have h₁ : ‖(l : ℝ) • cellCenter b k (rowCell j row t)‖ ≤ R₀ * l := by
    rw [norm_smul, Real.norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (hR _ (cellCenter_mem_cube b hL hk _)) (Nat.cast_nonneg l)
  have h₂ := norm_le_norm_add_norm_sub' (toEuclidean (childCentre b k j row l t))
    ((l : ℝ) • cellCenter b k (rowCell j row t))
  rw [← dist_eq_norm] at h₂
  linarith

/-! ### Cluster sites near every point at linear scale -/

/-- **Sites of the cluster near every point at linear scale.** Under the density input, for every
`R` and `δ > 0`, eventually every site `z` with `|z| ≤ R l` has a site of the infinite cluster
within distance `δ l`. -/
theorem HasDensityInput.eventually_exists_mem_infiniteCluster_dist_le {θ : ℝ} (hθ : 0 < θ)
    {ω : Config d} (hdens : HasDensityInput d θ ω) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, ∀ z : Site d, ‖toEuclidean z‖ ≤ R * l →
      ∃ y ∈ infiniteCluster ω, dist (toEuclidean y) (toEuclidean z) ≤ δ * l := by
  filter_upwards [hdens.eventually_exists_mem_ball hθ tendsto_natCast_atTop_atTop R hδ,
    eventually_gt_atTop 0] with l hl hl0 z hz
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl0
  have hY : ‖(l : ℝ)⁻¹ • toEuclidean z‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl', inv_mul_le_iff₀ hl']
    linarith
  obtain ⟨y, hy, hyz⟩ := hl _ hY
  refine ⟨y, hy, ?_⟩
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl', inv_mul_lt_iff₀ hl',
    ← dist_eq_norm] at hyz
  linarith

end SandpileBall
