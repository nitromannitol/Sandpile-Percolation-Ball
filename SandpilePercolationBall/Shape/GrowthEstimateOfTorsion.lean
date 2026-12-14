import SandpilePercolationBall.Sandpile.Growth
import SandpilePercolationBall.Green.Normalized
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth of the odometer from the torsion estimate

Let `u` be the odometer of the sandpile started from `n` grains at a site `o`, `s` its final
heights, and `w = u + (2 d + 1)⁻¹ s`. Suppose that the torsion function of the cluster ball
`B_r(y)` of the infinite cluster satisfies, uniformly for centres `y` in a polynomially large
box and radii `r` between `(log l)^{C₂}` and `l^{C₀}`,
`τ(x) = (r² - |x - y|²)₊ / (2 d κ) + O(ε r²)` on the infinite cluster.
Then `w` grows quadratically: for every `C, e > 0` and all large scales `l`, if `x` lies in the
box `[-C l, C l]^d`, at distance at least `e l` from `o`, with `w x > 0`, then `w ≥ c (e l)²`
somewhere in the ball of radius `e l / 2` about `x`.

The proof applies the iterated doubling estimate `IsOdometer.exists_le_apply_of_torsion_logb`
with radii `r = A √(w y) + (log l)^{C₂}`. For such a radius the torsion estimate gives the bound
`τ ≤ r² / (2 d κ) + ε r²` and the lower bound `τ y ≥ r² / (2 d κ) - ε r²` at the centre, which
is the input of the doubling step.

* `growth_of_torsion_estimate`: the growth estimate, with `c = 1 / (256 A²)` where
  `A = 3 d κ (2 d + 1) + 1`.
-/

open Filter Asymptotics

namespace SandpileBall

variable {d : ℕ}

/-! ### Asymptotics in the scale -/

private lemma tendsto_natCast_real : Tendsto (fun l : ℕ => (l : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop

/-- `log^s` is eventually at most `l`. -/
private lemma eventually_log_rpow_le (s : ℝ) :
    ∀ᶠ l : ℕ in atTop, Real.log l ^ s ≤ l := by
  have h := ((isLittleO_log_rpow_rpow_atTop (s := 1) s one_pos).comp_tendsto
    tendsto_natCast_real).bound one_pos
  filter_upwards [h, eventually_ge_atTop 1] with l hl h1
  have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
  simp only [Function.comp, Real.rpow_one, Real.norm_eq_abs, one_mul] at hl
  exact (le_abs_self _).trans (hl.trans_eq (abs_of_nonneg (by linarith)))

private lemma isLittleO_const_rpow (c : ℝ) {r : ℝ} (hr : 0 < r) :
    (fun _ : ℝ => c) =o[atTop] fun x : ℝ => x ^ r :=
  isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hr)))

private lemma eventually_polylog (C₂ a e : ℝ) (ha : 0 < a) (he : 0 < e) :
    ∀ᶠ l : ℕ in atTop, (Real.logb 2 (a * (l : ℝ) ^ 2) + 1) * (Real.log l ^ C₂ + 1) ≤ e * l := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (fun x : ℝ => Real.logb 2 (a * x ^ 2) + 1) =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) := by
    have hlog := (isLittleO_log_rpow_atTop hhalf).const_mul_left (2 / Real.log 2)
    have := hlog.add (isLittleO_const_rpow (Real.log a / Real.log 2 + 1) hhalf)
    refine this.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.logb, Real.log_mul ha.ne' (by positivity), Real.log_pow]
    push_cast
    ring
  have h2 : (fun x : ℝ => Real.log x ^ C₂ + 1) =o[atTop] fun x : ℝ => x ^ (1 / 2 : ℝ) :=
    (isLittleO_log_rpow_rpow_atTop C₂ hhalf).add (isLittleO_const_rpow 1 hhalf)
  have h3 := ((h1.mul h2).comp_tendsto tendsto_natCast_real).bound he
  filter_upwards [h3, eventually_ge_atTop 1] with l hl h1
  have h1' : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have hsq : (l : ℝ) ^ (1 / 2 : ℝ) * (l : ℝ) ^ (1 / 2 : ℝ) = l := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  simp only [Function.comp, norm_mul, Real.norm_eq_abs] at hl
  have habs : |(l : ℝ)| = l := abs_of_nonneg (Nat.cast_nonneg l)
  rw [← abs_mul, ← abs_mul, hsq, habs] at hl
  exact (le_abs_self _).trans hl

/-! ### Scalar algebra -/

private lemma coord_bound_aux (C e L : ℝ) (hL : 0 ≤ L) (h : |C| + e / 2 ≤ L) :
    C * L + e * L / 2 ≤ L ^ 2 := by
  nlinarith [le_abs_self C, mul_le_mul_of_nonneg_right h hL]

private lemma sqrt_scale_aux {A e L : ℝ} (hA : 0 < A) (he : 0 ≤ e) (hL : 0 ≤ L) :
    A * √(1 / (256 * A ^ 2) * (e * L) ^ 2) = e * L / 16 := by
  have : 1 / (256 * A ^ 2) * (e * L) ^ 2 = (e * L / (16 * A)) ^ 2 := by
    field_simp
    ring
  rw [this, Real.sqrt_sq (by positivity)]
  field_simp

private lemma sq_ge_aux {A K w r : ℝ} (hA : 1 ≤ A) (hK : K ≤ A) (hw : 0 ≤ w)
    (hr : A * √w ≤ r) : K * w ≤ r ^ 2 := by
  have h0 : 0 ≤ A * √w := by positivity
  have h1 : (A * √w) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ h0 hr 2
  rw [mul_pow, Real.sq_sqrt hw] at h1
  nlinarith [mul_nonneg (sub_nonneg.2 hA) hw, mul_nonneg (sub_nonneg.2 hK) hw,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hA) hw) (by linarith : (0 : ℝ) ≤ A)]

private lemma two_mul_lt_three_mul_aux {q r2 t : ℝ} (hq : 0 < q) (hr : 0 < r2)
    (ht : r2 / q - 1 / (10 * q) * r2 ≤ t) :
    2 * (r2 / q + 1 / (10 * q) * r2) < 3 * t := by
  have h0 : 0 < r2 / q := by positivity
  have h1 : 1 / (10 * q) * r2 = r2 / q / 10 := by field_simp
  rw [h1] at ht ⊢
  linarith

private lemma three_mul_le_aux {κ w r2 : ℝ} (hd : 0 < (d : ℝ)) (hκ : 0 < κ) (hr : 0 ≤ r2)
    (h : 3 * d * κ * (2 * d + 1) * w ≤ r2) :
    3 * w ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * (r2 / (2 * d * κ) + 1 / (10 * (2 * d * κ)) * r2) := by
  have h1 : 2 * (2 * d + 1 : ℝ)⁻¹ * (r2 / (2 * d * κ)) = r2 / ((2 * d + 1) * d * κ) := by
    field_simp
  have h2 : 3 * w ≤ r2 / ((2 * d + 1) * d * κ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h3 : 0 ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * (1 / (10 * (2 * d * κ)) * r2) := by positivity
  rw [mul_add]
  linarith

/-! ### The torsion data for the doubling step -/

section Witness

variable {ω : Config d}

/-- If the torsion function of the cluster ball `B_r(y)` satisfies
`τ(x) = (r² - |x - y|²)₊ / (2 d κ) + O(ε r²)` on the infinite cluster, with `ε = 1 / (20 d κ)`,
then `M' = r² / (2 d κ) + ε r²` bounds `τ`, is more than `2 / 3` of `τ y`, and
`M' ≥ 3 w / (2 η)` as soon as `r² ≥ 3 d κ (2 d + 1) w`. -/
private lemma exists_torsion_witness (hd : 0 < (d : ℝ)) {κ : ℝ} (hκ : 0 < κ) {y : Site d}
    {r w : ℝ} (hy : y ∈ infiniteCluster ω) (hr : 0 < r) (hw : 3 * d * κ * (2 * d + 1) * w ≤ r ^ 2)
    (h : ∀ x ∈ infiniteCluster ω,
      |torsion ω (clusterBall ω y r) x -
        max 0 (r ^ 2 - dist (toEuclidean x) (toEuclidean y) ^ 2) / (2 * d * κ)| ≤
          1 / (10 * (2 * d * κ)) * r ^ 2) :
    ∃ M', (∀ z, torsion ω (clusterBall ω y r) z ≤ M') ∧
      2 * M' < 3 * torsion ω (clusterBall ω y r) y ∧ 3 * w ≤ 2 * (2 * d + 1 : ℝ)⁻¹ * M' := by
  have hq : 0 < 2 * (d : ℝ) * κ := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  refine ⟨r ^ 2 / (2 * d * κ) + 1 / (10 * (2 * d * κ)) * r ^ 2, fun z => ?_, ?_,
    three_mul_le_aux hd hκ hr2.le hw⟩
  · by_cases hz : z ∈ infiniteCluster ω
    · have h1 := (abs_le.1 (h z hz)).2
      have h2 : max 0 (r ^ 2 - dist (toEuclidean z) (toEuclidean y) ^ 2) ≤ r ^ 2 :=
        max_le hr2.le (by linarith [sq_nonneg (dist (toEuclidean z) (toEuclidean y))])
      have h3 := div_le_div_of_nonneg_right h2 hq.le
      linarith
    · rw [torsion_eq_zero_of_notMem (fun hzB => hz (coe_clusterBall_subset y r hzB))]
      positivity
  · have h1 := (abs_le.1 (h y hy)).1
    rw [dist_self, max_eq_right (by simp [hr2.le])] at h1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h1
    exact two_mul_lt_three_mul_aux hq hr2 (by linarith)

end Witness

/-! ### The growth estimate -/

section Growth

variable {ω : Config d}

/-- A site `y` with `0 < u y + (2 d + 1)⁻¹ s y` (where `s` is the vector of final heights) other
than the source lies in the infinite cluster: either it fires, or it carries a grain and then
it is next to a site that fires. -/
private lemma mem_infiniteCluster_of_pos_add {o : Site d} {n : ℕ} {u : Site d → ℕ}
    (hu : IsOdometer ω o n u) {y : Site d} (hyo : y ≠ o)
    (hy : 0 < (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) :
    y ∈ infiniteCluster ω := by
  by_cases hu0 : 0 < u y
  · exact hu.mem_infiniteCluster_of_pos hu0
  have hu0' : u y = 0 := by omega
  have hs : 0 < heights ω o n u y := by
    rw [hu0', Nat.cast_zero, zero_add] at hy
    have := pos_of_mul_pos_right hy (by positivity : (0 : ℝ) ≤ (2 * d + 1 : ℝ)⁻¹)
    exact_mod_cast this
  rcases exists_pos_of_heights_pos hs with h | h | ⟨z, hyz, hz⟩
  · exact absurd h hu0
  · exact absurd h hyo
  · exact mem_infiniteCluster_of_openAdj (hu.mem_infiniteCluster_of_pos hz) hyz.symm

/-- Coordinates of a site at Euclidean distance at most `t` from `x`. -/
private lemma abs_apply_le_of_dist_le {x y : Site d} {t : ℝ}
    (h : dist (toEuclidean y) (toEuclidean x) ≤ t) (i : Fin d) :
    |(y i : ℝ)| ≤ |(x i : ℝ)| + t := by
  have h1 := (PiLp.dist_apply_le (toEuclidean y) (toEuclidean x) i).trans h
  rw [Real.dist_eq, toEuclidean_apply, toEuclidean_apply] at h1
  linarith [abs_sub_abs_le_abs_sub (y i : ℝ) (x i : ℝ)]

end Growth

/-- **Growth of the odometer from the torsion estimate.** Suppose that, on the cluster balls
`B_r(y)` of the infinite cluster with centre in the box `[-l^{C₀}, l^{C₀}]^d` and radius
`(log l)^{C₂} ≤ r ≤ l^{C₀}`, the torsion function satisfies
`|τ(x) - (r² - |x - y|²)₊ / (2 d κ)| ≤ ε r²` on the infinite cluster for large `l` (for every
`C₀` and `ε > 0`). Then there is `c > 0` such that for all `C, e > 0` and all large `l`, for every
odometer `u` with source `o` and final heights `s`, every site `x` of the box `[-C l, C l]^d`
at distance at least `e l` from `o` where `w = u + (2 d + 1)⁻¹ s` is positive, there is a site `y`
within distance `e l / 2` of `x` with `w y ≥ c (e l)²`. -/
theorem growth_of_torsion_estimate (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ) {ω : Config d} {C₂ : ℝ}
    (htors : ∀ C₀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop, ∀ y : Site d,
      (∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ C₀) → ∀ r : ℝ, Real.log l ^ C₂ ≤ r → r ≤ (l : ℝ) ^ C₀ →
      ∀ x ∈ infiniteCluster ω,
        |torsion ω (clusterBall ω y r) x -
          max 0 (r ^ 2 - dist (toEuclidean x) (toEuclidean y) ^ 2) / (2 * d * κ)| ≤ ε * r ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ C e : ℝ, 0 < e → ∀ᶠ l : ℕ in atTop,
      ∀ (o : Site d) (n : ℕ) (u : Site d → ℕ), IsOdometer ω o n u →
      ∀ x : Site d, (∀ i, (|x i| : ℝ) ≤ C * l) → e * l ≤ dist (toEuclidean x) (toEuclidean o) →
      0 < (u x : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u x →
      ∃ y, dist (toEuclidean y) (toEuclidean x) ≤ e * l / 2 ∧
        c * (e * l) ^ 2 ≤ (u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hK : 0 ≤ 3 * (d : ℝ) * κ * (2 * d + 1) := by positivity
  obtain ⟨A, hA1, hAK⟩ : ∃ A : ℝ, 1 ≤ A ∧ 3 * d * κ * (2 * d + 1) ≤ A :=
    ⟨3 * d * κ * (2 * d + 1) + 1, by linarith, by linarith⟩
  have hApos : 0 < A := by linarith
  refine ⟨1 / (256 * A ^ 2), by positivity, fun C e he => ?_⟩
  have E1 := htors 2 (1 / (10 * (2 * d * κ))) (by positivity)
  have E3 : ∀ᶠ l : ℕ in atTop, C * l + e * l / 2 ≤ (l : ℝ) ^ 2 :=
    (tendsto_natCast_real.eventually_ge_atTop (|C| + e / 2)).mono fun l hl =>
      coord_bound_aux C e l (Nat.cast_nonneg l) hl
  have E4 : ∀ᶠ l : ℕ in atTop, e * l / 16 + Real.log l ^ C₂ ≤ (l : ℝ) ^ 2 := by
    filter_upwards [tendsto_natCast_real.eventually_ge_atTop (e / 16 + 1),
      eventually_log_rpow_le C₂] with l hl hP
    linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) l)]
  have E5 : ∀ᶠ l : ℕ in atTop, (2 * d + 1 : ℝ)⁻¹ ≤ 1 / (256 * A ^ 2) * (e * l) ^ 2 := by
    have : Tendsto (fun l : ℕ => 1 / (256 * A ^ 2) * ((e * (l : ℝ)) ^ 2)) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_natCast_real.const_mul_atTop he)).const_mul_atTop (by positivity)
    exact this.eventually_ge_atTop _
  have E6 := eventually_polylog C₂ ((2 * d + 1) * (1 / (256 * A ^ 2) * e ^ 2)) (e / 4)
    (by positivity) (by positivity)
  filter_upwards [E1, eventually_ge_atTop 1, E3, E4, E5, E6] with l h1 hl1 h3 h4 h5 h6
  intro o n u hu x hx hxo hx0
  have hL1 : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hel : 0 < e * l := mul_pos he (by linarith)
  have hP0 : 0 ≤ Real.log l ^ C₂ := Real.rpow_nonneg (Real.log_nonneg hL1) _
  have hsM := sqrt_scale_aux hApos he.le (Nat.cast_nonneg (α := ℝ) l)
  have hM6 : (2 * d + 1) * (1 / (256 * A ^ 2) * (e * (l : ℝ)) ^ 2) =
      (2 * d + 1) * (1 / (256 * A ^ 2) * e ^ 2) * (l : ℝ) ^ 2 := by ring
  have hM1 : 1 ≤ (2 * d + 1 : ℝ) * (1 / (256 * A ^ 2) * (e * l) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 * d + 1)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  rw [← hM6] at h6
  have hlb : 0 ≤ Real.logb 2 ((2 * d + 1 : ℝ) * (1 / (256 * A ^ 2) * (e * l) ^ 2)) :=
    Real.logb_nonneg one_lt_two hM1
  generalize hMdef : 1 / (256 * A ^ 2) * (e * (l : ℝ)) ^ 2 = M at *
  generalize hPdef : Real.log (l : ℝ) ^ C₂ = P at *
  have hPle : P ≤ 7 * (e * l) / 16 := by
    linarith [mul_nonneg hlb (by linarith : (0 : ℝ) ≤ P + 1)]
  have h4A : 4 * A * √M = e * l / 4 := by rw [mul_assoc, hsM]; ring
  have hT : 4 * A * √M + (Real.logb 2 ((2 * d + 1) * M) + 1) * (P + 1) ≤ e * l / 2 := by
    linarith
  have ho : e * l / 2 + (A * √M + P) ≤ dist (toEuclidean o) (toEuclidean x) := by
    rw [dist_comm, hsM]
    linarith
  refine (hu.exists_le_apply_of_torsion_logb hApos.le hP0 ho ?_ hx0 h5 hT).imp
    fun y hy => ⟨hy.2.trans hT, hy.1⟩
  intro y hyx hw0 hwM
  have hyo : y ≠ o := by
    rintro rfl
    rw [dist_comm] at hxo
    linarith
  have hyV := mem_infiniteCluster_of_pos_add hu hyo hw0
  have hsq : √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) ≤ √M :=
    Real.sqrt_le_sqrt hwM.le
  have hAs : A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) ≤ e * l / 16 := by
    rw [← hsM]
    exact mul_le_mul_of_nonneg_left hsq hApos.le
  have hApos' : 0 < A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) :=
    mul_pos hApos (Real.sqrt_pos.2 hw0)
  have hcoord : ∀ i, (|y i| : ℝ) ≤ (l : ℝ) ^ (2 : ℝ) := fun i => by
    rw [Real.rpow_two]
    linarith [abs_apply_le_of_dist_le hyx i, hx i]
  have hrL : A * √((u y : ℝ) + (2 * d + 1 : ℝ)⁻¹ * heights ω o n u y) + P ≤
      (l : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    linarith
  exact exists_torsion_witness hdpos hκ hyV (by linarith)
    (sq_ge_aux hA1 hAK hw0.le (le_add_of_nonneg_right hP0))
    (h1 y hcoord _ (le_add_of_nonneg_left hApos'.le) hrL)

end SandpileBall
