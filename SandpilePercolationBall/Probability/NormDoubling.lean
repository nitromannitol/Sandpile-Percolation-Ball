import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# A scale at which a decreasing chain of norms is comparable

Let `N 0 ≥ N 1 ≥ ⋯ ≥ N I` be seminorms on a real vector space `E` of finite dimension `r`, with
`N I` definite and `N 0 ≤ c • N I`. If `c ^ r < 3 ^ I` (in particular if `r * log₂ c < I`), then
some index `i < I` satisfies `N i f ≤ 32 (r + 1) N (i + 1) f` for every `f ∈ E`.

The proof compares volumes of unit balls. Write `B_i` for the closed unit ball of `N i` in
coordinates `E ≃ ℝ ^ r`; then `B_0 ⊆ B_1 ⊆ ⋯ ⊆ B_I ⊆ c • B_0`, so `vol B_I ≤ c ^ r vol B_0`.
If the comparison fails at `i`, pick `v` with `N (i + 1) v ≤ 1 < N i v / (32 (r + 1))`. The nine
balls of `N i` of radius `t = r / (r + 1)` centred at `j v / (8 (r + 1))`, `j = 0, …, 8`, lie in
`B_{i + 1}` and are pairwise disjoint, and each has volume `t ^ r vol B_i ≥ vol B_i / 3`, because
`(1 + 1 / r) ^ r ≤ e < 3`. Hence `vol B_{i + 1} ≥ 3 vol B_i`, and the comparison cannot fail at
every `i < I`.

## Main statements

* `SandpileBall.three_mul_volume_closedBall_le`: the volume-tripling step in `Fin r → ℝ`.
* `SandpileBall.exists_simul_index_pi`: the statement for seminorms on `Fin r → ℝ`.
* `SandpileBall.exists_simul_index_of_pow_lt`: the statement on a finite-dimensional real vector
  space, under `c ^ r < 3 ^ I`.
* `SandpileBall.exists_simul_index`: the same under `r * log₂ c < I`.
* `SandpileBall.exists_simul_index_of_finrank_le`: the same with `r` only an upper bound for the
  dimension, for `c ≥ 1`.
* `SandpileBall.exists_simul_index_of_norm`: the same on a normed space, for
  `a ‖f‖ ≤ N I f` and `N 0 f ≤ b ‖f‖`, under `r * log₂ (b / a) < I`.
-/

open MeasureTheory Module Set Pointwise

namespace SandpileBall

/-! ### Seminorms on `Fin r → ℝ` -/

section Pi

variable {r : ℕ}

/-- A seminorm on `Fin r → ℝ` is bounded by a positive multiple of the sup norm. -/
lemma exists_seminorm_le_mul_norm_pi (p : Seminorm ℝ (Fin r → ℝ)) :
    ∃ b > 0, ∀ x, p x ≤ b * ‖x‖ := by
  classical
  refine ⟨∑ j, p (Pi.single j 1) + 1, by positivity, fun x ↦ ?_⟩
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin r → ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc p x = p (∑ j, x j • (Pi.single j 1 : Fin r → ℝ)) := by rw [← hx]
    _ ≤ ∑ j, p (x j • (Pi.single j 1 : Fin r → ℝ)) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
    _ = ∑ j, ‖x j‖ * p (Pi.single j 1) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ j, ‖x‖ * p (Pi.single j 1) := by
        gcongr with j
        exact norm_le_pi_norm x j
    _ ≤ (∑ j, p (Pi.single j 1) + 1) * ‖x‖ := by
        rw [← Finset.mul_sum, add_mul, one_mul, mul_comm]
        exact le_add_of_nonneg_right (norm_nonneg x)

/-- Every seminorm on `Fin r → ℝ` is continuous. -/
lemma continuous_seminorm_pi (p : Seminorm ℝ (Fin r → ℝ)) : Continuous p := by
  obtain ⟨b, hb, hp⟩ := exists_seminorm_le_mul_norm_pi p
  refine Seminorm.continuous (r := 1)
    (Filter.mem_of_superset (Metric.ball_mem_nhds 0 (inv_pos.2 hb)) fun x hx ↦ ?_)
  rw [Seminorm.mem_ball_zero]
  rw [mem_ball_zero_iff] at hx
  calc p x ≤ b * ‖x‖ := hp x
    _ < b * b⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hb.ne'

/-- A definite seminorm on `Fin r → ℝ` dominates a positive multiple of the sup norm. -/
lemma exists_mul_norm_le_seminorm_pi (p : Seminorm ℝ (Fin r → ℝ))
    (hp : ∀ x, p x = 0 → x = 0) : ∃ a > 0, ∀ x, a * ‖x‖ ≤ p x := by
  rcases subsingleton_or_nontrivial (Fin r → ℝ) with hs | hs
  · refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [Subsingleton.elim x 0, norm_zero, mul_zero]
    exact apply_nonneg p 0
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : Fin r → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) (continuous_seminorm_pi p).continuousOn
  have hx₀' : x₀ ≠ 0 := by
    rintro rfl
    simp at hx₀
  have ha : 0 < p x₀ := (apply_nonneg p _).lt_of_ne fun h ↦ hx₀' (hp _ h.symm)
  refine ⟨p x₀, ha, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hx' : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']
  have h : p x₀ ≤ p (‖x‖⁻¹ • x) := hmin hu
  rw [map_smul_eq_mul, norm_inv, norm_norm] at h
  calc p x₀ * ‖x‖ ≤ ‖x‖⁻¹ * p x * ‖x‖ := by gcongr
    _ = p x := by field_simp

/-- Closed balls of a seminorm on `Fin r → ℝ` are measurable. -/
lemma measurableSet_seminorm_closedBall (p : Seminorm ℝ (Fin r → ℝ)) (x : Fin r → ℝ)
    (t : ℝ) : MeasurableSet (p.closedBall x t) :=
  (isClosed_le ((continuous_seminorm_pi p).comp (continuous_id.sub continuous_const))
    continuous_const).measurableSet

/-- The volume of a closed ball of radius `t > 0` of a seminorm on `Fin r → ℝ` is `t ^ r` times
the volume of its closed unit ball. -/
lemma volume_seminorm_closedBall (p : Seminorm ℝ (Fin r → ℝ)) (x : Fin r → ℝ) {t : ℝ}
    (ht : 0 < t) :
    volume (p.closedBall x t) = ENNReal.ofReal (t ^ r) * volume (p.closedBall 0 1) := by
  have h1 : p.closedBall x t = x +ᵥ p.closedBall 0 t := by
    rw [Seminorm.vadd_closedBall, vadd_eq_add, add_zero]
  have h2 : p.closedBall 0 t = t • p.closedBall 0 1 := by
    rw [Seminorm.smul_closedBall_zero (norm_pos_iff.2 ht.ne'), Real.norm_eq_abs, abs_of_pos ht,
      mul_one]
  rw [h1, measure_vadd, h2, Measure.addHaar_smul, finrank_fin_fun, abs_of_pos (pow_pos ht r)]

/-- The closed unit ball of a seminorm on `Fin r → ℝ` has positive volume. -/
lemma volume_seminorm_closedBall_pos (p : Seminorm ℝ (Fin r → ℝ)) :
    0 < volume (p.closedBall 0 1) := by
  obtain ⟨b, hb, hp⟩ := exists_seminorm_le_mul_norm_pi p
  refine (Metric.measure_closedBall_pos volume 0 (inv_pos.2 hb)).trans_le
    (measure_mono fun x hx ↦ ?_)
  rw [Seminorm.mem_closedBall_zero]
  rw [mem_closedBall_zero_iff] at hx
  calc p x ≤ b * ‖x‖ := hp x
    _ ≤ b * b⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ hb.ne'

/-- The closed unit ball of a definite seminorm on `Fin r → ℝ` has finite volume. -/
lemma volume_seminorm_closedBall_lt_top (p : Seminorm ℝ (Fin r → ℝ))
    (hp : ∀ x, p x = 0 → x = 0) : volume (p.closedBall 0 1) < ⊤ := by
  obtain ⟨a, ha, hpa⟩ := exists_mul_norm_le_seminorm_pi p hp
  refine (measure_mono fun x hx ↦ ?_).trans_lt
    (measure_closedBall_lt_top (x := (0 : Fin r → ℝ)) (r := a⁻¹))
  rw [Seminorm.mem_closedBall_zero] at hx
  rw [mem_closedBall_zero_iff]
  calc ‖x‖ = a⁻¹ * (a * ‖x‖) := by field_simp
    _ ≤ a⁻¹ * 1 := by gcongr; exact (hpa x).trans hx
    _ = a⁻¹ := mul_one _

end Pi

/-! ### The volume-tripling step -/

/-- `(r / (r + 1)) ^ r ≥ 1 / 3`, since `(1 + 1 / r) ^ r ≤ e < 3`. -/
lemma inv_three_le_div_add_one_pow (r : ℕ) : (3 : ℝ)⁻¹ ≤ ((r : ℝ) / (r + 1)) ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h1 : (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp 1 := by
    calc (1 + 1 / (r : ℝ)) ^ r ≤ Real.exp (1 / r) ^ r := by
          gcongr
          linarith [Real.add_one_le_exp (1 / (r : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hr'.ne']
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h4 : ((r : ℝ) / (r + 1)) ^ r = ((1 + 1 / (r : ℝ)) ^ r)⁻¹ := by
    rw [← inv_pow]
    congr 1
    field_simp
  rw [h4]
  exact inv_anti₀ (by positivity) (h1.trans h3.le)

/-- **Volume tripling.** Let `q ≤ p` be seminorms on `Fin r → ℝ`. If some `v` satisfies
`q v ≤ 1` and `p v > 32 (r + 1)`, then the closed unit ball of `q` has at least three times the
volume of the closed unit ball of `p`: it contains the nine pairwise disjoint balls of `p` of
radius `r / (r + 1)` centred at `j v / (8 (r + 1))`, `j = 0, …, 8`. -/
theorem three_mul_volume_closedBall_le {r : ℕ} {p q : Seminorm ℝ (Fin r → ℝ)}
    (hqp : ∀ x, q x ≤ p x) {v : Fin r → ℝ} (hqv : q v ≤ 1) (hpv : 32 * (r + 1) < p v) :
    3 * volume (p.closedBall 0 1) ≤ volume (q.closedBall 0 1) := by
  set s : ℝ := 1 / (8 * (r + 1)) with hs
  set t : ℝ := r / (r + 1) with ht
  have hr1 : (0 : ℝ) < r + 1 := by positivity
  have hs0 : 0 < s := by positivity
  have hst : 8 * s + t = 1 := by
    rw [hs, ht]
    field_simp
    ring
  have ht1 : t < 1 := by
    rw [ht, div_lt_one hr1]
    linarith
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hpv
    linarith
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with rfl | h
    · exact absurd (Subsingleton.elim v 0) hv0
    · exact h
  have ht0 : 0 < t := by positivity
  have hsv : 4 < s * p v := by
    have : s * (32 * (r + 1)) = 4 := by
      rw [hs]
      field_simp
      norm_num
    rw [← this]
    gcongr
  let S : ℕ → Set (Fin r → ℝ) := fun j ↦ p.closedBall (((j : ℝ) * s) • v) t
  have hsub : (⋃ j ∈ Finset.range 9, S j) ⊆ q.closedBall 0 1 := by
    refine iUnion₂_subset fun j hj y hy ↦ ?_
    rw [Finset.mem_range] at hj
    rw [Seminorm.mem_closedBall] at hy
    rw [Seminorm.mem_closedBall_zero]
    have hj8 : (j : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.1 hj
    calc q y = q ((y - ((j : ℝ) * s) • v) + ((j : ℝ) * s) • v) := by rw [sub_add_cancel]
      _ ≤ q (y - ((j : ℝ) * s) • v) + q (((j : ℝ) * s) • v) := map_add_le_add q _ _
      _ = q (y - ((j : ℝ) * s) • v) + (j : ℝ) * s * q v := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      _ ≤ t + 8 * s * 1 := by
          gcongr
          exact (hqp _).trans hy
      _ = 1 := by linarith
  have hdisj : (↑(Finset.range 9) : Set ℕ).PairwiseDisjoint S := by
    intro j _ k _ hjk
    refine Set.disjoint_left.2 fun y hyj hyk ↦ ?_
    have hyj' : p (y - ((j : ℝ) * s) • v) ≤ t := hyj
    have hyk' : p (y - ((k : ℝ) * s) • v) ≤ t := hyk
    have hjk' : 1 ≤ |(j : ℝ) - k| := by
      rcases Nat.lt_or_gt_of_ne hjk with h | h
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h1 : p ((((j : ℝ) - k) * s) • v) ≤ 2 * t := by
      have : (((j : ℝ) - k) * s) • v
          = (y - ((k : ℝ) * s) • v) - (y - ((j : ℝ) * s) • v) := by
        rw [sub_mul, sub_smul]
        abel
      rw [this]
      linarith [map_sub_le_add p (y - ((k : ℝ) * s) • v) (y - ((j : ℝ) * s) • v)]
    have h2 : s * p v ≤ p ((((j : ℝ) - k) * s) • v) := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hs0, mul_assoc]
      calc s * p v = 1 * (s * p v) := (one_mul _).symm
        _ ≤ |(j : ℝ) - k| * (s * p v) := by gcongr
    linarith
  have hmeas : ∀ j ∈ Finset.range 9, MeasurableSet (S j) :=
    fun j _ ↦ measurableSet_seminorm_closedBall p _ _
  have hvol : ∀ j, volume (S j) = ENNReal.ofReal (t ^ r) * volume (p.closedBall 0 1) :=
    fun j ↦ volume_seminorm_closedBall p _ ht0
  have hnum : (3 : ENNReal) ≤ 9 * ENNReal.ofReal (t ^ r) := by
    have h3 : (3 : ℝ) ≤ 9 * t ^ r := by
      have := inv_three_le_div_add_one_pow r
      rw [← ht] at this
      linarith
    calc (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
      _ ≤ ENNReal.ofReal (9 * t ^ r) := ENNReal.ofReal_le_ofReal h3
      _ = 9 * ENNReal.ofReal (t ^ r) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          norm_num
  calc 3 * volume (p.closedBall 0 1)
      ≤ 9 * ENNReal.ofReal (t ^ r) * volume (p.closedBall 0 1) := by gcongr
    _ = ∑ j ∈ Finset.range 9, volume (S j) := by
        simp only [hvol, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        norm_num
        ring
    _ = volume (⋃ j ∈ Finset.range 9, S j) := (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ volume (q.closedBall 0 1) := measure_mono hsub

/-! ### Comparable consecutive norms -/

section Chain

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- In a chain of seminorms that decreases up to index `I`, later members are smaller. -/
lemma seminorm_le_of_le_of_le {I : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) {i j : ℕ} (hij : i ≤ j) (hjI : j ≤ I) (f : E) :
    N j f ≤ N i f := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (hmono j (by omega) f).trans (ih (by omega))

/-- If `N I ≤ N 0 ≤ c • N I` with `N I` definite on a nontrivial space, then `c > 0`. -/
lemma pos_of_seminorm_le_mul [Nontrivial E] {I : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) (hdef : ∀ f, N I f = 0 → f = 0) {c : ℝ}
    (hc : ∀ f, N 0 f ≤ c * N I f) : 0 < c := by
  obtain ⟨f, hf⟩ := exists_ne (0 : E)
  have hI : 0 < N I f := (apply_nonneg _ _).lt_of_ne fun h ↦ hf (hdef f h.symm)
  have h0 : N I f ≤ N 0 f := seminorm_le_of_le_of_le N hmono (Nat.zero_le I) le_rfl f
  by_contra hcn
  push Not at hcn
  have := mul_nonpos_of_nonpos_of_nonneg hcn hI.le
  linarith [hc f]

end Chain

/-- **Comparable consecutive norms, coordinate version.** Let `N 0, N 1, …` be seminorms on
`Fin r → ℝ`, decreasing up to index `I`, with `N I` definite and `N 0 ≤ c • N I`. If
`c ^ r < 3 ^ I`, then some `i < I` satisfies `N i f ≤ 32 (r + 1) N (i + 1) f` for all `f`. -/
theorem exists_simul_index_pi {r I : ℕ} (N : ℕ → Seminorm ℝ (Fin r → ℝ))
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) (hdef : ∀ f, N I f = 0 → f = 0) {c : ℝ}
    (hc : ∀ f, N 0 f ≤ c * N I f) (hI : c ^ r < 3 ^ I) :
    ∃ i < I, ∀ f, N i f ≤ 32 * (r + 1) * N (i + 1) f := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hI0 : 0 < I := by
      rcases Nat.eq_zero_or_pos I with rfl | h
      · norm_num at hI
      · exact h
    refine ⟨0, hI0, fun f ↦ ?_⟩
    rw [Subsingleton.elim f 0, map_zero, map_zero, mul_zero]
  have : NeZero r := ⟨hr.ne'⟩
  have hc0 : 0 < c := pos_of_seminorm_le_mul N hmono hdef hc
  have hpos : ∀ i ≤ I, ∀ f, f ≠ 0 → 0 < N i f := fun i hi f hf ↦
    ((apply_nonneg _ _).lt_of_ne fun h ↦ hf (hdef f h.symm)).trans_le
      (seminorm_le_of_le_of_le N hmono hi le_rfl f)
  by_contra hfail
  push Not at hfail
  set V : ℕ → ENNReal := fun i ↦ volume ((N i).closedBall 0 1) with hV
  have hstep : ∀ i < I, 3 * V i ≤ V (i + 1) := by
    intro i hi
    obtain ⟨w, hw⟩ := hfail i hi
    have hw0 : w ≠ 0 := by
      rintro rfl
      simp at hw
    have hq := hpos (i + 1) hi w hw0
    refine three_mul_volume_closedBall_le (hmono i hi) (v := (N (i + 1) w)⁻¹ • w) ?_ ?_
    · rw [map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hq, inv_mul_cancel₀ hq.ne']
    · rw [map_smul_eq_mul, norm_inv, Real.norm_eq_abs, abs_of_pos hq, inv_mul_eq_div,
        lt_div_iff₀ hq]
      exact hw
  have hchain : ∀ k ≤ I, 3 ^ k * V 0 ≤ V k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      calc 3 ^ (k + 1) * V 0 = 3 * (3 ^ k * V 0) := by ring
        _ ≤ 3 * V k := by gcongr; exact ih (by omega)
        _ ≤ V (k + 1) := hstep k (by omega)
  have htop : V I ≤ ENNReal.ofReal (c ^ r) * V 0 := by
    calc V I ≤ volume ((N 0).closedBall 0 c) := by
          refine measure_mono fun f hf ↦ ?_
          rw [Seminorm.mem_closedBall_zero] at hf ⊢
          calc N 0 f ≤ c * N I f := hc f
            _ ≤ c * 1 := by gcongr
            _ = c := mul_one c
      _ = ENNReal.ofReal (c ^ r) * V 0 := volume_seminorm_closedBall (N 0) 0 hc0
  have hV0 : V 0 ≠ 0 := (volume_seminorm_closedBall_pos (N 0)).ne'
  have hVI : V I ≠ ⊤ := (volume_seminorm_closedBall_lt_top (N I) hdef).ne
  have hV0' : V 0 ≠ ⊤ := by
    refine ne_top_of_le_ne_top hVI ((le_mul_of_one_le_left' ?_).trans (hchain I le_rfl))
    exact one_le_pow₀ (by norm_num)
  have h := (hchain I le_rfl).trans htop
  rw [ENNReal.mul_le_mul_iff_left hV0 hV0'] at h
  have h' : (3 : ℝ) ^ I ≤ c ^ r := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_pow (by norm_num)]
    simpa using h
  linarith

section General

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- **Comparable consecutive norms.** Let `N 0, N 1, …` be seminorms on a real vector space `E`
of finite dimension `r`, decreasing up to index `I`, with `N I` definite and `N 0 ≤ c • N I`. If
`c ^ r < 3 ^ I`, then some `i < I` satisfies `N i f ≤ 32 (r + 1) N (i + 1) f` for all `f ∈ E`. -/
theorem exists_simul_index_of_pow_lt {I : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) (hdef : ∀ f, N I f = 0 → f = 0) {c : ℝ}
    (hc : ∀ f, N 0 f ≤ c * N I f) (hI : c ^ finrank ℝ E < 3 ^ I) :
    ∃ i < I, ∀ f, N i f ≤ 32 * (finrank ℝ E + 1) * N (i + 1) f := by
  let e := (Module.finBasis ℝ E).equivFun
  let N' : ℕ → Seminorm ℝ (Fin (finrank ℝ E) → ℝ) := fun i ↦ (N i).comp e.symm.toLinearMap
  have hN' : ∀ i x, N' i x = N i (e.symm x) := fun _ _ ↦ rfl
  obtain ⟨i, hi, h⟩ := exists_simul_index_pi N'
    (fun i hi x ↦ by simpa only [hN'] using hmono i hi (e.symm x))
    (fun x hx ↦ e.symm.injective (by rw [map_zero]; exact hdef _ hx))
    (fun x ↦ by simpa only [hN'] using hc (e.symm x)) hI
  refine ⟨i, hi, fun f ↦ ?_⟩
  simpa only [hN', LinearEquiv.symm_apply_apply] using h (e f)

/-- **Comparable consecutive norms**, under the logarithmic condition `r * log₂ c < I`. Let
`N 0, N 1, …` be seminorms on a real vector space `E` of finite dimension `r`, decreasing up to
index `I`, with `N I` definite and `N 0 ≤ c • N I`. Then some `i < I` satisfies
`N i f ≤ 32 (r + 1) N (i + 1) f` for all `f ∈ E`. -/
theorem exists_simul_index {I : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) (hdef : ∀ f, N I f = 0 → f = 0) {c : ℝ}
    (hc : ∀ f, N 0 f ≤ c * N I f) (hI : finrank ℝ E * Real.logb 2 c < I) :
    ∃ i < I, ∀ f, N i f ≤ 32 * (finrank ℝ E + 1) * N (i + 1) f := by
  refine exists_simul_index_of_pow_lt N hmono hdef hc ?_
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hr : finrank ℝ E = 0 := finrank_zero_of_subsingleton
    rw [hr, pow_zero]
    rw [hr, Nat.cast_zero, zero_mul, Nat.cast_pos] at hI
    exact one_lt_pow₀ (by norm_num) hI.ne'
  have hc0 : 0 < c := pos_of_seminorm_le_mul N hmono hdef hc
  have h2 : c ^ finrank ℝ E < 2 ^ I := by
    rw [← Real.log_lt_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.logb, mul_div_assoc', div_lt_iff₀ hl] at hI
    exact hI
  exact h2.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) I)

/-- **Comparable consecutive norms**, with an upper bound `r` for the dimension. Let
`N 0, N 1, …` be seminorms on a real vector space `E` with `finrank ℝ E ≤ r`, decreasing up to
index `I`, with `N I` definite and `N 0 ≤ c • N I` for some `c ≥ 1`. If `r * log₂ c < I`, then
some `i < I` satisfies `N i f ≤ 32 (r + 1) N (i + 1) f` for all `f ∈ E`. -/
theorem exists_simul_index_of_finrank_le {I r : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) (hdef : ∀ f, N I f = 0 → f = 0) {c : ℝ}
    (hc1 : 1 ≤ c) (hc : ∀ f, N 0 f ≤ c * N I f) (hr : finrank ℝ E ≤ r)
    (hI : r * Real.logb 2 c < I) :
    ∃ i < I, ∀ f, N i f ≤ 32 * (r + 1) * N (i + 1) f := by
  have hl : 0 ≤ Real.logb 2 c := Real.logb_nonneg (by norm_num) hc1
  have hr' : (finrank ℝ E : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨i, hi, h⟩ := exists_simul_index N hmono hdef hc
    ((mul_le_mul_of_nonneg_right hr' hl).trans_lt hI)
  refine ⟨i, hi, fun f ↦ (h f).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by gcongr) (apply_nonneg _ _)

end General

/-- **Comparable consecutive norms**, with the comparison to a reference norm. Let `N 0, N 1, …`
be seminorms on a finite-dimensional real normed space `E` of dimension `r`, decreasing up to
index `I`, with `a ‖f‖ ≤ N I f` and `N 0 f ≤ b ‖f‖` for some `a > 0`. If `r * log₂ (b / a) < I`,
then some `i < I` satisfies `N i f ≤ 32 (r + 1) N (i + 1) f` for all `f ∈ E`. -/
theorem exists_simul_index_of_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : ℕ} (N : ℕ → Seminorm ℝ E)
    (hmono : ∀ i < I, ∀ f, N (i + 1) f ≤ N i f) {a b : ℝ} (ha : 0 < a)
    (hNI : ∀ f, a * ‖f‖ ≤ N I f) (hN0 : ∀ f, N 0 f ≤ b * ‖f‖)
    (hI : finrank ℝ E * Real.logb 2 (b / a) < I) :
    ∃ i < I, ∀ f, N i f ≤ 32 * (finrank ℝ E + 1) * N (i + 1) f := by
  refine exists_simul_index N hmono (fun f hf ↦ ?_) (fun f ↦ ?_) hI
  · have := hNI f
    rw [hf] at this
    exact norm_eq_zero.1 (le_antisymm (le_of_mul_le_mul_left (by simpa using this) ha)
      (norm_nonneg f))
  · rcases eq_or_ne f 0 with rfl | hf
    · simp
    have hf' : 0 < ‖f‖ := norm_pos_iff.2 hf
    have hb : 0 ≤ b := by
      have := (apply_nonneg (N 0) f).trans (hN0 f)
      exact nonneg_of_mul_nonneg_left this hf'
    calc N 0 f ≤ b * ‖f‖ := hN0 f
      _ = b / a * (a * ‖f‖) := by field_simp
      _ ≤ b / a * N I f := by gcongr; exact hNI f

end SandpileBall
