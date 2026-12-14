import SandpilePercolationBall.Continuum.HarmonicEstimates
import Mathlib.Analysis.Calculus.Taylor

/-!
# Taylor expansion of harmonic functions and the Liouville theorem with polynomial growth

Let `E` be a finite-dimensional real inner product space of dimension `n`. For `W : E → ℝ`, a
center `x₀` and an order `j`, the Taylor polynomial is
`T_j W(X) = ∑_{k ≤ j} (k!)⁻¹ D^k W(x₀)(X - x₀, …, X - x₀)` (`taylorPoly W x₀ j`).

* `abs_sub_taylorPoly_le`: Taylor's theorem with remainder. If `W` is `C^{j+1}` on an open set
  containing the segment `[x₀, X]` and `‖D^{j+1} W‖ ≤ C` on that segment, then
  `|W(X) - T_j W(X)| ≤ C ‖X - x₀‖^{j+1} / j!`.
* `HarmonicOnNhd.abs_sub_taylorPoly_le`: if `W` is harmonic on `ball x₀ s` with `|W| ≤ B`, then
  `|W(X) - T_j W(X)| ≤ C(n, j) B (‖X - x₀‖ / s)^{j+1}` for `‖X - x₀‖ ≤ s / 2`, with
  `C(n, j) = harmonicTaylorConst n j` (`HarmonicOnNhd.abs_sub_taylorPoly_zero_le` at `x₀ = 0`).
* **Liouville theorem** (`HarmonicOnNhd.iteratedFDeriv_eq_zero_of_abs_le`,
  `HarmonicOnNhd.eq_taylorPoly_of_abs_le`): a function harmonic on the whole space with
  `|W(X)| ≤ B (1 + ‖X‖)^j` satisfies `D^{j+1} W = 0` and equals its Taylor polynomial of order `j`
  at any center. The same holds under the weaker growth condition `W = o(‖X‖^{j+1})`
  (`HarmonicOnNhd.iteratedFDeriv_eq_zero_of_isLittleO`,
  `HarmonicOnNhd.eq_taylorPoly_of_isLittleO`). In particular bounded harmonic functions
  (`HarmonicOnNhd.eq_of_abs_le`) and harmonic functions of sublinear growth
  (`HarmonicOnNhd.eq_of_isLittleO`) are constant.
* The `IsWeakHarmonicOn.*` versions state the same results for continuous weakly harmonic
  functions.

## Proof

Taylor's theorem is the one-dimensional `taylor_mean_remainder_bound` applied to
`t ↦ W(x₀ + t (X - x₀))`, whose `k`-th derivative is `D^k W(x₀ + t (X - x₀))(X - x₀, …)`. For
harmonic `W`, the remainder is bounded by the interior derivative estimates on balls of radius
`s / 2` centered on the segment. For the Liouville theorem, the interior estimate on `ball x r`
gives `‖D^{j+1} W(x)‖ ≤ C (M + ε (2 r)^{j+1}) / r^{j+1}`, which is small for large `r`; Taylor's
theorem with `C = 0` then identifies `W` with its Taylor polynomial.
-/

open MeasureTheory InnerProductSpace Set Filter Topology Metric Function Module Asymptotics
open scoped Nat

namespace SandpileBall

/-! ### Taylor polynomials -/

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : E → ℝ}

/-- The Taylor polynomial of order `j` of `W` at `x₀`:
`T_j W(X) = ∑_{k ≤ j} (k!)⁻¹ D^k W(x₀)(X - x₀, …, X - x₀)`. -/
noncomputable def taylorPoly (W : E → ℝ) (x₀ : E) (j : ℕ) (X : E) : ℝ :=
  ∑ k ∈ Finset.range (j + 1), (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k W x₀ (fun _ => X - x₀)

theorem taylorPoly_zero_center (W : E → ℝ) (j : ℕ) (X : E) :
    taylorPoly W 0 j X =
      ∑ k ∈ Finset.range (j + 1), (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k W 0 (fun _ => X) := by
  simp [taylorPoly]

@[simp]
theorem taylorPoly_order_zero (W : E → ℝ) (x₀ X : E) : taylorPoly W x₀ 0 X = W x₀ := by
  simp [taylorPoly]

/-- The derivatives of `t ↦ W(x₀ + t v)` are the iterated derivatives of `W` along `v`. -/
theorem iteratedDeriv_comp_add_smul {U : Set E} (hU : IsOpen U) {x₀ v : E} {m : ℕ}
    (hW : ContDiffOn ℝ m W U) {t : ℝ} (ht : x₀ + t • v ∈ U) {k : ℕ} (hk : k ≤ m) :
    iteratedDeriv k (fun t => W (x₀ + t • v)) t =
      iteratedFDeriv ℝ k W (x₀ + t • v) (fun _ => v) := by
  set L : ℝ →L[ℝ] E := ContinuousLinearMap.toSpanSingleton ℝ v
  set U' : Set E := (fun y => x₀ + y) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hLU' : IsOpen (L ⁻¹' U') := hU'.preimage L.continuous
  have hf : ContDiffOn ℝ m (fun y => W (x₀ + y)) U' :=
    hW.comp (contDiff_const.add contDiff_id).contDiffOn fun y hy => hy
  have htL : L t ∈ U' := by simpa [U', L] using ht
  have h1 := L.iteratedFDerivWithin_comp_right hf hU'.uniqueDiffOn hLU'.uniqueDiffOn htL
    (by exact_mod_cast hk)
  rw [iteratedFDerivWithin_of_isOpen k hLU' htL, iteratedFDerivWithin_of_isOpen k hU' htL,
    iteratedFDeriv_comp_add_left] at h1
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ k ((fun y => W (x₀ + y)) ∘ L) t (fun _ => 1) = _
  rw [h1]
  simp [L]

/-- **Taylor's theorem with remainder.** If `W` is `C^{j+1}` on an open set `U` containing the
segment `[x₀, X]` and `‖D^{j+1} W‖ ≤ C` on that segment, then
`|W(X) - T_j W(X)| ≤ C ‖X - x₀‖^{j+1} / j!`. -/
theorem abs_sub_taylorPoly_le {U : Set E} (hU : IsOpen U) {x₀ X : E} {j : ℕ}
    (hW : ContDiffOn ℝ (j + 1) W U) (hseg : segment ℝ x₀ X ⊆ U) {C : ℝ}
    (hC : ∀ y ∈ segment ℝ x₀ X, ‖iteratedFDeriv ℝ (j + 1) W y‖ ≤ C) :
    |W X - taylorPoly W x₀ j X| ≤ C * ‖X - x₀‖ ^ (j + 1) / j ! := by
  set v := X - x₀
  set g : ℝ → ℝ := fun t => W (x₀ + t • v)
  set S : Set ℝ := (fun t : ℝ => x₀ + t • v) ⁻¹' U
  have hS : IsOpen S := hU.preimage (by fun_prop)
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • v ∈ segment ℝ x₀ X := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have hIS : Icc (0 : ℝ) 1 ⊆ S := fun t ht => hseg (hseg' t ht)
  have hg : ContDiffOn ℝ (j + 1) g S :=
    hW.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun t ht => ht
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ≤ j + 1,
      iteratedDerivWithin k g (Icc 0 1) t = iteratedFDeriv ℝ k W (x₀ + t • v) (fun _ => v) := by
    intro t ht k hk
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      ((hg.contDiffAt (hS.mem_nhds (hIS ht))).of_le (by exact_mod_cast hk)) ht]
    exact iteratedDeriv_comp_add_smul hU hW (hIS ht) hk
  have hrem := taylor_mean_remainder_bound (f := g) (C := C * ‖v‖ ^ (j + 1)) zero_le_one
    (hg.mono hIS) (right_mem_Icc.2 zero_le_one) fun t ht => by
      rw [hderiv t ht (j + 1) le_rfl, Real.norm_eq_abs]
      refine ((iteratedFDeriv ℝ (j + 1) W (x₀ + t • v)).le_opNorm _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right (hC _ (hseg' t ht)) (by positivity)
  have htaylor : taylorWithinEval g j (Icc 0 1) 0 1 = taylorPoly W x₀ j X := by
    rw [taylor_within_apply, taylorPoly]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hderiv 0 (left_mem_Icc.2 zero_le_one) k
      (by have := Finset.mem_range.1 hk; omega)]
    simp [v]
  have hg1 : g 1 = W X := by simp [g, v]
  rw [htaylor, hg1, Real.norm_eq_abs] at hrem
  simpa using hrem

end Taylor

/-! ### Growth conditions -/

section Growth

variable {E : Type*} [NormedAddCommGroup E] {W : E → ℝ}

/-- A continuous function with `W = o(‖X‖^{j+1})` at infinity satisfies, for every `ε > 0`,
`|W(X)| ≤ M + ε ‖X‖^{j+1}` for some `M`. -/
theorem exists_le_add_of_isLittleO {j : ℕ} (hc : Continuous W)
    (h : W =o[cocompact E] fun X => ‖X‖ ^ (j + 1)) :
    ∀ ε > 0, ∃ M, ∀ X, |W X| ≤ M + ε * ‖X‖ ^ (j + 1) := by
  intro ε hε
  obtain ⟨K, hK, hKε⟩ := mem_cocompact.1 (h.def hε)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, fun X => ?_⟩
  have hX : 0 ≤ ε * ‖X‖ ^ (j + 1) := by positivity
  by_cases hXK : X ∈ K
  · have := hM X hXK
    rw [Real.norm_eq_abs] at this
    linarith [le_max_left M 0]
  · have := hKε hXK
    simp only [mem_ofPred_eq, Real.norm_eq_abs, abs_pow, abs_norm] at this
    linarith [le_max_right M 0]

/-- Polynomial growth `|W(X)| ≤ B (1 + ‖X‖)^j` implies, for every `ε > 0`,
`|W(X)| ≤ M + ε ‖X‖^{j+1}` for some `M`. -/
theorem exists_le_add_of_abs_le {j : ℕ} {B : ℝ} (hB : ∀ X, |W X| ≤ B * (1 + ‖X‖) ^ j) :
    ∀ ε > 0, ∃ M, ∀ X, |W X| ≤ M + ε * ‖X‖ ^ (j + 1) := by
  intro ε hε
  have hB0 : 0 ≤ B := by simpa using (abs_nonneg _).trans (hB 0)
  set T := max 1 (B * 2 ^ j / ε)
  refine ⟨B * (1 + T) ^ j, fun X => (hB X).trans ?_⟩
  have hX : 0 ≤ ε * ‖X‖ ^ (j + 1) := by positivity
  rcases le_total ‖X‖ T with hXT | hXT
  · have : B * (1 + ‖X‖) ^ j ≤ B * (1 + T) ^ j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) j) hB0
    linarith
  · have h1 : 1 ≤ ‖X‖ := (le_max_left _ _).trans hXT
    have h2 : B * 2 ^ j ≤ ε * ‖X‖ := by
      have := (le_max_right 1 (B * 2 ^ j / ε)).trans hXT
      rwa [div_le_iff₀ hε, mul_comm ‖X‖] at this
    have h3 : B * (1 + ‖X‖) ^ j ≤ ε * ‖X‖ ^ (j + 1) :=
      calc B * (1 + ‖X‖) ^ j ≤ B * (2 * ‖X‖) ^ j :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) j) hB0
        _ = B * 2 ^ j * ‖X‖ ^ j := by rw [mul_pow, mul_assoc]
        _ ≤ ε * ‖X‖ * ‖X‖ ^ j := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ε * ‖X‖ ^ (j + 1) := by rw [pow_succ]; ring
    have : 0 ≤ B * (1 + T) ^ j := by positivity
    linarith

end Growth

/-! ### Taylor expansion of harmonic functions -/

section Harmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {W : E → ℝ}

/-- The constant `2^{j+1} C(n, j + 1) / j!` of the Taylor estimate for harmonic functions. -/
noncomputable def harmonicTaylorConst (n j : ℕ) : ℝ :=
  2 ^ (j + 1) * harmonicDerivConst n (j + 1) / j !

theorem harmonicTaylorConst_nonneg (n j : ℕ) : 0 ≤ harmonicTaylorConst n j :=
  div_nonneg (mul_nonneg (by positivity) (harmonicDerivConst_nonneg n (j + 1))) (by positivity)

/-- **Taylor expansion of harmonic functions.** If `W` is harmonic on `ball x₀ s` and `|W| ≤ B`
there, then for `‖X - x₀‖ ≤ s / 2`,
`|W(X) - T_j W(X)| ≤ C(n, j) B (‖X - x₀‖ / s)^{j+1}` with `C(n, j) = harmonicTaylorConst n j`. -/
theorem HarmonicOnNhd.abs_sub_taylorPoly_le {x₀ X : E} {s B : ℝ} (hs : 0 < s)
    (hW : HarmonicOnNhd W (ball x₀ s)) (hB : ∀ y ∈ ball x₀ s, |W y| ≤ B) (j : ℕ)
    (hX : ‖X - x₀‖ ≤ s / 2) :
    |W X - taylorPoly W x₀ j X| ≤
      harmonicTaylorConst (finrank ℝ E) j * B * (‖X - x₀‖ / s) ^ (j + 1) := by
  have hseg : segment ℝ x₀ X ⊆ closedBall x₀ (s / 2) :=
    (convex_closedBall x₀ (s / 2)).segment_subset (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall, dist_eq_norm])
  have hsub : ∀ y ∈ closedBall x₀ (s / 2), ball y (s / 2) ⊆ ball x₀ s := fun y hy =>
    ball_subset_ball' (by rw [mem_closedBall] at hy; linarith)
  have h := SandpileBall.abs_sub_taylorPoly_le (j := j) isOpen_ball
    (HarmonicOnNhd.contDiffOn_enat (n := j + 1) hW)
    (hseg.trans (closedBall_subset_ball (by linarith)))
    (C := harmonicDerivConst (finrank ℝ E) (j + 1) * B / (s / 2) ^ (j + 1)) fun y hy =>
      HarmonicOnNhd.norm_iteratedFDeriv_le (by positivity) (hW.mono (hsub y (hseg hy)))
        (fun w hw => hB w (hsub y (hseg hy) hw)) (j + 1)
  refine h.trans_eq ?_
  rw [harmonicTaylorConst, div_pow, div_pow]
  field_simp

/-- **Taylor expansion of harmonic functions at the origin.** If `W` is harmonic on `ball 0 s`
and `|W| ≤ B` there, then `|W(X) - T_j W(X)| ≤ C(n, j) B (‖X‖ / s)^{j+1}` for `‖X‖ ≤ s / 2`,
where `T_j W(X) = ∑_{k ≤ j} (k!)⁻¹ D^k W(0)(X, …, X)` (`taylorPoly_zero_center`). -/
theorem HarmonicOnNhd.abs_sub_taylorPoly_zero_le {X : E} {s B : ℝ} (hs : 0 < s)
    (hW : HarmonicOnNhd W (ball 0 s)) (hB : ∀ y ∈ ball 0 s, |W y| ≤ B) (j : ℕ)
    (hX : ‖X‖ ≤ s / 2) :
    |W X - taylorPoly W 0 j X| ≤ harmonicTaylorConst (finrank ℝ E) j * B * (‖X‖ / s) ^ (j + 1) := by
  simpa using HarmonicOnNhd.abs_sub_taylorPoly_le hs hW hB j (X := X) (by simpa using hX)

/-! ### Liouville theorems -/

/-- A function harmonic on the whole space with `|W(X)| ≤ M + ε ‖X‖^{j+1}` for every `ε > 0`
(and some `M` depending on `ε`) has vanishing derivatives of order `j + 1`. -/
theorem HarmonicOnNhd.iteratedFDeriv_eq_zero_of_le_add (hW : HarmonicOnNhd W univ) {j : ℕ}
    (hgrowth : ∀ ε > 0, ∃ M, ∀ X, |W X| ≤ M + ε * ‖X‖ ^ (j + 1)) :
    iteratedFDeriv ℝ (j + 1) W = 0 := by
  funext x
  set C := harmonicDerivConst (finrank ℝ E) (j + 1)
  have hC : 0 ≤ C := harmonicDerivConst_nonneg _ _
  set K := C * 2 ^ (j + 1) + 1
  have hK : 0 < K := by positivity
  rw [Pi.zero_apply, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hM⟩ := hgrowth (ε / K) (by positivity)
  have hM0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (hM 0)
  set r := max (‖x‖ + 1) (C * M / (ε / K) + 1)
  have hr1 : 1 ≤ r := le_max_of_le_left (by linarith [norm_nonneg x])
  have hr0 : 0 < r := by linarith
  have hrx : ‖x‖ ≤ r := le_max_of_le_left (by linarith)
  have hrM : C * M ≤ ε / K * r ^ (j + 1) := by
    have h1 : C * M / (ε / K) ≤ r := le_max_of_le_right (by linarith)
    rw [div_le_iff₀ (by positivity)] at h1
    calc C * M ≤ r * (ε / K) := h1
      _ ≤ r ^ (j + 1) * (ε / K) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 (Nat.succ_ne_zero j)) (by positivity)
      _ = ε / K * r ^ (j + 1) := mul_comm _ _
  have hB : ∀ y ∈ ball x r, |W y| ≤ M + ε / K * (2 * r) ^ (j + 1) := fun y hy => by
    have h1 : ‖y‖ ≤ 2 * r := by
      have := norm_le_norm_add_norm_sub' y x
      rw [mem_ball, dist_eq_norm] at hy
      linarith
    refine (hM y).trans ?_
    gcongr
  refine (HarmonicOnNhd.norm_iteratedFDeriv_le hr0 (hW.mono (subset_univ _)) hB (j + 1)).trans ?_
  have hrpos : 0 < r ^ (j + 1) := by positivity
  calc C * (M + ε / K * (2 * r) ^ (j + 1)) / r ^ (j + 1)
      = C * M / r ^ (j + 1) + C * 2 ^ (j + 1) * (ε / K) := by
        rw [mul_pow]
        field_simp
    _ ≤ ε / K + C * 2 ^ (j + 1) * (ε / K) := by
        have h : C * M / r ^ (j + 1) ≤ ε / K := by
          rw [div_le_iff₀ hrpos]
          exact hrM
        linarith
    _ = 0 + ε := by
        simp only [K]
        field_simp
        ring

/-- A function harmonic on the whole space whose derivatives of order `j + 1` vanish equals its
Taylor polynomial of order `j` at any center. -/
theorem HarmonicOnNhd.eq_taylorPoly_of_iteratedFDeriv_eq_zero (hW : HarmonicOnNhd W univ)
    {j : ℕ} (h : iteratedFDeriv ℝ (j + 1) W = 0) (x₀ X : E) : W X = taylorPoly W x₀ j X := by
  have := SandpileBall.abs_sub_taylorPoly_le (j := j) (C := 0) isOpen_univ
    (HarmonicOnNhd.contDiff (n := j + 1) hW).contDiffOn (subset_univ _) (x₀ := x₀) (X := X)
    fun y _ => by simp [h]
  rw [zero_mul, zero_div] at this
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-- **Liouville theorem.** A function harmonic on the whole space with
`|W(X)| ≤ M + ε ‖X‖^{j+1}` for every `ε > 0` (and some `M` depending on `ε`) equals its Taylor
polynomial of order `j` at any center. -/
theorem HarmonicOnNhd.eq_taylorPoly_of_le_add (hW : HarmonicOnNhd W univ) {j : ℕ}
    (hgrowth : ∀ ε > 0, ∃ M, ∀ X, |W X| ≤ M + ε * ‖X‖ ^ (j + 1)) (x₀ X : E) :
    W X = taylorPoly W x₀ j X :=
  HarmonicOnNhd.eq_taylorPoly_of_iteratedFDeriv_eq_zero hW
    (HarmonicOnNhd.iteratedFDeriv_eq_zero_of_le_add hW hgrowth) x₀ X

/-- **Liouville theorem, little-o form.** If `W` is harmonic on the whole space and
`W = o(‖X‖^{j+1})` at infinity, then `D^{j+1} W = 0`. -/
theorem HarmonicOnNhd.iteratedFDeriv_eq_zero_of_isLittleO (hW : HarmonicOnNhd W univ) {j : ℕ}
    (h : W =o[cocompact E] fun X => ‖X‖ ^ (j + 1)) : iteratedFDeriv ℝ (j + 1) W = 0 :=
  HarmonicOnNhd.iteratedFDeriv_eq_zero_of_le_add hW
    (exists_le_add_of_isLittleO (HarmonicOnNhd.contDiff (n := 0) hW).continuous h)

/-- **Liouville theorem, little-o form.** If `W` is harmonic on the whole space and
`W = o(‖X‖^{j+1})` at infinity, then `W` equals its Taylor polynomial of order `j` at any
center. -/
theorem HarmonicOnNhd.eq_taylorPoly_of_isLittleO (hW : HarmonicOnNhd W univ) {j : ℕ}
    (h : W =o[cocompact E] fun X => ‖X‖ ^ (j + 1)) (x₀ X : E) : W X = taylorPoly W x₀ j X :=
  HarmonicOnNhd.eq_taylorPoly_of_le_add hW
    (exists_le_add_of_isLittleO (HarmonicOnNhd.contDiff (n := 0) hW).continuous h) x₀ X

/-- **Liouville theorem with polynomial growth.** If `W` is harmonic on the whole space and
`|W(X)| ≤ B (1 + ‖X‖)^j`, then `D^{j+1} W = 0`. -/
theorem HarmonicOnNhd.iteratedFDeriv_eq_zero_of_abs_le (hW : HarmonicOnNhd W univ) {j : ℕ}
    {B : ℝ} (hB : ∀ X, |W X| ≤ B * (1 + ‖X‖) ^ j) : iteratedFDeriv ℝ (j + 1) W = 0 :=
  HarmonicOnNhd.iteratedFDeriv_eq_zero_of_le_add hW (exists_le_add_of_abs_le hB)

/-- **Liouville theorem with polynomial growth.** If `W` is harmonic on the whole space and
`|W(X)| ≤ B (1 + ‖X‖)^j`, then `W` equals its Taylor polynomial of order `j` at any center; in
particular `W` is a polynomial of degree at most `j`. -/
theorem HarmonicOnNhd.eq_taylorPoly_of_abs_le (hW : HarmonicOnNhd W univ) {j : ℕ} {B : ℝ}
    (hB : ∀ X, |W X| ≤ B * (1 + ‖X‖) ^ j) (x₀ X : E) : W X = taylorPoly W x₀ j X :=
  HarmonicOnNhd.eq_taylorPoly_of_le_add hW (exists_le_add_of_abs_le hB) x₀ X

/-- **Liouville theorem.** A bounded function harmonic on the whole space is constant. -/
theorem HarmonicOnNhd.eq_of_abs_le (hW : HarmonicOnNhd W univ) {B : ℝ} (hB : ∀ X, |W X| ≤ B)
    (X Y : E) : W X = W Y := by
  have h := HarmonicOnNhd.eq_taylorPoly_of_abs_le (j := 0) hW (B := B) (by simpa using hB) Y X
  rwa [taylorPoly_order_zero] at h

/-- **Liouville theorem, sublinear growth.** A function harmonic on the whole space with
`W = o(‖X‖)` at infinity is constant. -/
theorem HarmonicOnNhd.eq_of_isLittleO (hW : HarmonicOnNhd W univ)
    (h : W =o[cocompact E] fun X => ‖X‖) (X Y : E) : W X = W Y := by
  have h := HarmonicOnNhd.eq_taylorPoly_of_isLittleO (j := 0) hW (by simpa using h) Y X
  rwa [taylorPoly_order_zero] at h

end Harmonic

/-! ### Weakly harmonic functions -/

section Weak

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {W : E → ℝ}

/-- **Taylor expansion** of continuous weakly harmonic functions. -/
theorem IsWeakHarmonicOn.abs_sub_taylorPoly_le {x₀ X : E} {s B : ℝ} (hs : 0 < s)
    (hc : ContinuousOn W (ball x₀ s)) (hW : IsWeakHarmonicOn W (ball x₀ s) μ)
    (hB : ∀ y ∈ ball x₀ s, |W y| ≤ B) (j : ℕ) (hX : ‖X - x₀‖ ≤ s / 2) :
    |W X - taylorPoly W x₀ j X| ≤
      harmonicTaylorConst (finrank ℝ E) j * B * (‖X - x₀‖ / s) ^ (j + 1) :=
  HarmonicOnNhd.abs_sub_taylorPoly_le hs (hW.harmonicOnNhd isOpen_ball hc) hB j hX

/-- **Liouville theorem with polynomial growth** for continuous weakly harmonic functions:
`|W(X)| ≤ B (1 + ‖X‖)^j` implies `D^{j+1} W = 0`. -/
theorem IsWeakHarmonicOn.iteratedFDeriv_eq_zero_of_abs_le (hc : Continuous W)
    (hW : IsWeakHarmonicOn W univ μ) {j : ℕ} {B : ℝ} (hB : ∀ X, |W X| ≤ B * (1 + ‖X‖) ^ j) :
    iteratedFDeriv ℝ (j + 1) W = 0 :=
  HarmonicOnNhd.iteratedFDeriv_eq_zero_of_abs_le (hW.harmonicOnNhd isOpen_univ hc.continuousOn)
    hB

/-- **Liouville theorem with polynomial growth** for continuous weakly harmonic functions:
`|W(X)| ≤ B (1 + ‖X‖)^j` implies that `W` equals its Taylor polynomial of order `j`. -/
theorem IsWeakHarmonicOn.eq_taylorPoly_of_abs_le (hc : Continuous W)
    (hW : IsWeakHarmonicOn W univ μ) {j : ℕ} {B : ℝ} (hB : ∀ X, |W X| ≤ B * (1 + ‖X‖) ^ j)
    (x₀ X : E) : W X = taylorPoly W x₀ j X :=
  HarmonicOnNhd.eq_taylorPoly_of_abs_le (hW.harmonicOnNhd isOpen_univ hc.continuousOn) hB x₀ X

/-- **Liouville theorem, little-o form**, for continuous weakly harmonic functions:
`W = o(‖X‖^{j+1})` implies that `W` equals its Taylor polynomial of order `j`. -/
theorem IsWeakHarmonicOn.eq_taylorPoly_of_isLittleO (hc : Continuous W)
    (hW : IsWeakHarmonicOn W univ μ) {j : ℕ} (h : W =o[cocompact E] fun X => ‖X‖ ^ (j + 1))
    (x₀ X : E) : W X = taylorPoly W x₀ j X :=
  HarmonicOnNhd.eq_taylorPoly_of_isLittleO (hW.harmonicOnNhd isOpen_univ hc.continuousOn) h x₀ X

/-- **Liouville theorem.** A bounded continuous weakly harmonic function on the whole space is
constant. -/
theorem IsWeakHarmonicOn.eq_of_abs_le (hc : Continuous W) (hW : IsWeakHarmonicOn W univ μ)
    {B : ℝ} (hB : ∀ X, |W X| ≤ B) (X Y : E) : W X = W Y :=
  HarmonicOnNhd.eq_of_abs_le (hW.harmonicOnNhd isOpen_univ hc.continuousOn) hB X Y

/-- **Liouville theorem, sublinear growth.** A continuous weakly harmonic function on the whole
space with `W = o(‖X‖)` at infinity is constant. -/
theorem IsWeakHarmonicOn.eq_of_isLittleO (hc : Continuous W) (hW : IsWeakHarmonicOn W univ μ)
    (h : W =o[cocompact E] fun X => ‖X‖) (X Y : E) : W X = W Y :=
  HarmonicOnNhd.eq_of_isLittleO (hW.harmonicOnNhd isOpen_univ hc.continuousOn) h X Y

end Weak

end SandpileBall
