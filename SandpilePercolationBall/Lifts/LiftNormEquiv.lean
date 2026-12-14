import SandpilePercolationBall.Lifts.LiftPolynomial
import SandpilePercolationBall.Lifts.LiftBallSup
import SandpilePercolationBall.Percolation.DensityAt
import SandpilePercolationBall.Sandpile.Growth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Harmonic polynomials are controlled by their values on the infinite cluster

Section 2.1 of the proof (harmonic polynomials from the Green estimate) compares, at a good scale
`s` around a center `z`, the size of a harmonic polynomial `P` of degree at most `j` with the
supremum `N_s(P(· - z)) = sup_{V ∩ B_s(z)} |P(· - z)|` of its values on the infinite cluster `V`.
The upper bound `N_s(P(· - z)) ≤ ∑_k s^k ‖P_k‖` is `abs_le_sum_polyNorm_mul_pow`; this file proves
the converse `s^k ‖P_k‖ ≤ C N_s(P(· - z))`, with `C` depending only on `d`, `θ`, `C₀` and `j`.

The input is the density estimate `HasDensityAt ω θ 10 C₀ z s`:
* testing it against the tent function `max (ρ - |X - c|) 0`, the rescaled infinite cluster meets
  every ball `B_ρ(c) ⊆ B_10` once `s` is large in terms of `ρ`
  (`exists_mem_infiniteCluster_of_hasDensityAt`): otherwise the lattice sum vanishes while
  `θ ∫ φ ≥ θ (ρ / 2) |B_{ρ/2}|` stays bounded below;
* let `M` be the maximum of `|P|` on `B_{s/2}`, attained at `Y₀`. By the interior derivative
  estimates, `s^k ‖P_k‖ ≤ (k!)⁻¹ C(d, k) 2^k M`, so `|P| ≤ A M` on `B_{2s}` and `P` is
  `C(d, 1) A M / s`-Lipschitz on `B_s`. A site `x ∈ V` with `|x - z - Y₀| < ρ s` and `ρ` small
  then gives `M ≤ |P(x - z)| + M / 2 ≤ N_s(P(· - z)) + M / 2`.

## Main results

* `exists_mem_infiniteCluster_of_hasDensityAt`: at good scales, every rescaled ball of fixed
  radius inside `B_10` contains the rescaled position of a site of the infinite cluster.
* `exists_pow_mul_polyNorm_homComponent_le`: `s^k ‖P_k‖ ≤ C sup_{V ∩ B_s(z)} |P(· - z)|` for
  harmonic polynomials of degree at most `j` and `k ≤ j`.
-/

open Filter Topology MeasureTheory InnerProductSpace Metric Set

namespace SandpileBall

variable {d : ℕ}

/-! ### Occupied subballs -/

/-- The tent function `X ↦ max (ρ - |X - c|) 0`, of height `ρ` and supported in `B_ρ(c)`. -/
private noncomputable def tent (c : Space d) (ρ : ℝ) (X : Space d) : ℝ :=
  max (ρ - dist X c) 0

private lemma lipschitzWith_tent (c : Space d) (ρ : ℝ) : LipschitzWith 1 (tent c ρ) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, dist_comm X Y]
  exact abs_dist_sub_le Y X c

private lemma tent_nonneg (c : Space d) (ρ : ℝ) (X : Space d) : 0 ≤ tent c ρ X :=
  le_max_right _ _

private lemma abs_tent_le {ρ : ℝ} (hρ : 0 ≤ ρ) (c X : Space d) : |tent c ρ X| ≤ ρ := by
  rw [abs_of_nonneg (tent_nonneg c ρ X)]
  exact max_le (by linarith [dist_nonneg (x := X) (y := c)]) hρ

private lemma tent_eq_zero {c X : Space d} {ρ K : ℝ} (hc : ‖c‖ + ρ ≤ K) (hX : K < ‖X‖) :
    tent c ρ X = 0 := by
  refine max_eq_right ?_
  have := norm_sub_norm_le X c
  rw [dist_eq_norm]
  linarith

private lemma half_le_tent {c X : Space d} {ρ : ℝ} (hX : X ∈ ball c (ρ / 2)) :
    ρ / 2 ≤ tent c ρ X := by
  rw [mem_ball] at hX
  exact le_max_of_le_left (by linarith)

private lemma volume_real_ball_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball (0 : Space d) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

/-- `∫_{B_ρ(c)} φ ≥ (ρ / 2) |B_{ρ/2}|` for the tent function `φ`, uniformly in `c`. -/
private lemma integral_tent_ge {ρ : ℝ} (hρ : 0 < ρ) (c : Space d) :
    ρ / 2 * volume.real (ball (0 : Space d) (ρ / 2)) ≤ ∫ X in ball c ρ, tent c ρ X := by
  have hint : IntegrableOn (tent c ρ) (ball c ρ) :=
    ((lipschitzWith_tent c ρ).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall
  have hsub : ball c (ρ / 2) ⊆ ball c ρ := ball_subset_ball (by linarith)
  rw [← Measure.addHaar_real_ball_center volume c]
  calc ρ / 2 * volume.real (ball c (ρ / 2)) ≤ ∫ X in ball c (ρ / 2), tent c ρ X :=
        setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
          (fun X hX => half_le_tent hX) (hint.mono_set hsub)
    _ ≤ ∫ X in ball c ρ, tent c ρ X :=
        setIntegral_mono_set hint (ae_of_all _ fun X => tent_nonneg c ρ X) hsub.eventuallyLE

/-- **Occupied subballs.** At a scale where the density estimate holds, every rescaled ball of
fixed radius `ρ` inside the ball of radius `10` contains the rescaled position of a site of the
infinite cluster, once `s` exceeds a threshold depending only on `d`, `θ`, `C₀` and `ρ`. -/
theorem exists_mem_infiniteCluster_of_hasDensityAt {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S : ℝ, 0 < S ∧ ∀ (ω : Config d) (z : Site d) (s : ℝ), S ≤ s →
      HasDensityAt ω θ 10 C₀ z s → ∀ c : Space d, ‖c‖ + ρ ≤ 10 →
        ∃ x ∈ infiniteCluster ω, s⁻¹ • (toEuclidean x - toEuclidean z) ∈ Metric.ball c ρ := by
  set a : ℝ := θ * (ρ / 2 * volume.real (ball (0 : Space d) (ρ / 2)))
  set b : ℝ := (|C₀| + 1) * (1 + ρ)
  have ha0 : 0 < a := mul_pos hθ (mul_pos (half_pos hρ) (volume_real_ball_pos (half_pos hρ)))
  have hb0 : 0 < b := by positivity
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.1
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (gt_mem_nhds (div_pos ha0 hb0)))
  refine ⟨max S₀ 1, lt_max_of_lt_right one_pos, fun ω z s hs hD c hc => ?_⟩
  by_contra hne
  have hempty : {x | x ∈ infiniteCluster ω ∧
      s⁻¹ • (toEuclidean x - toEuclidean z) ∈ ball c ρ} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x hx => hne ⟨x, hx.1, hx.2⟩
  have h := hD (tent c ρ) 1 ρ c ρ (lipschitzWith_tent c ρ) (abs_tent_le hρ.le c)
    (fun X hX => tent_eq_zero hc hX) hc
  rw [hempty, finsum_mem_empty, mul_zero, zero_sub, abs_neg, NNReal.coe_one] at h
  have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_of_max_le_right hs)
  have ht : 0 ≤ s ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hs0.le _
  have hts : b * s ^ (-(1 / 8 : ℝ)) < a := (lt_div_iff₀' hb0).1 (hS₀ s (le_of_max_le_left hs))
  have hI : a ≤ θ * ∫ X in ball c ρ, tent c ρ X :=
    mul_le_mul_of_nonneg_left (integral_tent_ge hρ c) hθ.le
  have hC : C₀ * (1 + ρ) * s ^ (-(1 / 8 : ℝ)) ≤ b * s ^ (-(1 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (by linarith)) ht
  linarith [le_abs_self (θ * ∫ X in ball c ρ, tent c ρ X)]

/-! ### Norm equivalence -/

/-- `s^k (x M / (s / 2)^k) = x 2^k M`. -/
private lemma pow_mul_div_half_pow {s : ℝ} (hs : 0 < s) (x M : ℝ) (k : ℕ) :
    s ^ k * (x * M / (s / 2) ^ k) = x * 2 ^ k * M := by
  have : (s / 2) ^ k ≠ 0 := by positivity
  field_simp
  rw [div_pow]
  field_simp

/-- `x M / (s / 2)^k (2 s)^k = x 4^k M`. -/
private lemma div_half_pow_mul_two_mul_pow {s : ℝ} (hs : 0 < s) (x M : ℝ) (k : ℕ) :
    x * M / (s / 2) ^ k * (2 * s) ^ k = x * 4 ^ k * M := by
  have h : (2 * s) ^ k = 4 ^ k * (s / 2) ^ k := by
    rw [← mul_pow]
    ring
  have : (s / 2) ^ k ≠ 0 := by positivity
  rw [h]
  field_simp

/-- The Lipschitz step: if `t ≤ ρ s` and `C₁ A ρ ≤ 1/2`, then `2 C₁ (A M) t / (2 s) ≤ M / 2`. -/
private lemma lipschitz_bound_le {s C₁ A M ρ t : ℝ} (hs : 0 < s) (hC₁ : 0 ≤ C₁) (hA : 0 ≤ A)
    (hM : 0 ≤ M) (ht : t ≤ ρ * s) (hρ : C₁ * A * ρ ≤ 1 / 2) :
    2 * C₁ * (A * M) * t / (2 * s) ≤ M / 2 := by
  rw [div_le_iff₀ (by positivity)]
  calc 2 * C₁ * (A * M) * t ≤ 2 * C₁ * (A * M) * (ρ * s) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 2 * (C₁ * A * ρ) * (M * s) := by ring
    _ ≤ 2 * (1 / 2) * (M * s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ zero_le_two) (by positivity)
    _ = M / 2 * (2 * s) := by ring

/-- **Polynomials are controlled by their values on the infinite cluster.** At good scales
`s ≥ S`, the weighted norms `s^k ‖P_k‖` of the homogeneous components of a harmonic polynomial of
degree at most `j` are bounded by `C sup_{V ∩ B_s(z)} |P(· - z)|`. -/
theorem exists_pow_mul_polyNorm_homComponent_le {d : ℕ} {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ) (j : ℕ) :
    ∃ C S : ℝ, 0 ≤ C ∧ 1 ≤ S ∧ ∀ (ω : Config d) (z : Site d) (s : ℝ), S ≤ s →
      HasDensityAt ω θ 10 C₀ z s → ∀ P ∈ harmonicPolys d j, ∀ k ≤ j,
        s ^ k * polyNorm (homComponent k P) ≤
          C * ballSup ω z s (fun x => P (toEuclidean x - toEuclidean z)) := by
  set A : ℝ := ∑ k ∈ Finset.range (j + 1),
    ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * 4 ^ k with hA
  set C₁ : ℝ := harmonicDerivConst d 1
  have hterm : ∀ k, 0 ≤ ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k :=
    fun k => mul_nonneg (by positivity) (harmonicDerivConst_nonneg d k)
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_nonneg (hterm k) (by positivity)
  have hC₁0 : 0 ≤ C₁ := harmonicDerivConst_nonneg d 1
  set ρ : ℝ := (4 * (C₁ * A + 1))⁻¹ with hρ
  have hCA : 0 ≤ C₁ * A := mul_nonneg hC₁0 hA0
  have hρ0 : 0 < ρ := by positivity
  have hρ4 : ρ ≤ 1 / 4 := by
    rw [hρ, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have hρA : C₁ * A * ρ ≤ 1 / 2 := by
    rw [hρ, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨S₀, -, hS₀⟩ := exists_mem_infiniteCluster_of_hasDensityAt (d := d) hθ C₀ hρ0
  refine ⟨2 * A, max 1 S₀, by positivity, le_max_left _ _, fun ω z s hs hD P hP k hk => ?_⟩
  have hs0 : 0 < s := lt_of_lt_of_le one_pos (le_of_max_le_left hs)
  set m := ballSup ω z s (fun x => P (toEuclidean x - toEuclidean z))
  have hcont : Continuous P := (HarmonicOnNhd.contDiff (n := 0) hP.1).continuous
  obtain ⟨Y₀, hY₀, hmax⟩ := (isCompact_closedBall (0 : Space d) (s / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by positivity)) (continuous_abs.comp hcont).continuousOn
  set M₀ := |P Y₀|
  have hM₀0 : 0 ≤ M₀ := abs_nonneg _
  have hmax' : ∀ Y ∈ ball (0 : Space d) (s / 2), |P Y| ≤ M₀ :=
    fun Y hY => hmax (ball_subset_closedBall hY)
  -- the coefficient bound
  have hcoef : ∀ l, polyNorm (homComponent l P) ≤
      ((Nat.factorial l : ℕ) : ℝ)⁻¹ * harmonicDerivConst d l * M₀ / (s / 2) ^ l :=
    polyNorm_homComponent_le_of_abs_le (half_pos hs0) (hP.1.mono (subset_univ _)) hmax'
  -- the growth bound on `B_{2s}`
  have hgrowth : ∀ Y ∈ ball (0 : Space d) (2 * s), |P Y| ≤ A * M₀ := by
    intro Y hY
    refine (abs_le_sum_polyNorm_mul_pow hP Y).trans ?_
    rw [hA, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have hY' : ‖Y‖ ^ l ≤ (2 * s) ^ l :=
      pow_le_pow_left₀ (norm_nonneg Y) (mem_ball_zero_iff.1 hY).le l
    calc polyNorm (homComponent l P) * ‖Y‖ ^ l
        ≤ ((Nat.factorial l : ℕ) : ℝ)⁻¹ * harmonicDerivConst d l * M₀ / (s / 2) ^ l *
            (2 * s) ^ l :=
          mul_le_mul (hcoef l) hY' (by positivity) ((polyNorm_nonneg _).trans (hcoef l))
      _ = ((Nat.factorial l : ℕ) : ℝ)⁻¹ * harmonicDerivConst d l * 4 ^ l * M₀ :=
          div_half_pow_mul_two_mul_pow hs0 _ _ l
  -- the Lipschitz bound on `B_s`
  have hlip : ∀ Y ∈ ball (0 : Space d) (2 * s / 2), ∀ Y' ∈ ball (0 : Space d) (2 * s / 2),
      |P Y - P Y'| ≤ 2 * C₁ * (A * M₀) * ‖Y - Y'‖ / (2 * s) := by
    intro Y hY Y' hY'
    have h := HarmonicOnNhd.abs_sub_le (by positivity : (0 : ℝ) < 2 * s)
      (hP.1.mono (subset_univ _)) hgrowth hY hY'
    rwa [finrank_euclideanSpace_fin] at h
  -- an occupied subball near the maximum point
  have hY₀n : ‖Y₀‖ ≤ s / 2 := mem_closedBall_zero_iff.1 hY₀
  have hc : ‖s⁻¹ • Y₀‖ + ρ ≤ 10 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs0]
    have : s⁻¹ * ‖Y₀‖ ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hs0]
      linarith
    linarith
  obtain ⟨x, hxV, hx⟩ := hS₀ ω z s (le_of_max_le_right hs) hD (s⁻¹ • Y₀) hc
  set Y := toEuclidean x - toEuclidean z
  have hYY₀ : ‖Y - Y₀‖ < ρ * s := by
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hs0, inv_mul_lt_iff₀ hs0] at hx
    linarith
  have hρs : ρ * s ≤ s / 4 := by
    have := mul_le_mul_of_nonneg_right hρ4 hs0.le
    linarith
  have hYn : ‖Y‖ < 3 / 4 * s := by
    have := norm_sub_norm_le Y Y₀
    linarith
  have hxB : x ∈ clusterBall ω z s := mem_clusterBall.2 ⟨hxV, by
    rw [dist_eq_norm]
    linarith⟩
  have hPx : |P Y| ≤ m := abs_le_ballSup (h := fun x => P (toEuclidean x - toEuclidean z)) hxB
  have hPY : |P Y₀ - P Y| ≤ M₀ / 2 := by
    refine (hlip Y₀ (mem_ball_zero_iff.2 (by linarith)) Y
      (mem_ball_zero_iff.2 (by linarith))).trans ?_
    refine lipschitz_bound_le hs0 hC₁0 hA0 hM₀0 ?_ hρA
    rw [norm_sub_rev]
    exact hYY₀.le
  have hM₀m : M₀ ≤ 2 * m := by
    have := abs_sub_abs_le_abs_sub (P Y₀) (P Y)
    linarith
  -- conclusion
  have hk' : k ∈ Finset.range (j + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hk)
  calc s ^ k * polyNorm (homComponent k P)
      ≤ s ^ k * (((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * M₀ / (s / 2) ^ k) :=
        mul_le_mul_of_nonneg_left (hcoef k) (by positivity)
    _ = ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * 2 ^ k * M₀ :=
        pow_mul_div_half_pow hs0 _ _ k
    _ ≤ ((Nat.factorial k : ℕ) : ℝ)⁻¹ * harmonicDerivConst d k * 4 ^ k * M₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ zero_le_two (by norm_num) k) (hterm k)) hM₀0
    _ ≤ A * M₀ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun l => ((Nat.factorial l : ℕ) : ℝ)⁻¹ *
          harmonicDerivConst d l * 4 ^ l) (fun l _ => mul_nonneg (hterm l) (by positivity)) hk')
        hM₀0
    _ ≤ A * (2 * m) := mul_le_mul_of_nonneg_left hM₀m hA0
    _ = 2 * A * m := by ring

end SandpileBall
