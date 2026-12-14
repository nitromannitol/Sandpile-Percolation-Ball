import SandpilePercolationBall.Lifts.LiftNormEquiv

/-!
# Weighted counting of infinite-cluster sites at a good scale

At a scale `l` where the density estimate `HasDensityAt ω θ 10 C₀ z l` holds, the rescaled ball
`B_δ(Y) ⊆ B_10` contains at least `κ l^d` sites of the infinite cluster, with `κ` depending only on
`d`, `θ` and `δ`, once `l` is large in terms of `d`, `θ`, `C₀` and `δ`. The statement is in
weighted form: if `w ≥ 0` on a finite set `F` containing these sites and `w ≥ m` at them, then
`∑_F w ≥ κ l^d m`.

The proof tests the density estimate against the tent function `X ↦ max (δ - |X - Y|) 0`, which is
`1`-Lipschitz, bounded by `δ`, and satisfies `∫_{B_δ(Y)} φ ≥ (δ / 2) |B_{δ/2}|`.

## Main results

* `exists_mul_le_sum_of_hasDensityAt`: the weighted counting estimate.
-/

open MeasureTheory Metric

namespace SandpileBall

variable {d : ℕ}

/-- The tent function `X ↦ max (ρ - |X - c|) 0`, of height `ρ` and supported in `B_ρ(c)`. -/
private noncomputable def densityTent (c : Space d) (ρ : ℝ) (X : Space d) : ℝ :=
  max (ρ - dist X c) 0

private lemma lipschitzWith_densityTent (c : Space d) (ρ : ℝ) :
    LipschitzWith 1 (densityTent c ρ) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, dist_comm X Y]
  exact abs_dist_sub_le Y X c

private lemma densityTent_nonneg (c : Space d) (ρ : ℝ) (X : Space d) : 0 ≤ densityTent c ρ X :=
  le_max_right _ _

private lemma densityTent_le {ρ : ℝ} (hρ : 0 ≤ ρ) (c X : Space d) : densityTent c ρ X ≤ ρ :=
  max_le (by linarith [dist_nonneg (x := X) (y := c)]) hρ

private lemma abs_densityTent_le {ρ : ℝ} (hρ : 0 ≤ ρ) (c X : Space d) :
    |densityTent c ρ X| ≤ ρ := by
  rw [abs_of_nonneg (densityTent_nonneg c ρ X)]
  exact densityTent_le hρ c X

private lemma densityTent_eq_zero {c X : Space d} {ρ K : ℝ} (hc : ‖c‖ + ρ ≤ K) (hX : K < ‖X‖) :
    densityTent c ρ X = 0 := by
  refine max_eq_right ?_
  have := norm_sub_norm_le X c
  rw [dist_eq_norm]
  linarith

private lemma half_le_densityTent {c X : Space d} {ρ : ℝ} (hX : X ∈ ball c (ρ / 2)) :
    ρ / 2 ≤ densityTent c ρ X := by
  rw [mem_ball] at hX
  exact le_max_of_le_left (by linarith)

private lemma volume_real_ball_pos_density {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball (0 : Space d) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

/-- `∫_{B_ρ(c)} φ ≥ (ρ / 2) |B_{ρ/2}|` for the tent function `φ`, uniformly in `c`. -/
private lemma integral_densityTent_ge {ρ : ℝ} (hρ : 0 < ρ) (c : Space d) :
    ρ / 2 * volume.real (ball (0 : Space d) (ρ / 2)) ≤ ∫ X in ball c ρ, densityTent c ρ X := by
  have hint : IntegrableOn (densityTent c ρ) (ball c ρ) :=
    ((lipschitzWith_densityTent c ρ).continuous.continuousOn.integrableOn_compact
      (isCompact_closedBall c ρ)).mono_set ball_subset_closedBall
  have hsub : ball c (ρ / 2) ⊆ ball c ρ := ball_subset_ball (by linarith)
  rw [← Measure.addHaar_real_ball_center volume c]
  calc ρ / 2 * volume.real (ball c (ρ / 2)) ≤ ∫ X in ball c (ρ / 2), densityTent c ρ X :=
        setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne
          (fun X hX => half_le_densityTent hX) (hint.mono_set hsub)
    _ ≤ ∫ X in ball c ρ, densityTent c ρ X :=
        setIntegral_mono_set hint (ae_of_all _ fun X => densityTent_nonneg c ρ X)
          hsub.eventuallyLE

/-- **Weighted counting at a good scale.** At a scale `l` where the density estimate holds at `z`,
every rescaled ball `B_δ(Y)` inside the ball of radius `10` carries at least `κ l^d` sites of the
infinite cluster, in the weighted form: if `w ≥ 0` on a finite set `F` containing these sites
and `w ≥ m` at them, then `∑_F w ≥ κ l^d m`. -/
theorem exists_mul_le_sum_of_hasDensityAt {θ : ℝ} (hθ : 0 < θ) (C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ κ l₁ : ℝ, 0 < κ ∧ 0 < l₁ ∧ ∀ (ω : Config d) (z : Site d) (l : ℝ), l₁ ≤ l →
      HasDensityAt ω θ 10 C₀ z l → ∀ Y : Space d, ‖Y‖ + δ ≤ 10 →
      ∀ (F : Finset (Site d)) (w : Site d → ℝ) (m : ℝ), 0 ≤ m → (∀ x ∈ F, 0 ≤ w x) →
      (∀ x ∈ infiniteCluster ω, l⁻¹ • (toEuclidean x - toEuclidean z) ∈ ball Y δ →
        x ∈ F ∧ m ≤ w x) →
      κ * l ^ d * m ≤ ∑ x ∈ F, w x := by
  classical
  set V : ℝ := volume.real (ball (0 : Space d) (δ / 2)) with hV
  have hV0 : 0 < V := volume_real_ball_pos_density (half_pos hδ)
  set a : ℝ := θ * (δ / 2 * V) with ha
  set b : ℝ := (|C₀| + 1) * (1 + δ) with hb
  have ha0 : 0 < a := mul_pos hθ (mul_pos (half_pos hδ) hV0)
  have hb0 : 0 < b := by positivity
  obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).eventually
      (gt_mem_nhds (div_pos (half_pos ha0) hb0)))
  refine ⟨θ * V / 4, max S₀ 1, by positivity, lt_max_of_lt_right one_pos,
    fun ω z l hl hD Y hY F w m hm hw hF => ?_⟩
  have hl0 : 0 < l := lt_of_lt_of_le one_pos (le_of_max_le_right hl)
  set p : Site d → Prop := fun x => x ∈ infiniteCluster ω ∧
    l⁻¹ • (toEuclidean x - toEuclidean z) ∈ ball Y δ with hp
  have hset : {x | x ∈ infiniteCluster ω ∧ l⁻¹ • (toEuclidean x - toEuclidean z) ∈ ball Y δ} =
      ↑(F.filter p) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, hp]
    exact ⟨fun h => ⟨(hF x h.1 h.2).1, h⟩, fun h => h.2⟩
  have h := hD (densityTent Y δ) 1 δ Y δ (lipschitzWith_densityTent Y δ)
    (abs_densityTent_le hδ.le Y) (fun X hX => densityTent_eq_zero hY hX) hY
  rw [hset, finsum_mem_coe_finset, NNReal.coe_one] at h
  set S : ℝ := ∑ x ∈ F.filter p, densityTent Y δ (l⁻¹ • (toEuclidean x - toEuclidean z)) with hS
  have ht : 0 ≤ l ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hl0.le _
  have hts : b * l ^ (-(1 / 8 : ℝ)) < a / 2 :=
    (lt_div_iff₀' hb0).1 (hS₀ l (le_of_max_le_left hl))
  have hI : a ≤ θ * ∫ X in ball Y δ, densityTent Y δ X :=
    mul_le_mul_of_nonneg_left (integral_densityTent_ge hδ Y) hθ.le
  have hC : C₀ * (1 + δ) * l ^ (-(1 / 8 : ℝ)) ≤ b * l ^ (-(1 / 8 : ℝ)) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₀]) (by linarith)) ht
  have hrpow : l ^ (-(d : ℝ)) = (l ^ d)⁻¹ := by
    rw [Real.rpow_neg hl0.le, Real.rpow_natCast]
  have hld : 0 < l ^ d := pow_pos hl0 d
  have h1 : a / 2 ≤ (l ^ d)⁻¹ * S := by
    rw [hrpow] at h
    have := (abs_le.1 h).1
    linarith
  have h2 : a / 2 * l ^ d ≤ S := by
    have := mul_le_mul_of_nonneg_left h1 hld.le
    rwa [← mul_assoc, mul_inv_cancel₀ hld.ne', one_mul, mul_comm] at this
  have h3 : ∑ x ∈ F.filter p, w x ≤ ∑ x ∈ F, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x hx _ => hw x hx
  have h4 : ∑ x ∈ F.filter p, m / δ * densityTent Y δ (l⁻¹ • (toEuclidean x - toEuclidean z)) ≤
      ∑ x ∈ F.filter p, w x := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hxp1, hxp2⟩ := (Finset.mem_filter.1 hx).2
    have hwx := (hF x hxp1 hxp2).2
    have hφ := densityTent_le hδ.le Y (l⁻¹ • (toEuclidean x - toEuclidean z))
    calc m / δ * densityTent Y δ (l⁻¹ • (toEuclidean x - toEuclidean z)) ≤ m / δ * δ :=
          mul_le_mul_of_nonneg_left hφ (div_nonneg hm hδ.le)
      _ = m := by field_simp
      _ ≤ w x := hwx
  rw [← Finset.mul_sum] at h4
  have h5 : m / δ * (a / 2 * l ^ d) ≤ m / δ * S :=
    mul_le_mul_of_nonneg_left h2 (div_nonneg hm hδ.le)
  have h6 : θ * V / 4 * l ^ d * m = m / δ * (a / 2 * l ^ d) := by
    rw [ha]
    field_simp
    ring
  linarith

end SandpileBall
