import SandpilePercolationBall.LocalDensity.TaylorPointBall
import SandpilePercolationBall.LocalDensity.Heights
import SandpilePercolationBall.Lifts.ForcingLimitScale
import SandpilePercolationBall.Continuum.LatticeCompactnessCount
import SandpilePercolationBall.Green.Normalized
import SandpilePercolationBall.Sandpile.Growth

/-!
# Counting vertices and heights in scaled balls

Let `V` be the infinite cluster of `ω` and `R_k → ∞` scales. For a ball `B = B_ρ(c)` of `ℝ^d`
write `V_k(B) = {x ∈ V : x / R_k ∈ B}`.

* `finite_setOf_mem_infiniteCluster_smul_mem_ball`: `V_k(B)` is finite.
* `HasDensityInput.tendsto_card_ball`: under the density input with density `θ`, a form of
  Lemma 2.1(c), `R_k^{-d} #V_k(B) → θ |B|`. The density input at the origin and the scale `R_k`
  is tested with a Lipschitz cutoff equal to one on `B`.
* `eventually_forall_mem_Icc_of_isStableOn`: if the heights `s_k` are stable on `V_k(B)` for all
  large `k` and every ball `B` with `B̄ ⊆ O`, then, uniformly on the sites `x ∈ V` with `x / R_k`
  in a compact subset of `O`, eventually `0 ≤ s_k(x) ≤ 2d - 1`.
* `eventually_sum_ge_of_isBurnable`: if `s_k` has no forbidden subconfiguration on `V_k(B_r(c))`
  and `r' < r`, then eventually
  `2 R_k^{-d} ∑_{V_k(B_r(c))} s_k ≥ θ (2d |B_{r'}| - (2d - 1) |B_r|) - ε`. This is
  a form of (3.1), `#E - 2d #B ≤ 2 ∑_E s` (`sum_heights_ge_of_isBurnable`), with
  `E = V_k(B_r(c))` and `B = E \ V_k(B_{r'}(c))`: once `R_k⁻¹ < r - r'`, a site of `E` with an
  open neighbor outside `E` is not in `V_k(B_{r'}(c))`.
-/

open MeasureTheory Set Filter Topology Metric

namespace SandpileBall

variable {d : ℕ}

/-- The vertices of `V` whose position rescaled by `R > 0` lies in a given ball
form a finite set. -/
theorem finite_setOf_mem_infiniteCluster_smul_mem_ball (ω : Config d) {R : ℝ} (hR : 0 < R)
    (c : Space d) (ρ : ℝ) :
    {x | x ∈ infiniteCluster ω ∧ R⁻¹ • toEuclidean x ∈ ball c ρ}.Finite := by
  refine (finite_setOf_dist_toEuclidean_le 0 (R * (‖c‖ + ρ))).subset fun x hx => ?_
  have h₁ : ‖R⁻¹ • toEuclidean x‖ ≤ ‖c‖ + ρ := by
    have := mem_ball.1 hx.2
    have h₂ := norm_le_norm_add_norm_sub' (R⁻¹ • toEuclidean x) c
    rw [← dist_eq_norm] at h₂
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, inv_mul_le_iff₀ hR] at h₁
  rw [mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
  exact h₁

/-- **Counting vertices in scaled balls.** Under the density input with density `θ`, the
number of sites `x` of the infinite cluster with `x / R_k ∈ B_ρ(c)` is `θ |B_ρ(c)| R_k^d` up to
`o(R_k^d)`. -/
theorem HasDensityInput.tendsto_card_ball {θ : ℝ} {ω : Config d} (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (c : Space d) (ρ : ℝ) :
    Tendsto (fun k => (R k)⁻¹ ^ d *
        ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c ρ}, (1 : ℝ))
      atTop (𝓝 (θ * volume.real (ball c ρ))) := by
  obtain ⟨C₁, -, hdens⟩ := hdens
  set K₁ : ℕ := ⌈‖c‖ + ρ⌉₊ + 1 with hK₁_def
  obtain ⟨T, -, -, hT⟩ := hdens K₁
  have hK₁ : ‖c‖ + ρ ≤ (K₁ : ℝ) - 1 := by
    rw [hK₁_def, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact Nat.le_ceil _
  obtain ⟨φ, L, hφL, hφ01, hφ1, hφ0⟩ :=
    exists_lipschitzWith_cutoff (0 : Space d) (r := (K₁ : ℝ) - 1) (s := K₁) (by linarith)
  have hball : ∀ X ∈ ball c ρ, φ X = 1 := fun X hX => by
    refine hφ1 X (mem_closedBall.2 ?_)
    rw [dist_zero_right]
    have h₁ := mem_ball.1 hX
    have h₂ := norm_le_norm_add_norm_sub' X c
    rw [← dist_eq_norm] at h₂
    linarith
  set A := densityConstant d K₁ * ((L : ℝ) + 1)
  have hlim : Tendsto (fun k => A * R k ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hR).const_mul A
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hR.eventually_ge_atTop (T 0), hR.eventually_gt_atTop 0] with k hTk hRk
  have h := hT 0 (R k) hTk φ L 1 c ρ hφL
    (fun X => by rw [abs_of_nonneg (hφ01 X).1]; exact (hφ01 X).2)
    (fun X hX => hφ0 X (by rw [dist_zero_right]; exact hX.le)) (by linarith)
  simp only [toEuclidean_zero, sub_zero] at h
  have hsum : ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c ρ},
      φ ((R k)⁻¹ • toEuclidean x) =
      ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c ρ}, (1 : ℝ) :=
    finsum_mem_congr rfl fun x hx => hball _ hx.2
  have hint : ∫ X in ball c ρ, φ X = volume.real (ball c ρ) := by
    rw [setIntegral_congr_fun measurableSet_ball hball, setIntegral_const, smul_eq_mul, mul_one]
  rw [hsum, hint, Real.rpow_neg hRk.le, Real.rpow_natCast, ← inv_pow] at h
  rw [Real.norm_eq_abs]
  exact h

/-- **Stable heights are bounded on compact sets.** If the heights `s_k` are stable on the
vertices `x` of `V` with `x / R_k ∈ B` for all large `k`, for every ball `B` whose closure lies in
the open set `O`, then for every compact `K ⊆ O`, eventually `0 ≤ s_k(x) ≤ 2d - 1` at every site
`x` of the infinite cluster with `x / R_k ∈ K`. -/
theorem eventually_forall_mem_Icc_of_isStableOn {ω : Config d} {O : Set (Space d)}
    (hO : IsOpen O) {R : ℕ → ℝ} {s : ℕ → Site d → ℤ}
    (hstab : ∀ (c : Space d) (r : ℝ), 0 < r → closedBall c r ⊆ O → ∀ᶠ k in atTop,
      IsStableOn ω (s k) {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r})
    {K : Set (Space d)} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∀ᶠ k in atTop, ∀ x ∈ infiniteCluster ω, (R k)⁻¹ • toEuclidean x ∈ K →
      0 ≤ s k x ∧ s k x ≤ 2 * d - 1 := by
  have hr : ∀ X ∈ K, ∃ r > 0, closedBall X r ⊆ O := fun X hX => by
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO X (hKO hX)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεO⟩
  choose! r hr0 hrO using hr
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun X _ => ball X (r X))
    (fun X hX => ball_mem_nhds X (hr0 X hX))
  have hev := (eventually_all_finset t).2 fun X _ => hstab X.1 (r X.1) (hr0 X.1 X.2) (hrO X.1 X.2)
  filter_upwards [hev] with k hk x hx hxK
  obtain ⟨X, hXt, hxX⟩ := mem_iUnion₂.1 (ht hxK)
  obtain ⟨h0, hdeg⟩ := hk X hXt x ⟨hx, hxX⟩
  have h2 : (degree ω x : ℤ) ≤ 2 * d := by exact_mod_cast degree_le_two_mul ω x
  exact ⟨h0, by omega⟩

/-- **Lower bound for heights with no forbidden subconfiguration.** Under the density input with
density `θ`, if the heights `s_k` eventually have no forbidden subconfiguration on the
vertices `x` of `V` with `x / R_k ∈ B_r(c)` and `r' < r`, then for every `ε > 0`, eventually
`2 R_k^{-d} ∑ s_k ≥ θ (2d |B_{r'}(c)| - (2d - 1) |B_r(c)|) - ε`, the sum running over these
sites. -/
theorem eventually_sum_ge_of_isBurnable {θ : ℝ} {ω : Config d} (hdens : HasDensityInput d θ ω)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {s : ℕ → Site d → ℤ} {c : Space d} {r' r : ℝ}
    (hr'r : r' < r)
    (hburn : ∀ᶠ k in atTop, IsBurnable ω (s k)
      {x | x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop,
      θ * (2 * d * volume.real (ball c r') - (2 * d - 1) * volume.real (ball c r)) - ε ≤
        2 * ((R k)⁻¹ ^ d * ∑ᶠ x ∈ {x | x ∈ infiniteCluster ω ∧
          (R k)⁻¹ • toEuclidean x ∈ ball c r}, (s k x : ℝ)) := by
  have hlim := ((hdens.tendsto_card_ball hR c r').const_mul (2 * (d : ℝ))).sub
    ((hdens.tendsto_card_ball hR c r).const_mul (2 * (d : ℝ) - 1))
  have hval : 2 * d * (θ * volume.real (ball c r')) - (2 * d - 1) * (θ * volume.real (ball c r)) =
      θ * (2 * d * volume.real (ball c r') - (2 * d - 1) * volume.real (ball c r)) := by ring
  rw [hval] at hlim
  have hsub : 0 < r - r' := sub_pos.2 hr'r
  filter_upwards [(tendsto_order.1 hlim).1 _ (sub_lt_self _ hε), hburn,
    hR.eventually_gt_atTop (r - r')⁻¹, hR.eventually_gt_atTop 0] with k hk hb hRk hR0
  have hfin := finite_setOf_mem_infiniteCluster_smul_mem_ball ω hR0 c r
  have hfin' := finite_setOf_mem_infiniteCluster_smul_mem_ball ω hR0 c r'
  set E := hfin.toFinset with hE_def
  set E' := hfin'.toFinset with hE'_def
  have hE'E : E' ⊆ E := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact ⟨hx.1, ball_subset_ball hr'r.le hx.2⟩
  have hRinv : (R k)⁻¹ < r - r' := (inv_lt_comm₀ hR0 hsub).2 hRk
  have hB : ∀ x ∈ E, ∀ y, OpenAdj ω x y → y ∉ E → x ∈ E \ E' := by
    intro x hx y hxy hy
    refine Finset.mem_sdiff.2 ⟨hx, fun hx' => hy ?_⟩
    rw [Set.Finite.mem_toFinset] at hx hx' ⊢
    refine ⟨mem_infiniteCluster_of_openAdj hx.1 hxy, mem_ball.2 ?_⟩
    have h₁ := mem_ball.1 hx'.2
    calc dist ((R k)⁻¹ • toEuclidean y) c
        ≤ dist ((R k)⁻¹ • toEuclidean y) ((R k)⁻¹ • toEuclidean x) +
          dist ((R k)⁻¹ • toEuclidean x) c := dist_triangle _ _ _
      _ = (R k)⁻¹ + dist ((R k)⁻¹ • toEuclidean x) c := by
          rw [dist_smul₀, dist_comm, hxy.dist_toEuclidean, norm_inv, Real.norm_eq_abs,
            abs_of_pos hR0, mul_one]
      _ < r := by linarith
  have key := sum_heights_ge_of_isBurnable hb (E := E) (B := E \ E')
    (fun x hx => (Set.Finite.mem_toFinset hfin).1 hx)
    (fun x hx => ((Set.Finite.mem_toFinset hfin).1 hx).1) hB
  have hcard : ((E \ E').card : ℤ) = E.card - E'.card := by
    have := Finset.card_sdiff_add_card_eq_card hE'E
    omega
  rw [hcard] at key
  have keyR : (E.card : ℝ) - 2 * d * (E.card - E'.card) ≤ 2 * ∑ x ∈ E, (s k x : ℝ) := by
    exact_mod_cast key
  have hc : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r), (1 : ℝ) =
      E.card := by
    have h := finsum_mem_eq_finite_toFinset_sum (fun _ => (1 : ℝ)) hfin
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hc' : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r'), (1 : ℝ) =
      E'.card := by
    have h := finsum_mem_eq_finite_toFinset_sum (fun _ => (1 : ℝ)) hfin'
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h
  have hsE : ∑ᶠ (x) (_ : x ∈ infiniteCluster ω ∧ (R k)⁻¹ • toEuclidean x ∈ ball c r),
      (s k x : ℝ) = ∑ x ∈ E, (s k x : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum (fun x => (s k x : ℝ)) hfin
  rw [hc, hc'] at hk
  rw [hsE]
  have hP : 0 ≤ (R k)⁻¹ ^ d := by positivity
  have h₃ := mul_le_mul_of_nonneg_left keyR hP
  have e : (R k)⁻¹ ^ d * ((E.card : ℝ) - 2 * d * (E.card - E'.card)) =
      2 * d * ((R k)⁻¹ ^ d * E'.card) - (2 * d - 1) * ((R k)⁻¹ ^ d * E.card) := by ring
  rw [e] at h₃
  have e' : (R k)⁻¹ ^ d * (2 * ∑ x ∈ E, (s k x : ℝ)) =
      2 * ((R k)⁻¹ ^ d * ∑ x ∈ E, (s k x : ℝ)) := by ring
  rw [e'] at h₃
  exact hk.le.trans h₃

end SandpileBall
