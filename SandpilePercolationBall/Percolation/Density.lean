import SandpilePercolationBall.Percolation.Uniqueness
import SandpilePercolationBall.Percolation.RiemannSum
import SandpilePercolationBall.Percolation.DensityTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Density of the infinite cluster

The occupied counting measure of the infinite cluster `C∞`, rescaled by `s^{-d}` at scale `s`,
converges almost surely to `θ(p)` times Lebesgue measure, uniformly over the centers in a ball of
radius `C s`. This is input (ii) of Section 2 of the manuscript.

The proof combines the tail bound on the density of `C∞` in triadic cubes (`DensityTail`) with
the Borel–Cantelli lemma, and then applies the deterministic results of
`Percolation/RiemannSum.lean`.

* The event `{x ∈ C∞}` is measurable: the cluster of `x` is infinite if and only if, for every
  `N`, an open path inside the cube of size `N + 1` joins `x` to a site outside the cube of size
  `N`, and each of these events only depends on finitely many bonds. Hence the density of `C∞` in
  a triadic cube is a random variable.
* By the density tail, the density in a triadic cube of level `m` deviates from `θ` by more than
  `3^{-(m+1)/4}` with probability at most `A exp(-3^{cm} / A)`. The cubes `□_m(3^m (k + z))` with
  `|k|_∞ ≤ a 3^m + b` are `O(3^{dm})` in number, and this power of `3^m` is absorbed by the
  stretched exponential (`exists_measure_biUnion_le`). For `a = K` and `b = 0` the probability
  that one of them deviates is summable in `m`. By Borel–Cantelli, almost surely all of them are
  within `3^{-(m+1)/4} → 0` of `θ` for `m` large; intersecting over `K ∈ ℕ`, the density of `C∞`
  converges in the sense of `HasTriadicDensity`.

## Main statements

* `measurableSet_mem_infiniteCluster`: `{ω | x ∈ C∞(ω)}` is measurable.
* `exists_measure_biUnion_le`: under the density tail, one of the triadic cubes of level `m` in a
  box of side `O(3^m)` deviates with probability at most `A exp(-3^{cm} / A)`.
* `ae_hasTriadicDensity`: almost surely the densities of `C∞` in triadic cubes converge to `θ`.
* `ae_tendsto_sum_infiniteCluster`: almost surely, for every continuous compactly supported `φ`,
  `s^{-d} ∑_{x ∈ C∞} φ((x - c)/s) → θ ∫ φ`, uniformly over `|c| ≤ C s`.
* `ae_tendsto_ncard_ball`: the same for the number of sites of `C∞` in balls.
* `ae_exists_mem_infiniteCluster_ball`: if `θ > 0`, almost surely every ball of radius `r s`
  centered in the ball of radius `C s` meets `C∞`, for `s` large.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### Measurability of the infinite cluster -/

/-- A finite set of sites lies in a lattice cube of any given center. -/
lemma exists_subset_latticeCube {F : Set (Site d)} (hF : F.Finite) (x : Site d) :
    ∃ N : ℕ, F ⊆ latticeCube x N := by
  obtain ⟨u, hu⟩ := hF.bddAbove
  obtain ⟨l, hl⟩ := hF.bddBelow
  refine ⟨Finset.univ.sup fun i => (u i - x i).toNat ⊔ (x i - l i).toNat, fun y hy i => ?_⟩
  have h₁ : (u i - x i).toNat ⊔ (x i - l i).toNat ≤
      Finset.univ.sup fun i => (u i - x i).toNat ⊔ (x i - l i).toNat :=
    Finset.le_sup (f := fun i => (u i - x i).toNat ⊔ (x i - l i).toNat) (Finset.mem_univ i)
  have h₂ : y i ≤ u i := hu hy i
  have h₃ : l i ≤ y i := hl hy i
  have h₄ := Int.self_le_toNat (u i - x i)
  have h₅ := Int.self_le_toNat (x i - l i)
  have h₆ : (u i - x i).toNat ≤ (u i - x i).toNat ⊔ (x i - l i).toNat := le_sup_left
  have h₇ : (x i - l i).toNat ≤ (u i - x i).toNat ⊔ (x i - l i).toNat := le_sup_right
  rw [abs_le]
  constructor <;> omega

/-- The cluster of `x` is infinite if and only if, for every `N`, an open path with all its bonds
in the cube of center `x` and size `N + 1` joins `x` to a site outside the cube of size `N`. -/
lemma mem_infiniteCluster_iff {ω : Config d} {x : Site d} :
    x ∈ infiniteCluster ω ↔
      ∀ N : ℕ, ∃ y ∉ latticeCube x N, (openGraphIn ω (latticeCube x (N + 1))).Reachable x y := by
  constructor
  · intro hx N
    obtain ⟨u, hu, huQ⟩ := (Set.Infinite.sdiff hx (finite_latticeCube x N)).nonempty
    obtain ⟨w, hwQ, hxw, w', hw'Q, hww'⟩ :=
      exists_exit_of_reachable (center_mem_latticeCube x N) huQ hu
    have hsub := latticeCube_mono (z := x) N.le_succ
    have hw' : w' ∈ latticeCube x (N + 1) := fun i => by
      have h₁ := hwQ i
      have h₂ := hww'.abs_sub_apply_le i
      rw [abs_le] at h₁ h₂ ⊢
      push_cast
      omega
    refine ⟨w', hw'Q, (hxw.mono (openGraphIn_mono ω hsub)).trans ?_⟩
    exact SimpleGraph.Adj.reachable (G := openGraphIn ω (latticeCube x (N + 1)))
      ⟨hww', hsub hwQ, hw'⟩
  · intro h
    by_contra hfin
    obtain ⟨N, hN⟩ := exists_subset_latticeCube (Set.not_infinite.1 hfin) x
    obtain ⟨y, hyN, hy⟩ := h N
    exact hyN (hN (hy.mono (openGraphIn_le_openGraph ω _)))

/-- The event `{x ∈ C∞}` is measurable. -/
theorem measurableSet_mem_infiniteCluster (x : Site d) :
    MeasurableSet {ω : Config d | x ∈ infiniteCluster ω} := by
  have h : {ω : Config d | x ∈ infiniteCluster ω} = ⋂ N : ℕ, {ω | ∃ y ∉ latticeCube x N,
      (openGraphIn ω (latticeCube x (N + 1))).Reachable x y} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact mem_infiniteCluster_iff
  rw [h]
  refine MeasurableSet.iInter fun N => measurableSet_of_local
    ((finite_latticeCube x (N + 1)).prod Set.finite_univ) fun ω ω' hωω' => ?_
  simp only [Set.mem_ofPred_eq]
  rw [openGraphIn_congr fun y hy i => hωω' (y, i) ⟨hy, Set.mem_univ i⟩]

/-- The density of `C∞` in a triadic cube is a random variable. -/
theorem measurable_clusterDensity (m : ℕ) (z : Site d) :
    Measurable fun ω : Config d => clusterDensity ω m z := by
  classical
  have h : (fun ω : Config d => clusterDensity ω m z) = fun ω =>
      (∑ y ∈ triadicCubeFinset m z, (infiniteCluster ω).indicator 1 y) / (3 : ℝ) ^ (d * m) := by
    funext ω
    rw [clusterDensity, ncard_inter_triadicCube_eq_sum]
  rw [h]
  refine Measurable.div_const (Finset.measurable_sum _ fun y _ => ?_) _
  simp only [Set.indicator_apply, Pi.one_apply]
  exact Measurable.ite (measurableSet_mem_infiniteCluster y) measurable_const measurable_const

/-! ### Stretched exponential tails -/

/-- A power is absorbed by a stretched exponential:
`x^n exp(-x/A) ≤ (2A)^n n! exp(-x/(2A))`. -/
lemma pow_mul_exp_neg_div_le {x A : ℝ} (hx : 0 ≤ x) (hA : 0 < A) (n : ℕ) :
    x ^ n * Real.exp (-(x / A)) ≤ (2 * A) ^ n * n.factorial * Real.exp (-(x / (2 * A))) := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have h := Real.pow_div_factorial_le_exp (x := x / (2 * A)) (by positivity) n
  rw [div_le_iff₀ hf] at h
  have h₂ : x ^ n = (2 * A) ^ n * (x / (2 * A)) ^ n := by
    rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
  have h₃ : Real.exp (x / (2 * A)) * Real.exp (-(x / A)) = Real.exp (-(x / (2 * A))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  calc x ^ n * Real.exp (-(x / A)) = (2 * A) ^ n * (x / (2 * A)) ^ n * Real.exp (-(x / A)) := by
        rw [h₂]
    _ ≤ (2 * A) ^ n * (Real.exp (x / (2 * A)) * n.factorial) * Real.exp (-(x / A)) := by
        gcongr
    _ = (2 * A) ^ n * n.factorial * Real.exp (-(x / (2 * A))) := by
        rw [← h₃]
        ring

/-- The bounds `exp(-3^{cm} / A)` are summable over the levels `m`. -/
lemma summable_exp_neg_three_rpow {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    Summable fun m : ℕ => Real.exp (-((3 : ℝ) ^ (c * m)) / A) := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set γ := Real.log 3 * c with hγ
  have hγ0 : 0 < γ := by positivity
  refine Summable.of_nonneg_of_le (fun m => (Real.exp_pos _).le) (fun m => ?_)
    (Real.summable_exp_nat_mul_iff.2 (neg_lt_zero.2 (div_pos hγ0 hA)))
  rw [Real.exp_le_exp]
  have h₁ : (3 : ℝ) ^ (c * m) = Real.exp (γ * m) := by
    rw [Real.rpow_def_of_pos (by norm_num), hγ, mul_assoc]
  have h₂ := Real.add_one_le_exp (γ * m)
  have h₃ : (m : ℝ) * γ ≤ (3 : ℝ) ^ (c * m) := by
    rw [h₁]
    linarith
  rw [neg_div, show (m : ℝ) * -(γ / A) = -((m * γ) / A) by ring]
  exact neg_le_neg (div_le_div_of_nonneg_right h₃ hA.le)

/-! ### Deviations of the density -/

section Deviations

variable {p : unitInterval}

/-- **Union bound over a box of triadic cubes.** Assume that every triadic cube `□_m(z)` has
density further than `3^{-(m+1)/4}` from `θ(p)` with probability at most `A exp(-3^{cm} / A)`.
Then for all `a, b ∈ ℕ` there is `A' > 0` such that, at every level `m` and for every shift `z`,
one of the `(2(a 3^m + b) + 1)^d` cubes `□_m(3^m (k + z))` with `|k|_∞ ≤ a 3^m + b` deviates with
probability at most `A' exp(-3^{cm} / A')`: the number of cubes is absorbed by the stretched
exponential. -/
theorem exists_measure_biUnion_le {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (h : ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
      percolation d p {ω | ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ)) <
          |clusterDensity ω m z - percolationProbability d p|} ≤
        ENNReal.ofReal (A * Real.exp (-((3 : ℝ) ^ (c * m)) / A)))
    (a b : ℕ) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ (m : ℕ) (z : Site d),
      percolation d p (⋃ k ∈ indexBox (d := d) ((a * 3 ^ m + b : ℕ) : ℤ),
        {ω | ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ)) <
          |clusterDensity ω m (fun i => 3 ^ m * (k i + z i)) - percolationProbability d p|}) ≤
        ENNReal.ofReal (A' * Real.exp (-((3 : ℝ) ^ (c * m)) / A')) := by
  set n := ⌈(d : ℝ) / c⌉₊ with hn
  set B := (2 * a + 2 * b + 1 : ℝ) ^ d * (A * ((2 * A) ^ n * n.factorial)) with hB
  have hB0 : 0 < B := by positivity
  refine ⟨max B (2 * A), lt_max_of_lt_right (by positivity), fun m z => ?_⟩
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => h m _ fun i => Dvd.intro _ rfl).trans ?_
  rw [Finset.sum_const, card_indexBox, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := (3 : ℝ) ^ (c * m) with hx
  have hx0 : 0 ≤ x := by positivity
  -- The number of cubes is at most `(2a + 2b + 1)^d x^n`.
  have hcard : (((2 * (a * 3 ^ m + b) + 1) ^ d : ℕ) : ℝ) ≤ (2 * a + 2 * b + 1) ^ d * x ^ n := by
    have h3 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    have h₁ : (2 * (a * 3 ^ m + b) + 1 : ℝ) ≤ (2 * a + 2 * b + 1) * 3 ^ m := by
      have : (0 : ℝ) ≤ b := b.cast_nonneg
      nlinarith
    have h₂ : ((3 : ℝ) ^ m) ^ d ≤ x ^ n := by
      have hdn : (d : ℝ) ≤ c * n := by
        have := Nat.le_ceil ((d : ℝ) / c)
        rw [← hn, div_le_iff₀ hc] at this
        linarith
      have e₁ : ((3 : ℝ) ^ m) ^ d = (3 : ℝ) ^ ((m : ℝ) * d) := by
        rw [Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_natCast]
      rw [e₁, hx, ← Real.rpow_mul_natCast (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      calc (m : ℝ) * d ≤ m * (c * n) := mul_le_mul_of_nonneg_left hdn m.cast_nonneg
        _ = c * m * n := by ring
    calc (((2 * (a * 3 ^ m + b) + 1) ^ d : ℕ) : ℝ) = (2 * (a * 3 ^ m + b) + 1 : ℝ) ^ d := by
          norm_cast
      _ ≤ ((2 * a + 2 * b + 1) * 3 ^ m) ^ d := pow_le_pow_left₀ (by positivity) h₁ d
      _ = (2 * a + 2 * b + 1) ^ d * ((3 : ℝ) ^ m) ^ d := mul_pow _ _ _
      _ ≤ (2 * a + 2 * b + 1) ^ d * x ^ n := by gcongr
  have hab := pow_mul_exp_neg_div_le hx0 hA n
  have hmono : Real.exp (-(x / (2 * A))) ≤ Real.exp (-x / max B (2 * A)) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hx0 (by positivity) (le_max_right _ _)
  calc (((2 * (a * 3 ^ m + b) + 1) ^ d : ℕ) : ℝ) * (A * Real.exp (-x / A))
      ≤ (2 * a + 2 * b + 1) ^ d * x ^ n * (A * Real.exp (-x / A)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * a + 2 * b + 1) ^ d * A * (x ^ n * Real.exp (-(x / A))) := by
        rw [neg_div]
        ring
    _ ≤ (2 * a + 2 * b + 1) ^ d * A *
          ((2 * A) ^ n * n.factorial * Real.exp (-(x / (2 * A)))) := by gcongr
    _ = B * Real.exp (-(x / (2 * A))) := by
        rw [hB]
        ring
    _ ≤ max B (2 * A) * Real.exp (-x / max B (2 * A)) :=
        mul_le_mul (le_max_left _ _) hmono (Real.exp_pos _).le (by positivity)

/-- **Borel–Cantelli.** Under the density tail, for every `K`, almost surely for all large `m`,
every triadic cube `□_m(3^m k)` with `|k|_∞ ≤ K 3^m` has density within `3^{-(m+1)/4}` of
`θ`. -/
theorem ae_eventually_abs_clusterDensity_sub_le (hdens : DensityTail d p) (K : ℕ) :
    ∀ᵐ ω ∂(percolation d p), ∀ᶠ m in atTop, ∀ k : Site d, (∀ i, |k i| ≤ K * 3 ^ m) →
      |clusterDensity ω m (fun i => 3 ^ m * k i) - percolationProbability d p| ≤
        ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨A, c, hA, hc, h⟩ := hdens
  obtain ⟨A', hA', hB⟩ := exists_measure_biUnion_le hA hc h K 0
  have hfin : ∑' m : ℕ, percolation d p (⋃ k ∈ indexBox (d := d) ((K * 3 ^ m + 0 : ℕ) : ℤ),
      {ω | ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ)) <
        |clusterDensity ω m (fun i => 3 ^ m * (k i + (0 : Site d) i)) -
          percolationProbability d p|}) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := ∑' m : ℕ, A' * Real.exp (-((3 : ℝ) ^ (c * m)) / A'))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
      ((summable_exp_neg_three_rpow hc hA').mul_left A')]
    exact ENNReal.tsum_le_tsum fun m => hB m 0
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm k hk
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt, Pi.zero_apply,
    add_zero] at hm
  exact hm k (mem_indexBox.2 fun i => by push_cast; exact hk i)

/-- The tolerance `3^{-(m+1)/4}` tends to `0`. -/
lemma tendsto_three_pow_rpow_neg :
    Tendsto (fun m : ℕ => ((3 : ℝ) ^ (m + 1)) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num)).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp (tendsto_add_atTop_nat 1))

/-- **Convergence of the densities in triadic cubes.** Under the density tail, almost surely the
density of `C∞` in the triadic cubes of level `m` converges to `θ(p)`, uniformly over the cubes
`□_m(3^m k)` with `|k|_∞ ≤ K 3^m`, for every `K`. -/
theorem ae_hasTriadicDensity (hdens : DensityTail d p) :
    ∀ᵐ ω ∂(percolation d p),
      HasTriadicDensity (infiniteCluster ω) (percolationProbability d p) := by
  filter_upwards [ae_all_iff.2 fun K => ae_eventually_abs_clusterDensity_sub_le hdens K]
    with ω hω K η hη
  filter_upwards [hω K, tendsto_three_pow_rpow_neg.eventually (gt_mem_nhds hη)] with m hm hδ k hk
  exact (hm k hk).trans hδ.le

end Deviations

/-! ### Main statements -/

/-- **Density of the infinite cluster.** Almost surely, for every continuous compactly supported
`φ` on `ℝ^d` and every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} ∑_{x ∈ C∞} φ((x - c) / s) → θ(p) ∫ φ` as `s → ∞`. -/
theorem ae_tendsto_sum_infiniteCluster {p : unitInterval} (hdens : DensityTail d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ infiniteCluster ω, φ (s⁻¹ • (toEuclidean x - c))
          - percolationProbability d p * ∫ X, φ X| ≤ ε := by
  filter_upwards [ae_hasTriadicDensity hdens] with ω hω φ hφ hφs C ε hε
  exact hω.eventually_abs_finsum_sub_integral_le hφ hφs C hε

/-- **Number of sites of the infinite cluster in balls.** Almost surely, for every ball
`B(X, r)` and every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} |{x ∈ C∞ : (x - c) / s ∈ B(X, r)}| → θ(p) |B(X, r)|` as `s → ∞`. -/
theorem ae_tendsto_ncard_ball {p : unitInterval} (hdens : DensityTail d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ X : Space d, ∀ r > 0, ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop,
      ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) *
            {x ∈ infiniteCluster ω | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard
          - percolationProbability d p * (volume (Metric.ball X r)).toReal| ≤ ε := by
  filter_upwards [ae_hasTriadicDensity hdens] with ω hω X r hr C ε hε
  exact hω.eventually_abs_ncard_ball_sub_le measureReal_nonneg X hr C hε

/-- **The infinite cluster meets every large ball.** If `θ(p) > 0`, almost surely, for every
`r > 0` and `C`, for all large `s`, every ball of radius `r s` whose center `c` satisfies
`|c| ≤ C s` contains a site of the infinite cluster. -/
theorem ae_exists_mem_infiniteCluster_ball {p : unitInterval}
    (hdens : DensityTail d p) (hθ : 0 < percolationProbability d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ r > 0, ∀ C : ℝ, ∀ᶠ s : ℝ in atTop, ∀ c : Space d,
      ‖c‖ ≤ C * s → ∃ x ∈ infiniteCluster ω, toEuclidean x ∈ Metric.ball c (r * s) := by
  filter_upwards [ae_tendsto_ncard_ball hdens] with ω hω r hr C
  have hvol : 0 < (volume (Metric.ball (0 : Space d) r)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hv : 0 < percolationProbability d p * (volume (Metric.ball (0 : Space d) r)).toReal :=
    mul_pos hθ hvol
  filter_upwards [hω 0 r hr C _ (half_pos hv), eventually_gt_atTop 0] with s hs hs0 c hc
  have h := (abs_le.1 (hs c hc)).1
  have hpos : 0 < s ^ (-(d : ℝ)) *
      ({x ∈ infiniteCluster ω | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball 0 r}.ncard : ℝ) := by
    linarith
  have hne : {x ∈ infiniteCluster ω | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball 0 r}.ncard ≠ 0 :=
    fun h0 => by rw [h0, Nat.cast_zero, mul_zero] at hpos; exact lt_irrefl _ hpos
  obtain ⟨x, hxV, hxB⟩ := Set.nonempty_of_ncard_ne_zero hne
  refine ⟨x, hxV, ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs0),
    inv_mul_lt_iff₀ hs0, ← dist_eq_norm, mul_comm] at hxB
  exact hxB

end SandpileBall
