import SandpilePercolationBall.Percolation.Uniqueness
import SandpilePercolationBall.Percolation.RiemannSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Density of the infinite cluster

The occupied counting measure of the infinite cluster `C∞`, rescaled by `s^{-d}` at scale `s`,
converges almost surely to `θ(p)` times Lebesgue measure, uniformly over the centers in a ball of
radius `C s`. This is input (ii) of Section 2 of the manuscript.

The proof combines the estimate of Dario and Gu on the density of `C∞` in triadic cubes
(`ClusterDensityEstimate`) with the Borel–Cantelli lemma, and then applies the deterministic
results of `Percolation/RiemannSum.lean`.

* The event `{x ∈ C∞}` is measurable: the cluster of `x` is infinite if and only if, for every
  `N`, an open path inside the cube of size `N + 1` joins `x` to a site outside the cube of size
  `N`, and each of these events only depends on finitely many bonds. Hence the density of `C∞` in
  a triadic cube is a random variable.
* By the Markov inequality applied to `exp((|density - θ| / (C 3^{-dm/2}))^σ)`, the density in a
  triadic cube of level `m` deviates from `θ` by more than `C 3^{-dm/2} t` with probability at
  most `2 exp(-t^σ)`. Take `t_m = ((d log 3 + 1) m)^{1/σ}`. The cubes `□_m(3^m k)` with
  `|k|_∞ ≤ K 3^m` are `(2K 3^m + 1)^d ≤ (2K + 1)^d 3^{dm}` in number, so the probability that one
  of them deviates is at most `2 (2K + 1)^d e^{-m}`, which is summable. By Borel–Cantelli, almost
  surely all of them are within `δ_m = C 3^{-dm/2} t_m → 0` of `θ` for `m` large; intersecting
  over `K ∈ ℕ`, the density of `C∞` converges in the sense of `HasTriadicDensity`.

For `d = 1` the exponent `σ = 2(d-1)/(3d² + 2d - 1)` vanishes and the hypothesis
`ClusterDensityEstimate` reads `e ≤ 2`; it is contradictory, and the statements hold vacuously.

## Main statements

* `measurableSet_mem_infiniteCluster`: `{ω | x ∈ C∞(ω)}` is measurable.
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

/-! ### Deviations of the density -/

/-- Markov inequality for a stretched exponential moment: if
`E[exp((|Y| / a)^σ)] ≤ 2`, then `ℙ(|Y| > a t) ≤ 2 exp(-t^σ)`. -/
lemma measure_mul_lt_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    (hY : Measurable Y) {a σ t : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) (ht : 0 ≤ t)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ σ)) ∂μ ≤ 2) :
    μ {ω | a * t < |Y ω|} ≤ ENNReal.ofReal (2 * Real.exp (-(t ^ σ))) := by
  have hf : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ σ))) μ := by
    fun_prop
  have hε0 : ENNReal.ofReal (Real.exp (t ^ σ)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  calc μ {ω | a * t < |Y ω|}
      ≤ μ {ω | ENNReal.ofReal (Real.exp (t ^ σ)) ≤
          ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ σ))} := by
        refine measure_mono fun ω hω => ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (Real.rpow_le_rpow ht ?_ hσ))
        rw [le_div_iff₀ ha]
        linarith
    _ ≤ (∫⁻ ω, ENNReal.ofReal (Real.exp ((|Y ω| / a) ^ σ)) ∂μ) /
          ENNReal.ofReal (Real.exp (t ^ σ)) :=
        meas_ge_le_lintegral_div hf hε0 ENNReal.ofReal_ne_top
    _ ≤ 2 / ENNReal.ofReal (Real.exp (t ^ σ)) := ENNReal.div_le_div_right h _
    _ = ENNReal.ofReal (2 * Real.exp (-(t ^ σ))) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (Real.exp_pos _),
          ENNReal.ofReal_ofNat]

/-- The bound `(2K 3^m + 1)^d · 2 exp(-(d log 3 + 1) m) ≤ 2 (2K + 1)^d e^{-m}`. -/
lemma card_mul_exp_le (K m : ℕ) :
    ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-((d * Real.log 3 + 1) * m))) ≤
      2 * (2 * K + 1) ^ d * Real.exp (m * (-1)) := by
  have h3 : (3 : ℝ) ^ (m * d) = Real.exp ((m * d : ℕ) * Real.log 3) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have h₁ : ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ≤ (2 * K + 1) * 3 ^ m := by
    push_cast
    have : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    linarith
  have h₂ : ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d ≤
      (2 * K + 1) ^ d * Real.exp ((m * d : ℕ) * Real.log 3) := by
    rw [← h3, pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h₁ d
  have e : Real.exp ((m * d : ℕ) * Real.log 3) * Real.exp (-((d * Real.log 3 + 1) * m)) =
      Real.exp (m * (-1)) := by
    rw [← Real.exp_add]
    push_cast
    ring_nf
  calc ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-((d * Real.log 3 + 1) * m)))
      ≤ (2 * K + 1) ^ d * Real.exp ((m * d : ℕ) * Real.log 3) *
          (2 * Real.exp (-((d * Real.log 3 + 1) * m))) :=
        mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = 2 * (2 * K + 1) ^ d * Real.exp (m * (-1)) := by
        rw [← e]
        ring

/-- **Borel–Cantelli.** Under the moment bound of Dario and Gu with exponent `σ > 0`, for every
`K`, almost surely for all large `m`, every triadic cube `□_m(3^m k)` with `|k|_∞ ≤ K 3^m` has
density within `C 3^{-dm/2} ((d log 3 + 1) m)^{1/σ}` of `θ`. -/
theorem ae_eventually_abs_clusterDensity_sub_le {p : unitInterval} {C σ : ℝ} (hC : 0 < C)
    (hσ : 0 < σ)
    (h : ∀ (m : ℕ) (z : Site d), (∀ i, (3 : ℤ) ^ m ∣ z i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((|clusterDensity ω m z - percolationProbability d p| /
            (C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)))) ^ σ)) ∂(percolation d p) ≤ 2)
    (K : ℕ) :
    ∀ᵐ ω ∂(percolation d p), ∀ᶠ m in atTop, ∀ k : Site d, (∀ i, |k i| ≤ K * 3 ^ m) →
      |clusterDensity ω m (fun i => 3 ^ m * k i) - percolationProbability d p| ≤
        C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)) * (((d : ℝ) * Real.log 3 + 1) * m) ^ σ⁻¹ := by
  set θ := percolationProbability d p
  set A : ℝ := (d : ℝ) * Real.log 3 + 1 with hA
  have hA0 : 0 < A := by
    have : 0 ≤ (d : ℝ) * Real.log 3 := mul_nonneg d.cast_nonneg (Real.log_nonneg (by norm_num))
    linarith
  -- The bad events.
  set B : ℕ → Set (Config d) := fun m => ⋃ k ∈ indexBox (d := d) ((K * 3 ^ m : ℕ) : ℤ),
    {ω | C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)) * (A * m) ^ σ⁻¹ <
      |clusterDensity ω m (fun i => 3 ^ m * k i) - θ|} with hB
  have hBm : ∀ m : ℕ, percolation d p (B m) ≤ ENNReal.ofReal
      (((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-(A * m)))) := by
    intro m
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ k : Site d, percolation d p {ω | C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)) *
        (A * m) ^ σ⁻¹ < |clusterDensity ω m (fun i => 3 ^ m * k i) - θ|} ≤
          ENNReal.ofReal (2 * Real.exp (-(A * m))) := by
      intro k
      have hAm : 0 ≤ A * m := by positivity
      have := measure_mul_lt_abs_le ((measurable_clusterDensity m _).sub_const θ)
        (by positivity) hσ.le (Real.rpow_nonneg hAm σ⁻¹)
        (h m (fun i => 3 ^ m * k i) fun i => Dvd.intro _ rfl)
      rwa [Real.rpow_inv_rpow hAm hσ.ne'] at this
    refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [Finset.sum_const, card_indexBox, nsmul_eq_mul,
      ENNReal.ofReal_mul (p := ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d) (by positivity),
      ← Nat.cast_pow, ENNReal.ofReal_natCast]
    congr 3
    ring
  -- Summability of the probabilities of the bad events.
  have hsum : Summable fun m : ℕ =>
      ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-(A * m))) := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((Real.summable_exp_nat_mul_iff.2 (by norm_num : (-1 : ℝ) < 0)).mul_left
        (2 * (2 * (K : ℝ) + 1) ^ d))
    exact card_mul_exp_le K m
  have hfin : ∑' m, percolation d p (B m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
      (r := ∑' m : ℕ, ((2 * K * 3 ^ m + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-(A * m))))) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.tsum_le_tsum hBm
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with m hm k hk
  simp only [hB, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hm
  exact hm k (mem_indexBox.2 fun i => by push_cast; exact hk i)

/-- The deviation scale `C 3^{-dm/2} ((d log 3 + 1) m)^{1/σ}` tends to `0`. -/
lemma tendsto_deviation (hd : 1 ≤ d) (C σ : ℝ) :
    Tendsto (fun m : ℕ => C * (3 : ℝ) ^ (-((d : ℝ) * m / 2)) *
      (((d : ℝ) * Real.log 3 + 1) * m) ^ σ⁻¹) atTop (𝓝 0) := by
  set A : ℝ := (d : ℝ) * Real.log 3 + 1 with hA
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA0 : 0 ≤ A := by positivity
  have hb : 0 < (d : ℝ) * Real.log 3 / 2 := by positivity
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero σ⁻¹ _ hb).comp
    tendsto_natCast_atTop_atTop).const_mul (C * A ^ σ⁻¹)
  rw [mul_zero] at hlim
  refine hlim.congr fun m => ?_
  simp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), Real.mul_rpow hA0 m.cast_nonneg]
  have e : Real.log 3 * -((d : ℝ) * m / 2) = -((d : ℝ) * Real.log 3 / 2) * m := by ring
  rw [e]
  ring

/-- For `d = 1` the density estimate of Dario and Gu is contradictory: its exponent vanishes and
it asserts `e ≤ 2`. For `d ≥ 2` the exponent is positive. -/
lemma clusterDensityExponent_pos {p : unitInterval} (hd : 1 ≤ d)
    (hdens : ClusterDensityEstimate d p) :
    0 < (2 * ((d : ℝ) - 1)) / (3 * (d : ℝ) ^ 2 + 2 * d - 1) := by
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · exfalso
    obtain ⟨C, -, h⟩ := hdens
    have h₀ := h 0 0 fun i => by simp
    simp only [Nat.cast_one, sub_self, mul_zero, zero_div, Real.rpow_zero, lintegral_const,
      measure_univ, mul_one] at h₀
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h₀
    have := Real.add_one_lt_exp (one_ne_zero (α := ℝ))
    linarith
  · have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have h₁ : 0 < 2 * ((d : ℝ) - 1) := by linarith
    have h₄ : (2 : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h2 2
    have h₂ : 0 < 3 * (d : ℝ) ^ 2 + 2 * d - 1 := by linarith
    exact div_pos h₁ h₂

/-- **Convergence of the densities in triadic cubes.** Under the density estimate of Dario and
Gu, almost surely the density of `C∞` in the triadic cubes of level `m` converges to `θ(p)`,
uniformly over the cubes `□_m(3^m k)` with `|k|_∞ ≤ K 3^m`, for every `K`. -/
theorem ae_hasTriadicDensity {p : unitInterval} (hd : 1 ≤ d)
    (hdens : ClusterDensityEstimate d p) :
    ∀ᵐ ω ∂(percolation d p),
      HasTriadicDensity (infiniteCluster ω) (percolationProbability d p) := by
  have hσ := clusterDensityExponent_pos hd hdens
  obtain ⟨C, hC, h⟩ := hdens
  filter_upwards [ae_all_iff.2 fun K => ae_eventually_abs_clusterDensity_sub_le hC hσ h K]
    with ω hω K η hη
  filter_upwards [hω K, (tendsto_deviation hd C _).eventually (gt_mem_nhds hη)] with m hm hδ k hk
  exact (hm k hk).trans hδ.le

/-! ### Main statements -/

/-- **Density of the infinite cluster.** Almost surely, for every continuous compactly supported
`φ` on `ℝ^d` and every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} ∑_{x ∈ C∞} φ((x - c) / s) → θ(p) ∫ φ` as `s → ∞`. -/
theorem ae_tendsto_sum_infiniteCluster {p : unitInterval} (hd : 1 ≤ d)
    (hdens : ClusterDensityEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ φ : Space d → ℝ, Continuous φ → HasCompactSupport φ →
      ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop, ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) * ∑ᶠ x ∈ infiniteCluster ω, φ (s⁻¹ • (toEuclidean x - c))
          - percolationProbability d p * ∫ X, φ X| ≤ ε := by
  filter_upwards [ae_hasTriadicDensity hd hdens] with ω hω φ hφ hφs C ε hε
  exact hω.eventually_abs_finsum_sub_integral_le hφ hφs C hε

/-- **Number of sites of the infinite cluster in balls.** Almost surely, for every ball
`B(X, r)` and every `C`, uniformly over the centers `c` with `|c| ≤ C s`,
`s^{-d} |{x ∈ C∞ : (x - c) / s ∈ B(X, r)}| → θ(p) |B(X, r)|` as `s → ∞`. -/
theorem ae_tendsto_ncard_ball {p : unitInterval} (hd : 1 ≤ d)
    (hdens : ClusterDensityEstimate d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ X : Space d, ∀ r > 0, ∀ C : ℝ, ∀ ε > 0, ∀ᶠ s : ℝ in atTop,
      ∀ c : Space d, ‖c‖ ≤ C * s →
        |s ^ (-(d : ℝ)) *
            {x ∈ infiniteCluster ω | s⁻¹ • (toEuclidean x - c) ∈ Metric.ball X r}.ncard
          - percolationProbability d p * (volume (Metric.ball X r)).toReal| ≤ ε := by
  filter_upwards [ae_hasTriadicDensity hd hdens] with ω hω X r hr C ε hε
  exact hω.eventually_abs_ncard_ball_sub_le measureReal_nonneg X hr C hε

/-- **The infinite cluster meets every large ball.** If `θ(p) > 0`, almost surely, for every
`r > 0` and `C`, for all large `s`, every ball of radius `r s` whose center `c` satisfies
`|c| ≤ C s` contains a site of the infinite cluster. -/
theorem ae_exists_mem_infiniteCluster_ball {p : unitInterval} (hd : 1 ≤ d)
    (hdens : ClusterDensityEstimate d p) (hθ : 0 < percolationProbability d p) :
    ∀ᵐ ω ∂(percolation d p), ∀ r > 0, ∀ C : ℝ, ∀ᶠ s : ℝ in atTop, ∀ c : Space d,
      ‖c‖ ≤ C * s → ∃ x ∈ infiniteCluster ω, toEuclidean x ∈ Metric.ball c (r * s) := by
  filter_upwards [ae_tendsto_ncard_ball hd hdens] with ω hω r hr C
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
