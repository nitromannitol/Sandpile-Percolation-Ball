import SandpilePercolationBall.Zd.Basic
import SandpilePercolationBall.Green.GreenFromHeatKernel
import SandpilePercolationBall.Walk.HeatKernelBridge
import SandpilePercolationBall.Shape.Environment
import SandpilePercolationBall.Percolation.CriticalBound
import LatticeProb.Walk.ContinuousHeatGauss

/-!
# The Green function and density inputs on `ℤ^d`

On `ℤ^d`, the configuration `allOpen d` in which every bond is open, the inputs of the proof of
Theorem 1.2 are the Green function and density inputs of Section 9 at `p = 1`.

At `p = 1` percolation is the point mass at `allOpen d`, so `θ(1) = 1`. The walk with rate one
along each bond of `ℤ^d` has the heat kernel `p_t(x, y) = q_{2d t}(y - x)`, where `q` is the
kernel of the simple random walk on `ℤ^d` that jumps at total rate one (`openHeatD_allOpen`). Its
local limit theorem (`LatticeProb.ContinuousTime.exists_abs_ctHeat_sub_ctGauss_le`) is the
estimate of Theorem 1 of Dario and Gu with the variance `σ = 2` (`heatKernelBodyD_one`); the
Gaussian `(4πt)^{-d/2} exp(-|z|²/(4t))` is the heat kernel of `Δ`. Theorem 2 of Dario and Gu then
gives the Green function estimate with diffusivity `κ = σ/2 = 1`, and so the Green function input
with `a = θ(1) κ = 1` (`hasGreenInput_allOpen`). The density input with `θ = 1` holds because the
cluster density of `allOpen d` is `1` (`hasDensityInput_allOpen`).
-/

open MeasureTheory Filter Topology

namespace SandpileBall

variable {d : ℕ}

/-! ### The all-open configuration in the setting of `LatticeProb` -/

/-- Transporting the all-open configuration gives the all-open configuration of `LatticeProb`. -/
theorem toLatticeConfig_allOpen :
    toLatticeConfig (allOpen d) = LatticeProb.Percolation.allOpen d := by
  funext b
  obtain ⟨a, rfl⟩ := toLatticeBond_surjective b
  rw [toLatticeConfig_apply_toLatticeBond]
  rfl

/-- The neighbours of a site in the lattice with every bond open. -/
theorem neighborFinset_openGraph_allOpen (x : Site d) :
    (LatticeProb.Percolation.openGraph (LatticeProb.Percolation.allOpen d)).neighborFinset x =
      LatticeProb.nbrFinset x := by
  ext y
  rw [SimpleGraph.mem_neighborFinset, ← LatticeProb.Graph.Zd.neighborFinset_eq,
    SimpleGraph.mem_neighborFinset, LatticeProb.Percolation.openGraph_allOpen]

/-- Every site of `ℤ^d` has degree `2d`. -/
theorem degree_openGraph_allOpen (x : Site d) :
    (LatticeProb.Percolation.openGraph (LatticeProb.Percolation.allOpen d)).degree x = 2 * d := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_openGraph_allOpen,
    LatticeProb.Graph.Zd.card_nbrFinset]

/-- The sum over the neighbours of a site of `ℤ^d`, direction by direction. -/
theorem sum_neighborFinset_openGraph_allOpen (x : Site d) (u : Site d → ℝ) :
    ∑ z ∈ (LatticeProb.Percolation.openGraph
        (LatticeProb.Percolation.allOpen d)).neighborFinset x, u z =
      ∑ i : Fin d, (u (x + LatticeProb.unit i) + u (x - LatticeProb.unit i)) := by
  classical
  rw [neighborFinset_openGraph_allOpen, LatticeProb.nbrFinset, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_pair]
    intro h
    have := congrFun h i
    simp only [LatticeProb.unit, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at this
    omega
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
    rintro a (rfl | rfl) (h | h) <;>
      · have h1 := congrFun h i
        have h2 := congrFun h j
        simp [LatticeProb.unit, Pi.single_eq_same, Pi.single_eq_of_ne, hij] at h1 h2

/-! ### The heat kernel of `ℤ^d` -/

/-- The powers of the lazy kernel of `ℤ^d` with clock `2d` are the simple random walk kernels. -/
theorem lazyPow_allOpen_eq_srwHeat [NeZero d] (n : ℕ) (x y : Site d) :
    Rigidity.Green.lazyPow
        (LatticeProb.Percolation.openGraph (LatticeProb.Percolation.allOpen d)) (2 * d) n x y =
      LatticeProb.srwHeat d n (y - x) := by
  induction n generalizing x with
  | zero =>
      rw [Rigidity.Green.lazyPow_zero, LatticeProb.srwHeat_zero]
      by_cases h : x = y
      · subst h
        simp
      · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.2 (Ne.symm h))]
  | succ n ih =>
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      rw [Rigidity.Green.lazyPow_succ, degree_openGraph_allOpen,
        sum_neighborFinset_openGraph_allOpen, LatticeProb.srwHeat_succ, LatticeProb.walkOp,
        LatticeProb.nbrSum]
      simp only [ih]
      have e : ∀ i : Fin d, LatticeProb.srwHeat d n (y - (x + LatticeProb.unit i)) +
          LatticeProb.srwHeat d n (y - (x - LatticeProb.unit i)) =
          LatticeProb.srwHeat d n (y - x + LatticeProb.unit i) +
            LatticeProb.srwHeat d n (y - x - LatticeProb.unit i) := by
        intro i
        rw [add_comm (LatticeProb.srwHeat d n (y - x + LatticeProb.unit i))]
        congr 2 <;> abel
      simp only [e]
      push_cast
      field_simp
      ring

/-- **Poissonisation on `ℤ^d`**: the heat kernel of the walk with rate one along each bond of
`ℤ^d` is the continuous-time simple random walk kernel at time `2d t`. -/
theorem openHeatD_allOpen [NeZero d] (t : ℝ) (x y : Site d) :
    Rigidity.Green.openHeatD (LatticeProb.Percolation.allOpen d) t x y =
      LatticeProb.ContinuousTime.ctHeat d (2 * d * t) (y - x) := by
  have h := LatticeProb.ContinuousTime.hasSum_ctHeat (d := d)
    (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)) (2 * d * t) (y - x)
  have e : (fun n : ℕ => Rigidity.Green.poissonWeight (2 * d) t n *
      Rigidity.Green.lazyPow
        (LatticeProb.Percolation.openGraph (LatticeProb.Percolation.allOpen d)) (2 * d) n x y) =
      fun n : ℕ => Real.exp (-(2 * d * t)) * (2 * d * t) ^ n / n.factorial *
        LatticeProb.srwHeat d n (y - x) := by
    funext n
    rw [lazyPow_allOpen_eq_srwHeat, poissonWeight_two_mul]
  rw [Rigidity.Green.openHeatD, Rigidity.Green.vsrwHeat, e]
  exact h.tsum_eq


/-! ### The Gaussian and the local limit theorem -/

/-- The displacement of `edzD` has the Euclidean norm of the lattice difference. -/
theorem norm_edzD (x y : Site d) :
    ‖Rigidity.Green.edzD x y‖ = LatticeProb.euclidNorm (y - x) := by
  rw [EuclideanSpace.norm_eq, LatticeProb.euclidNorm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Rigidity.Green.edzD x y i = (x i : ℝ) - (y i : ℝ) := rfl
  rw [h, Real.norm_eq_abs, sq_abs]
  simp only [Pi.sub_apply, Int.cast_sub]
  ring

/-- **The Gaussian on `ℤ^d`**: the Gaussian counterpart of the continuous-time simple random
walk kernel at time `2d t` is the heat kernel `(4πt)^{-d/2} exp(-|z|²/(4t))` of `Δ`, that is
`gaussianHeatD` with the variance `σ = 2`. -/
theorem ctGauss_two_mul_eq_gaussianHeatD [NeZero d] {t : ℝ} (ht : 0 < t) (z : Site d)
    (w : Space d) (hw : ‖w‖ = LatticeProb.euclidNorm z) :
    LatticeProb.ContinuousTime.ctGauss d (2 * d * t) z = Rigidity.Green.gaussianHeatD d 2 t w := by
  have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht' : 0 < 2 * (d : ℝ) * t := by positivity
  rw [LatticeProb.ContinuousTime.ctGauss_eq hd ht', Rigidity.Green.gaussianHeatD, hw,
    neg_div, ← mul_assoc]
  have h1 : (2 * Real.pi / d) ^ (-((d : ℝ) / 2)) * (2 * d * t) ^ (-((d : ℝ) / 2)) =
      (2 * Real.pi * 2 * t) ^ (-((d : ℝ) / 2)) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have h2 : Real.exp (-(d * LatticeProb.euclidNorm z ^ 2 / 2) / (2 * d * t)) =
      Real.exp (-(LatticeProb.euclidNorm z ^ 2 / (2 * 2 * t))) := by
    congr 1
    field_simp
  rw [h1, h2]

/-- The percolation probability at `p = 1` is `1`. -/
theorem percolationProbability_one (hd : 1 ≤ d) : percolationProbability d 1 = 1 := by
  have h : ∀ᵐ ω ∂(percolation d 1), ω ∈ {ω : Config d | (0 : Site d) ∈ infiniteCluster ω} := by
    filter_upwards [ae_eq_allOpen_percolation_one] with ω hω
    subst hω
    simp [infiniteCluster_allOpen hd]
  have h1 : percolation d 1 {ω : Config d | (0 : Site d) ∈ infiniteCluster ω} = 1 :=
    (measure_congr (ae_eq_univ.2 (ae_iff.1 h))).trans measure_univ
  rw [percolationProbability, measureReal_def, h1]
  simp

/-- **The local limit theorem for `ℤ^d`** in the form of Theorem 1 of Dario and Gu, at `p = 1`:
the heat kernel of `ℤ^d` is within `C t^{-d/2 - 1} exp(-|x - y|²/(C t))` of the Gaussian
`(4πt)^{-d/2} exp(-|x - y|²/(4t))`. -/
theorem abs_openHeatD_allOpen_sub_gaussianHeatD_le (hd : 2 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x y : Site d, ∀ t : ℝ, 1 ≤ t → ‖Rigidity.Green.edzD x y‖ ≤ t →
      |Rigidity.Green.openHeatD (LatticeProb.Percolation.allOpen d) t x y -
          Rigidity.Green.gaussianHeatD d 2 t (Rigidity.Green.edzD x y)| ≤
        C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) *
          Real.exp (-(‖Rigidity.Green.edzD x y‖ ^ 2 / (C * t))) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C₀, c, hC₀, hc, hL⟩ :=
    LatticeProb.ContinuousTime.exists_abs_ctHeat_sub_ctGauss_le (d := d) (by omega)
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  set e : ℝ := -((d : ℝ) + 2) / 2 with he
  have hC1 : 0 ≤ C₀ * (2 * (d : ℝ)) ^ e := by positivity
  have hC2 : 0 ≤ 4 * (d : ℝ) / c := by positivity
  refine ⟨2 + 4 * d / c + C₀ * (2 * (d : ℝ)) ^ e, by linarith, fun x y t ht hN => ?_⟩
  set C : ℝ := 2 + 4 * d / c + C₀ * (2 * (d : ℝ)) ^ e with hC
  have hCpos : 0 < C := by linarith
  have htpos : 0 < t := by linarith
  set t' : ℝ := 2 * d * t with ht'
  have ht'1 : 1 ≤ t' := by rw [ht']; nlinarith
  have ht'pos : 0 < t' := by linarith
  set N : ℝ := LatticeProb.euclidNorm (y - x) with hNdef
  have hNe : ‖Rigidity.Green.edzD x y‖ = N := norm_edzD x y
  have hN0 : 0 ≤ N := LatticeProb.euclidNorm_nonneg _
  rw [hNe] at hN ⊢
  rw [openHeatD_allOpen, ← ctGauss_two_mul_eq_gaussianHeatD htpos (y - x)
    (Rigidity.Green.edzD x y) hNe]
  refine (hL t' ht'1 (y - x)).trans ?_
  -- the polynomial factor
  have hpoly : C₀ * t' ^ e ≤ C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) := by
    rw [ht', Real.mul_rpow (by positivity) htpos.le, ← mul_assoc]
    refine mul_le_mul ?_ ?_ (by positivity) (by linarith)
    · linarith [show 0 ≤ 2 + 4 * (d : ℝ) / c from by positivity]
    · refine Real.rpow_le_rpow_of_exponent_le ht ?_
      rw [he]
      linarith
  -- the exponential factor
  have hexp : Real.exp (-c * N ^ 2 / (t' + N)) ≤ Real.exp (-(N ^ 2 / (C * t))) := by
    refine Real.exp_le_exp.2 ?_
    have hcC : 4 * (d : ℝ) ≤ c * C := by
      have : 4 * (d : ℝ) / c ≤ C := by linarith
      rw [div_le_iff₀ hc] at this
      linarith
    have hden : t' + N ≤ c * (C * t) := by
      have h1 : t' + N ≤ 4 * d * t := by
        rw [ht']
        nlinarith
      nlinarith
    have h2 : N ^ 2 / (C * t) ≤ c * N ^ 2 / (t' + N) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg N]
    calc -c * N ^ 2 / (t' + N) = -(c * N ^ 2 / (t' + N)) := by ring
      _ ≤ -(N ^ 2 / (C * t)) := neg_le_neg h2
  calc C₀ * t' ^ e * Real.exp (-c * N ^ 2 / (t' + N))
      ≤ C * t ^ (-((d : ℝ) / 2) - (1 / 2 - δ)) * Real.exp (-(N ^ 2 / (C * t))) := by
        gcongr

/-- **Theorem 1 of Dario and Gu at `p = 1`.** On `ℤ^d`, `d ≥ 2`, the estimate `HeatKernelBodyD`
holds with the variance `σ = 2`, with the minimal scale `T ≡ 1`. -/
theorem heatKernelBodyD_one (hd : 2 ≤ d) : HeatKernelBodyD d 1 2 := by
  intro δ hδ
  obtain ⟨C, hC2, hC⟩ := abs_openHeatD_allOpen_sub_gaussianHeatD_le hd hδ
  have hCpos : 0 < C := by linarith
  refine ⟨C, 1, hCpos, one_pos, fun y => ⟨fun _ => 1, measurable_const, fun _ => zero_le_one,
    fun R hR => ?_, ?_⟩⟩
  · by_cases hR1 : R ≤ 1
    · have hset : {ω : LatticeProb.Percolation.Configuration d | R ≤ (fun _ => (1 : ℝ)) ω} =
          Set.univ := by
        ext ω
        simpa using hR1
      rw [hset, measure_univ]
      refine ENNReal.one_le_ofReal.2 ?_
      have h1 : -(1 / C) + 1 ≤ Real.exp (-(1 / C)) := by
        simpa [add_comm] using Real.add_one_le_exp (-(1 / C))
      have h2 : Real.exp (-(1 / C)) ≤ Real.exp (-Real.rpow R 1 / C) := by
        refine Real.exp_le_exp.2 ?_
        have : Real.rpow R 1 = R := Real.rpow_one R
        rw [this, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right hR1 hCpos.le
      have h3 : 1 / C ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hC2
      have h4 : C * (-(1 / C) + 1) = C - 1 := by field_simp; ring
      nlinarith [Real.exp_pos (-Real.rpow R 1 / C)]
    · have hset : {ω : LatticeProb.Percolation.Configuration d | R ≤ (fun _ => (1 : ℝ)) ω} =
          ∅ := by
        ext ω
        simpa using hR1
      rw [hset, measure_empty]
      exact zero_le
  · rw [← map_toLatticeConfig_percolation, toLatticeConfig.measurableEmbedding.ae_map_iff]
    filter_upwards [ae_eq_allOpen_percolation_one] with ω hω
    subst hω
    intro h _ x _ t ht _ hxt
    have hθ : LatticeProb.Percolation.theta d 1 = 1 := by
      rw [← percolationProbability_eq_theta]
      exact percolationProbability_one (by omega)
    rw [hθ, inv_one, one_mul, toLatticeConfig_allOpen]
    exact hC x y t ht hxt


/-! ### The Green function input -/

/-- **The Green function input on `ℤ^d`**, `d ≥ 2`, with `a = θ(1) κ = 1`: Theorem 2 of Dario and
Gu at `p = 1` has the diffusivity `κ = σ/2 = 1`, so the continuum operator is `Δ`. -/
theorem hasGreenInput_allOpen (hd : 2 ≤ d) : HasGreenInput d 1 (allOpen d) := by
  have hpc : criticalProbability d < ((1 : unitInterval) : ℝ) := by
    simpa using criticalProbability_lt_one hd
  have hgreen := greenFunctionEstimate_of_heatKernelBody hd hpc (σ := 2) two_pos
    (heatKernelBodyD_one hd)
  obtain ⟨C, C₁, hC, hC₁, hG⟩ := ae_hasGreenAsymptotics hd hgreen
  obtain ⟨ω, hω, rfl⟩ := (hG.and ae_eq_allOpen_percolation_one).exists
  have ha : homogenizedConductivity d 1 (2 / 2) = 1 := by
    rw [homogenizedConductivity, percolationProbability_one (by omega)]
    norm_num
  rw [ha] at hω
  exact ⟨C, C₁, hC, hC₁, hω⟩

/-! ### The density input -/

/-- The triadic cube `□_m(z)` has `3^{dm}` sites. -/
theorem ncard_triadicCube (m : ℕ) (z : Site d) : (triadicCube m z).ncard = 3 ^ (d * m) := by
  rw [← coe_triadicCubeFinset, Set.ncard_coe_finset, card_triadicCubeFinset]

/-- The density of the infinite cluster of `ℤ^d` in every triadic cube is `1`. -/
theorem clusterDensity_allOpen (hd : 1 ≤ d) (m : ℕ) (z : Site d) :
    clusterDensity (allOpen d) m z = 1 := by
  rw [clusterDensity, infiniteCluster_allOpen hd, Set.univ_inter, ncard_triadicCube]
  push_cast
  exact div_self (by positivity)

/-- The density tail holds at `p = 1`, because the event is contained in the null set of
configurations other than `allOpen d`. -/
theorem densityTail_one (hd : 1 ≤ d) : DensityTail d 1 := by
  refine ⟨1, 1, one_pos, one_pos, fun m z _ => ?_⟩
  have hnull : percolation d 1 {ω : Config d | ¬ ω = allOpen d} = 0 :=
    ae_iff.1 ae_eq_allOpen_percolation_one
  refine le_of_eq_of_le (measure_mono_null (fun ω hω => ?_) hnull) zero_le
  intro h
  subst h
  rw [Set.mem_ofPred_eq, clusterDensity_allOpen hd, percolationProbability_one hd, sub_self,
    abs_zero] at hω
  exact absurd hω (not_lt.2 (by positivity))

/-- **The density input on `ℤ^d`**, `d ≥ 1`, with `θ = 1`. -/
theorem hasDensityInput_allOpen (hd : 1 ≤ d) : HasDensityInput d 1 (allOpen d) := by
  obtain ⟨C₂, hC₂, hD⟩ := ae_forall_hasDensityAt_of_threshold hd (densityTail_one hd)
  obtain ⟨ω, hω, rfl⟩ := (hD.and ae_eq_allOpen_percolation_one).exists
  rw [percolationProbability_one hd] at hω
  exact ⟨C₂, hC₂, hω⟩

end SandpileBall
