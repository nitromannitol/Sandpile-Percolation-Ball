/- Vendored from https://github.com/nitromannitol/Percolation-Cluster-Homogenization at commit 51e38b875e2fdebe3a4ec08b84595ff060be59ea,
   file `PercolationClusterHomogenization/Proofs/Partition/AlmostSure.lean`. Changes are limited to porting to the Lean and Mathlib
   versions of this repository. -/
import PercolationClusterHomogenization.Proofs.Partition.Measurability
import PercolationClusterHomogenization.Proofs.Percolation.PlanarTriadicPartition
import PercolationClusterHomogenization.Percolation.SlabTriadicPartition
import PercolationClusterHomogenization.Percolation.Blocks.SlabConnectivity

/-!
# The partition into good cubes exists almost surely

Armstrong and Dario, Proposition 2.1 applied to the good cubes (Definition 2.9). For
supercritical bond percolation on `ℤᵈ`, `d ≥ 2`, a triadic cube of large scale fails to be
well-connected relative to its rounded three-quarter cube with probability at most
`C exp(-c 3ⁿ)`: in dimension two from rectangle crossings (`planar_wellConnectedIn_large_scale`),
in dimension at least three from slab connectivity. The same bound then holds for the
well-connected cubes of scale at least two, after enlarging the constant, and the stopping
construction gives, almost surely, a partition of `ℤᵈ` into good cubes, with sizes having a
uniform exponential moment and an approximately local partition.
-/

namespace Rigidity.Percolation

open LatticeProb.Percolation MeasureTheory Rigidity.External
open scoped ENNReal

variable {d : ℕ}

/-- **Armstrong and Dario, Proposition 2.1, for the good cubes.** An exponential estimate for the
failure of well-connectedness of large cubes gives, almost surely, the partition into good
cubes, a uniform exponential moment of the size of the partition cube of a vertex, and the
approximate locality of the partition. -/
theorem partition_estimates_of_large_scale (hd : 0 < d) (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (n₀ : ℕ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hlarge : ∀ Q : TriadicCube d, n₀ ≤ Q.scale →
      μ {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale))) :
    (∀ᵐ ω ∂μ, PartitionEvent ω) ∧
    (∃ θ : ℝ, 0 < θ ∧ ∀ x : Vertex d,
      Integrable (fun ω => Real.exp (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x / θ))
        μ ∧
      (∫ ω, Real.exp (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x / θ) ∂μ) ≤ 2) ∧
    (∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (A : TriadicCube d) (n : ℕ),
      μ {ω | ∃ x ∈ A.boundaryInterior n, ∃ Q R : TriadicCube d,
        x ∈ Q.vertices ∧ x ∈ R.vertices ∧ Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧
          R.IsMaximalStopping
            (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) A.vertices) ∧ Q ≠ R} ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ ((A.scale : ℝ) - n) *
          Real.exp (-k * (3 : ℝ) ^ n))) := by
  have hlarge' : ∀ Q : TriadicCube d, max n₀ 2 ≤ Q.scale →
      μ {ω | Q ∉ TriadicCube.wellConnectedCubes ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale)) := by
    intro Q hQ
    have h2 : 2 ≤ Q.scale := le_of_max_le_right hQ
    have heq : {ω | Q ∉ TriadicCube.wellConnectedCubes ω} =
        {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} := by
      ext ω
      simp only [TriadicCube.wellConnectedCubes, Set.mem_ofPred_eq, h2, true_and]
    rw [heq]
    exact hlarge Q (le_of_max_le_left hQ)
  have hall := TriadicCube.measure_le_exp_of_large_scale μ
    (fun Q => {ω | Q ∉ TriadicCube.wellConnectedCubes ω}) (max n₀ 2) C c hC hc hlarge'
  set B : ℝ := C + Real.exp (c * (3 : ℝ) ^ (max n₀ 2)) with hBdef
  have hB : 0 ≤ B := by positivity
  exact TriadicCube.wellConnected_partition_estimates hd μ TriadicCube.wellConnectedCubes
    TriadicCube.measurableSet_mem_wellConnectedCubes (ENNReal.ofReal B) ENNReal.ofReal_ne_top c hc
    (fun Q => by
      rw [← ENNReal.ofReal_mul hB]
      exact hall Q)

/-- In dimension at least three, a triadic cube of large scale fails to be well-connected
relative to its rounded three-quarter cube with probability at most `C exp(-c 3ⁿ)`. -/
theorem exists_wellConnectedIn_large_scale_of_three_le [NeZero d] (hd : 3 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ (n₀ : ℕ) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧ ∀ Q : TriadicCube d, n₀ ≤ Q.scale →
      latticeBondLaw d p {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale)) := by
  have hp0 : 0 < (p : ℝ) := lt_of_le_of_lt (criticalProbability_nonneg d) hpc
  obtain ⟨width, hwidth, ρ, c, hρ, hρ₁, hc, hcρ, hcroot, hctwo, hprob⟩ :=
    (uniformCubeSlabConnectivity_of_criticalProbability_lt hd p hpc).exists_parameters
      ⟨0, by omega⟩ hp0
  obtain ⟨M, hM⟩ :=
    TriadicCube.eventually_measure_not_wellConnectedIn_threeQuarter_le_of_twoPoint_slabs
      (by omega) ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) width hwidth p ρ c hρ.le
      hρ₁ hc hcρ hcroot hctwo hprob
  let rate : ℝ := ((c / (2 * ((10 * d * width : ℕ) : ℝ))) / 2) / 40
  let C : ℝ := 1 + 4 * 7 ^ d * ((d + 1).factorial : ℝ) / (rate / 2) ^ (d + 1)
  have hrate : 0 < rate := by dsimp only [rate]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨M, C, rate / 2, hC, by positivity, fun Q hscale => ?_⟩
  have hpow : M ≤ 3 ^ Q.scale := by
    calc
      M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ 3 ^ M := by gcongr; omega
      _ ≤ 3 ^ Q.scale := pow_le_pow_right₀ (by omega) hscale
  exact hM Q hpow

/-- For supercritical bond percolation on `ℤᵈ`, `d ≥ 2`, a triadic cube of large scale fails to
be well-connected relative to its rounded three-quarter cube with probability at most
`C exp(-c 3ⁿ)`. -/
theorem exists_wellConnectedIn_large_scale [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ (n₀ : ℕ) (C c : ℝ), 0 ≤ C ∧ 0 < c ∧ ∀ Q : TriadicCube d, n₀ ≤ Q.scale →
      latticeBondLaw d p {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale)) := by
  rcases Nat.eq_or_lt_of_le hd with rfl | h
  · obtain ⟨C, c, hC, hc, hlarge⟩ := planar_wellConnectedIn_large_scale hpc
    exact ⟨7, C, c, hC, hc, hlarge⟩
  · exact exists_wellConnectedIn_large_scale_of_three_le h hpc

/-- **Armstrong and Dario, Proposition 2.1, for the partition into good cubes** of supercritical
bond percolation on `ℤᵈ`, `d ≥ 2`: almost surely the partition exists, the size of the partition
cube of a vertex has a uniform exponential moment, and the partition is approximately local. -/
theorem partition_estimates [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    (∀ᵐ ω ∂(latticeBondLaw d p), PartitionEvent ω) ∧
    (∃ θ : ℝ, 0 < θ ∧ ∀ x : Vertex d,
      Integrable (fun ω => Real.exp (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x / θ))
        (latticeBondLaw d p) ∧
      (∫ ω, Real.exp (TriadicCube.stoppingSize (TriadicCube.goodCubes ω) x / θ)
        ∂(latticeBondLaw d p)) ≤ 2) ∧
    (∃ K k : ℝ, 0 < K ∧ 0 < k ∧ ∀ (A : TriadicCube d) (n : ℕ),
      (latticeBondLaw d p) {ω | ∃ x ∈ A.boundaryInterior n, ∃ Q R : TriadicCube d,
        x ∈ Q.vertices ∧ x ∈ R.vertices ∧ Q.IsMaximalStopping (TriadicCube.goodCubes ω) ∧
          R.IsMaximalStopping
            (TriadicCube.localGoodCentered (TriadicCube.goodCubes ω) A.vertices) ∧ Q ≠ R} ≤
        ENNReal.ofReal (K * (3 : ℝ) ^ ((A.scale : ℝ) - n) *
          Real.exp (-k * (3 : ℝ) ^ n))) := by
  obtain ⟨n₀, C, c, hC, hc, hlarge⟩ := exists_wellConnectedIn_large_scale hd hpc
  exact partition_estimates_of_large_scale (by omega) _ n₀ C c hC hc hlarge

/-- A large-scale well-connectedness estimate gives an exponential bound on the probability that
a triadic cube is not good. -/
theorem exists_measure_not_mem_goodCubes_le_of_large_scale (μ : Measure (Configuration d))
    [IsProbabilityMeasure μ] (n₀ : ℕ) (C c : ℝ) (hC : 0 ≤ C) (hc : 0 < c)
    (hlarge : ∀ Q : TriadicCube d, n₀ ≤ Q.scale →
      μ {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale))) :
    ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∀ Q : TriadicCube d,
      μ {ω | Q ∉ TriadicCube.goodCubes ω} ≤
        ENNReal.ofReal (C' * Real.exp (-c' * (3 : ℝ) ^ Q.scale)) := by
  have hlarge' : ∀ Q : TriadicCube d, max n₀ 2 ≤ Q.scale →
      μ {ω | Q ∉ TriadicCube.wellConnectedCubes ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale)) := by
    intro Q hQ
    have h2 : 2 ≤ Q.scale := le_of_max_le_right hQ
    have heq : {ω | Q ∉ TriadicCube.wellConnectedCubes ω} =
        {ω | ¬ Q.wellConnectedIn Q.threeQuarterCube.vertices ω} := by
      ext ω
      simp only [TriadicCube.wellConnectedCubes, Set.mem_ofPred_eq, h2, true_and]
    rw [heq]
    exact hlarge Q (le_of_max_le_left hQ)
  have hall := TriadicCube.measure_le_exp_of_large_scale μ
    (fun Q => {ω | Q ∉ TriadicCube.wellConnectedCubes ω}) (max n₀ 2) C c hC hc hlarge'
  set B : ℝ := C + Real.exp (c * (3 : ℝ) ^ (max n₀ 2)) with hBdef
  have hB : 0 ≤ B := by positivity
  have hgood := TriadicCube.measure_not_mem_goodOfWellConnected_le μ
    TriadicCube.wellConnectedCubes (ENNReal.ofReal B) c hc (fun Q => by
      rw [← ENNReal.ofReal_mul hB]
      exact hall Q)
  refine ⟨max (Real.exp (c / 3)) ((1 + 3 ^ d) * B), c / 3, by positivity, by positivity,
    fun Q => (hgood Q).trans ?_⟩
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  apply max_le
  · exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · have h1 : ((1 : ℝ≥0∞) + 3 ^ d) = ENNReal.ofReal (1 + 3 ^ d) := by
      rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-- **Armstrong and Dario, Lemma 2.7**, for the good cubes of supercritical bond percolation on
`ℤᵈ`, `d ≥ 2`: a triadic cube of scale `n` fails to be good with probability at most
`C exp(-c 3ⁿ)`. -/
theorem exists_measure_not_mem_goodCubes_le [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ Q : TriadicCube d,
      latticeBondLaw d p {ω | Q ∉ TriadicCube.goodCubes ω} ≤
        ENNReal.ofReal (C * Real.exp (-c * (3 : ℝ) ^ Q.scale)) := by
  obtain ⟨n₀, C, c, hC, hc, hlarge⟩ := exists_wellConnectedIn_large_scale hd hpc
  exact exists_measure_not_mem_goodCubes_le_of_large_scale _ n₀ C c hC hc hlarge

/-- **The partition into good cubes** exists almost surely for supercritical bond percolation on
`ℤᵈ`, `d ≥ 2`. -/
theorem ae_partitionEvent [NeZero d] (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∀ᵐ ω ∂(latticeBondLaw d p), PartitionEvent ω :=
  (partition_estimates hd hpc).1

/-- The partition into good cubes exists almost surely for supercritical planar bond
percolation. -/
theorem ae_partitionEvent_two {p : unitInterval} (hpc : criticalProbability 2 < (p : ℝ)) :
    ∀ᵐ ω ∂(latticeBondLaw 2 p), PartitionEvent ω :=
  ae_partitionEvent le_rfl hpc

/-- The partition into good cubes exists almost surely for supercritical bond percolation in
dimension at least three. -/
theorem ae_partitionEvent_of_three_le [NeZero d] (hd : 3 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < (p : ℝ)) :
    ∀ᵐ ω ∂(latticeBondLaw d p), PartitionEvent ω :=
  ae_partitionEvent (by omega) hpc

end Rigidity.Percolation
