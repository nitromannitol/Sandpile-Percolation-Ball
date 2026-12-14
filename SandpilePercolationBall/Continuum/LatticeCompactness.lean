import SandpilePercolationBall.Continuum.LatticeCompactnessCount
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Compactness of rescaled lattice charges

Let `l k → ∞` be scales, `z k ∈ ℤ^d` centres, and `f k : ℤ^d → ℝ` charges with `0 ≤ f k ≤ M`,
supported in the lattice ball of radius `K · l k` around `z k`. Rescaling by `l k` around `z k`,
the charges are tested against functions on `ℝ^d` through the pairing
`⟪f k, φ⟫ = (l k)^{-d} ∑_y f k y · φ((y - z k) / l k)` (`scaledPairing`).

## Main results

* `exists_subseq_tendsto_scaledPairing`: along a subsequence, the pairings converge for every
  bounded continuous `φ` to `∫ φ σ`, for a measurable density `σ` with `0 ≤ σ ≤ M` everywhere and
  `σ = 0` outside the closed ball of radius `K`.
* `exists_subseq_tendsto_scaledPairing_of_abs_le`: the signed version, for `|f k| ≤ M`, with
  `|σ| ≤ M`.
* `integral_eq_of_tendsto_scaledPairing_one`: if the masses `⟪f k, 1⟫` converge to `m`, then
  `∫ σ = m`.
* `tendsto_scaledPairing_of_hasCompactSupport`: the convergence holds in particular for continuous
  compactly supported test functions.

## Proof

The pairings are integrals against the finite measures `μ_k = l^{-d} ∑_y f(y) δ_{(y - z)/l}`
(`scaledMeasure`), whose masses are bounded by `M · vol(B_{K + √d})` (lattice-point count) and which
all live on the closed ball of radius `K`. Writing `μ_k = m_k P_k` with `P_k` a probability measure,
Prokhorov's theorem and the metrizability of weak convergence give a subsequence along which
`m_k → m` and `P_k → P`; the limit is `ν = m P` (`exists_subseq_tendsto_integral`).

For a compact set `C`, testing against a continuous cut-off of a `δ`-thickening of `C` and counting
lattice points with unit cubes gives `ν(C) ≤ M · vol(C_{2δ})`, hence `ν(C) ≤ M · vol(C)`. By inner
regularity `ν ≤ M · vol`, so `ν` has a Radon–Nikodym density with respect to Lebesgue measure,
bounded by `M` almost everywhere and vanishing almost everywhere outside the ball of radius `K`;
modifying it on a null set gives `σ` (`exists_density_of_tendsto_scaledPairing`).
-/

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal BoundedContinuousFunction

namespace SandpileBall

variable {d : ℕ}

/-- The scaled pairing `l^{-d} ∑_y g(y) φ((y - z) / l)` of a charge `g` on `ℤ^d` with a test
function `φ` on `ℝ^d`, at scale `l` around the centre `z`. -/
noncomputable def scaledPairing (l : ℝ) (z : Site d) (g : Site d → ℝ) (φ : Space d → ℝ) : ℝ :=
  l ^ (-(d : ℤ)) * ∑ᶠ y, g y * φ (l⁻¹ • (toEuclidean y - toEuclidean z))

section Pairing

variable {l K M R : ℝ} {z : Site d} {g : Site d → ℝ}

/-- For a charge vanishing beyond distance `R` from `z`, the pairing is a finite sum over the sites
within distance `R` of `z`. -/
theorem scaledPairing_eq_sum
    (hg : Function.support g ⊆ {y | dist (toEuclidean y) (toEuclidean z) ≤ R})
    (φ : Space d → ℝ) :
    scaledPairing l z g φ = l⁻¹ ^ d * ∑ y ∈ siteBall z R, g y * φ (scaledPos l z y) := by
  rw [scaledPairing, zpow_neg, zpow_natCast, inv_pow, finsum_eq_sum_of_support_subset]
  · rfl
  · intro y hy
    rw [Finset.mem_coe, mem_siteBall]
    refine hg fun h => hy ?_
    simp [h]

/-- Upper bound for the pairing with a test function `φ ≤ 1` which is nonpositive outside `A`, by
the lattice-point count of `A`. -/
theorem scaledPairing_le (hl : 0 < l) (hg0 : ∀ y, 0 ≤ g y) (hgM : ∀ y, g y ≤ M)
    (hg : Function.support g ⊆ {y | dist (toEuclidean y) (toEuclidean z) ≤ K * l})
    {A : Set (Space d)} {φ : Space d → ℝ} (hφ1 : ∀ x, φ x ≤ 1) (hφA : ∀ x ∉ A, φ x ≤ 0)
    (hA : volume (cthickening (√d * l⁻¹) (A ∩ closedBall 0 K)) ≠ ∞) :
    scaledPairing l z g φ ≤ M * volume.real (cthickening (√d * l⁻¹) (A ∩ closedBall 0 K)) := by
  classical
  have hM : 0 ≤ M := (hg0 0).trans (hgM 0)
  set S := (siteBall z (K * l)).filter fun y => scaledPos l z y ∈ A
  have hS : ∀ y ∈ S, scaledPos l z y ∈ A ∩ closedBall 0 K := fun y hy => by
    rw [Finset.mem_filter, mem_siteBall] at hy
    exact ⟨hy.2, scaledPos_mem_closedBall hl hy.1⟩
  have hcount := card_mul_le_volume_real_cthickening hl z hS hA
  rw [scaledPairing_eq_sum hg]
  calc l⁻¹ ^ d * ∑ y ∈ siteBall z (K * l), g y * φ (scaledPos l z y)
      ≤ l⁻¹ ^ d * ∑ y ∈ siteBall z (K * l), if scaledPos l z y ∈ A then M else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
          (pow_nonneg (inv_nonneg.2 hl.le) d)
        split_ifs with h
        · exact (mul_le_of_le_one_right (hg0 y) (hφ1 _)).trans (hgM y)
        · exact mul_nonpos_of_nonneg_of_nonpos (hg0 y) (hφA _ h)
    _ = M * ((S.card : ℝ) * l⁻¹ ^ d) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ M * volume.real (cthickening (√d * l⁻¹) (A ∩ closedBall 0 K)) :=
        mul_le_mul_of_nonneg_left hcount hM

/-- The pairing vanishes for a test function vanishing on the closed ball of radius `K`. -/
theorem scaledPairing_eq_zero (hl : 0 < l)
    (hg : Function.support g ⊆ {y | dist (toEuclidean y) (toEuclidean z) ≤ K * l})
    {φ : Space d → ℝ} (hφ : ∀ x ∈ closedBall (0 : Space d) K, φ x = 0) :
    scaledPairing l z g φ = 0 := by
  rw [scaledPairing_eq_sum hg, Finset.sum_eq_zero fun y hy => ?_, mul_zero]
  rw [hφ _ (scaledPos_mem_closedBall hl (mem_siteBall.1 hy)), mul_zero]

end Pairing

section Measure

/-- The measure `l^{-d} ∑_y g(y) δ_{(y - z)/l}`, the sum running over the sites within distance `R`
of `z`. For a nonnegative charge supported in that ball, integrating against it is the scaled
pairing (`integral_scaledMeasure`). -/
noncomputable def scaledMeasure (l R : ℝ) (z : Site d) (g : Site d → ℝ) : Measure (Space d) :=
  ∑ y ∈ siteBall z R, ENNReal.ofReal (l⁻¹ ^ d * g y) • Measure.dirac (scaledPos l z y)

instance (l R : ℝ) (z : Site d) (g : Site d → ℝ) : IsFiniteMeasure (scaledMeasure l R z g) := by
  refine ⟨?_⟩
  unfold scaledMeasure
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.2 fun y _ => by simp

theorem integral_scaledMeasure {l R : ℝ} (hl : 0 < l) {z : Site d} {g : Site d → ℝ}
    (hg0 : ∀ y, 0 ≤ g y)
    (hg : Function.support g ⊆ {y | dist (toEuclidean y) (toEuclidean z) ≤ R})
    (φ : Space d →ᵇ ℝ) :
    ∫ x, φ x ∂(scaledMeasure l R z g) = scaledPairing l z g φ := by
  rw [scaledPairing_eq_sum hg, scaledMeasure, integral_finsetSum_measure, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun y _ => ?_
    have h : 0 ≤ l⁻¹ ^ d * g y := mul_nonneg (pow_nonneg (inv_nonneg.2 hl.le) d) (hg0 y)
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal h, smul_eq_mul, mul_assoc]
  · exact fun y _ => (φ.integrable _).smul_measure ENNReal.ofReal_ne_top

theorem scaledMeasure_compl_closedBall {l K : ℝ} (hl : 0 < l) (z : Site d) (g : Site d → ℝ) :
    scaledMeasure l (K * l) z g (closedBall 0 K)ᶜ = 0 := by
  rw [scaledMeasure, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_closedBall.compl,
    indicator_of_notMem (notMem_compl_iff.2 (scaledPos_mem_closedBall hl (mem_siteBall.1 hy))),
    smul_zero]

end Measure

/-- Integrating against a finite measure is its mass times integrating against its
normalization. -/
lemma integral_eq_mass_mul_integral_normalize {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (μ : FiniteMeasure Ω) (φ : Ω → ℝ) :
    ∫ x, φ x ∂(μ : Measure Ω) = μ.mass * ∫ x, φ x ∂(μ.normalize : Measure Ω) := by
  have h := congrArg (fun ν : FiniteMeasure Ω => ∫ x, φ x ∂(ν : Measure Ω))
    μ.self_eq_mass_smul_normalize
  rw [h, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, NNReal.smul_def, smul_eq_mul]

/-- Extraction of a convergent subsequence, assuming all scales are at least `1`. -/
theorem exists_subseq_tendsto_integral_of_one_le (l : ℕ → ℝ) (hl1 : ∀ k, 1 ≤ l k)
    (z : ℕ → Site d) (K M : ℝ) (f : ℕ → Site d → ℝ) (hf0 : ∀ k y, 0 ≤ f k y)
    (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : FiniteMeasure (Space d), ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ) atTop
        (𝓝 (∫ x, φ x ∂(ν : Measure (Space d)))) := by
  have hl : ∀ k, 0 < l k := fun k => zero_lt_one.trans_le (hl1 k)
  let μ : ℕ → FiniteMeasure (Space d) := fun k =>
    ⟨scaledMeasure (l k) (K * l k) (z k) (f k), inferInstance⟩
  have hint : ∀ k (φ : Space d →ᵇ ℝ),
      ∫ x, φ x ∂(μ k : Measure (Space d)) = scaledPairing (l k) (z k) (f k) φ :=
    fun k φ => integral_scaledMeasure (hl k) (hf0 k) (hf k) φ
  -- uniform bound on the masses
  set B : Set (Space d) := cthickening √d (closedBall 0 K)
  have hB : volume B ≠ ∞ := (isCompact_closedBall (0 : Space d) K).cthickening.measure_lt_top.ne
  have hmass : ∀ k, (μ k).mass ≤ (M * volume.real B).toNNReal := by
    intro k
    have hsub : cthickening (√d * (l k)⁻¹) (univ ∩ closedBall (0 : Space d) K) ⊆ B := by
      rw [univ_inter]
      exact cthickening_mono (mul_le_of_le_one_right (Real.sqrt_nonneg _)
        (inv_le_one_of_one_le₀ (hl1 k))) _
    have hM : 0 ≤ M := (hf0 k 0).trans (hfM k 0)
    have h1 : ((μ k).mass : ℝ) =
        scaledPairing (l k) (z k) (f k) (BoundedContinuousFunction.const (Space d) 1) := by
      rw [← hint]
      simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one,
        measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    have h2 := scaledPairing_le (hl k) (hf0 k) (hfM k) (hf k) (A := univ)
      (φ := BoundedContinuousFunction.const (Space d) 1) (fun _ => le_rfl)
      (fun x hx => absurd (mem_univ x) hx) ((measure_mono hsub).trans_lt hB.lt_top).ne
    rw [← h1] at h2
    have h3 := h2.trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hB) hM)
    exact (Real.toNNReal_coe (r := (μ k).mass)).symm.trans_le (Real.toNNReal_le_toNNReal h3)
  -- normalized measures form a relatively compact set
  let P : ℕ → ProbabilityMeasure (Space d) := fun k => (μ k).normalize
  let P₀ : ProbabilityMeasure (Space d) := (0 : FiniteMeasure (Space d)).normalize
  let S : Set (ProbabilityMeasure (Space d)) := {Q | ∃ k, μ k ≠ 0 ∧ P k = Q}
  have htight : IsTightMeasureSet {x | ∃ Q ∈ S, (Q : Measure (Space d)) = x} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨closedBall 0 K, isCompact_closedBall 0 K, ?_⟩
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hk, Measure.smul_apply]
    simp [μ, scaledMeasure_compl_closedBall (hl k)]
  have hcpt : IsCompact (Icc (0 : ℝ≥0) (M * volume.real B).toNNReal ×ˢ (closure S ∪ {P₀})) :=
    isCompact_Icc.prod ((isCompact_closure_of_isTightMeasureSet htight).union isCompact_singleton)
  have hmem : ∀ k, ((μ k).mass, P k) ∈
      Icc (0 : ℝ≥0) (M * volume.real B).toNNReal ×ˢ (closure S ∪ {P₀}) := by
    intro k
    refine ⟨⟨zero_le, hmass k⟩, ?_⟩
    by_cases hk : μ k = 0
    · right
      simp only [P, P₀, hk, mem_singleton_iff]
    · exact Or.inl (subset_closure ⟨k, hk, rfl⟩)
  obtain ⟨⟨m, Q⟩, -, ψ, hψ, hlim⟩ := hcpt.tendsto_subseq hmem
  have hm : Tendsto (fun j => (μ (ψ j)).mass) atTop (𝓝 m) :=
    (continuous_fst.tendsto _).comp hlim
  have hQ : Tendsto (fun j => P (ψ j)) atTop (𝓝 Q) := (continuous_snd.tendsto _).comp hlim
  refine ⟨ψ, hψ, m • Q.toFiniteMeasure, fun φ => ?_⟩
  have h := (NNReal.tendsto_coe.2 hm).mul
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQ φ)
  convert h using 1
  · funext j
    rw [← hint, integral_eq_mass_mul_integral_normalize]
  · rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure, NNReal.smul_def, smul_eq_mul]

/-- **Compactness of rescaled charges.** Along a subsequence, the scaled pairings converge, for
every bounded continuous test function, to the integral against a finite measure. -/
theorem exists_subseq_tendsto_integral (l : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (z : ℕ → Site d) (K M : ℝ) (f : ℕ → Site d → ℝ) (hf0 : ∀ k y, 0 ≤ f k y)
    (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ ν : FiniteMeasure (Space d), ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ) atTop
        (𝓝 (∫ x, φ x ∂(ν : Measure (Space d)))) := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hl.eventually_ge_atTop 1)
  obtain ⟨ψ, hψ, ν, hν⟩ := exists_subseq_tendsto_integral_of_one_le (fun k => l (k + k₀))
    (fun k => hk₀ _ (Nat.le_add_left _ _)) (fun k => z (k + k₀)) K M (fun k => f (k + k₀))
    (fun k => hf0 _) (fun k => hfM _) (fun k => hf _)
  exact ⟨fun j => ψ j + k₀, fun a b h => Nat.add_lt_add_right (hψ h) k₀, ν, hν⟩

section Density

variable {l : ℕ → ℝ} {z : ℕ → Site d} {K M : ℝ} {f : ℕ → Site d → ℝ}
  {ν : Measure (Space d)} [IsFiniteMeasure ν]

/-- A weak limit of rescaled charges supported in the balls of radius `K · l k` gives no mass to
the complement of the closed ball of radius `K`. -/
theorem measure_compl_closedBall_eq_zero_of_tendsto (hl : Tendsto l atTop atTop)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k})
    (hν : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun k => scaledPairing (l k) (z k) (f k) φ) atTop (𝓝 (∫ x, φ x ∂ν))) :
    ν (closedBall 0 K)ᶜ = 0 := by
  have hb : ∀ x : Space d, ‖min 1 (max 0 (‖x‖ - K))‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_min zero_le_one (le_max_left 0 (‖x‖ - K))], min_le_left _ _⟩
  let w : Space d →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ (by fun_prop) 1 hb
  have hw0 : 0 ≤ (w : Space d → ℝ) := fun x => le_min zero_le_one (le_max_left _ _)
  have hint : ∫ x, w x ∂ν = 0 := by
    refine tendsto_nhds_unique (hν w) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hl.eventually_gt_atTop 0] with k hk
    refine (scaledPairing_eq_zero hk (hf k) fun x hx => ?_).symm
    rw [mem_closedBall_zero_iff] at hx
    simp [w, max_eq_left (sub_nonpos.2 hx)]
  have hae := (integral_eq_zero_iff_of_nonneg hw0 (w.integrable ν)).1 hint
  refine measure_mono_null (fun x hx => ?_) (ae_iff.1 hae)
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
  have : 0 < min 1 (max 0 (‖x‖ - K)) :=
    lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.2 hx))
  exact this.ne'

/-- A weak limit of rescaled charges bounded by `M` gives mass at most `M · vol(C)` to every
compact set `C`. -/
theorem measure_le_of_isCompact_of_tendsto (hl : Tendsto l atTop atTop)
    (hf0 : ∀ k y, 0 ≤ f k y) (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k})
    (hν : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun k => scaledPairing (l k) (z k) (f k) φ) atTop (𝓝 (∫ x, φ x ∂ν)))
    {C : Set (Space d)} (hC : IsCompact C) :
    ν C ≤ ENNReal.ofReal M * volume C := by
  have hM : 0 ≤ M := (hf0 0 0).trans (hfM 0 0)
  have hεl : Tendsto (fun k => √d * (l k)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hl).const_mul (√(d : ℝ))
  have key : ∀ r > 0, ν.real C ≤ M * volume.real (cthickening r C) := by
    intro r hr
    have hδ : 0 < r / 2 := by positivity
    have hb : ∀ x, ‖(thickenedIndicator hδ C x : ℝ)‖ ≤ 1 := fun x => by
      rw [Real.norm_eq_abs, NNReal.abs_eq]
      exact_mod_cast thickenedIndicator_le_one hδ C x
    let φ : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _
      (NNReal.continuous_coe.comp (thickenedIndicator hδ C).continuous) 1 hb
    have hfin : volume (cthickening r C) ≠ ∞ := hC.cthickening.measure_lt_top.ne
    have h1 : ν.real C ≤ ∫ x, φ x ∂ν := by
      rw [← integral_indicator_one hC.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hC.measurableSet) (φ.integrable ν)
        fun x => ?_
      by_cases hx : x ∈ C
      · simp [hx, φ, thickenedIndicator_one hδ C hx]
      · simp [hx, φ]
    have h2 : ∫ x, φ x ∂ν ≤ M * volume.real (cthickening r C) := by
      refine le_of_tendsto (hν φ) ?_
      filter_upwards [hl.eventually_gt_atTop 0, hεl.eventually (Iic_mem_nhds hδ)] with k hk hkδ
      have hsub : cthickening (√d * (l k)⁻¹) (thickening (r / 2) C ∩ closedBall 0 K) ⊆
          cthickening r C := by
        refine (cthickening_subset_of_subset _ inter_subset_left).trans
          ((cthickening_thickening_subset (by positivity) _ _).trans (cthickening_mono ?_ _))
        linarith
      refine (scaledPairing_le hk (hf0 k) (hfM k) (hf k) (A := thickening (r / 2) C)
        (φ := φ) (fun x => ?_) (fun x hx => ?_) ((measure_mono hsub).trans_lt
          hfin.lt_top).ne).trans (mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin) hM)
      · change (thickenedIndicator hδ C x : ℝ) ≤ 1
        exact_mod_cast thickenedIndicator_le_one hδ C x
      · change (thickenedIndicator hδ C x : ℝ) ≤ 0
        rw [thickenedIndicator_zero hδ C hx, NNReal.coe_zero]
    exact h1.trans h2
  have hlim : Tendsto (fun r => M * volume.real (cthickening r C)) (𝓝[>] 0)
      (𝓝 (M * volume.real C)) :=
    (((ENNReal.tendsto_toReal hC.measure_lt_top.ne).comp
      (tendsto_measure_cthickening_of_isCompact hC)).mono_left nhdsWithin_le_nhds).const_mul M
  have hreal : ν.real C ≤ M * volume.real C :=
    ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)
  calc ν C = ENNReal.ofReal (ν.real C) := (ENNReal.ofReal_toReal (measure_ne_top ν C)).symm
    _ ≤ ENNReal.ofReal (M * volume.real C) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal M * volume C := by
        rw [ENNReal.ofReal_mul hM, measureReal_def,
          ENNReal.ofReal_toReal (hC.measure_lt_top (μ := volume)).ne]

/-- A weak limit of rescaled charges bounded by `M` is at most `M` times Lebesgue measure. -/
theorem le_smul_volume_of_tendsto (hl : Tendsto l atTop atTop)
    (hf0 : ∀ k y, 0 ≤ f k y) (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k})
    (hν : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun k => scaledPairing (l k) (z k) (f k) φ) atTop (𝓝 (∫ x, φ x ∂ν))) :
    ν ≤ ENNReal.ofReal M • volume := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [hs.measure_eq_iSup_isCompact ν, Measure.smul_apply, smul_eq_mul]
  refine iSup₂_le fun C hCs => iSup_le fun hC => ?_
  exact (measure_le_of_isCompact_of_tendsto hl hf0 hfM hf hν hC).trans
    (mul_le_mul_right (measure_mono hCs) _)

/-- **Density of the limit.** A finite measure which is the weak limit of rescaled charges with
`0 ≤ f k ≤ M`, supported in the balls of radius `K · l k`, has a measurable density `σ` with
`0 ≤ σ ≤ M` everywhere and `σ = 0` outside the closed ball of radius `K`. -/
theorem exists_density_of_tendsto_scaledPairing (hl : Tendsto l atTop atTop)
    (hf0 : ∀ k y, 0 ≤ f k y) (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k})
    (hν : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun k => scaledPairing (l k) (z k) (f k) φ) atTop (𝓝 (∫ x, φ x ∂ν))) :
    ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ x, 0 ≤ σ x) ∧ (∀ x, σ x ≤ M) ∧
      (∀ x ∉ closedBall (0 : Space d) K, σ x = 0) ∧
      ∀ φ : Space d →ᵇ ℝ, ∫ x, φ x ∂ν = ∫ x, φ x * σ x := by
  have hM : 0 ≤ M := (hf0 0 0).trans (hfM 0 0)
  have hle := le_smul_volume_of_tendsto hl hf0 hfM hf hν
  have hac : ν ≪ volume := Measure.absolutelyContinuous_of_le_smul hle
  have hcompl := measure_compl_closedBall_eq_zero_of_tendsto hl hf hν
  set ρ := ν.rnDeriv volume
  have hρm : Measurable ρ := Measure.measurable_rnDeriv _ _
  have hρM : ∀ᵐ x ∂volume, ρ x ≤ ENNReal.ofReal M := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite hρm fun s _ _ => ?_
    rw [Measure.setLIntegral_rnDeriv hac, setLIntegral_const]
    exact Measure.le_iff'.1 hle s
  have hρ0 : ∀ᵐ x ∂volume, x ∉ closedBall (0 : Space d) K → ρ x = 0 := by
    have h : ∫⁻ x in (closedBall (0 : Space d) K)ᶜ, ρ x = 0 := by
      rw [Measure.setLIntegral_rnDeriv hac, hcompl]
    rw [lintegral_eq_zero_iff hρm] at h
    exact ((ae_restrict_iff' measurableSet_closedBall.compl).1 h).mono fun x hx hxK => hx hxK
  refine ⟨(closedBall 0 K).indicator fun x => min (ρ x).toReal M,
    (hρm.ennreal_toReal.min measurable_const).indicator measurableSet_closedBall,
    fun x => indicator_nonneg (fun x _ => le_min ENNReal.toReal_nonneg hM) x, fun x => ?_,
    fun x hx => indicator_of_notMem hx _, fun φ => ?_⟩
  · by_cases hx : x ∈ closedBall (0 : Space d) K
    · rw [indicator_of_mem hx]
      exact min_le_right _ _
    · rw [indicator_of_notMem hx]
      exact hM
  · conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν volume hac]
    rw [integral_withDensity_eq_integral_toReal_smul hρm (Measure.rnDeriv_lt_top _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hρM, hρ0] with x hxM hx0
    by_cases hx : x ∈ closedBall (0 : Space d) K
    · rw [smul_eq_mul, mul_comm, indicator_of_mem hx,
        min_eq_left (ENNReal.toReal_le_of_le_ofReal hM hxM)]
    · rw [hx0 hx, indicator_of_notMem hx]
      simp

end Density

/-- **Compactness of rescaled lattice charges.** Let `l k → ∞`, and let `f k` be charges with
`0 ≤ f k ≤ M`, supported in the lattice balls of radius `K · l k` around `z k`. Then there are a
subsequence `ψ` and a measurable density `σ` with `0 ≤ σ ≤ M` everywhere and `σ = 0` outside the
closed ball of radius `K`, such that for every bounded continuous `φ`,
`(l k)^{-d} ∑_y f k y φ((y - z k) / l k) → ∫ φ σ` along `ψ`. -/
theorem exists_subseq_tendsto_scaledPairing (l : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (z : ℕ → Site d) (K M : ℝ) (f : ℕ → Site d → ℝ) (hf0 : ∀ k y, 0 ≤ f k y)
    (hfM : ∀ k y, f k y ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ x, 0 ≤ σ x) ∧
      (∀ x, σ x ≤ M) ∧ (∀ x ∉ closedBall (0 : Space d) K, σ x = 0) ∧
      ∀ φ : Space d →ᵇ ℝ, Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ)
        atTop (𝓝 (∫ x, φ x * σ x)) := by
  obtain ⟨ψ, hψ, ν, hν⟩ := exists_subseq_tendsto_integral l hl z K M f hf0 hfM hf
  obtain ⟨σ, hσm, hσ0, hσM, hσK, hσ⟩ := exists_density_of_tendsto_scaledPairing
    (l := fun j => l (ψ j)) (z := fun j => z (ψ j)) (f := fun j => f (ψ j))
    (hl.comp hψ.tendsto_atTop) (fun _ => hf0 _) (fun _ => hfM _) (fun _ => hf _) hν
  exact ⟨ψ, hψ, σ, hσm, hσ0, hσM, hσK, fun φ => hσ φ ▸ hν φ⟩

/-- A measurable function bounded by `M` and vanishing outside the closed ball of radius `K` is
integrable against every bounded continuous function. -/
lemma integrable_mul_of_abs_le {K M : ℝ} {σ : Space d → ℝ} (hσm : Measurable σ)
    (hσM : ∀ x, |σ x| ≤ M) (hσK : ∀ x ∉ closedBall (0 : Space d) K, σ x = 0)
    (φ : Space d →ᵇ ℝ) : Integrable (fun x => φ x * σ x) := by
  have hσ : Integrable σ := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall (0 : Space d) K)
      fun x hx => ?_).1 ?_
    · by_contra h
      exact hx (hσK x h)
    · exact Measure.integrableOn_of_bounded (isCompact_closedBall _ _).measure_lt_top.ne
        hσm.aestronglyMeasurable (M := M) (ae_of_all _ fun x => (hσM x))
  exact hσ.bdd_mul φ.continuous.aestronglyMeasurable (ae_of_all _ fun x => φ.norm_coe_le_norm x)

/-- **Compactness of rescaled lattice charges, signed version.** For charges with `|f k| ≤ M`,
supported in the lattice balls of radius `K · l k` around `z k`, there are a subsequence `ψ` and a
measurable density `σ` with `|σ| ≤ M` everywhere and `σ = 0` outside the closed ball of radius `K`,
such that the scaled pairings converge to `∫ φ σ` along `ψ` for every bounded continuous `φ`. -/
theorem exists_subseq_tendsto_scaledPairing_of_abs_le (l : ℕ → ℝ) (hl : Tendsto l atTop atTop)
    (z : ℕ → Site d) (K M : ℝ) (f : ℕ → Site d → ℝ) (hfM : ∀ k y, |f k y| ≤ M)
    (hf : ∀ k, Function.support (f k) ⊆ {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k}) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ σ : Space d → ℝ, Measurable σ ∧ (∀ x, |σ x| ≤ M) ∧
      (∀ x ∉ closedBall (0 : Space d) K, σ x = 0) ∧
      ∀ φ : Space d →ᵇ ℝ, Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ)
        atTop (𝓝 (∫ x, φ x * σ x)) := by
  set fp : ℕ → Site d → ℝ := fun k y => max (f k y) 0
  set fn : ℕ → Site d → ℝ := fun k y => max (-f k y) 0
  have hsupp : ∀ (g : ℝ → ℝ), g 0 = 0 → ∀ k,
      Function.support (fun y => g (f k y)) ⊆
        {y | dist (toEuclidean y) (toEuclidean (z k)) ≤ K * l k} := fun g hg k y hy =>
    hf k fun h => hy (by simp [h, hg])
  have hM : 0 ≤ M := (abs_nonneg _).trans (hfM 0 0)
  obtain ⟨ψ₁, hψ₁, σ₁, hσ₁m, hσ₁0, hσ₁M, hσ₁K, hσ₁⟩ :=
    exists_subseq_tendsto_scaledPairing l hl z K M fp (fun _ _ => le_max_right _ _)
      (fun k y => max_le ((le_abs_self _).trans (hfM k y)) hM)
      (hsupp (fun t => max t 0) (by simp))
  obtain ⟨ψ₂, hψ₂, σ₂, hσ₂m, hσ₂0, hσ₂M, hσ₂K, hσ₂⟩ :=
    exists_subseq_tendsto_scaledPairing (fun j => l (ψ₁ j)) (hl.comp hψ₁.tendsto_atTop)
      (fun j => z (ψ₁ j)) K M (fun j => fn (ψ₁ j)) (fun _ _ => le_max_right _ _)
      (fun j y => max_le ((neg_le_abs _).trans (hfM _ y)) hM)
      (fun j => hsupp (fun t => max (-t) 0) (by simp) (ψ₁ j))
  refine ⟨fun j => ψ₁ (ψ₂ j), hψ₁.comp hψ₂, fun x => σ₁ x - σ₂ x, hσ₁m.sub hσ₂m, fun x => ?_,
    fun x hx => ?_, fun φ => ?_⟩
  · change |σ₁ x - σ₂ x| ≤ M
    rw [abs_le]
    constructor <;> linarith [hσ₁0 x, hσ₁M x, hσ₂0 x, hσ₂M x]
  · change σ₁ x - σ₂ x = 0
    rw [hσ₁K x hx, hσ₂K x hx, sub_zero]
  · have hi₁ := integrable_mul_of_abs_le hσ₁m
      (fun x => abs_le.2 ⟨by linarith [hσ₁0 x], hσ₁M x⟩) hσ₁K φ
    have hi₂ := integrable_mul_of_abs_le hσ₂m
      (fun x => abs_le.2 ⟨by linarith [hσ₂0 x], hσ₂M x⟩) hσ₂K φ
    have hint : ∫ x, φ x * (σ₁ x - σ₂ x) = (∫ x, φ x * σ₁ x) - ∫ x, φ x * σ₂ x := by
      simp_rw [mul_sub]
      exact integral_sub hi₁ hi₂
    rw [hint]
    refine (((hσ₁ φ).comp hψ₂.tendsto_atTop).sub (hσ₂ φ)).congr fun j => ?_
    simp only [Function.comp_apply]
    rw [scaledPairing_eq_sum (hsupp (fun t => max t 0) (by simp) _),
      scaledPairing_eq_sum (hsupp (fun t => max (-t) 0) (by simp) _),
      scaledPairing_eq_sum (hf _), ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_mul, max_zero_sub_eq_self]

/-- **Mass identity.** If the pairings converge along a subsequence to `∫ φ σ` for every bounded
continuous `φ`, and the total masses `⟪f k, 1⟫` converge to `m`, then `∫ σ = m`. -/
theorem integral_eq_of_tendsto_scaledPairing_one {l : ℕ → ℝ} {z : ℕ → Site d}
    {f : ℕ → Site d → ℝ} {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {σ : Space d → ℝ}
    (hσ : ∀ φ : Space d →ᵇ ℝ, Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ)
      atTop (𝓝 (∫ x, φ x * σ x)))
    {m : ℝ} (hm : Tendsto (fun k => scaledPairing (l k) (z k) (f k) fun _ => 1) atTop (𝓝 m)) :
    ∫ x, σ x = m := by
  have h := hσ (BoundedContinuousFunction.const (Space d) 1)
  simp only [BoundedContinuousFunction.const_apply, one_mul] at h
  exact tendsto_nhds_unique h (hm.comp hψ.tendsto_atTop)

/-- Convergence against bounded continuous functions includes continuous compactly supported test
functions. -/
theorem tendsto_scaledPairing_of_hasCompactSupport {l : ℕ → ℝ} {z : ℕ → Site d}
    {f : ℕ → Site d → ℝ} {ψ : ℕ → ℕ} {σ : Space d → ℝ}
    (hσ : ∀ φ : Space d →ᵇ ℝ, Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ)
      atTop (𝓝 (∫ x, φ x * σ x)))
    {φ : Space d → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun j => scaledPairing (l (ψ j)) (z (ψ j)) (f (ψ j)) φ) atTop
      (𝓝 (∫ x, φ x * σ x)) := by
  obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
  exact hσ (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ C hC)

end SandpileBall
