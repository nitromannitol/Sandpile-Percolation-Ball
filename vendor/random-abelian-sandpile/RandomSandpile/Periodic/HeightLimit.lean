/- Copied from https://github.com/nitromannitol/Random-Abelian-Sandpile at commit f8be61495e27117bdda028b1f61c65e758a3a310,
   file `RandomSandpile/Periodic/HeightLimit.lean`. Changes are limited to the module system: the `module` header,
   `public` on imports and the public section are removed. -/
import RandomSandpile.Periodic.Statement
import SandpilePercolationBall.Continuum.LatticeCompactness
import Mathlib.MeasureTheory.Function.ContinuousMapDense


open SandpileBall

/-!
# Subsequential limits of the rescaled heights (Proposition 5.2, Step 1)

This file establishes Step 1 of Proposition 5.2 of the note on periodic digraphs: for a sequence of
nonnegative integer configurations `η k` on `ℤ^d × F` with total mass `n k → ∞`, cell sums bounded
by `K`, and support confined to `{|l| ≤ C R k}` where `R k = n k^{1/d}`, the rescaled heights
`f_k = rescaledHeights (η k) (R k)` satisfy:

1. **Cells and basic properties.** Each `f_k` is constant on the half-open cubes
   `heightCell (R k) l = {X : ⌊R k • X⌉ = l}` of side `(R k)⁻¹` and volume `(R k)^{-d}`, satisfies
   `0 ≤ f_k ≤ K`, vanishes outside the ball of radius `C + √d` (when `R k ≥ 1`), and has `∫ f_k = 1`.
2. **Weak-* compactness.** Along a subsequence, `f_k` converges weakly-* in `L^∞` to a measurable
   density `f` with `0 ≤ f ≤ K`, `∫ f = 1`, and `f = 0` outside `closedBall 0 C`:
   `∫ f_k φ → ∫ f φ` for every integrable `φ`.
3. **Locally uniform convergence of potentials.** Along the same subsequence, for positive definite
   `B`, `ellipticNewtonPotential hB f_k → ellipticNewtonPotential hB f` uniformly on compact sets.
-/

namespace RandomSandpile

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal BoundedContinuousFunction Matrix

variable {d : ℕ}

/-! ### 1. Cells and basic properties of the rescaled heights -/

/-- The cell `{X : ⌊R X⌉ = l}` on which `rescaledHeights η R` takes the constant value
`∑ j, η (l, j)` (Proposition 5.2). -/
def heightCell (R : ℝ) (l : Site d) : Set (Space d) :=
  {X : Space d | nearestSite (R • X) = l}

@[simp]
theorem mem_heightCell {R : ℝ} {l : Site d} {X : Space d} :
    X ∈ heightCell R l ↔ nearestSite (R • X) = l :=
  Iff.rfl

/-- For `R > 0`, `heightCell R l` is the half-open cube `∏ i, (R⁻¹ (l_i - 1/2), R⁻¹ (l_i + 1/2)]`
of side `R⁻¹` (Proposition 5.2). -/
theorem heightCell_eq_preimage_pi_Ioc {R : ℝ} (hR : 0 < R) (l : Site d) :
    heightCell R l =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i =>
        Set.Ioc (R⁻¹ * ((l i : ℝ) - 1 / 2)) (R⁻¹ * ((l i : ℝ) + 1 / 2))) := by
  ext X
  simp only [mem_heightCell, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_Ioc, funext_iff, nearestSite, PiLp.smul_apply, smul_eq_mul, Int.ceil_eq_iff]
  refine forall_congr' fun i => ?_
  have hinv : 0 < R⁻¹ := inv_pos.2 hR
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (l i : ℝ) - 1 / 2 < R * X i := by linarith
      simpa [← mul_assoc, inv_mul_cancel₀ hR.ne'] using mul_lt_mul_of_pos_left this hinv
    · have : R * X i ≤ (l i : ℝ) + 1 / 2 := by linarith
      simpa [← mul_assoc, inv_mul_cancel₀ hR.ne'] using mul_le_mul_of_nonneg_left this hinv.le
  · rintro ⟨h1, h2⟩
    constructor
    · have := mul_lt_mul_of_pos_left h1 hR
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at this
      linarith
    · have := mul_le_mul_of_nonneg_left h2 hR.le
      rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul] at this
      linarith

/-- For `R > 0`, each cell `heightCell R l` is measurable (Proposition 5.2). -/
theorem measurableSet_heightCell {R : ℝ} (hR : 0 < R) (l : Site d) :
    MeasurableSet (heightCell R l) := by
  rw [heightCell_eq_preimage_pi_Ioc hR l]
  exact WithLp.measurable_ofLp 2 _ (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

/-- For `R > 0`, each cell `heightCell R l` has Lebesgue measure `R^{-d}` (Proposition 5.2). -/
theorem volume_heightCell {R : ℝ} (hR : 0 < R) (l : Site d) :
    volume (heightCell R l) = ENNReal.ofReal R⁻¹ ^ d := by
  rw [heightCell_eq_preimage_pi_Ioc hR l,
    (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  have hsub : ∀ i : Fin d,
      R⁻¹ * ((l i : ℝ) + 1 / 2) - R⁻¹ * ((l i : ℝ) - 1 / 2) = R⁻¹ := fun i => by ring
  simp_rw [Real.volume_Ioc, hsub]
  simp

/-- Real-valued volume of `heightCell R l`: `volume.real (heightCell R l) = R⁻¹ ^ d`
(Proposition 5.2). -/
theorem volume_real_heightCell {R : ℝ} (hR : 0 < R) (l : Site d) :
    volume.real (heightCell R l) = R⁻¹ ^ d := by
  rw [measureReal_def, volume_heightCell hR l, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (inv_nonneg.2 hR.le)]

/-- Distinct cells `heightCell R l` are pairwise disjoint (Proposition 5.2). -/
theorem pairwiseDisjoint_heightCell (R : ℝ) :
    Pairwise fun l l' => Disjoint (heightCell (d := d) R l) (heightCell R l') := by
  intro l l' hne
  refine Set.disjoint_left.2 fun X hX hX' => hne ?_
  rw [mem_heightCell] at hX hX'
  exact hX.symm.trans hX'

/-- Every point of `heightCell R l` lies within distance `√d / (2 * R)` of `R⁻¹ • l`
(Proposition 5.2). -/
theorem heightCell_subset_closedBall {R : ℝ} (hR : 0 < R) (l : Site d) :
    heightCell R l ⊆ closedBall (R⁻¹ • toEuclidean l) (√d / (2 * R)) := by
  intro X hX
  rw [heightCell_eq_preimage_pi_Ioc hR l] at hX
  rw [mem_closedBall, EuclideanSpace.dist_eq]
  have hcoord : ∀ i : Fin d, dist (X i) ((R⁻¹ • toEuclidean l) i) ^ 2 ≤ (1 / (2 * R)) ^ 2 := by
    intro i
    have hi := hX i (Set.mem_univ i)
    simp only [Set.mem_Ioc] at hi
    rw [Real.dist_eq, PiLp.smul_apply, smul_eq_mul, toEuclidean_apply]
    have habs : |X i - R⁻¹ * (l i : ℝ)| ≤ 1 / (2 * R) := by
      rw [abs_le]
      have h1 : R⁻¹ * ((l i : ℝ) - 1 / 2) = R⁻¹ * (l i : ℝ) - 1 / (2 * R) := by
        field_simp
      have h2 : R⁻¹ * ((l i : ℝ) + 1 / 2) = R⁻¹ * (l i : ℝ) + 1 / (2 * R) := by
        field_simp
      constructor <;> linarith [hi.1, hi.2]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc √(∑ i, dist (X i) ((R⁻¹ • toEuclidean l) i) ^ 2)
      ≤ √(∑ _i : Fin d, (1 / (2 * R)) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
    _ = √d / (2 * R) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
        ring

/-- `rescaledHeights η R` is constant on `heightCell R l`, equal to `∑ j, η (l, j)`
(Proposition 5.2). -/
theorem rescaledHeights_eq_of_mem_heightCell {F : Type*} [Fintype F] (η : Site d × F → ℤ)
    {R : ℝ} {l : Site d} {X : Space d} (hX : X ∈ heightCell R l) :
    rescaledHeights η R X = ∑ j, (η (l, j) : ℝ) := by
  simp only [rescaledHeights, mem_heightCell.1 hX]

/-- Nonnegativity of the rescaled heights `f_k ≥ 0` (Proposition 5.2, Step 1). -/
theorem rescaledHeights_nonneg {F : Type*} [Fintype F] {η : Site d × F → ℤ}
    (hη : ∀ x, 0 ≤ η x) (R : ℝ) (X : Space d) :
    0 ≤ rescaledHeights η R X :=
  Finset.sum_nonneg fun _ _ => Int.cast_nonneg (hη _)

/-- Uniform upper bound `f_k ≤ K` for the rescaled heights (Proposition 5.2, Step 1). -/
theorem rescaledHeights_le {F : Type*} [Fintype F] {η : Site d × F → ℤ} {K : ℝ}
    (hη : ∀ l, ∑ j, (η (l, j) : ℝ) ≤ K) (R : ℝ) (X : Space d) :
    rescaledHeights η R X ≤ K :=
  hη (nearestSite (R • X))

/-- Confinement of the rescaled heights at scale `R > 0`: if `η` vanishes outside `{|l| ≤ C R}`,
then `rescaledHeights η R` vanishes outside `{|X| ≤ C + √d / (2 R)}` (Proposition 5.2, Step 1). -/
theorem rescaledHeights_eq_zero_of_norm_gt_add {F : Type*} [Fintype F] {η : Site d × F → ℤ}
    {R C : ℝ} (hR : 0 < R) (hηC : ∀ x, C * R < ‖toEuclidean x.1‖ → η x = 0)
    {X : Space d} (hX : C + √d / (2 * R) < ‖X‖) :
    rescaledHeights η R X = 0 := by
  set l := nearestSite (R • X)
  have hl : C * R < ‖toEuclidean l‖ := by
    have hdist : ‖X - R⁻¹ • toEuclidean l‖ ≤ √d / (2 * R) := by
      have hmem := heightCell_subset_closedBall hR l (show X ∈ heightCell R l from rfl)
      rwa [mem_closedBall, dist_eq_norm] at hmem
    have htri : ‖X‖ ≤ ‖R⁻¹ • toEuclidean l‖ + ‖X - R⁻¹ • toEuclidean l‖ := by
      simpa [add_sub_cancel] using norm_add_le (R⁻¹ • toEuclidean l) (X - R⁻¹ • toEuclidean l)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)] at htri
    have hlt : C < R⁻¹ * ‖toEuclidean l‖ := by linarith
    have := mul_lt_mul_of_pos_right hlt hR
    rwa [mul_comm R⁻¹, mul_assoc, inv_mul_cancel₀ hR.ne', mul_one] at this
  exact Finset.sum_eq_zero fun j _ => by
    change (η (l, j) : ℝ) = 0
    rw [hηC (l, j) hl]
    simp

/-- Confinement of the rescaled heights for `R ≥ 1`: if `η` vanishes outside `{|l| ≤ C R}`,
then `rescaledHeights η R` vanishes outside `{|X| ≤ C + √d}` (Proposition 5.2, Step 1). -/
theorem rescaledHeights_eq_zero_of_norm_gt {F : Type*} [Fintype F] {η : Site d × F → ℤ}
    {R C : ℝ} (hR : 1 ≤ R) (hηC : ∀ x, C * R < ‖toEuclidean x.1‖ → η x = 0)
    {X : Space d} (hX : C + √d < ‖X‖) :
    rescaledHeights η R X = 0 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hle : √d / (2 * R) ≤ √d := by
    have h2R : 1 ≤ 2 * R := by linarith
    exact div_le_self (Real.sqrt_nonneg _) h2R
  exact rescaledHeights_eq_zero_of_norm_gt_add hR0 hηC (by linarith)

/-- A configuration on `ℤ^d × F` that vanishes beyond a finite radius has finite support. -/
theorem finite_support_of_eq_zero_of_norm_gt {F : Type*} [Fintype F] {η : Site d × F → ℤ} {R : ℝ}
    (hη : ∀ x, R < ‖toEuclidean x.1‖ → η x = 0) :
    (Function.support η).Finite := by
  refine ((finite_setOf_dist_toEuclidean_le (0 : Site d) R).prod Set.finite_univ).subset ?_
  intro x hx
  refine ⟨?_, Set.mem_univ _⟩
  simp only [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
  by_contra h
  exact hx (hη x (lt_of_not_ge h))

/-- Expansion of `rescaledHeights η R` as a finite sum of cell indicators (Proposition 5.2). -/
theorem rescaledHeights_eq_sum_indicator {F : Type*} [Fintype F] (η : Site d × F → ℤ) (R : ℝ)
    {S : Finset (Site d)} (hS : ∀ l, (∃ j, η (l, j) ≠ 0) → l ∈ S) (X : Space d) :
    rescaledHeights η R X =
      ∑ l ∈ S, (heightCell R l).indicator (fun _ => ∑ j, (η (l, j) : ℝ)) X := by
  by_cases hmem : nearestSite (R • X) ∈ S
  · rw [Finset.sum_eq_single (nearestSite (R • X))]
    · rw [Set.indicator_of_mem (mem_heightCell.2 rfl)]
      rfl
    · intro l _ hne
      exact Set.indicator_of_notMem (fun h => hne (mem_heightCell.1 h).symm) _
    · intro hnot
      exact absurd hmem hnot
  · rw [Finset.sum_eq_zero]
    · exact Finset.sum_eq_zero fun j _ => by
        by_contra hj
        exact hmem (hS _ ⟨j, by exact_mod_cast hj⟩)
    · intro l hl
      exact Set.indicator_of_notMem (fun h => hmem (mem_heightCell.1 h ▸ hl)) _

/-- For `R ≥ 0` and finitely supported `η`, `rescaledHeights η R` is measurable
(Proposition 5.2). -/
theorem measurable_rescaledHeights {F : Type*} [Fintype F] {η : Site d × F → ℤ} {R : ℝ}
    (hR : 0 ≤ R) (hsupp : (Function.support η).Finite) :
    Measurable (rescaledHeights η R) := by
  rcases hR.eq_or_lt with rfl | hRpos
  · have hconst : rescaledHeights η 0 = fun _ => ∑ j, (η (nearestSite 0, j) : ℝ) := by
      funext X
      simp [rescaledHeights]
    rw [hconst]
    exact measurable_const
  · classical
    set S : Finset (Site d) := hsupp.toFinset.image Prod.fst
    have hS : ∀ l, (∃ j, η (l, j) ≠ 0) → l ∈ S := by
      rintro l ⟨j, hj⟩
      exact Finset.mem_image.2 ⟨(l, j), hsupp.mem_toFinset.2 hj, rfl⟩
    have hfun : rescaledHeights η R =
        fun X => ∑ l ∈ S, (heightCell R l).indicator (fun _ => ∑ j, (η (l, j) : ℝ)) X :=
      funext (rescaledHeights_eq_sum_indicator η R hS)
    rw [hfun]
    exact Finset.measurable_sum S fun l _ =>
      measurable_const.indicator (measurableSet_heightCell hRpos l)

/-- For `R > 0` and finitely supported `η`, `rescaledHeights η R` has compact support
(Proposition 5.2). -/
theorem hasCompactSupport_rescaledHeights {F : Type*} [Fintype F] {η : Site d × F → ℤ} {R : ℝ}
    (hR : 0 < R) (hsupp : (Function.support η).Finite) :
    HasCompactSupport (rescaledHeights η R) := by
  classical
  set S : Finset (Site d) := hsupp.toFinset.image Prod.fst
  have hS : ∀ l, (∃ j, η (l, j) ≠ 0) → l ∈ S := by
    rintro l ⟨j, hj⟩
    exact Finset.mem_image.2 ⟨(l, j), hsupp.mem_toFinset.2 hj, rfl⟩
  -- Bound the support by a closed ball containing all cells `heightCell R l` for `l ∈ S`.
  have hR_bound : ∃ ρ : ℝ, ∀ l ∈ S, heightCell R l ⊆ closedBall (0 : Space d) ρ := by
    by_cases hne : S.Nonempty
    · refine ⟨R⁻¹ * S.sup' hne (fun l => ‖toEuclidean l‖) + √d / (2 * R), fun l hl X hX => ?_⟩
      have h1 := heightCell_subset_closedBall hR l hX
      rw [mem_closedBall, dist_eq_norm] at h1
      rw [mem_closedBall_zero_iff]
      have h2 : ‖R⁻¹ • toEuclidean l‖ ≤ R⁻¹ * S.sup' hne (fun l => ‖toEuclidean l‖) := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun l => ‖toEuclidean l‖) hl)
          (inv_nonneg.2 hR.le)
      have h3 : ‖X‖ ≤ ‖X - R⁻¹ • toEuclidean l‖ + ‖R⁻¹ • toEuclidean l‖ := by
        simpa [sub_add_cancel] using norm_add_le (X - R⁻¹ • toEuclidean l) (R⁻¹ • toEuclidean l)
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, fun l hl => by simp [hne] at hl⟩
  obtain ⟨ρ, hρ⟩ := hR_bound
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space d) ρ) fun X hX => ?_
  rw [rescaledHeights_eq_sum_indicator η R hS]
  exact Finset.sum_eq_zero fun l hl =>
    Set.indicator_of_notMem (fun h => hX (hρ l hl h)) _

/-- Integrating `rescaledHeights η R` against a locally integrable test function `φ` splits as a
sum over the cells (Proposition 5.2). -/
theorem integral_rescaledHeights_mul_eq_sum {F : Type*} [Fintype F] {η : Site d × F → ℤ} {R : ℝ}
    (hR : 0 < R) {S : Finset (Site d)} (hS : ∀ l, (∃ j, η (l, j) ≠ 0) → l ∈ S)
    {φ : Space d → ℝ} (hφ : LocallyIntegrable φ volume) :
    ∫ X, rescaledHeights η R X * φ X =
      ∑ l ∈ S, (∑ j, (η (l, j) : ℝ)) * ∫ X in heightCell R l, φ X := by
  have hfun : (fun X => rescaledHeights η R X * φ X) =
      fun X => ∑ l ∈ S, (heightCell R l).indicator (fun Y => (∑ j, (η (l, j) : ℝ)) * φ Y) X := by
    funext X
    rw [rescaledHeights_eq_sum_indicator η R hS X, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hX : X ∈ heightCell R l <;> simp [hX]
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_indicator (measurableSet_heightCell hR l), integral_const_mul]
  · intro l _
    have hφl : IntegrableOn φ (heightCell R l) volume :=
      (hφ.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (heightCell_subset_closedBall hR l)
    exact (integrable_indicator_iff (measurableSet_heightCell hR l)).2 (hφl.const_mul _)

/-- The integral of `rescaledHeights η R` equals `R⁻¹ ^ d` times the total mass of `η`
(Proposition 5.2, Step 1). -/
theorem integral_rescaledHeights {F : Type*} [Fintype F] {η : Site d × F → ℤ} {R : ℝ}
    (hR : 0 < R) (hsupp : (Function.support η).Finite) :
    ∫ X, rescaledHeights η R X = R⁻¹ ^ d * ∑ᶠ x, (η x : ℝ) := by
  classical
  set S : Finset (Site d) := hsupp.toFinset.image Prod.fst
  have hS : ∀ l, (∃ j, η (l, j) ≠ 0) → l ∈ S := by
    rintro l ⟨j, hj⟩
    exact Finset.mem_image.2 ⟨(l, j), hsupp.mem_toFinset.2 hj, rfl⟩
  have h1 := integral_rescaledHeights_mul_eq_sum hR hS
    (locallyIntegrable_const (1 : ℝ))
  simp only [mul_one, setIntegral_const, smul_eq_mul, volume_real_heightCell hR] at h1
  rw [h1, ← Finset.sum_mul, mul_comm]
  congr 1
  rw [← Finset.sum_product']
  symm
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [Finset.mem_coe, Finset.mem_product]
  refine ⟨hS x.1 ⟨x.2, ?_⟩, Finset.mem_univ _⟩
  intro h0
  exact hx (by simp [h0])

/-- Cast of a finitely supported integer `finsum` to `ℝ`. -/
lemma finsum_int_cast {α : Type*} {η : α → ℤ} (hsupp : (Function.support η).Finite) :
    ∑ᶠ x, (η x : ℝ) = ((∑ᶠ x, η x : ℤ) : ℝ) := by
  classical
  rw [finsum_eq_sum_of_support_subset (fun x => (η x : ℝ)) (s := hsupp.toFinset) fun x hx => by
      rw [Finset.mem_coe, hsupp.mem_toFinset]
      intro h0
      exact hx (by simp [h0]),
    finsum_eq_sum_of_support_subset η (s := hsupp.toFinset) fun x hx => by
      rwa [Finset.mem_coe, hsupp.mem_toFinset],
    Int.cast_sum]

/-- `rootScale d n` is nonnegative. -/
theorem rootScale_nonneg (d n : ℕ) : 0 ≤ rootScale d n :=
  Real.rpow_nonneg (Nat.cast_nonneg n) _

/-- For `n ≥ 1`, `rootScale d n > 0`. -/
theorem rootScale_pos {n : ℕ} (hn : 1 ≤ n) : 0 < rootScale d n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))) _

/-- For `n ≥ 1`, `1 ≤ rootScale d n`. -/
theorem one_le_rootScale {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rootScale d n :=
  Real.one_le_rpow (Nat.one_le_cast.2 hn) (by positivity)

/-- For `d > 0`, `(rootScale d n) ^ d = n`. -/
theorem rootScale_pow (hd : 0 < d) (n : ℕ) : rootScale d n ^ d = (n : ℝ) := by
  rw [rootScale, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 hd.ne'), Real.rpow_one]

/-- If `d > 0` and `n k → ∞`, then `rootScale d (n k) → ∞` (Proposition 5.2). -/
theorem tendsto_rootScale (hd : 0 < d) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    Tendsto (fun k => rootScale d (n k)) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0 : ℝ) < (1 : ℝ) / d)).comp
    (tendsto_natCast_atTop_atTop.comp hn)

/-- At scale `R = rootScale d n` (`d > 0`, `n ≥ 1`), a finitely supported configuration of total
mass `n` has rescaled heights of integral `1` (Proposition 5.2, Step 1). -/
theorem integral_rescaledHeights_rootScale (hd : 0 < d) {F : Type*} [Fintype F]
    {η : Site d × F → ℤ} {n : ℕ} (hn : 1 ≤ n) (hsupp : (Function.support η).Finite)
    (hmass : ∑ᶠ x, η x = (n : ℤ)) :
    ∫ X, rescaledHeights η (rootScale d n) X = 1 := by
  rw [integral_rescaledHeights (rootScale_pos hn) hsupp, finsum_int_cast hsupp, hmass,
    Int.cast_natCast, inv_pow, rootScale_pow hd n]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))

/-! ### 2. Weak-* compactness of the rescaled heights -/

/-- Comparing the continuum pairing `∫ f_k φ` with the discrete lattice pairing
`scaledPairing (R k) 0 (fun l => ∑ j, η k (l, j)) φ`: their difference tends to `0` for every
continuous `φ` by uniform continuity on `closedBall 0 (C + √d)` (Proposition 5.2, Step 1). -/
theorem tendsto_integral_rescaledHeights_sub_scaledPairing (hd : 0 < d) {F : Type*} [Fintype F]
    {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {η : ℕ → Site d × F → ℤ}
    (hη0 : ∀ k x, 0 ≤ η k x) (hηmass : ∀ k, ∑ᶠ x, η k x = (n k : ℤ))
    (hηC : ∀ k x, C * rootScale d (n k) < ‖toEuclidean x.1‖ → η k x = 0)
    {φ : Space d → ℝ} (hφ : Continuous φ) :
    Tendsto (fun k =>
      (∫ X, rescaledHeights (η k) (rootScale d (n k)) X * φ X) -
        scaledPairing (rootScale d (n k)) 0 (fun l => ∑ j, (η k (l, j) : ℝ)) φ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn φ (closedBall (0 : Space d) (C + √d)) :=
    (isCompact_closedBall (0 : Space d) (C + √d)).uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hucδ⟩ := huc (ε / 2) (half_pos hε)
  have hRlim : Tendsto (fun k => rootScale d (n k)) atTop atTop := tendsto_rootScale hd hn
  have hrad_lim : Tendsto (fun k => √(d : ℝ) / (2 * rootScale d (n k))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (2 * rootScale d (n k))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (hRlim.const_mul_atTop two_pos)
    simpa [div_eq_mul_inv] using h1.const_mul (√(d : ℝ))
  filter_upwards [hn.eventually_ge_atTop 1, hrad_lim.eventually (gt_mem_nhds hδ)] with k hnk hrad
  set R : ℝ := rootScale d (n k)
  set g : Site d → ℝ := fun l => ∑ j, (η k (l, j) : ℝ)
  set S : Finset (Site d) := siteBall (0 : Site d) (C * R)
  have hR1 : 1 ≤ R := one_le_rootScale hnk
  have hR0 : 0 < R := rootScale_pos hnk
  have hg0 : ∀ l, 0 ≤ g l := fun l => Finset.sum_nonneg fun _ _ => Int.cast_nonneg (hη0 k _)
  have hsupp_g : Function.support g ⊆
      {l | dist (toEuclidean l) (toEuclidean (0 : Site d)) ≤ C * R} := by
    intro l hl
    simp only [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    apply hl
    exact Finset.sum_eq_zero fun j _ => by
      have := hηC k (l, j) (lt_of_not_ge hlt)
      simp [this]
  have hS : ∀ l, (∃ j, η k (l, j) ≠ 0) → l ∈ S := by
    rintro l ⟨j, hj⟩
    rw [mem_siteBall, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    exact hj (hηC k (l, j) (lt_of_not_ge hlt))
  have hint1 : ∫ X, rescaledHeights (η k) R X * φ X =
      ∑ l ∈ S, g l * ∫ X in heightCell R l, φ X :=
    integral_rescaledHeights_mul_eq_sum hR0 hS hφ.locallyIntegrable
  have hint2 : scaledPairing R 0 g φ =
      ∑ l ∈ S, g l * ∫ X in heightCell R l, φ (scaledPos R 0 l) := by
    rw [scaledPairing_eq_sum hsupp_g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_heightCell hR0 l]
    ring
  have hdiff : (∫ X, rescaledHeights (η k) R X * φ X) - scaledPairing R 0 g φ =
      ∑ l ∈ S, g l * ∫ X in heightCell R l, (φ X - φ (scaledPos R 0 l)) := by
    rw [hint1, hint2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_sub, ← integral_sub]
    · exact (hφ.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
        (heightCell_subset_closedBall hR0 l)
    · exact integrableOn_const (by
        rw [volume_heightCell hR0 l]
        exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)
  have hmass_sum : R⁻¹ ^ d * ∑ l ∈ S, g l = 1 := by
    have hsupp_η : (Function.support (η k)).Finite := finite_support_of_eq_zero_of_norm_gt (hηC k)
    have hsum : ∑ l ∈ S, g l = (n k : ℝ) := by
      have hprod : ∑ l ∈ S, g l = ∑ x ∈ S ×ˢ (Finset.univ : Finset F), (η k x : ℝ) := by
        rw [Finset.sum_product]
      rw [hprod, ← finsum_eq_sum_of_support_subset (fun x => (η k x : ℝ)) fun x hx => by
        rw [Finset.mem_coe, Finset.mem_product]
        refine ⟨hS x.1 ⟨x.2, fun h0 => hx (by simp [h0])⟩, Finset.mem_univ _⟩,
        finsum_int_cast hsupp_η, hηmass k, Int.cast_natCast]
    rw [hsum, inv_pow, rootScale_pow hd (n k)]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))
  rw [Real.dist_eq, sub_zero, hdiff, ← Real.norm_eq_abs]
  have hbound : ‖∑ l ∈ S, g l * ∫ X in heightCell R l, (φ X - φ (scaledPos R 0 l))‖ ≤
      (ε / 2) * (R⁻¹ ^ d * ∑ l ∈ S, g l) := by
    calc ‖∑ l ∈ S, g l * ∫ X in heightCell R l, (φ X - φ (scaledPos R 0 l))‖
        ≤ ∑ l ∈ S, ‖g l * ∫ X in heightCell R l, (φ X - φ (scaledPos R 0 l))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l ∈ S, g l * ((ε / 2) * volume.real (heightCell R l)) := by
          refine Finset.sum_le_sum fun l hl => ?_
          rw [norm_mul, Real.norm_of_nonneg (hg0 l)]
          refine mul_le_mul_of_nonneg_left ?_ (hg0 l)
          refine norm_setIntegral_le_of_norm_le_const (by
            rw [volume_heightCell hR0 l]
            exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top) fun X hX => ?_
          have hlC : ‖toEuclidean l‖ ≤ C * R := by
            have := mem_siteBall.1 hl
            rwa [toEuclidean_zero, dist_zero_right] at this
          have hpos_eq : scaledPos R 0 l = R⁻¹ • toEuclidean l := by
            simp [scaledPos, toEuclidean_zero]
          have hpos_mem : scaledPos R 0 l ∈ closedBall (0 : Space d) (C + √d) := by
            rw [mem_closedBall_zero_iff, hpos_eq, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
            have hle : R⁻¹ * ‖toEuclidean l‖ ≤ C := by
              calc R⁻¹ * ‖toEuclidean l‖ ≤ R⁻¹ * (C * R) :=
                    mul_le_mul_of_nonneg_left hlC (inv_nonneg.2 hR0.le)
                _ = C := by field_simp
            linarith [Real.sqrt_nonneg (d : ℝ)]
          have hdist : dist X (scaledPos R 0 l) ≤ √d / (2 * R) := by
            rw [hpos_eq]
            exact mem_closedBall.1 (heightCell_subset_closedBall hR0 l hX)
          have hX_mem : X ∈ closedBall (0 : Space d) (C + √d) := by
            rw [mem_closedBall_zero_iff]
            have htri : ‖X‖ ≤ ‖scaledPos R 0 l‖ + dist X (scaledPos R 0 l) := by
              rw [dist_eq_norm]
              simpa [add_sub_cancel] using norm_add_le (scaledPos R 0 l) (X - scaledPos R 0 l)
            have hpos_C : ‖scaledPos R 0 l‖ ≤ C := by
              rw [hpos_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR0.le)]
              calc R⁻¹ * ‖toEuclidean l‖ ≤ R⁻¹ * (C * R) :=
                    mul_le_mul_of_nonneg_left hlC (inv_nonneg.2 hR0.le)
                _ = C := by field_simp
            have hrad_le : √d / (2 * R) ≤ √d :=
              div_le_self (Real.sqrt_nonneg _) (by linarith)
            linarith
          have hlt := hucδ X hX_mem (scaledPos R 0 l) hpos_mem (hdist.trans_lt hrad)
          rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
          exact hlt.le
      _ = (ε / 2) * (R⁻¹ ^ d * ∑ l ∈ S, g l) := by
          simp_rw [volume_real_heightCell hR0]
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
  rw [hmass_sum, mul_one] at hbound
  exact hbound.trans_lt (half_lt_self hε)

/-- Extending weak-* convergence from bounded continuous test functions to all integrable test
functions under a uniform `L^∞` bound `|f_j| ≤ K`, `|f| ≤ K` (Proposition 5.2, Step 1). -/
theorem tendsto_integral_mul_of_bounded_of_tendsto_bcf {K : ℝ}
    {fseq : ℕ → Space d → ℝ} {f : Space d → ℝ}
    (hfseq_m : ∀ j, AEStronglyMeasurable (fseq j) volume)
    (hfseq_b : ∀ j X, |fseq j X| ≤ K)
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ X, |f X| ≤ K)
    (hbcf : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun j => ∫ X, fseq j X * φ X) atTop (𝓝 (∫ X, f X * φ X)))
    {φ : Space d → ℝ} (hφ : Integrable φ volume) :
    Tendsto (fun j => ∫ X, fseq j X * φ X) atTop (𝓝 (∫ X, f X * φ X)) := by
  have hK0 : 0 ≤ K := (abs_nonneg (f 0)).trans (hf_b 0)
  set M : ℝ := K + 1
  have hM0 : 0 < M := by linarith
  have hbound_int : ∀ {h ψ : Space d → ℝ}, AEStronglyMeasurable h volume → (∀ X, |h X| ≤ K) →
      Integrable ψ volume → |∫ X, h X * ψ X| ≤ K * ∫ X, ‖ψ X‖ := by
    intro h ψ hm hb hψ
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hψ.norm.const_mul K) (Eventually.of_forall fun X => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hb X) (norm_nonneg _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgsupp, hφg, hgc, hgi⟩ :=
    hφ.exists_hasCompactSupport_integral_sub_le (show 0 < ε / (3 * M) by positivity)
  obtain ⟨B, hB⟩ := hgc.bounded_above_of_compact_support hgsupp
  let gb : Space d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgc B hB
  have hlim := Metric.tendsto_nhds.1 (hbcf gb) (ε / 3) (by positivity)
  filter_upwards [hlim] with j hj
  have h1 : |(∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X| ≤ K * (ε / (3 * M)) := by
    have hi1 : Integrable (fun X => fseq j X * φ X) volume :=
      hφ.bdd_mul (hfseq_m j) (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hfseq_b j X))
    have hi2 : Integrable (fun X => fseq j X * g X) volume :=
      hgi.bdd_mul (hfseq_m j) (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hfseq_b j X))
    rw [← integral_sub hi1 hi2]
    have hfun : (fun X => fseq j X * φ X - fseq j X * g X) = fun X => fseq j X * (φ X - g X) :=
      funext fun X => (mul_sub _ _ _).symm
    rw [hfun]
    exact (hbound_int (hfseq_m j) (hfseq_b j) (hφ.sub hgi)).trans
      (mul_le_mul_of_nonneg_left hφg hK0)
  have h2 : |(∫ X, f X * φ X) - ∫ X, f X * g X| ≤ K * (ε / (3 * M)) := by
    have hi1 : Integrable (fun X => f X * φ X) volume :=
      hφ.bdd_mul hf_m (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hf_b X))
    have hi2 : Integrable (fun X => f X * g X) volume :=
      hgi.bdd_mul hf_m (Eventually.of_forall fun X => (Real.norm_eq_abs _).trans_le (hf_b X))
    rw [← integral_sub hi1 hi2]
    have hfun : (fun X => f X * φ X - f X * g X) = fun X => f X * (φ X - g X) :=
      funext fun X => (mul_sub _ _ _).symm
    rw [hfun]
    exact (hbound_int hf_m hf_b (hφ.sub hgi)).trans
      (mul_le_mul_of_nonneg_left hφg hK0)
  have hKM : K * (ε / (3 * M)) ≤ ε / 3 := by
    have hle : K ≤ M := by linarith
    calc K * (ε / (3 * M)) ≤ M * (ε / (3 * M)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 3 := by field_simp
  rw [Real.dist_eq] at hj ⊢
  have htri : |(∫ X, fseq j X * φ X) - ∫ X, f X * φ X| ≤
      |(∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X| +
      |(∫ X, fseq j X * g X) - ∫ X, f X * g X| +
      |(∫ X, f X * φ X) - ∫ X, f X * g X| := by
    have hsub : (∫ X, fseq j X * φ X) - ∫ X, f X * φ X =
        ((∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X) +
        ((∫ X, fseq j X * g X) - ∫ X, f X * g X) -
        ((∫ X, f X * φ X) - ∫ X, f X * g X) := by ring
    rw [hsub]
    calc |((∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X) +
            ((∫ X, fseq j X * g X) - ∫ X, f X * g X) -
            ((∫ X, f X * φ X) - ∫ X, f X * g X)|
        ≤ |((∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X) +
            ((∫ X, fseq j X * g X) - ∫ X, f X * g X)| +
          |(∫ X, f X * φ X) - ∫ X, f X * g X| := abs_sub _ _
      _ ≤ |(∫ X, fseq j X * φ X) - ∫ X, fseq j X * g X| +
          |(∫ X, fseq j X * g X) - ∫ X, f X * g X| +
          |(∫ X, f X * φ X) - ∫ X, f X * g X| := by
          gcongr
          exact abs_add_le _ _
  change |(∫ X, fseq j X * g X) - ∫ X, f X * g X| < ε / 3 at hj
  linarith

/-- Under total mass `n k` and confinement at scale `R k = n k^{1/d}`, the scaled lattice
pairing against the constant function `1` tends to `1` (Proposition 5.2, Step 1). -/
private lemma tendsto_scaledPairing_one_rescaled (hd : 0 < d) {F : Type*} [Fintype F]
    {C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {η : ℕ → Site d × F → ℤ}
    (hηmass : ∀ k, ∑ᶠ x, η k x = (n k : ℤ))
    (hηC : ∀ k x, C * rootScale d (n k) < ‖toEuclidean x.1‖ → η k x = 0) :
    Tendsto (fun k => scaledPairing (rootScale d (n k)) 0
      (fun l => ∑ j, (η k (l, j) : ℝ)) fun _ => 1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with k hnk
  have hsupp_η : (Function.support (η k)).Finite := finite_support_of_eq_zero_of_norm_gt (hηC k)
  have hS : ∀ l, (∃ j, η k (l, j) ≠ 0) →
      l ∈ siteBall (0 : Site d) (C * rootScale d (n k)) := by
    rintro l ⟨j, hj⟩
    rw [mem_siteBall, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    exact hj (hηC k (l, j) (lt_of_not_ge hlt))
  have hsupp_g : Function.support (fun l => ∑ j, (η k (l, j) : ℝ)) ⊆
      {l | dist (toEuclidean l) (toEuclidean (0 : Site d)) ≤ C * rootScale d (n k)} := by
    intro l hl
    simp only [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    apply hl
    exact Finset.sum_eq_zero fun j _ => by
      have := hηC k (l, j) (lt_of_not_ge hlt)
      simp [this]
  rw [scaledPairing_eq_sum hsupp_g]
  simp only [mul_one]
  have hsum : ∑ l ∈ siteBall (0 : Site d) (C * rootScale d (n k)), ∑ j, (η k (l, j) : ℝ) =
      (n k : ℝ) := by
    have hprod : ∑ l ∈ siteBall (0 : Site d) (C * rootScale d (n k)), ∑ j, (η k (l, j) : ℝ) =
        ∑ x ∈ siteBall (0 : Site d) (C * rootScale d (n k)) ×ˢ (Finset.univ : Finset F),
          (η k x : ℝ) := by
      rw [Finset.sum_product]
    rw [hprod, ← finsum_eq_sum_of_support_subset (fun x => (η k x : ℝ)) fun x hx => by
      rw [Finset.mem_coe, Finset.mem_product]
      refine ⟨hS x.1 ⟨x.2, fun h0 => hx (by simp [h0])⟩, Finset.mem_univ _⟩,
      finsum_int_cast hsupp_η, hηmass k, Int.cast_natCast]
  rw [hsum, inv_pow, rootScale_pow hd (n k)]
  exact (inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega))).symm

/-- **Weak-* compactness of the rescaled heights (Proposition 5.2, Step 1).**
For `d > 0`, `n k → ∞`, `R k = n k^{1/d}`, and nonnegative configurations `η k` with cell sums
bounded by `K`, total mass `n k`, and support confined to `{|l| ≤ C R k}`, there exist a strictly
increasing subsequence `ψ` and a measurable density `f` with `0 ≤ f ≤ K`, `∫ f = 1`, and `f = 0`
outside `closedBall 0 C`, such that `∫ f_{ψ j} φ → ∫ f φ` for every integrable `φ`. -/
theorem exists_subseq_tendsto_rescaledHeights_weakStar (hd : 0 < d) {F : Type*} [Fintype F]
    {K C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {η : ℕ → Site d × F → ℤ}
    (hη0 : ∀ k x, 0 ≤ η k x) (hηK : ∀ k l, ∑ j, (η k (l, j) : ℝ) ≤ K)
    (hηmass : ∀ k, ∑ᶠ x, η k x = (n k : ℤ))
    (hηC : ∀ k x, C * rootScale d (n k) < ‖toEuclidean x.1‖ → η k x = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : Space d → ℝ,
      Measurable f ∧ (∀ X, 0 ≤ f X ∧ f X ≤ K) ∧ ∫ X, f X = 1 ∧
      (∀ X ∉ closedBall (0 : Space d) C, f X = 0) ∧
      ∀ φ : Space d → ℝ, Integrable φ volume →
        Tendsto (fun j => ∫ X, rescaledHeights (η (ψ j)) (rootScale d (n (ψ j))) X * φ X)
          atTop (𝓝 (∫ X, f X * φ X)) := by
  have hRlim : Tendsto (fun k => rootScale d (n k)) atTop atTop := tendsto_rootScale hd hn
  have hg0 : ∀ k l, 0 ≤ ∑ j, (η k (l, j) : ℝ) :=
    fun k l => Finset.sum_nonneg fun _ _ => Int.cast_nonneg (hη0 k _)
  have hsupp_g : ∀ k, Function.support (fun l => ∑ j, (η k (l, j) : ℝ)) ⊆
      {l | dist (toEuclidean l) (toEuclidean (0 : Site d)) ≤ C * rootScale d (n k)} := by
    intro k l hl
    simp only [Set.mem_ofPred_eq, toEuclidean_zero, dist_zero_right]
    by_contra hlt
    apply hl
    exact Finset.sum_eq_zero fun j _ => by
      have := hηC k (l, j) (lt_of_not_ge hlt)
      simp [this]
  obtain ⟨ψ, hψ, f, hfm, hf0, hfK, hfC, hlim_pair⟩ :=
    exists_subseq_tendsto_scaledPairing (fun k => rootScale d (n k)) hRlim (fun _ => 0) C K
      (fun k l => ∑ j, (η k (l, j) : ℝ)) hg0 hηK hsupp_g
  have hmass_lim := tendsto_scaledPairing_one_rescaled hd hn hηmass hηC
  have hf_int : ∫ X, f X = 1 :=
    integral_eq_of_tendsto_scaledPairing_one hψ hlim_pair hmass_lim
  have hbcf : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun j => ∫ X, rescaledHeights (η (ψ j)) (rootScale d (n (ψ j))) X * φ X)
        atTop (𝓝 (∫ X, f X * φ X)) := by
    intro φ
    have hdiff := (tendsto_integral_rescaledHeights_sub_scaledPairing hd hn hη0 hηmass hηC
      φ.continuous).comp hψ.tendsto_atTop
    have hadd := hdiff.add (hlim_pair φ)
    rw [zero_add] at hadd
    have heq : ∫ X, φ X * f X = ∫ X, f X * φ X :=
      integral_congr_ae (Eventually.of_forall fun X => mul_comm _ _)
    rw [heq] at hadd
    exact hadd.congr fun j => sub_add_cancel _ _
  refine ⟨ψ, hψ, f, hfm, fun X => ⟨hf0 X, hfK X⟩, hf_int, hfC, fun φ hφ => ?_⟩
  exact tendsto_integral_mul_of_bounded_of_tendsto_bcf (K := K)
    (fun j => (measurable_rescaledHeights (rootScale_nonneg d (n (ψ j)))
      (finite_support_of_eq_zero_of_norm_gt (hηC (ψ j)))).aestronglyMeasurable)
    (fun j X => by
      rw [abs_of_nonneg (rescaledHeights_nonneg (hη0 (ψ j)) (rootScale d (n (ψ j))) X)]
      exact rescaledHeights_le (hηK (ψ j)) (rootScale d (n (ψ j))) X)
    hfm.aestronglyMeasurable
    (fun X => by
      rw [abs_of_nonneg (hf0 X)]
      exact hfK X)
    hbcf hφ

/-! ### 3. Locally uniform convergence of elliptic Newtonian potentials -/

/-- The elliptic fundamental solution `Φ_B` is locally integrable on `ℝ^d` for `d ≥ 2`
(Proposition 5.2, Step 1). -/
theorem locallyIntegrable_ellipticFundamentalSolution (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    LocallyIntegrable (ellipticFundamentalSolution hB) volume := by
  refine locallyIntegrable_iff.2 fun s hs => ?_
  rw [← integrable_indicator_iff hs.measurableSet]
  set s' : Set (Space d) := (ellipticSqrtCLE hB) ⁻¹' s
  have hs'_eq : s' = (ellipticSqrtCLE hB).symm '' s :=
    ((ellipticSqrtEquiv hB).toEquiv.image_symm_eq_preimage s).symm
  have hs'_cpt : IsCompact s' := hs'_eq ▸ hs.image (ellipticSqrtCLE hB).symm.continuous
  have hΓ : LocallyIntegrable (fun Z : Space d => fundamentalSolution d 1 ‖Z‖) volume :=
    locallyIntegrable_fundamentalSolution_of_finrank_eq hd finrank_euclideanSpace_fin
  have hint' : Integrable
      (s'.indicator fun Y : Space d => (√(B.det))⁻¹ * fundamentalSolution d 1 ‖Y‖) volume :=
    (integrable_indicator_iff hs'_cpt.measurableSet).2
      ((hΓ.integrableOn_isCompact hs'_cpt).const_mul (√(B.det))⁻¹)
  have hcomp : s.indicator (ellipticFundamentalSolution hB) ∘ ellipticSqrtEquiv hB =
      s'.indicator fun Y : Space d => (√(B.det))⁻¹ * fundamentalSolution d 1 ‖Y‖ := by
    funext Y
    simp only [Function.comp_apply]
    by_cases hY : Y ∈ s'
    · have hYs : ellipticSqrtEquiv hB Y ∈ s := hY
      rw [Set.indicator_of_mem hYs, Set.indicator_of_mem hY,
        ellipticFundamentalSolution_apply_sqrtEquiv]
    · have hYs : ellipticSqrtEquiv hB Y ∉ s := hY
      rw [Set.indicator_of_notMem hYs, Set.indicator_of_notMem hY]
  have hme : MeasurableEmbedding (ellipticSqrtEquiv hB) :=
    (ellipticSqrtCLE hB).toHomeomorph.measurableEmbedding
  have hmap : Integrable (s.indicator (ellipticFundamentalSolution hB))
      (Measure.map (ellipticSqrtEquiv hB) volume) := by
    rw [hme.integrable_map_iff, hcomp]
    exact hint'
  rw [map_ellipticSqrtEquiv_volume hB] at hmap
  have hc0 : ENNReal.ofReal (√(B.det))⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.2 (Real.sqrt_pos.2 hB.det_pos)
  exact (integrable_smul_measure hc0 ENNReal.ofReal_ne_top).1 hmap

/-- The shifted fundamental solution `Y ↦ Φ_B(X - Y)` cut off to a closed ball is integrable
(Proposition 5.2, Step 1). -/
theorem integrable_indicator_ellipticFundamentalSolution_sub (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) (ρ : ℝ) (X : Space d) :
    Integrable
      ((closedBall (0 : Space d) ρ).indicator fun Y => ellipticFundamentalSolution hB (X - Y))
      volume := by
  set h : Space d → ℝ :=
    (closedBall (0 : Space d) (‖X‖ + max ρ 0)).indicator (ellipticFundamentalSolution hB)
  have hh : Integrable h volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((locallyIntegrable_ellipticFundamentalSolution hd hB).integrableOn_isCompact
        (isCompact_closedBall 0 _))
  have hsub : Integrable
      ((closedBall (0 : Space d) ρ).indicator fun Y => h (X - Y)) volume :=
    (hh.comp_sub_left X).indicator measurableSet_closedBall
  refine hsub.congr (Eventually.of_forall fun Y => ?_)
  by_cases hY : Y ∈ closedBall (0 : Space d) ρ
  · rw [Set.indicator_of_mem hY, Set.indicator_of_mem hY]
    have hYρ : ‖Y‖ ≤ max ρ 0 := (mem_closedBall_zero_iff.1 hY).trans (le_max_left _ _)
    have hmem : X - Y ∈ closedBall (0 : Space d) (‖X‖ + max ρ 0) :=
      mem_closedBall_zero_iff.2 ((norm_sub_le X Y).trans (by linarith))
    exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hY, Set.indicator_of_notMem hY]

/-- **Continuity of translation in `L¹`:** for every integrable `h : ℝ^d → ℝ`,
`∫ ‖h(Z + v) - h(Z)‖ dZ → 0` as `v → 0` (Proposition 5.2, Step 1). -/
theorem tendsto_integral_norm_comp_add_right {h : Space d → ℝ} (hh : Integrable h volume) :
    Tendsto (fun v : Space d => ∫ Z, ‖h (Z + v) - h Z‖) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hgsupp, hhg, hgc, hgi⟩ :=
    hh.exists_hasCompactSupport_integral_sub_le (show 0 < ε / 3 by positivity)
  obtain ⟨R, hR⟩ := hgsupp.isCompact.isBounded.subset_closedBall (0 : Space d)
  set S : Set (Space d) := closedBall (0 : Space d) (R + 1)
  set V : ℝ := volume.real S
  have hV0 : 0 ≤ V := measureReal_nonneg
  set η : ℝ := ε / (3 * (V + 1))
  have hη : 0 < η := by positivity
  have huc : UniformContinuousOn g (closedBall (0 : Space d) (R + 2)) :=
    (isCompact_closedBall (0 : Space d) (R + 2)).uniformContinuousOn_of_continuous hgc.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hucδ⟩ := huc η hη
  filter_upwards [Metric.ball_mem_nhds (0 : Space d) (lt_min hδ one_pos)] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hvδ : ‖v‖ < δ := lt_of_lt_of_le hv (min_le_left _ _)
  have hv1 : ‖v‖ < 1 := lt_of_lt_of_le hv (min_le_right _ _)
  have hgnorm : ∫ Z, ‖g (Z + v) - g Z‖ ≤ η * V := by
    have hsupp_diff : ∀ Z ∉ S, ‖g (Z + v) - g Z‖ = 0 := by
      intro Z hZ
      rw [mem_closedBall_zero_iff, not_le] at hZ
      have hZ_not : Z ∉ tsupport g := fun hmem => by
        have := mem_closedBall_zero_iff.1 (hR hmem)
        linarith
      have hZv_not : Z + v ∉ tsupport g := fun hmem => by
        have h1 := mem_closedBall_zero_iff.1 (hR hmem)
        have h2 : ‖Z‖ ≤ ‖Z + v‖ + ‖v‖ := by
          simpa [add_sub_cancel_right] using norm_sub_le (Z + v) v
        linarith
      rw [image_eq_zero_of_notMem_tsupport hZv_not, image_eq_zero_of_notMem_tsupport hZ_not,
        sub_zero, norm_zero]
    have hEq : ∫ Z, ‖g (Z + v) - g Z‖ = ∫ Z in S, ‖g (Z + v) - g Z‖ := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
      dsimp only
      by_cases hZ : Z ∈ S
      · rw [Set.indicator_of_mem hZ]
      · rw [Set.indicator_of_notMem hZ, hsupp_diff Z hZ]
    rw [hEq]
    have hbound : ∫ Z in S, ‖g (Z + v) - g Z‖ ≤ ∫ _Z in S, η := by
      refine integral_mono_ae ((hgi.comp_add_right v).sub hgi).norm.integrableOn
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne) ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with Z hZ
      have hZR : ‖Z‖ ≤ R + 1 := mem_closedBall_zero_iff.1 hZ
      have hZ2 : Z ∈ closedBall (0 : Space d) (R + 2) :=
        mem_closedBall_zero_iff.2 (by linarith)
      have hZv2 : Z + v ∈ closedBall (0 : Space d) (R + 2) :=
        mem_closedBall_zero_iff.2 ((norm_add_le Z v).trans (by linarith))
      have hdist : dist (Z + v) Z < δ := by
        simpa [dist_eq_norm] using hvδ
      have hlt := hucδ (Z + v) hZv2 Z hZ2 hdist
      rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
      exact hlt.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hbound
    exact hbound
  have hηV : η * V < ε / 3 := by
    have hlt : V < V + 1 := lt_add_one V
    calc η * V = (ε / 3) * (V / (V + 1)) := by
          dsimp only [η]
          field_simp
      _ < (ε / 3) * 1 := by
          refine mul_lt_mul_of_pos_left ?_ (by positivity)
          exact (div_lt_one (by positivity)).2 hlt
      _ = ε / 3 := mul_one _
  have h1 : Integrable (fun Z => ‖h (Z + v) - g (Z + v)‖) volume :=
    ((hh.sub hgi).norm).comp_add_right v
  have h2 : Integrable (fun Z => ‖g (Z + v) - g Z‖) volume :=
    ((hgi.comp_add_right v).sub hgi).norm
  have h3 : Integrable (fun Z => ‖g Z - h Z‖) volume := (hgi.sub hh).norm
  have h12 : Integrable (fun Z => ‖h (Z + v) - g (Z + v)‖ + ‖g (Z + v) - g Z‖) volume := h1.add h2
  have htri : ∫ Z, ‖h (Z + v) - h Z‖ ≤
      (∫ Z, ‖h (Z + v) - g (Z + v)‖) + (∫ Z, ‖g (Z + v) - g Z‖) + ∫ Z, ‖g Z - h Z‖ := by
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    refine integral_mono ((hh.comp_add_right v).sub hh).norm (h12.add h3) fun Z => ?_
    have hsplit : h (Z + v) - h Z = (h (Z + v) - g (Z + v)) + (g (Z + v) - g Z) + (g Z - h Z) := by
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have h1_eq : ∫ Z, ‖h (Z + v) - g (Z + v)‖ = ∫ Z, ‖h Z - g Z‖ :=
    integral_add_right_eq_self (fun Z => ‖h Z - g Z‖) v
  have h3_eq : ∫ Z, ‖g Z - h Z‖ = ∫ Z, ‖h Z - g Z‖ :=
    integral_congr_ae (Eventually.of_forall fun Z => norm_sub_rev _ _)
  rw [h1_eq, h3_eq] at htri
  have hnonneg : 0 ≤ ∫ Z, ‖h (Z + v) - h Z‖ :=
    integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- **Uniform equicontinuity of elliptic Newtonian potentials (Proposition 5.2, Step 1).**
For `d ≥ 2`, positive definite `B`, and a compact set `s`, the family of potentials
`ellipticNewtonPotential hB g` over all measurable densities `g` with `|g| ≤ K` and vanishing
outside `closedBall 0 ρ` is uniformly equicontinuous on `s`. -/
theorem exists_dist_ellipticNewtonPotential_lt (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (K ρ : ℝ) {s : Set (Space d)} (hs : IsCompact s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : Space d → ℝ, AEStronglyMeasurable g volume →
      (∀ Y, |g Y| ≤ K) → (∀ Y, ρ < ‖Y‖ → g Y = 0) →
      ∀ X₁ ∈ s, ∀ X₂ ∈ s, dist X₁ X₂ < δ →
        dist (ellipticNewtonPotential hB g X₁) (ellipticNewtonPotential hB g X₂) < ε := by
  set M : ℝ := max K 0 + 1
  have hM0 : 0 < M := by positivity
  obtain ⟨R₀, hR₀⟩ := hs.isBounded.subset_closedBall (0 : Space d)
  set h : Space d → ℝ :=
    (closedBall (0 : Space d) (R₀ + max ρ 0)).indicator (ellipticFundamentalSolution hB)
  have hh : Integrable h volume :=
    (integrable_indicator_iff measurableSet_closedBall).2
      ((locallyIntegrable_ellipticFundamentalSolution hd hB).integrableOn_isCompact
        (isCompact_closedBall 0 _))
  have htrans := Metric.tendsto_nhds.1 (tendsto_integral_norm_comp_add_right hh) (ε / M)
    (by positivity)
  rw [Metric.eventually_nhds_iff] at htrans
  obtain ⟨δ, hδ, htransδ⟩ := htrans
  refine ⟨δ, hδ, fun g hgm hgK hgρ X₁ hX₁ X₂ hX₂ hdist => ?_⟩
  have hgM : ∀ Y, |g Y| ≤ M := fun Y =>
    (hgK Y).trans ((le_max_left K 0).trans (by linarith))
  have hint : ∀ X : Space d,
      Integrable (fun Y => ellipticFundamentalSolution hB (X - Y) * g Y) volume := by
    intro X
    have hbase := integrable_indicator_ellipticFundamentalSolution_sub hd hB ρ X
    have hmul := hbase.bdd_mul hgm (Eventually.of_forall fun Y =>
      (Real.norm_eq_abs _).trans_le (hgM Y))
    refine hmul.congr (Eventually.of_forall fun Y => ?_)
    dsimp only
    by_cases hY : Y ∈ closedBall (0 : Space d) ρ
    · rw [Set.indicator_of_mem hY, mul_comm]
    · rw [mem_closedBall_zero_iff, not_le] at hY
      simp [hgρ Y hY]
  rw [Real.dist_eq, ellipticNewtonPotential, ellipticNewtonPotential,
    ← integral_sub (hint X₁) (hint X₂), ← Real.norm_eq_abs]
  have hfun : (fun Y => ellipticFundamentalSolution hB (X₁ - Y) * g Y -
        ellipticFundamentalSolution hB (X₂ - Y) * g Y) =
      fun Y => (ellipticFundamentalSolution hB (X₁ - Y) -
        ellipticFundamentalSolution hB (X₂ - Y)) * g Y :=
    funext fun Y => (sub_mul _ _ _).symm
  rw [hfun]
  have hmaj : Integrable (fun Y => M * ‖h (X₁ - Y) - h (X₂ - Y)‖) volume :=
    ((hh.comp_sub_left X₁).sub (hh.comp_sub_left X₂)).norm.const_mul M
  have hle : ‖∫ Y, (ellipticFundamentalSolution hB (X₁ - Y) -
        ellipticFundamentalSolution hB (X₂ - Y)) * g Y‖ ≤
      M * ∫ Y, ‖h (X₁ - Y) - h (X₂ - Y)‖ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le hmaj (Eventually.of_forall fun Y => ?_)
    by_cases hY : ρ < ‖Y‖
    · simp only [hgρ Y hY, mul_zero, norm_zero]
      positivity
    · push Not at hY
      have hX₁R : ‖X₁‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ hX₁)
      have hX₂R : ‖X₂‖ ≤ R₀ := mem_closedBall_zero_iff.1 (hR₀ hX₂)
      have hYρ : ‖Y‖ ≤ max ρ 0 := hY.trans (le_max_left _ _)
      have hmem1 : X₁ - Y ∈ closedBall (0 : Space d) (R₀ + max ρ 0) :=
        mem_closedBall_zero_iff.2 ((norm_sub_le X₁ Y).trans (by linarith))
      have hmem2 : X₂ - Y ∈ closedBall (0 : Space d) (R₀ + max ρ 0) :=
        mem_closedBall_zero_iff.2 ((norm_sub_le X₂ Y).trans (by linarith))
      dsimp only [h]
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_mem hmem2, norm_mul, Real.norm_eq_abs,
        mul_comm M]
      exact mul_le_mul_of_nonneg_left (hgM Y) (abs_nonneg _)
  have hchg : ∫ Y, ‖h (X₁ - Y) - h (X₂ - Y)‖ = ∫ Z, ‖h (Z + (X₁ - X₂)) - h Z‖ := by
    have hshift := integral_sub_left_eq_self
      (fun Z => ‖h (Z + (X₁ - X₂)) - h Z‖) volume X₂
    rw [← hshift]
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    dsimp only
    have hsub : X₂ - Y + (X₁ - X₂) = X₁ - Y := by abel
    rw [hsub]
  have hlt : ∫ Z, ‖h (Z + (X₁ - X₂)) - h Z‖ < ε / M := by
    have hlt' := htransδ (by rwa [dist_zero_right, ← dist_eq_norm])
    have hnn : 0 ≤ ∫ Z, ‖h (Z + (X₁ - X₂)) - h Z‖ := integral_nonneg fun _ => norm_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hlt'
  calc ‖∫ Y, (ellipticFundamentalSolution hB (X₁ - Y) -
          ellipticFundamentalSolution hB (X₂ - Y)) * g Y‖
      ≤ M * ∫ Y, ‖h (X₁ - Y) - h (X₂ - Y)‖ := hle
    _ = M * ∫ Z, ‖h (Z + (X₁ - X₂)) - h Z‖ := by rw [hchg]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hlt hM0
    _ = ε := mul_div_cancel₀ ε hM0.ne'

/-- **Uniform convergence of elliptic Newtonian potentials on compact sets (Proposition 5.2,
Step 1).** If uniformly bounded densities `fseq j` vanishing outside a fixed ball converge weakly-*
to `f`, then `ellipticNewtonPotential hB (fseq j) → ellipticNewtonPotential hB f` uniformly on
every compact set `s`. -/
theorem tendstoUniformlyOn_ellipticNewtonPotential_of_weakStar (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {K ρ : ℝ}
    {fseq : ℕ → Space d → ℝ} {f : Space d → ℝ}
    (hfseq_m : ∀ᶠ j in atTop, AEStronglyMeasurable (fseq j) volume)
    (hfseq_b : ∀ᶠ j in atTop, ∀ Y, |fseq j Y| ≤ K)
    (hfseq_supp : ∀ᶠ j in atTop, ∀ Y, ρ < ‖Y‖ → fseq j Y = 0)
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ Y, |f Y| ≤ K)
    (hf_supp : ∀ Y, ρ < ‖Y‖ → f Y = 0)
    (hweak : ∀ φ : Space d → ℝ, Integrable φ volume →
      Tendsto (fun j => ∫ Y, fseq j Y * φ Y) atTop (𝓝 (∫ Y, f Y * φ Y)))
    {s : Set (Space d)} (hs : IsCompact s) :
    TendstoUniformlyOn (fun j => ellipticNewtonPotential hB (fseq j))
      (ellipticNewtonPotential hB f) atTop s := by
  have hpt : ∀ X : Space d,
      Tendsto (fun j => ellipticNewtonPotential hB (fseq j) X) atTop
        (𝓝 (ellipticNewtonPotential hB f X)) := by
    intro X
    set φ : Space d → ℝ :=
      (closedBall (0 : Space d) ρ).indicator fun Y => ellipticFundamentalSolution hB (X - Y)
    have hφ : Integrable φ volume :=
      integrable_indicator_ellipticFundamentalSolution_sub hd hB ρ X
    have hlim := hweak φ hφ
    have hlim_eq : ∫ Y, f Y * φ Y = ellipticNewtonPotential hB f X := by
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      by_cases hY : Y ∈ closedBall (0 : Space d) ρ
      · simp [φ, Set.indicator_of_mem hY, mul_comm]
      · rw [mem_closedBall_zero_iff, not_le] at hY
        simp [hf_supp Y hY]
    rw [hlim_eq] at hlim
    refine hlim.congr' ?_
    filter_upwards [hfseq_supp] with j hj
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    by_cases hY : Y ∈ closedBall (0 : Space d) ρ
    · simp [φ, Set.indicator_of_mem hY, mul_comm]
    · rw [mem_closedBall_zero_iff, not_le] at hY
      simp [hj Y hY]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hequi⟩ :=
    exists_dist_ellipticNewtonPotential_lt hd hB K ρ hs (show 0 < ε / 3 by positivity)
  obtain ⟨t, hcover⟩ := hs.elim_finite_subcover (fun x : s => ball (x : Space d) δ)
    (fun _ => isOpen_ball) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self hδ⟩)
  have ht_ev : ∀ᶠ j in atTop, ∀ x ∈ t,
      dist (ellipticNewtonPotential hB f x) (ellipticNewtonPotential hB (fseq j) x) < ε / 3 := by
    rw [Filter.eventually_all_finset]
    intro x _
    have hx := Metric.tendsto_nhds.1 (hpt x) (ε / 3) (by positivity)
    filter_upwards [hx] with j hj
    rwa [dist_comm]
  filter_upwards [hfseq_m, hfseq_b, hfseq_supp, ht_ev] with j hjm hjb hjsupp hjt X hX
  obtain ⟨x, hxt, hXx⟩ := Set.mem_iUnion₂.1 (hcover hX)
  have hxs : (x : Space d) ∈ s := x.2
  have hdist_Xx : dist X (x : Space d) < δ := mem_ball.1 hXx
  have hdist_xX : dist (x : Space d) X < δ := by rwa [dist_comm]
  have h1 : dist (ellipticNewtonPotential hB f X) (ellipticNewtonPotential hB f x) < ε / 3 :=
    hequi f hf_m hf_b hf_supp X hX x hxs hdist_Xx
  have h2 : dist (ellipticNewtonPotential hB f x)
      (ellipticNewtonPotential hB (fseq j) x) < ε / 3 :=
    hjt x hxt
  have h3 : dist (ellipticNewtonPotential hB (fseq j) x)
      (ellipticNewtonPotential hB (fseq j) X) < ε / 3 :=
    hequi (fseq j) hjm hjb hjsupp x hxs X hX hdist_xX
  calc dist (ellipticNewtonPotential hB f X) (ellipticNewtonPotential hB (fseq j) X)
      ≤ dist (ellipticNewtonPotential hB f X) (ellipticNewtonPotential hB f x) +
        dist (ellipticNewtonPotential hB f x) (ellipticNewtonPotential hB (fseq j) x) +
        dist (ellipticNewtonPotential hB (fseq j) x) (ellipticNewtonPotential hB (fseq j) X) :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- **Locally uniform convergence of elliptic Newtonian potentials (Proposition 5.2, Step 1).** -/
theorem tendstoLocallyUniformly_ellipticNewtonPotential_of_weakStar (hd : 2 ≤ d)
    {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) {K ρ : ℝ}
    {fseq : ℕ → Space d → ℝ} {f : Space d → ℝ}
    (hfseq_m : ∀ᶠ j in atTop, AEStronglyMeasurable (fseq j) volume)
    (hfseq_b : ∀ᶠ j in atTop, ∀ Y, |fseq j Y| ≤ K)
    (hfseq_supp : ∀ᶠ j in atTop, ∀ Y, ρ < ‖Y‖ → fseq j Y = 0)
    (hf_m : AEStronglyMeasurable f volume) (hf_b : ∀ Y, |f Y| ≤ K)
    (hf_supp : ∀ Y, ρ < ‖Y‖ → f Y = 0)
    (hweak : ∀ φ : Space d → ℝ, Integrable φ volume →
      Tendsto (fun j => ∫ Y, fseq j Y * φ Y) atTop (𝓝 (∫ Y, f Y * φ Y))) :
    TendstoLocallyUniformly (fun j => ellipticNewtonPotential hB (fseq j))
      (ellipticNewtonPotential hB f) atTop :=
  tendstoLocallyUniformly_iff_forall_isCompact.2 fun _ hs =>
    tendstoUniformlyOn_ellipticNewtonPotential_of_weakStar hd hB hfseq_m hfseq_b hfseq_supp
      hf_m hf_b hf_supp hweak hs

/-- **Proposition 5.2, Step 1.** Let `d ≥ 2`, `n k → ∞`, `R k = n k^{1/d}`, and let `η k` be
nonnegative integer configurations on `ℤ^d × F` with cell sums bounded by `K`, total mass `n k`,
and support confined to `{|l| ≤ C R k}`. Then there exist a strictly increasing subsequence `ψ` and
a measurable density `f : ℝ^d → ℝ` with `0 ≤ f ≤ K`, `∫ f = 1`, and `f = 0` outside
`closedBall 0 C`, such that along `ψ`:
* `∫ f_{ψ j} φ → ∫ f φ` for every integrable `φ`;
* for every positive definite matrix `B`, `ellipticNewtonPotential hB f_{ψ j}` converges locally
  uniformly on `ℝ^d` (hence uniformly on compact sets) to `ellipticNewtonPotential hB f`. -/
theorem exists_subseq_rescaledHeights_limit (hd : 2 ≤ d) {F : Type*} [Fintype F]
    {K C : ℝ} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {η : ℕ → Site d × F → ℤ}
    (hη0 : ∀ k x, 0 ≤ η k x) (hηK : ∀ k l, ∑ j, (η k (l, j) : ℝ) ≤ K)
    (hηmass : ∀ k, ∑ᶠ x, η k x = (n k : ℤ))
    (hηC : ∀ k x, C * rootScale d (n k) < ‖toEuclidean x.1‖ → η k x = 0) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ f : Space d → ℝ,
      Measurable f ∧ (∀ X, 0 ≤ f X ∧ f X ≤ K) ∧ ∫ X, f X = 1 ∧
      (∀ X ∉ closedBall (0 : Space d) C, f X = 0) ∧
      (∀ φ : Space d → ℝ, Integrable φ volume →
        Tendsto (fun j => ∫ X, rescaledHeights (η (ψ j)) (rootScale d (n (ψ j))) X * φ X)
          atTop (𝓝 (∫ X, f X * φ X))) ∧
      ∀ {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef),
        TendstoLocallyUniformly
          (fun j => ellipticNewtonPotential hB
            (rescaledHeights (η (ψ j)) (rootScale d (n (ψ j)))))
          (ellipticNewtonPotential hB f) atTop := by
  have hd0 : 0 < d := by omega
  obtain ⟨ψ, hψ, f, hfm, hf_bounds, hf_int, hfC, hweak⟩ :=
    exists_subseq_tendsto_rescaledHeights_weakStar hd0 hn hη0 hηK hηmass hηC
  refine ⟨ψ, hψ, f, hfm, hf_bounds, hf_int, hfC, hweak, fun hB => ?_⟩
  have hnψ : Tendsto (fun j => n (ψ j)) atTop atTop := hn.comp hψ.tendsto_atTop
  refine tendstoLocallyUniformly_ellipticNewtonPotential_of_weakStar hd hB (K := K) (ρ := C + √d)
    (Eventually.of_forall fun j =>
      (measurable_rescaledHeights (rootScale_nonneg d (n (ψ j)))
        (finite_support_of_eq_zero_of_norm_gt (hηC (ψ j)))).aestronglyMeasurable)
    (Eventually.of_forall fun j Y => by
      rw [abs_of_nonneg (rescaledHeights_nonneg (hη0 (ψ j)) (rootScale d (n (ψ j))) Y)]
      exact rescaledHeights_le (hηK (ψ j)) (rootScale d (n (ψ j))) Y)
    ?_ hfm.aestronglyMeasurable
    (fun Y => by
      rw [abs_of_nonneg (hf_bounds Y).1]
      exact (hf_bounds Y).2)
    (fun Y hY => hfC Y fun hmem => by
      have := mem_closedBall_zero_iff.1 hmem
      linarith [Real.sqrt_nonneg (d : ℝ)])
    hweak
  filter_upwards [hnψ.eventually_ge_atTop 1] with j hj Y hY
  exact rescaledHeights_eq_zero_of_norm_gt (one_le_rootScale hj) (hηC (ψ j)) hY

end RandomSandpile
