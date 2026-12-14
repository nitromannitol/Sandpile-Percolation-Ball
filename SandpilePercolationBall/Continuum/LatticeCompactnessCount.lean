import SandpilePercolationBall.Lattice.Basic
import Mathlib.Data.Pi.Interval
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Counting lattice points at a large scale

Seen from a centre `z ∈ ℤ^d` at scale `l > 0`, a site `y` sits at the point
`scaledPos l z y = (y - z) / l` of `ℝ^d`. This file proves the two counting facts needed to pass
from lattice sums to integrals:

* `finite_setOf_dist_toEuclidean_le`: only finitely many sites lie within a given distance of `z`;
  `siteBall z R` is the finite set of these sites.
* `card_mul_le_volume_cthickening`: if `S` is a finite set of sites whose scaled positions lie in a
  set `A`, then `#S · l^{-d} ≤ vol(A_{√d / l})`, where `A_r` is the closed `r`-thickening of `A`.
  The half-open cubes of side `1 / l` attached to the scaled sites are pairwise disjoint, have
  volume `l^{-d}` and lie within distance `√d / l` of their corner.
-/

open MeasureTheory Metric Set
open scoped ENNReal

namespace SandpileBall

variable {d : ℕ}

/-- The position `(y - z) / l` of the site `y`, seen from the centre `z` at scale `l`. -/
noncomputable def scaledPos (l : ℝ) (z y : Site d) : Space d :=
  l⁻¹ • (toEuclidean y - toEuclidean z)

@[simp]
lemma scaledPos_apply (l : ℝ) (z y : Site d) (i : Fin d) :
    scaledPos l z y i = l⁻¹ * ((y i : ℝ) - z i) := by
  simp [scaledPos]

lemma norm_scaledPos {l : ℝ} (hl : 0 < l) (z y : Site d) :
    ‖scaledPos l z y‖ = l⁻¹ * dist (toEuclidean y) (toEuclidean z) := by
  rw [scaledPos, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hl.le), dist_eq_norm]

lemma scaledPos_mem_closedBall {l K : ℝ} (hl : 0 < l) {z y : Site d}
    (hy : dist (toEuclidean y) (toEuclidean z) ≤ K * l) :
    scaledPos l z y ∈ closedBall (0 : Space d) K := by
  rw [mem_closedBall_zero_iff, norm_scaledPos hl]
  calc l⁻¹ * dist (toEuclidean y) (toEuclidean z) ≤ l⁻¹ * (K * l) := by gcongr
    _ = K := by field_simp

/-- Only finitely many sites lie within distance `R` of a given site. -/
theorem finite_setOf_dist_toEuclidean_le (z : Site d) (R : ℝ) :
    {y : Site d | dist (toEuclidean y) (toEuclidean z) ≤ R}.Finite := by
  refine (Set.finite_Icc (z - fun _ => ⌈R⌉) (z + fun _ => ⌈R⌉)).subset fun y hy => ?_
  have hy' : ‖toEuclidean y - toEuclidean z‖ ≤ R := by
    rw [← dist_eq_norm]
    exact hy
  have hi : ∀ i, |(y i : ℝ) - z i| ≤ R := fun i => by
    have h := (PiLp.norm_apply_le (toEuclidean y - toEuclidean z) i).trans hy'
    simpa [Real.norm_eq_abs] using h
  have hR := Int.le_ceil R
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h : (((z i - ⌈R⌉ : ℤ)) : ℝ) ≤ y i := by
      push_cast
      linarith [(abs_le.1 (hi i)).1]
    exact_mod_cast h
  · have h : (y i : ℝ) ≤ ((z i + ⌈R⌉ : ℤ) : ℝ) := by
      push_cast
      linarith [(abs_le.1 (hi i)).2]
    exact_mod_cast h

/-- The finite set of sites within distance `R` of the site `z`. -/
noncomputable def siteBall (z : Site d) (R : ℝ) : Finset (Site d) :=
  (finite_setOf_dist_toEuclidean_le z R).toFinset

@[simp]
lemma mem_siteBall {z y : Site d} {R : ℝ} :
    y ∈ siteBall z R ↔ dist (toEuclidean y) (toEuclidean z) ≤ R :=
  Set.Finite.mem_toFinset _

/-- The half-open cube of side `l⁻¹` whose lowest corner is the scaled position of `y`. -/
def scaledCube (l : ℝ) (z y : Site d) : Set (Space d) :=
  WithLp.ofLp ⁻¹' (univ.pi fun i => Ico (scaledPos l z y i) (scaledPos l z y i + l⁻¹))

lemma mem_scaledCube {l : ℝ} {z y : Site d} {x : Space d} :
    x ∈ scaledCube l z y ↔ ∀ i, scaledPos l z y i ≤ x i ∧ x i < scaledPos l z y i + l⁻¹ := by
  simp [scaledCube]

lemma measurableSet_scaledCube (l : ℝ) (z y : Site d) : MeasurableSet (scaledCube l z y) :=
  WithLp.measurable_ofLp 2 _ (MeasurableSet.univ_pi fun _ => measurableSet_Ico)

lemma volume_scaledCube (l : ℝ) (z y : Site d) :
    volume (scaledCube l z y) = ENNReal.ofReal l⁻¹ ^ d := by
  rw [scaledCube, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, Real.volume_pi_Ico]
  simp

/-- The cubes attached to distinct sites are disjoint. -/
lemma pairwiseDisjoint_scaledCube {l : ℝ} (hl : 0 < l) (z : Site d) (S : Set (Site d)) :
    S.PairwiseDisjoint (scaledCube l z) := by
  intro y _ y' _ hne
  refine Set.disjoint_left.2 fun x hx hx' => hne (funext fun i => ?_)
  obtain ⟨h1, h2⟩ := mem_scaledCube.1 hx i
  obtain ⟨h1', h2'⟩ := mem_scaledCube.1 hx' i
  simp only [scaledPos_apply] at h1 h2 h1' h2'
  have hinv : 0 < l⁻¹ := inv_pos.2 hl
  have a : (y i : ℝ) < y' i + 1 := by
    have : l⁻¹ * ((y i : ℝ) - z i) < l⁻¹ * ((y' i : ℝ) - z i + 1) := by linarith
    linarith [lt_of_mul_lt_mul_left this hinv.le]
  have b : (y' i : ℝ) < y i + 1 := by
    have : l⁻¹ * ((y' i : ℝ) - z i) < l⁻¹ * ((y i : ℝ) - z i + 1) := by linarith
    linarith [lt_of_mul_lt_mul_left this hinv.le]
  have a' : y i < y' i + 1 := by exact_mod_cast a
  have b' : y' i < y i + 1 := by exact_mod_cast b
  omega

/-- The cube attached to a site lies within distance `√d / l` of its corner. -/
lemma scaledCube_subset_closedBall {l : ℝ} (hl : 0 < l) (z y : Site d) :
    scaledCube l z y ⊆ closedBall (scaledPos l z y) (√d * l⁻¹) := by
  intro x hx
  rw [mem_closedBall, EuclideanSpace.dist_eq]
  have hcoord : ∀ i, dist (x i) (scaledPos l z y i) ^ 2 ≤ l⁻¹ ^ 2 := fun i => by
    obtain ⟨h1, h2⟩ := mem_scaledCube.1 hx i
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc √(∑ i, dist (x i) (scaledPos l z y i) ^ 2) ≤ √(∑ _i : Fin d, l⁻¹ ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
    _ = √d * l⁻¹ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (inv_nonneg.2 hl.le)]

/-- **Lattice-point count.** If the scaled positions of the sites of a finite set `S` lie in `A`,
then `#S · l^{-d}` is at most the volume of the closed `√d / l`-thickening of `A`. -/
theorem card_mul_le_volume_cthickening {l : ℝ} (hl : 0 < l) (z : Site d) {S : Finset (Site d)}
    {A : Set (Space d)} (hS : ∀ y ∈ S, scaledPos l z y ∈ A) :
    (S.card : ℝ≥0∞) * ENNReal.ofReal l⁻¹ ^ d ≤ volume (cthickening (√d * l⁻¹) A) := by
  calc (S.card : ℝ≥0∞) * ENNReal.ofReal l⁻¹ ^ d = ∑ y ∈ S, volume (scaledCube l z y) := by
        simp [volume_scaledCube]
    _ = volume (⋃ y ∈ S, scaledCube l z y) :=
        (measure_biUnion_finset (pairwiseDisjoint_scaledCube hl z _)
          fun y _ => measurableSet_scaledCube l z y).symm
    _ ≤ volume (cthickening (√d * l⁻¹) A) :=
        measure_mono (iUnion₂_subset fun y hy => (scaledCube_subset_closedBall hl z y).trans
          (closedBall_subset_cthickening (hS y hy) _))

/-- Real-valued form of `card_mul_le_volume_cthickening`. -/
theorem card_mul_le_volume_real_cthickening {l : ℝ} (hl : 0 < l) (z : Site d)
    {S : Finset (Site d)} {A : Set (Space d)} (hS : ∀ y ∈ S, scaledPos l z y ∈ A)
    (hA : volume (cthickening (√d * l⁻¹) A) ≠ ∞) :
    (S.card : ℝ) * l⁻¹ ^ d ≤ volume.real (cthickening (√d * l⁻¹) A) := by
  have h := ENNReal.toReal_mono hA (card_mul_le_volume_cthickening hl z hS)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.2 hl.le),
    ENNReal.toReal_natCast] at h

end SandpileBall
